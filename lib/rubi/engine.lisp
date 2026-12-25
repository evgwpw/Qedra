; rubi/engine.lisp — движок правил Rubi (RUBI.1): порядок правил, индексация, int-check.
; Правила генерируются tools/rubi в lib/rubi/rules и грузятся лениво при первом вызове.
(module rubi
  (export rubi-integrate rubi-integrate-form rubi-integrate-within rubi-integrate-within-steps rubi-trace-run))

; общий бюджет вызова по часам (с загрузкой правил), с — потолок от зависаний: основной бюджет — шаги (rubi-step-limit).
; Стенд даёт задаче 20 с и при превышении перезапускает процесс, поэтому потолок меньше (иначе TIMEOUT + холодный старт).
(define rubi-time-limit 15.0)
; STEPS.LIMIT.1: бюджет в шагах ядра (builtin step-count, поле total) на ВЫЗОВ движка; #f — только часы.
; Число — детерминированная граница, не зависящая от нагрузки машины; превышение — тот же исход, что истечение времени
; (unknown, причина budget). Часы rubi-time-limit остаются потолком от зависаний. Шаги проверяются при входе в каждую
; подзадачу rubi-int (rubi-steps-over?), поэтому одна долгая операция F# проверку не прерывает — её ограничат часы.
; Умолчание 100 млн шагов — решение пользователя 2026-12-10 (как int-rubi-step-limit каскада с 2026-12-03): пилоты порта
; на часах (4 с) меняли вердикт 30–40 пограничных задач от нагрузки стенда.
(define rubi-step-limit 100000000)
(define *rubi-step-end* #f)     ; абсолютное значение счётчика шагов, при превышении которого вызов обрывается
(define *rubi-steps-hit* #f)    ; в этом вызове бюджет шагов исчерпан
(define (rubi-steps-over?)
  (and *rubi-step-end*
       (or *rubi-steps-hit*
           (if (> (cdr (assoc 'total (step-count))) *rubi-step-end*)
               (begin (set! *rubi-steps-hit* #t) #t)
               #f))))
(define rubi-max-depth 32)
(define *rubi-rules* '())
; корзины по обязательным головам образца (RUBI.SPEED) — не путать с *rubi-index* (RUBI.INDEX, флаг включения)
(define *rubi-hindex* (make-hash))
(define *rubi-prepared* (make-hash))  ; id → (np ip vars): образец компилируется при первом использовании
(define *rubi-fixed* (make-hash))     ; id → (cond . rhs) с переписанными именами исходника Rubi
(define *rubi-cond-fns* (make-hash))  ; id → замыкание условия: (lambda (binds) ...) без eval на кандидата
(define *rubi-failed* (make-hash))    ; выражение → (таблица id → #t): неудачи одного вызова rubi-integrate
(define *rubi-cache-hits* 0)          ; сколько раз кэш неудач сэкономил попытку
(define *rubi-cands2* (make-hash))    ; выражение → кандидаты, прошедшие отсев по головам и форме (RUBI.S8)
(define *rubi-flat-forms* (make-hash)) ; RUBI-15: выражение → каноническая плоская запись (ac-norm) для запасного сопоставления
(define *rubi-errors* (make-hash))    ; текст ошибки вычисления правила → число (диагностика)
(define *rubi-loaded* #f)
(define *rubi-depth* 0)
(define *rubi-stack* '())
; RUBI.SPEED.PROFILE: id правила -> сколько записей с ним на стеке (меняется только вместе со стеком, см. rubi-stack-push!/pop!)
(define *rubi-stack-ids* (make-hash))
(define (rubi-stack-push! key)
  (hash-set! *rubi-stack-ids* (car key) (+ 1 (hash-ref *rubi-stack-ids* (car key) 0)))
  (set! *rubi-stack* (cons key *rubi-stack*)))
(define (rubi-stack-pop!)
  (if (pair? *rubi-stack*)
      (let ((id (car (car *rubi-stack*))))
        (hash-set! *rubi-stack-ids* id (- (hash-ref *rubi-stack-ids* id 1) 1))
        (set! *rubi-stack* (cdr *rubi-stack*)))))
(define *rubi-last-reason* #f)
(define *rubi-last-rule* #f)
(define *rubi-tries* 0)
(define *rubi-ord* 0)
(define rubi-rule-files '())

; RUBI.9: профиль по фазам. Включается флагом *rubi-prof*; в обычной работе цена — одна проверка #f.
; Времена инклюзивные: eval включает вложенные вызовы, match и check — листовые фазы.
; eval-self считается как «своё время минус вложенные вызовы»; у вызова, прерванного бюджетом,
; стек не разматывается и self выходит отрицательным — такие замеры годны только для завершённых задач.
(define *rubi-prof* #f)
(define *rubi-p-match* 0)
(define *rubi-p-eval* 0)
(define *rubi-p-check* 0)
(define *rubi-p-matches* 0)
(define *rubi-p-evals* 0)
(define *rubi-p-checks* 0)
(define *rubi-p-calls* 0)
; для eval: сумма времени всех вызовов (sum) и своё время за вычетом вложенных (self)
(define *rubi-p-eval-sum* 0)
(define *rubi-p-eval-self* 0)
; RUBI.13: учёт вычислений условий правил — сколько вызовов, сколько времени, самые медленные.
(define *rubi-p-cond* 0)
(define *rubi-cond-calls* 0)
(define *rubi-cond-slow* '())
(define *rubi-cond-slow-limit* 5)
(define *rubi-rhs-slow* '())
(define *rubi-matched* '())
; RUBI.SPEED (шаг 1): распределение исходов проверки ответа (simplify/together/numeric/bad/skip) и
; счётчики кэша кандидатов на выражение — только под *rubi-prof*, в обычном режиме не считаются.
(define *rubi-chk-how* (make-hash))
; RUBI.CH567.2: диагностика причин отказа int-check — при *rubi-chk-trace* сюда складываются отвергнутые
; кандидаты задачи: список (правило ответ подынтегральное). Флаг по умолчанию #f, на поведение движка не
; влияет (только запись); чистит список вызывающий (tools/rubi/check-diag.lisp).
(define *rubi-chk-trace* #f)
(define *rubi-chk-log* '())
(define *rubi-p-candhit* 0)
(define *rubi-p-candmiss* 0)
(define *rubi-p-candn* 0)
; Этап C: мемоизация «выражение → результат | unknown» в пределах вызова, журнал причин отказа;
; настенные 5 с — единственный реальный бюджет (см. ниже про предел попыток).
(define *rubi-memo* (make-hash))
(define *rubi-fail-reasons* '())
; Предел попыток сопоставления на задачу — только страховка от бесконечного перебора, а не бюджет.
; Замер (2026-11-08): задача t_1_1_1_3/34 берётся после **6 215** попыток за 414 мс — прежние 5 000
; отсекали готовый ответ, а 3 000 на пилоте стоили 61 OK. Самая быстрая наблюдённая скорость —
; ≈15 000 попыток/с, значит 5 с настенного бюджета позволяют ≈75 000 попыток: 100 000 заведомо
; выше и внутри бюджета не срабатывает.
; RUBI-16: с плоским сопоставлением для ВСЕХ образцов (Flat как в источнике) 4.1.10/336, 345 идут
; путём источника (4.3.10 #2 с tan[e+k·π+f·x], k=1/2: E^(iπ)→−1) и берутся за 102 488 / 101 142
; попытки — прежний предел 100 000 отсекал готовый ответ; 120 000 — та же страховка, не бюджет.
(define *rubi-tries-limit* 120000)
; RUBI-18: исчерпана ли страховка поиска — причины те же, что у входа rubi-int (попытки, шаги). Пока она исчерпана,
; rubi-int сразу отказывает; перебор кандидатов уже идущих (родительских) уровней должен прекратиться, а не
; перебирать оставшихся кандидатов: rubi-loop* спрашивает это на входе каждого шага и возвращает unknown.
; Только дешёвые проверки: сравнение счётчика попыток и флаг *rubi-steps-hit* (его ставит rubi-steps-over? на входе
; rubi-int; сам step-count на каждом кандидате не зовём — это аллокация на горячем пути).
(define (rubi-limit-hit)
  (cond ((> *rubi-tries* *rubi-tries-limit*) 'tries)
        (*rubi-steps-hit* 'budget)
        (else #f)))
; EX.EXPLAIN: журнал шагов правил Rubi (рамка rubi-step). #f — рамки не пишутся (ни в steps, ни в attempts):
; объяснение отказа Rubi остаётся, но перебор правил (сколько и каких успело до бюджета) не зависит от скорости
; машины. Движок и проверки не меняются, пишется только журнал.
(define *rubi-step-log* #t)
; RUBI.STEPS: правила, чей ответ отвергнут проверкой int-check ((id . ответ)); пишется только при включённом журнале шагов.
; Рамка rubi-step закрывается до проверки, и integrate (int-rubi-call) по этому списку убирает такие рамки из журнала.
(define *rubi-rejected* '())
; Семантика источника: первое правило, чьи образец и условие подошли, окончательное — даже если его правая
; часть дала `unknown` (вложенный Int отказал): Int остаётся невычисленным, следующее правило не пробуется.
; Перебор следующего кандидата — только после ошибки правой части или провала int-check (RUBI.19, RUBI.FLAGS.D).

; ---------- RUBI.BACKTRACK (шаг 0): счётчики откатов ----------
; Откат — переход к следующему кандидату после того, как подошедшее по образцу и условию правило не дало принятого
; ответа (int-check, метка отказа в правой части, ошибка вычисления). Счётчики нужны для замера: сколько ответов
; получено через откат и по каким правилам, сколько откатов уходит в главу 9. Стоимость — hash-ref на откат,
; на результат не влияют.
(define *rubi-bt-n* 0)                   ; откатов за задачу
(define *rubi-bt-ne* (make-hash))        ; выражение -> #t: для него уже был откат
(define *rubi-bt-win* '())               ; id правила -> сколько ответов дано после отката на том же выражении
(define *rubi-bt-wins* 0)
(define *rubi-bt-9x* '())                ; id правила главы 9, к которому пришёл откат -> сколько раз
(define *rubi-bt-9x-n* 0)
(define (rubi-bt-reset)
  (set! *rubi-bt-n* 0)
  (set! *rubi-bt-ne* (make-hash))
  (set! *rubi-bt-win* '())
  (set! *rubi-bt-wins* 0)
  (set! *rubi-bt-9x* '())
  (set! *rubi-bt-9x-n* 0))
; счётчик в alist «ключ -> число» (без set-cdr!: пересборка, как в rubi-note-reason)
(define (rubi-bt-bump alst k)
  (let* ((old (assoc k alst))
         (n (+ 1 (if old (cdr old) 0))))
    (cons (cons k n) (filter (lambda (p) (not (equal? (car p) k))) alst))))
; id правила вида "Rubi 1.1.2.5 #11" или "9.3 #17" — номер главы
(define (rubi-rule-chapter id)
  (let ((s (if (string-contains? id "Rubi ") (substring id 5 (string-length id)) id)))
    (if (> (string-length s) 0) (substring s 0 1) "")))
; отметить откат: id — отказавшее правило, nx — правило, к которому переходим (первый из оставшихся кандидатов)
(define (rubi-bt-fallback ne id nx)
  (set! *rubi-bt-n* (+ *rubi-bt-n* 1))
  (hash-set! *rubi-bt-ne* ne #t)
  ; счётчик: откат пришёл к правилу главы 9 (диагностика, на выбор ответа не влияет)
  (if (and nx (equal? (rubi-rule-chapter nx) "9"))
      (begin (set! *rubi-bt-9x-n* (+ *rubi-bt-9x-n* 1))
             (set! *rubi-bt-9x* (rubi-bt-bump *rubi-bt-9x* nx))))
  #t)
; ответ на выражении ne дало правило id; если до этого на ne был откат — это «ответ через откат»
(define (rubi-bt-win ne id)
  (if (hash-ref *rubi-bt-ne* ne #f)
      (begin (set! *rubi-bt-wins* (+ *rubi-bt-wins* 1))
             (set! *rubi-bt-win* (rubi-bt-bump *rubi-bt-win* id))))
  #t)

; ---------- RUBI.FLAGS.D: ограничение перебора главы 9 снято ----------
; Прежний предел *rubi-bt-9x-tries* (5 000 попыток на подвыражение после отказа правила своей главы)
; и признак *rubi-bt-no9* были костылём RUBI.BACKTRACK: на rubi-ell1/3 перебор 9.x съедал бюджет.
; В источнике такого ограничения нет — перебор идёт по порядку файлов до конца, а отказ правила с
; 0^(-1) в правой части предотвращает условие правила, а не предел попыток (см. реестр, RUBI.FLAGS.D).

; Журнал причин отказа: alist (причина . число), чтобы гистограмму можно было напечатать в профиле.
(define (rubi-note-reason why)
  (let* ((old (assoc why *rubi-fail-reasons*))
         (n (+ 1 (if old (cdr old) 0))))
    (set! *rubi-fail-reasons*
          (cons (cons why n)
                (filter (lambda (p) (not (equal? (car p) why))) *rubi-fail-reasons*)))))

(define (rubi-prof-reset)
  (set! *rubi-p-match* 0)
  (set! *rubi-p-eval* 0)
  (set! *rubi-p-check* 0)
  (set! *rubi-p-matches* 0)
  (set! *rubi-p-evals* 0)
  (set! *rubi-p-checks* 0)
  (set! *rubi-p-calls* 0)
  (set! *rubi-p-eval-sum* 0)
  (set! *rubi-p-eval-self* 0)
  (set! *rubi-p-cond* 0)
  (set! *rubi-p-prep* 0)
  (set! *rubi-p-norm* 0)
  (set! *rubi-p-inert* 0)
  (set! *rubi-p-inertn* 0)
  (set! *rubi-p-deact* 0)
  (set! *rubi-p-deactn* 0)
  (set! *rubi-p-step* 0)
  (set! *rubi-p-inner* 0)
  (set! *rubi-p-rhs* 0)
  (set! *rubi-p-err* 0)
  (set! *rubi-p-scan* 0)
  (set! *rubi-p-idxn* 0)
  (set! *rubi-p-int-acc* 0)
  (set! *rubi-cond-calls* 0)
  (set! *rubi-cond-slow* '())
  (set! *rubi-rhs-slow* '())
  (set! *rubi-chk-how* (make-hash))
  (set! *rubi-p-candhit* 0)
  (set! *rubi-p-candmiss* 0)
  (set! *rubi-p-candn* 0)
  (set! *rubi-matched* '()))

; Топ частот по хэш-таблице «ключ → число»: ошибки правил и вызовы заглушек — гистограммы
; для выбора того, что реализовывать следующим (этап D).
(define (rubi-hist-top h n)
  (take (sort (map (lambda (k) (cons (hash-ref h k 0) k)) (hash-keys h))
              (lambda (a b) (> (car a) (car b))))
        n))

(define (rubi-error-top n) (rubi-hist-top *rubi-errors* n))

(define (rubi-prof-data)
  (list (cons 'calls *rubi-p-calls*)
        (cons 'matches *rubi-p-matches*)
        (cons 'match-us *rubi-p-match*)
        (cons 'evals *rubi-p-evals*)
        (cons 'eval-us *rubi-p-eval*)
        (cons 'eval-self *rubi-p-eval-self*)
        (cons 'checks *rubi-p-checks*)
        (cons 'check-us *rubi-p-check*)
        (cons 'prep-us *rubi-p-prep*)
        (cons 'norm-us *rubi-p-norm*)
        (cons 'inert-us *rubi-p-inert*)
        (cons 'inert-n *rubi-p-inertn*)
        (cons 'deact-us *rubi-p-deact*)
        (cons 'deact-n *rubi-p-deactn*)
        (cons 'step-us *rubi-p-step*)
        (cons 'inner-us *rubi-p-inner*)
        (cons 'rhs-us *rubi-p-rhs*)
        (cons 'err-us *rubi-p-err*)
        (cons 'scan-us *rubi-p-scan*)
        (cons 'idx-n *rubi-p-idxn*)
        (cons 'cond-calls *rubi-cond-calls*)
        (cons 'chk-how (rubi-hist-top *rubi-chk-how* 6))
        (cons 'cand-hit *rubi-p-candhit*)
        (cons 'cand-miss *rubi-p-candmiss*)
        (cons 'cand-n *rubi-p-candn*)
        (cons 'cond-us *rubi-p-cond*)
        (cons 'cond-slow *rubi-cond-slow*)
        (cons 'rhs-slow *rubi-rhs-slow*)
        (cons 'fail-reasons *rubi-fail-reasons*)
        (cons 'tries *rubi-tries*)
        (cons 'errors (rubi-error-top 20))
        (cons 'stubs (rubi-hist-top rubi::*rubi-stub-calls* 20))
        (cons 'matched *rubi-matched*)))

; RUBI.S16: образцы с Sqrt/Exp приводятся к степеням так же, как выражение (rubi-int-body: головы, (u^p)^q,
; ac-norm): раньше образец (/ 1 (sqrt (+ a (* b x^2)))) оставался с головой sqrt, а выражение к тому времени уже
; было (^ u -1/2) - 505 правил главы 1 (1.1.2.1 #16-#18 = ∫1/sqrt(a + b x^2) и др.) не срабатывали никогда;
; головы sqrt/exp также попадали в обязательные головы индекса, которых в выражении нет.
(define (rubi-pat-normalize pat)
  ; RUBI.NF: образец нормализуется ТОЙ ЖЕ функцией формы, что и выражение (одна форма на обе стороны
  ; сопоставления): головы sqrt/exp/I, `/`→^-1, свёртка чисел, склейка оснований, целая степень произведения
  (rubi-nf pat))

(define (rubi-add-rule id pat0 cond rhs &rest cls)
  (set! *rubi-rules*
        (let ((pat (rubi-pat-normalize pat0)))
          (cons (list *rubi-ord* id pat cond rhs #f (rubi-pat-heads pat '())
                      (rubi-pat-min-factors pat) (rubi-pat-exponents pat '())
                      #f (not (null? cond))
                      ; R175.K4.INERT: класс образца по регистру голов источника (active/inert/neutral)
                      (if (null? cls) 'neutral (car cls)))
                *rubi-rules*)))
  (set! *rubi-ord* (+ *rubi-ord* 1)))

; RUBI.6.2: файлы правил - данные, а не вызовы rubi-add-rule на каждое правило, и в двух частях:
;   <файл>.lisp       (rubi-rules-data "файл" '(("id" образец условие? головы мин-множителей показатели) ...))
;   <файл>.body.lisp  (rubi-bodies-data '(("id" условие правая-часть) ...))
;   <файл>.nf.lisp    (rubi-rules-nf-data '((id образец головы мин-множителей показатели) ...)) — только те
;                     правила, у которых образец единой формы (rubi-nf) отличается от базовой записи файла
;                     (ac-norm); файл читается всегда (tools/rubi/precompute.mjs). RUBI.FLAGS.A: флага формы
;                     больше нет — форма одна (единая); базовая запись остаётся данными генератора.
; RUBI.GEN.2: все 8506 образцов нормализовались при загрузке (rubi-rules-data) и ещё раз в rubi-build-index, и
; задача на стенде убивалась таймаутом 5 с. Теперь единая форма предвычислена: отличия — в <файл>.nf.lisp,
; образец уже нормализован (в rubi-build-index он же идёт как «образец для индекса»).
; Образец нормализован (rubi-pat-normalize), поля индекса вычислены tools/rubi/precompute.mjs; условие? - есть ли
; условие (#t/#f). Условия и правые части занимают ≈ 70 % текста, но нужны только правилам, чей образец подошёл,
; поэтому файл с телами читается при первом обращении к любому его правилу (rubi-fixed, rubi-cond-fn).
; Запись правила: (порядок id образец условие правая-часть подготовленный головы мин-множителей показатели
; файл условие? класс); у правил из rubi-add-rule (тесты) условие и правая часть лежат в записи, файл = #f.
; Порядок и учёт *rubi-ord* те же, что у rubi-add-rule.
; RUBI.CH8: головы спецфункций. Образцы правил 2.x/8.x записаны именами исходника Rubi (ProductLog, Erfc, FresnelS,
; SinIntegral, ExpIntegralEi, ...), а вход и ответы — головами диалекта (lambert_w, erfc, Si, Ei, ...), поэтому
; правила на такие головы не срабатывали вовсе (343 задачи гл. 8 с LambertW). Единые имена — те, что печатают обёртки
; правых частей (utils.lisp: rubi-fresnel-s → fresnel_s, rubi-sin-integral → sin_integral, ...): образцы переводятся
; при загрузке (*rubi-head-alias-pat*), вход — в rubi-integrate* (*rubi-head-alias-in*).
(define *rubi-head-alias-pat*
  '((ProductLog . lambert_w) (Erfc . erfc) (Erfi . erfi) (FresnelS . fresnel_s) (FresnelC . fresnel_c)
    (SinIntegral . sin_integral) (CosIntegral . cos_integral) (SinhIntegral . sinh_integral)
    (CoshIntegral . cosh_integral) (ExpIntegralEi . exp_integral_ei) (ExpIntegralE . exp_integral_e)
    (LogIntegral . log_integral) (LogGamma . log_gamma) (PolyGamma . poly_gamma)))
(define *rubi-head-alias-in*
  '((LambertW . lambert_w) (lambertw . lambert_w) (Si . sin_integral) (Ci . cos_integral) (Shi . sinh_integral)
    (Chi . cosh_integral) (Ei . exp_integral_ei) (li . log_integral) (expint . exp_integral_e)
    (fresnels . fresnel_s) (fresnelc . fresnel_c) (loggamma . log_gamma) (polygamma . poly_gamma)))
; переименование голов (car списков) по таблице; (quote ...) не трогается
(define (rubi-rename-heads f tbl)
  (cond ((not (pair? f)) f)
        ((equal? (car f) 'quote) f)
        (else (let ((a (and (symbol? (car f)) (assoc (car f) tbl))))
                (cons (if a (cdr a) (rubi-rename-heads (car f) tbl))
                      (map (lambda (g) (rubi-rename-heads g tbl)) (cdr f)))))))
(define (rubi-rename-head-names l tbl)
  (map (lambda (s) (let ((a (and (symbol? s) (assoc s tbl)))) (if a (cdr a) s))) l))

(define (rubi-rules-data file entries)
  (let loop ((l entries) (rules *rubi-rules*) (ord *rubi-ord*))
    (if (null? l)
        (begin (set! *rubi-rules* rules) (set! *rubi-ord* ord))
        (let ((e (car l)))
          (loop (cdr l)
                (cons (let ((p0 (rubi-rename-heads (cadr e) *rubi-head-alias-pat*)))
                        ; RUBI.GEN.2: поля (образец, головы, мин. число множителей, показатели) предвычислены
                        ; tools/rubi/precompute.mjs для обеих форм, поэтому при загрузке ничего не считается:
                        ; образцы единой формы (#t) приходят отдельным файлом <файл>.nf.lisp
                        ; (rubi-apply-nf-overrides). Раньше под #t здесь нормализовались все 8506 образцов —
                        ; холодный старт 8,8 с против 2,95 с при #f.
                        (list ord (car e) p0 #f #f #f
                              (let ((hs (nth e 3)))
                                (if (pair? hs) (rubi-rename-head-names hs *rubi-head-alias-pat*) hs))
                              (nth e 4) (nth e 5) file (caddr e)
                              ; R175.K4.INERT: класс образца (active/inert/neutral), предвычислен генератором
                              (if (> (length e) 6) (nth e 6) 'neutral)))
                      rules)
                (+ ord 1))))))

; RUBI.GEN.2: <файл>.nf.lisp — правила, у которых образец единой формы (#t) отличается от старой (#f).
; Собираем их в *rubi-nf-overrides* и после загрузки всех файлов подменяем в записях правил (порядок полей тот же).
; RUBI.GEN.3: каждый .nf.lisp ДОБАВЛЯЕТ записи, а не перезаписывает список: раньше здесь стояло set!, и после
; цикла загрузки в *rubi-nf-overrides* оставались записи только последнего файла (а применялись они вообще до
; цикла, когда список был пуст) — при #t движок работал со старыми образцами, и «быстрый» холодный старт был
; быстрым именно потому, что отличия не применялись.
(define *rubi-nf-overrides* '())   ; ((id образец головы мин-множителей показатели) ...)
; RUBI.NF.CH48: образцы в .nf.lisp тоже записаны именами исходника Rubi (ProductLog, ...) — как и базовые.
; Раньше подмена ставила такой образец в правило без rubi-rename-heads, и голова правила снова становилась
; ProductLog: правило 8.9 #37 переставало совпадать с lambert_w (при #t глава 8.9 — 198 потерь).
(define (rubi-rules-nf-data entries)
  (set! *rubi-nf-overrides*
        (append (map (lambda (e)
                       (list (car e)
                             (rubi-rename-heads (nth e 1) *rubi-head-alias-pat*)
                             (let ((hs (nth e 2)))
                               (if (pair? hs) (rubi-rename-head-names hs *rubi-head-alias-pat*) hs))
                             (nth e 3) (nth e 4)
                             ; R175.K4.INERT: класс образца есть и в отличиях единой формы
                             (if (> (length e) 5) (nth e 5) 'neutral)))
                     entries)
                *rubi-nf-overrides*)))
(define (rubi-apply-nf-overrides)
  (if (null? *rubi-nf-overrides*)
      #f
      (let ((h (make-hash)))
        (for-each (lambda (o) (hash-set! h (car o) o)) *rubi-nf-overrides*)
        (set! *rubi-rules*
              (map (lambda (r)
                     (let ((o (hash-ref h (nth r 1) #f)))
                       (if o
                           (list (nth r 0) (nth r 1) (nth o 1) (nth r 3) (nth r 4) (nth r 5)
                                 (nth o 2) (nth o 3) (nth o 4) (nth r 9) (nth r 10)
                                 (if (> (length o) 5) (nth o 5) (nth r 11)))
                           r)))
                   *rubi-rules*))
        (set! *rubi-nf-overrides* '()))))

; файл отличий есть не у каждого правила-файла (только там, где формы различаются) — отсутствие не ошибка
(define (rubi-load-nf-file f)
  (try (load (string-append lib-dir "rubi/rules/" f ".nf.lisp"))
       (lambda (e) (if (string-contains? (to-string e) "файл не найден") #f (error (to-string e))))))

(define *rubi-bodies* (make-hash))          ; id -> (условие . правая-часть) из прочитанных <файл>.body.lisp
(define *rubi-bodies-loaded* (make-hash))   ; файл -> #t
(define (rubi-bodies-data entries)
  (for-each (lambda (e) (hash-set! *rubi-bodies* (car e) (cons (cadr e) (caddr e)))) entries))
(define (rubi-load-bodies file)
  (if (not (hash-ref *rubi-bodies-loaded* file #f))
      (begin (hash-set! *rubi-bodies-loaded* file #t)
             (load (string-append lib-dir "rubi/rules/" file ".body.lisp")))))


; Имена исходника Rubi, попавшие в сгенерированные условия и правые части без перевода:
; not-equal (!=), part ([[i]]), diff (D[u,x] — у нас порядок аргументов обратный).
; Переписываются в приватные обёртки Rubi; (quote ...) не трогается.
(define (rubi-fix-names f)
  (cond ((symbol? f)
         (cond ((equal? f 'not-equal) 'rubi::rubi-not-equal)
               ((equal? f 'part) 'rubi::rubi-part)               ((equal? f 'diff) 'rubi::rubi-diff)
               ((equal? f 'Apart) 'rubi::rubi-apart)
               ((equal? f 'SmartApart) 'rubi::rubi-smart-apart)
               (else f)))
        ((pair? f)
         (cond
           ; Ветвь `If[условие, результат, неприменимо]` правой части: генератор записал её как 'unknown.
           ; Это «правило не сработало» (пробуем следующее), а не отказ вложенного Int — иначе правила
           ; 1.4.1 #19/#21/#22 (проверка Pp, Qq) обрывают перебор раньше 1.1.1.5–1.1.1.7: ∫(a+b*x)(a*c-b*c*x)^4.
           ((equal? f '(quote unknown)) '(quote rubi-no-rule))
           ((equal? (car f) 'quote) f)
           (else (cons (rubi-fix-names (car f)) (map rubi-fix-names (cdr f))))))
        (else f)))

; RUBI.2c: компиляция образца при загрузке занимала заметную долю старта — теперь при первом обращении.
; профиль: время первой подготовки правила (компиляция образца, условия, переписывание имён)
(define *rubi-p-prep* 0)
(define *rubi-p-norm* 0)    ; профиль: нормализация выражения в rubi-int
(define *rubi-p-inert* 0)   ; профиль: инертная нормализация (шлюз Fix+Unify) и число её вызовов/кэш-попаданий
(define *rubi-p-inertn* 0)
(define *rubi-p-deact* 0)   ; профиль: DeactivateTrig (условие 4.1.0.1 #1) — время и число вызовов
(define *rubi-p-deactn* 0)
(define *rubi-p-step* 0)    ; профиль: рамка with-step за вычетом тела
(define *rubi-p-inner* 0)   ; профиль: тело with-step (вызов правой части)
(define (rubi-prep-note t0)
  (if t0 (set! *rubi-p-prep* (+ *rubi-p-prep* (- (clock-us) t0)))))

(define (rubi-prepared r)
  (let ((id (nth r 1)))
    (or (hash-ref *rubi-prepared* id #f)
        (let* ((t0 (and *rubi-prof* (clock-us)))
               ; RUBI.FUZZ: деление в образце переписывается в степени (как у исходника Rubi и у нормализованного
               ; входа): иначе правила с образцом (/ 1 (* A B)) не видели вход (* A^-1 B^-1)
               (p (ac-build-prepared (nth r 2))))
          (hash-set! *rubi-prepared* id p)
          (rubi-prep-note t0)
          p))))

; RUBI.S8: файлы правил уже содержат переписанные имена (tools/rubi/generate.mjs, fixNames) —
; обход условия и правой части при первом применении (561 тыс. вызовов rubi-fix-names на задачу,
; до 3 с) не нужен. rubi-fix-names остаётся для правил, написанных вручную (применять к условию и правой части самому).
; RUBI.SYM.4: Log[E] в исходнике Rubi вычисляется в 1 (ещё при чтении). Условия правил Rubi написаны с
; Log[F], где F — образец-переменная, и при F = E это единица: 4.7.7 #2 требует e^2+b^2 c^2 Log[F]^2 != 0,
; то есть при e = I, b = c = 1, F = E правило НЕ применимо. Порт оставлял (log E) символом: условие
; проходило, а ответ получал 0^-1 — так ∫exp x cosh x и ∫exp(asinh x) уходили в unknown вместо правила
; 6.7.7 #2 (F^(c(a+bx)) Cosh[d+e x]); см. REPORT-RUBI-SYM4.md. Правые части не трогаем: в них Log[E]
; сворачивает rubi-fold-log-e на готовом ответе.
; Свёртка подставляется В САМО УСЛОВИЕ (if вместо вызова функции): условие уходит в eval, и имя функции
; модуля там не разрешается — правило молча падало в try у rubi-cond-check («условие ложно»), интеграл
; уходил к следующей стратегии (∫sin^4 t·e^t в INT.HEUR № 17: 4 ошибки условий, ответ вместо Rubi дала
; подстановка tan(t/2)).
(define (rubi-log-wrap e)
  (cond ((not (pair? e)) e)
        ((equal? (car e) 'quote) e)
        ((and (equal? (car e) 'log) (= (length e) 2))
         (let ((a (rubi-log-wrap (cadr e))))
           (if (equal? a 'E) 1 (list 'if (list 'equal? a (list 'quote 'E)) 1 (list 'log a)))))
        (else (cons (car e) (map rubi-log-wrap (cdr e))))))
(define (rubi-fixed r)
  (let ((f (nth r 9)))
    (if f
        (begin (rubi-load-bodies f) (hash-ref *rubi-bodies* (nth r 1) #f))
        (cons (nth r 3) (nth r 4)))))

; Замена ?a -> a только для переменных образца; (quote ...) не трогается.
(define (rubi-strip-vars f alst)
  (cond ((symbol? f) (let ((p (assoc f alst))) (if p (cdr p) f)))
        ((pair? f)
         (if (equal? (car f) 'quote) f
             (cons (car f) (map (lambda (e) (rubi-strip-vars e alst)) (cdr f)))))
        (else f)))

; RUBI.13: дешёвые конъюнкты условия проверяются до полного тела. В условиях Rubi порядок
; конъюнктов исходный, и дорогие вычисления (деление многочленов, дифференцирование) могут стоять
; раньше дешёвых проверок вроде (rubi-integerq ?p) или (rubi-ltq (* ?p ?q) 0); предпроверка
; отсекает кандидата, не трогая порядок самого тела (оно считается как раньше, если прошла).
(define (rubi-form-size e)
  (if (pair? e)
      (let loop ((l (cdr e)) (n 1))
        (if (null? l) n (loop (cdr l) (+ n (rubi-form-size (car l))))))
      1))

; RUBI.S8: ответ по голове кэшируется (одни и те же головы повторяются в тысячах условий)
(define *rubi-exp-heads* (make-hash))
(define (rubi-expensive-head? h)
  (and (symbol? h)
       (let ((c (hash-ref *rubi-exp-heads* h 'none)))
         (if (equal? c 'none)
             (let* ((s (to-string h))
                    (v (or (string-contains? s "polynomial")
                           (string-contains? s "algebraic-function")
                           (string-contains? s "poly-q")
                           ; RUBI.SPEED: rubi-eqq/neq — это simplify+together (rubi-zero?), rubi-posq/negq —
                           ; TogetherSimplify и численная проверка знака; в условиях они стоят рядом с
                           ; дешёвыми freeq/integerq/ltq, и предпроверка дешёвых конъюнктов должна идти первой
                           (string-contains? s "eqq")
                           (string-contains? s "neq")
                           (string-contains? s "posq")
                           (string-contains? s "negq")
                           (string-contains? s "zero")
                           (string-contains? s "pseudo-binomial")
                           (string-contains? s "rational-function")
                           (string-contains? s "nice-sqrt")
                           (and (member? s '("diff" "simplify" "expand" "factor" "apart" "together" "solve")) #t))))
               (hash-set! *rubi-exp-heads* h v)
               v)
             c))))

; Ранний выход: после первой дорогой головы остальные не смотрим; без рекурсии по хвосту-атомам
(define (rubi-form-expensive? e)
  (and (pair? e)
       (or (rubi-expensive-head? (car e))
           (let loop ((l (cdr e)))
             (cond ((null? l) #f)
                   ((and (pair? (car l)) (rubi-form-expensive? (car l))) #t)
                   (else (loop (cdr l))))))))

(define (rubi-cheap-conjunct? e)
  (and (<= (rubi-form-size e) 10) (not (rubi-form-expensive? e))))

; конъюнкты верхнего уровня, вложенные and разворачиваются
(define (rubi-conjuncts e)
  (if (and (pair? e) (equal? (car e) 'and))
      (let flat ((l (cdr e)) (acc '()))
        (if (null? l) acc (flat (cdr l) (append acc (rubi-conjuncts (car l))))))
      (list e)))

; Замер одного вычисления условия правила: при выключенном профиле — прямой вызов без накладных.
; Лимита времени на условие нет (RUBI.FLAGS.D): в источнике условие — часть правила и своего бюджета
; не имеет; прежний call-with-time-limit стоил ≈15 мкс на условие и давал регрессию пилота.
(define *rubi-cond-errors* 0)   ; сколько условий упало с ошибкой (диагностика)

(define (rubi-cond-check id f binds)
  (let* ((t0 (and *rubi-prof* (clock-us)))
         ; Ошибка вычисления условия (неподдержанная утилита, «Не число») = условие ложно для этих привязок.
         ; Перехват здесь, у места броска: исключение, прошедшее через весь стек сопоставителя (CPS,
         ; тысячи кадров), стоило ≈ 60 мс — по 10–15 таких условий на каждое подвыражение.
         (g (lambda ()
              (try (f binds)
                   (lambda (err)
                     (set! *rubi-cond-errors* (+ *rubi-cond-errors* 1))
                     (let ((m (string-append id " | cond | " (substring (to-string err) 0 (min 80 (string-length (to-string err)))))))
                       (hash-set! *rubi-errors* m (+ 1 (hash-ref *rubi-errors* m 0))))
                     #f))))
         (v (g)))
    (if t0
        (let ((us (- (clock-us) t0)))
          (set! *rubi-p-cond* (+ *rubi-p-cond* us))
          (set! *rubi-cond-calls* (+ *rubi-cond-calls* 1))
          (set! *rubi-cond-slow*
                (take-n (insert-sorted (cons us id) *rubi-cond-slow*) *rubi-cond-slow-limit*))))
    v))

(define (insert-sorted x l)
  (cond ((null? l) (list x))
        ((> (car x) (car (car l))) (cons x l))
        (else (cons (car l) (insert-sorted x (cdr l))))))

(define (take-n l n)
  (if (or (null? l) (= n 0)) '() (cons (car l) (take-n (cdr l) (- n 1)))))

; RUBI.D2: журнал отказов для диагностики (tools/rubi/diagnose.mjs). Выключен (#f): в обычной работе цена -
; одна проверка флага на ложное условие и на шаг цикла. Записи (в *rubi-trace-log*, новые в голове):
;   (cond-fail id conj util expr)  - образец подошёл, условие ложно; conj - номер первого ложного конъюнкта (с 1),
;                                    util - первая утилита rubi:: в нём или #f; пишется только для тупикового expr
;   (rhs-fail id reason expr)      - правая часть не дала ответа (error/tainted/check/nested-unknown/no-rule/unknown)
;   (dead expr ncands nmatched)    - подвыражение, для которого перебраны все кандидаты и ни один не дал ответа
;   (seen expr)                    - нормализованное подвыражение дошло до цикла правил
;   (fire id expr depth binds)     - правило принято (ответ прошёл int-check) на expr на глубине depth (RUBI.FUZZ;
;                                    binds — привязки, с которыми сработало правило)
(define *rubi-trace* #f)
; RUBI.CASE.2.8: общий ExpandExpression (IUF.m:3780-3798) — функция rubi-expand-expression-general в utils.lisp.
; RUBI.FLAGS.B: флаг *rubi-expand-general* удалён, ветвь источника одна.

; RUBI.NORULE (диагностика, временно): id правила, чьи привязки печатаются в журнал ('binds id ne строкой).
(define *rubi-debug-binds* #f)
(define *rubi-trace-log* '())
(define *rubi-trace-ne* #f)                 ; выражение, для которого сейчас сопоставляется правило
(define *rubi-trace-cf* (make-hash))        ; expr -> (alist id -> (conj . util)): ложные условия при подошедшем образце
(define *rubi-trace-nc* (make-hash))        ; expr -> число кандидатов после отсева
(define *rubi-trace-conjs* (make-hash))     ; id -> список (util . замыкание конъюнкта)
(define *rubi-trace-err* #f)

(define (rubi-trace-add rec) (set! *rubi-trace-log* (cons rec *rubi-trace-log*)))

; RUBI.FF.4: журнал ВЛОЖЕННЫХ отказов — где путь обрывается на самом деле. Первый тупик журнала (dead)
; часто законный и верхний (форма отвергнута условием верхнего уровня), а настоящий отказ — во вложенном
; Int за шлюзом/правой частью, и в dead он не попадал. Запись:
;   (dead-nested <глубина> <цепочка правил> <форма> <причина>)
; глубина — *rubi-depth* в момент тупика (0 — верхняя задача), цепочка — id правил на стеке (новые в голове,
; ближайшее к тупику — первым), форма — подзадача, причина:
;   no-candidate                     - к форме не подошёл ни один образец (или все кандидаты уже отвергнуты);
;   (cond-fail <правило> <конъюнкт>) - образцы подошли, но условия ложны (взят самый дальний конъюнкт);
;   (rhs-fail <правило> <вид>)       - правило совпало, правая часть дала отказ (error/check/tainted/unknown/…);
;   budget                           - задача исчерпала бюджет: путь верный, но длинный (кандидат на ускорение).
; Пишется только при *rubi-trace*; при #f — ни одной лишней ветки (кроме pending-флага в rubi-int-body).
(define *rubi-trace-rf* (make-hash))     ; выражение -> ((id . вид) ...): отказы правых частей на нём
(define *rubi-trace-deep* -1)            ; самая глубокая подзадача этого прогона (-1 — не было)
(define *rubi-trace-deep-rec* #f)        ; (глубина цепочка форма) для неё — источник причины budget

(define (rubi-trace-chain) (map (lambda (k) (car k)) *rubi-stack*))
(define (rubi-trace-rhs-fail id ne kind)
  (rubi-trace-add (list 'rhs-fail id (if (equal? kind 'error) (list 'error (substring *rubi-trace-err* 0 (min 70 (string-length *rubi-trace-err*)))) kind) ne))
  (hash-set! *rubi-trace-rf* ne (cons (cons id kind) (hash-ref *rubi-trace-rf* ne '()))))
; самый дальний ложный конъюнкт этого выражения (как в tools/rubi/ff-classes.mjs: прогресс по правилу)
; записи фильтруются по форме (id число-конъюнкта утилита): на синтетических правилах (тесты rubi/D2, rubi/S1)
; в таблицу попадают пустые элементы, и журнал падал в car; журнал не должен менять исход ни на какой форме.
(define (rubi-trace-cf-entry? p) (and (pair? p) (pair? (cdr p)) (number? (cadr p))))
(define (rubi-trace-cf-of ne) (filter rubi-trace-cf-entry? (hash-ref *rubi-trace-cf* ne '())))
(define (rubi-trace-deepest-cf cf)
  (let loop ((l (cdr cf)) (b (car cf)))
    (if (null? l) b (loop (cdr l) (if (> (cadr (car l)) (cadr b)) (car l) b)))))
(define (rubi-trace-dead-nested ne)
  (let* ((cf (rubi-trace-cf-of ne))
         (rf (hash-ref *rubi-trace-rf* ne '()))
         (why (cond ((and (pair? rf) (pair? (car rf))) (list 'rhs-fail (car (car rf)) (cdr (car rf))))
                    ((pair? cf) (let ((b (rubi-trace-deepest-cf cf))) (list 'cond-fail (car b) (cadr b))))
                    (else 'no-candidate))))
    (rubi-trace-add (list 'dead-nested *rubi-depth* (rubi-trace-chain) ne why))))

(define (rubi-trace-reset)
  (set! *rubi-trace-log* '())
  (set! *rubi-trace-ne* #f)
  (set! *rubi-trace-cf* (make-hash))
  (set! *rubi-trace-nc* (make-hash))
  (set! *rubi-trace-rf* (make-hash))
  (set! *rubi-trace-deep* -1)
  (set! *rubi-trace-deep-rec* #f))

; первая утилита rubi:: в конъюнкте (обход в глубину слева направо)
(define (rubi-trace-util c)
  (cond ((not (pair? c)) #f)
        ((and (symbol? (car c)) (string-contains? (to-string (car c)) "rubi::")) (car c))
        (else (let loop ((l (cdr c)))
                (cond ((null? l) #f)
                      ((rubi-trace-util (car l)) (rubi-trace-util (car l)))
                      (else (loop (cdr l))))))))

(define (rubi-trace-cond id cs alst binds)
  (let* ((fns (or (hash-ref *rubi-trace-conjs* id #f)
                  (let* ((bindings (map (lambda (v) (list (cdr (assoc v alst)) (list 'cadr (list 'assoc (list 'quote v) 'binds)))) (map car alst)))
                         (l (map (lambda (c)
                                   (cons (rubi-trace-util c)
                                         (eval (list 'lambda '(binds) (cons 'let (cons bindings (list (rubi-strip-vars c alst))))))))
                                 cs)))
                    (hash-set! *rubi-trace-conjs* id l)
                    l)))
         (hit (let loop ((l fns) (i 1))
                (cond ((null? l) (cons 0 #f))
                      ((not (try ((cdr (car l)) binds) (lambda (e) #f))) (cons i (car (car l))))
                      (else (loop (cdr l) (+ i 1))))))
         (tbl (hash-ref *rubi-trace-cf* *rubi-trace-ne* '()))
         (old (assoc id tbl)))
    ; из нескольких попыток одного правила на одном выражении - та, что дошла дальше
    (if (or (not old) (> (car hit) (cadr old)))
        (hash-set! *rubi-trace-cf* *rubi-trace-ne*
                   (cons (list id (car hit) (cdr hit)) (filter (lambda (p) (not (equal? (car p) id))) tbl))))))

; Компиляция условия правила в замыкание от привязок: на каждого кандидата больше нет
; ни ac-where-sub, ни eval — только let и вызов готовой лямбды.
; Условие правила из файла данных: замыкание-обёртка не читает тела, пока образец не подошёл
; (сопоставитель зовёт её только после структурного совпадения); без условия - #f, как раньше.
(define *rubi-cond-lazy* (make-hash))

; RUBI.FLAGS.A: охрана форм ядра (RUBI.TRIG.5/.6: привязки через стёртую голову sec/csc/tan/cot) удалена вместе с
; *rubi-trig-nf* — головы остаются головами, различие Sin[u]^-2 и Csc[u]^2 в образцах и в выражении сохраняется.
(define (rubi-cond-fn r) (rubi-cond-fn0 r))
(define (rubi-cond-fn0 r)
  (cond ((not (nth r 10)) #f)
        ((not (nth r 9)) (rubi-cond-fn-build r))
        (else
         (let ((id (nth r 1)))
           (or (hash-ref *rubi-cond-lazy* id #f)
               (let ((g (lambda (binds) ((rubi-cond-fn-build r) binds))))
                 (hash-set! *rubi-cond-lazy* id g)
                 g))))))

(define (rubi-cond-fn-build r)
  ; RUBI.SYM.4: Log[E] -> 1 в условии (автовычисление языка правил Rubi, см. rubi-log-wrap)
  ; RUBI.SPEED.PROFILE: кэш — ДО обхода условия: rubi-log-wrap раньше шёл по всему условию на каждое обращение, даже когда
  ; готовая функция уже лежала в *rubi-cond-fns* (738 тыс. вызовов на задачу 4.5.1.4/240, ≈ 7 % времени)
  (let ((id (nth r 1)))
    (or (hash-ref *rubi-cond-fns* id #f)
        (let ((cd (rubi-log-wrap (car (rubi-fixed r)))))
          (if (null? cd)
              #f
            (let* ((vars (caddr (rubi-prepared r)))
                   (alst (map (lambda (v)
                                (let ((s (to-string v)))
                                  (cons v (string->symbol (substring s 1 (string-length s))))))
                              vars))
                   (body0 (rubi-strip-vars cd alst))
                   (cs (rubi-conjuncts body0))
                   (cheap (filter rubi-cheap-conjunct? cs))
                   (body (if (or (null? cheap) (equal? (length cheap) (length cs)))
                             body0
                             (cons 'and (append cheap (filter (lambda (c) (not (rubi-cheap-conjunct? c))) cs)))))
                   (bindings (map (lambda (v)
                                    (list (cdr (assoc v alst))
                                          (list 'cadr (list 'assoc (list 'quote v) 'binds))))
                                  vars))
                   (t0 (and *rubi-prof* (clock-us)))
                   (f (eval (list 'lambda '(binds)
                                  (cons 'let (cons bindings (list body))))))
                   (_ (rubi-prep-note t0)))
              (let ((g (lambda (binds)
                         (let ((v (rubi-cond-check id f binds)))
                           (if (and *rubi-trace* (not v)) (rubi-trace-cond id cs alst binds))
                           v))))
                (hash-set! *rubi-cond-fns* id g)
                g)))))))

(define (rubi-pvar? x)
  (and (symbol? x)
       (let* ((s (to-string x)) (n (string-length s)))
         (and (> n 0) (equal? (substring s 0 1) "?")))))

; Этап B, п.3: форма образца. Правило требует не меньше x-зависимых множителей, чем в образце
; конкретных (не голых `?u`) множителей, и содержит литеральные показатели (1/3, 3/2, 9/4 …),
; которых в выражении нет — тогда правило не совпадёт и его можно не перебирать.
(define *rubi-shape-index* #t)
; Диагностика: если это список — в него попадают все нормализованные выражения, дошедшие до rubi-int
; (проверка индекса на подвыражениях настоящих задач). В обычной работе #f.
(define *rubi-seen* #f)

(define (rubi-expr-xfactors e x)
  (cond ((not (contains-sym? e x)) 0)
        ((and (pair? e) (equal? (car e) '*))
         (let loop ((fs (cdr e)) (n 0))
           (if (null? fs)
               n
               (loop (cdr fs) (if (contains-sym? (car fs) x) (+ n 1) n)))))
        (else 1)))

(define (rubi-pat-min-factors pat)
  (if (and (pair? pat) (equal? (car pat) '*))
      (let loop ((fs (cdr pat)) (n 0))
        (if (null? fs)
            n
            (loop (cdr fs) (if (rubi-pvar? (car fs)) n (+ n 1)))))
      0))

(define (rubi-expr-exponents e acc)
  (if (pair? e)
      (let ((acc (if (and (equal? (car e) '^) (= (length (cdr e)) 2) (number? (nth e 2)))
                     (cons (nth e 2) acc)
                     acc)))
        (let loop ((l (cdr e)) (a acc))
          (if (null? l) a (loop (cdr l) (rubi-expr-exponents (car l) a)))))
      acc))

(define (rubi-pat-exponents p acc)
  (if (pair? p)
      (let* ((h (car p))
             (literal (and (symbol? h) (not (rubi-pvar? h))))
             (acc (if (and literal (equal? h '^) (= (length (cdr p)) 2) (number? (nth p 2)))
                      (cons (nth p 2) acc)
                      acc)))
        (let loop ((l (cdr p)) (a acc))
          (if (null? l) a (loop (cdr l) (rubi-pat-exponents (car l) a)))))
      acc))

(define (rubi-exps-subset? need have)
  (let loop ((l need))
    (cond ((null? l) #t)
          ; RUBI.CH4: показатель образца может стоять у выражения обратной степенью (Sec[x]^n -> Cos[x]^-n,
          ; см. ac-trig-reciprocal-of): принимаем и противоположный знак (отсев шире, чем нужно, — только надмножество
          ; настоящих совпадений; в источнике индекса нет)
          ((and (number? (car l)) (not (= (car l) 0))
                (or (member? (car l) have) (member? (- 0 (car l)) have)))
           (loop (cdr l)))
          ((member? (car l) have) (loop (cdr l)))
          (else #f))))

; Правило r (элемент *rubi-rules*) допускается формой выражения: xc — число x-зависимых множителей
; верхнего уровня, exps — числовые показатели степеней выражения.
(define (rubi-shape-ok? r xc exps)
  (or (not *rubi-shape-index*)
      (and (>= xc (nth r 7)) (rubi-exps-subset? (nth r 8) exps))))

; RUBI.SPEED.PROFILE: то же rubi-exps-subset?, но выражение берётся таблицей hh (показатели -> #t), а не member? по списку:
; отбор правил по форме гонит этот предикат по тысячам правил на каждый новый ключ (на медленных задачах 4.2.4.2/4.5 —
; ≈ 40 % всех member?). Число ≠ 0 ищется в таблице (равенство ключей — equal?, как у member?); нуль и не-числа — прежним
; member? (у -0.0 и 0.0 хеши могут различаться).
(define (rubi-exps-hash have)
  (let ((h (make-hash)))
    (for-each (lambda (v) (hash-set! h v #t)) have)
    h))
(define (rubi-exps-subset-h? need hh have)
  (let loop ((l need))
    (cond ((null? l) #t)
          ((or (not (number? (car l))) (= (car l) 0))
           (if (member? (car l) have) (loop (cdr l)) #f))
          ((or (hash-ref hh (car l) #f) (hash-ref hh (- 0 (car l)) #f)) (loop (cdr l)))
          (else #f))))
(define (rubi-shape-ok-h? r xc hh exps)
  (or (not *rubi-shape-index*)
      (and (>= xc (nth r 7)) (rubi-exps-subset-h? (nth r 8) hh exps))))

; Диагностика корректности индекса: правила, которые индекс по форме отсёк, хотя по головам
; они проходили, но образец структурно подходит к выражению (условие не проверяется — это
; надмножество настоящих совпадений). Пусто — индекс ничего не потерял. Обязательные головы
; здесь не проверяются повторно: берутся правила из rubi-candidates, то есть уже отобранные.
(define (rubi-shape-lost e x)
  (let* ((ne (ac-strip-units (ac-norm (if (rubi-sqrt-head? e) (rubi-normalize-heads e) e))))
         (heads (rubi-expr-heads ne '()))
         (xc (rubi-expr-xfactors ne x))
         (exps (rubi-expr-exponents ne '())))
    (filter (lambda (r)
              (and (rubi-prefilter? (nth r 6) heads)
                   (not (rubi-shape-ok? r xc exps))
                   (let ((b (try (ac-match-prepared (rubi-prepared r) ne #f) (lambda (err) #f))))
                     (and b #t))))
            (rubi-candidates ne heads))))

(define (rubi-head-key pat)
  (if (and (pair? pat) (symbol? (car pat)) (not (rubi-pvar? (car pat))))
      (car pat)
      '*))

; RUBI.MATCH: необязательное слагаемое (a_. в сумме) может отсутствовать, поэтому голова + обязательна только
; тогда, когда обязательных слагаемых не меньше двух: иначе сумма может выродиться в одно слагаемое (или в 0),
; и требовать + у выражения нельзя — (sin (+ c_. (* d_. x))) с c=0 подходит к sin(x), где головы + нет.
(define (rubi-pat-mandatory-sums items)
  (length (filter (lambda (it) (not (and (ac-pattern-var? it) (ac-opt-var? it)))) items)))

(define (rubi-pat-heads p acc)
  (cond ((symbol? p) acc)
        ((pair? p)
         (let* ((h (car p))
                (need (and (symbol? h) (not (rubi-pvar? h))
                           (not (member? h '(* ^ / -)))
                           (or (not (equal? h '+)) (>= (rubi-pat-mandatory-sums (cdr p)) 2))))
                (acc (if need (cons h acc) acc)))
           (rubi-pat-heads-list (cdr p) acc)))
        (else acc)))

(define (rubi-pat-heads-list l acc)
  (if (null? l) acc (rubi-pat-heads-list (cdr l) (rubi-pat-heads (car l) acc))))

(define (rubi-expr-heads e acc)
  (if (pair? e)
      (let* ((acc (if (symbol? (car e)) (cons (car e) acc) acc))
             (al (rubi-head-alias (car e))))
        (rubi-expr-heads-list (cdr e) (if al (append al acc) acc)))
      acc))

; RUBI.CH4: образцы Rubi написаны в csc/cot/sec (905/528/400 вхождений), а нормализованное выражение — через
; sin/tan/cos (упрощатель порта: Csc[x] -> 1/Sin[x], Cot[x] -> 1/Tan[x], Sec[x] -> 1/Cos[x]; сопоставитель
; сводит головы образца к степеням, см. ac-trig-reciprocal-of в match.lisp). Обязательная голова csc/cot/sec
; считается выполненной, если в выражении есть соответствующая прямая голова. Фильтр только ослабляется
; (кандидатов больше), на корректность не влияет.
(define (rubi-head-alias h)
  (cond ((or (equal? h 'sin) (equal? h 'i-sin)) '(sin csc i-sin i-csc))
        ((or (equal? h 'tan) (equal? h 'i-tan)) '(tan cot i-tan i-cot))
        ((or (equal? h 'cos) (equal? h 'i-cos)) '(cos sec i-cos i-sec))
        ; RUBI.INERT.HEADS: инертные головы — отдельные символы (i-sin…i-csc). Образцы инертных глав
        ; источника требуют i-имена, а выражение может прийти в активной записи (и наоборот), поэтому
        ; требование головы закрывается любой из двух записей. Фильтр только ослабляется.
        ((or (equal? h 'sec) (equal? h 'i-sec)) '(sec cos i-sec i-cos))
        ((or (equal? h 'csc) (equal? h 'i-csc)) '(csc sin i-csc i-sin))
        ((or (equal? h 'cot) (equal? h 'i-cot)) '(cot tan i-cot i-tan))
        (else #f)))

(define (rubi-expr-heads-list l acc)
  (if (null? l) acc (rubi-expr-heads-list (cdr l) (rubi-expr-heads (car l) acc))))

; RUBI.INERT.HEADS: требование головы образца закрывается и синонимом (rubi-head-alias): образец инертной
; главы требует i-sec/i-csc, а выражение приходит в активной записи и наоборот (sec ~ i-sec, csc ~ i-csc).
; Фильтр только ослабляется — кандидатов больше, на корректность не влияет.
(define (rubi-req-head-present? h heads)
  (or (member? h heads)
      (let ((al (rubi-head-alias h)))
        (and al (any? (lambda (a) (member? a heads)) al)))))
(define (rubi-prefilter? req heads)
  (every? (lambda (h) (rubi-req-head-present? h heads)) req))

; RUBI.SPEED: класс корня образца — дешёвый (O(1)) отсев кандидата до полного AC-поиска.
; Сопоставитель ac-mt проверяет корень образца первым узлом, поэтому несовпадение класса корня
; означает «правило не подойдёт» без всякого перебора; при 900+ кандидатах на выражение это
; основная доля фазы сопоставления. Классы (консервативные: сомнительный случай — 'any):
;   'any          — корень-переменная, константа с переменными, (^ ...) (единица степени), AC-узел из
;                  одного фиксированного аргумента, узел с головой-переменной;
;   ('head h n)   — узел (h ...) ровно с n аргументами;
;   ('ac op plain)— AC-узел +/* с ≥2 фиксированными: выражение должно быть узлом той же операции,
;                  кроме случая, когда фиксированный аргумент-переменная может получить нейтральный элемент;
;   'pair         — голова-переменная (F_[...]) требует пары.
(define (rubi-pat-root-key pat)
  (cond ((symbol? pat)
         (if (ac-pattern-var? pat) 'any (list 'const pat)))
        ((not (pair? pat)) (list 'const pat))
        (else
         (let ((h (car pat)) (n (- (length pat) 1)))
           (cond ((ac-pattern-var? h) 'pair)
                 ((and (or (equal? h '+) (equal? h '*)) (>= n 2))
                  (let ((plain (length (filter ac-pattern-var? (cdr pat)))))
                    (if (>= plain 1) 'any (list 'ac h))))
                 ((and (or (equal? h '+) (equal? h '*)) (= n 1)) 'any)
                 ((equal? h '^) 'any)
                 (else (list 'head h n)))))))

(define *rubi-root-keys* (make-hash))
(define *rubi-root-filter* #t)   ; диагностика: #f — фильтр по классу корня выключен (сравнение до/после)
(define (rubi-rule-root-key r)
  (hash-ref *rubi-root-keys* (nth r 1) 'any))

; (rubi-root-ok? класс выражение): #f — правило заведомо не подойдёт (ни один AC-вариант не начнётся)
(define (rubi-root-ok? k e)
  (if (not *rubi-root-filter*)
      #t
      (cond ((equal? k 'any) #t)
        ((equal? k 'pair) (pair? e))
        ((equal? (car k) 'head)
         (and (pair? e) (equal? (car e) (cadr k)) (= (caddr k) (length (cdr e)))))
        ((equal? (car k) 'ac) (and (pair? e) (equal? (car e) (cadr k))))
        ((equal? (car k) 'const) (equal? (cadr k) e))
        (else #t))))

; Диагностика корректности фильтра по классу корня: при *rubi-root-check* отсеянное правило
; проверяется полным сопоставлением, и найденное совпадение попадает в *rubi-root-bad* (правило
; возвращается в перебор, чтобы поведение не менялось).
(define *rubi-root-check* #f)
(define *rubi-root-bad* '())
(define (rubi-root-suspect? r ne)
  (and *rubi-root-check*
       (let ((b (try (ac-match-prepared (rubi-prepared r) ne (rubi-cond-fn r)) (lambda (err) 'err))))
         (if (and b (not (equal? b 'err)))
             (begin (set! *rubi-root-bad* (cons (list (nth r 1) (rubi-rule-root-key r) ne) *rubi-root-bad*))
                    #t)
             #f))))

; RUBI.S8: то же по хеш-множеству голов (одно на выражение, а не member? по списку на каждое правило)
(define (rubi-head-set heads)
  (let ((h (make-hash)))
    (for-each (lambda (k) (hash-set! h k #t)) heads)
    h))

(define (rubi-prefilter-set? req hs)
  (let loop ((l req))
    (cond ((null? l) #t)
          ((hash-ref hs (car l) #f) (loop (cdr l)))
          (else #f))))

(define (rubi-unique l acc)
  (cond ((null? l) (reverse acc))
        ((member? (car l) acc) (rubi-unique (cdr l) acc))
        (else (rubi-unique (cdr l) (cons (car l) acc)))))

(define (rubi-bucket k) (hash-ref *rubi-hindex* k '()))

; списки правил в корзинах идут по убыванию номера порядка (cons при сборке индекса);
; слияние итеративное — рекурсия на 7.5 тыс. правил давала переполнение стека.
; Правило из нескольких корзин (тот же номер порядка) остаётся в списке повторно, подряд: счётчики попыток
; (*rubi-tries*, предел 9.x) считают повторы, и их снятие меняет ответы (RUBI.SPEED.1, задача 4.2.4.2/1142).
(define (rubi-merge2 a b)
  (let loop ((a a) (b b) (acc '()))
    (cond ((null? a) (append (reverse acc) b))
          ((null? b) (append (reverse acc) a))
          ((> (car (car a)) (car (car b))) (loop (cdr a) b (cons (car a) acc)))
          (else (loop a (cdr b) (cons (car b) acc))))))

(define (rubi-merge-lists ls)
  (cond ((null? ls) '())
        ((null? (cdr ls)) (car ls))
        (else (rubi-merge-lists (cons (rubi-merge2 (car ls) (cadr ls)) (cddr ls))))))

; Кандидаты — объединение корзин по головам, которые требует образец: правило с непустым
; набором обязательных голов может подойти, только если все они есть в выражении (rubi-prefilter?).
; Правила без таких голов (чистая алгебра) лежат в корзине none и перебираются всегда.
; RUBI.SPEED.1: слитый список зависит только от набора голов (таблица правил после загрузки неизменна), поэтому
; кэшируется на весь процесс по ключу «номера голов, известных индексу, по возрастанию»; сбрасывается в rubi-build-index.
; Головы вне индекса пустых корзин не дают и в ключ не входят.
(define *rubi-sig-heads* (make-hash))   ; голова → номер (все головы корзин и обязательные головы образцов)
(define *rubi-sig-feats* (make-hash))   ; структурный признак образца → номер (только признаки, которые чей-то образец требует)
(define *rubi-merged-cache* (make-hash)) ; ключ-набор голов → слитый список кандидатов
(define *rubi-sel-cache* (make-hash))    ; подпись отбора → (список кандидатов)
(define *rubi-sel-size* 0)               ; сколько ячеек списков лежит в *rubi-sel-cache* (предел памяти)
(define rubi-sel-cache-max 3000000)

; показатели выражения, значимые для rubi-exps-subset?: совпадающие с показателем какого-то образца или с противоположным
; ему (ослабление CH4); остальные ни на один отсев не влияют и в ключ не входят. Порядок — по возрастанию, если
; показатели сравнимы (иначе как есть).
(define *rubi-sig-exps* (make-hash))
(define (rubi-sig-exps-key exps)
  (let ((l (let loop ((l exps) (acc '()))
             (cond ((null? l) acc)
                   ((and (hash-ref *rubi-sig-exps* (car l) #f) (not (member? (car l) acc)))
                    (loop (cdr l) (cons (car l) acc)))
                   (else (loop (cdr l) acc))))))
    (try (sort l <) (lambda (e) l))))

(define (rubi-sig-head-key heads)
  (let loop ((l heads) (acc '()))
    (if (null? l)
        (sort acc <)
        (let ((i (hash-ref *rubi-sig-heads* (car l) #f)))
          (loop (cdr l) (if (and i (not (member? i acc))) (cons i acc) acc))))))

; RUBI.ORDER.CATCHALL: у источника определения Int упорядочены по специфичности образца, а образцы Int[u_, x_Symbol]
; (голая переменная: шлюз 4.1.0.1 #1 — IUF/4.1.0.1 (a sin)^m (b trg)^n.m:4, 4.7.5 #58 и др.) — самые общие, то
; есть последние; при равной специфичности — порядок загрузки.
; R175.K4.INERT: регистр голов источника (активные Sin/Cos/…, инертные sin/cos/…) в порте потерян, поэтому инертные
; главы (4.7.3, 4.7.5, …) ловили активный вход раньше шлюза 4.1.0.1 #1. Класс правила (active/inert/neutral) приходит
; из генератора; в активной фазе инертные правила идут после шлюза, в фазе DeactivateTrig (*rubi-gw-inert*) — активные.
; R175.K5.2: исключение — 4.7.5 #58 (подстановка tan v → x). В файле источника оно определено ДО 4.7.5 #65 и
; должно быть испробовано раньше: его правая часть сама возвращает rubi-no-rule, когда подстановка не годится.
; CATCHALL уводил #58 в конец, и для 4.7.2/153,167,178,180 первым срабатывало 4.7.5 #65, у которого правая часть
; 4.7.7 #20 вырождена (i·e·n + b·c·log E = 0 при log E = 1). С #58 на своём месте все четыре берутся;
; 4.5.7/200 и 4.7.7/74, 6.4.2/52,72,113 остаются взятыми (замер R175.K5.2).
; R206.LOSSES: #58 всегда идёт ПОСЛЕ шлюза (rubi-promote-gateway: сразу за ним; rubi-catchall-last: блок «шлюз, #58»).
; В источнике шлюз 4.1.0.1 #1 — первое правило главы 4 и стоит до 4.7.5 #58: при исключении «на своём месте»
; (до шлюза и до 9.3 #59) #58 перехватывал 1/(a + b cos^n) (4.2.7/74…80), csc^3/(a cos + b sin) (4.7.2/13) и
; log x · cos² (3.5/156), а его вложенный Int без ответа окончателен («первое правило окончательно»).
(define rubi-catchall-exceptions (list "Rubi 4.7.5 #58"))
(define (rubi-catchall-rule? r)
  (symbol? (nth r 2)))
(define (rubi-after-gateway-rule? r)
  (member? (nth r 1) rubi-catchall-exceptions))
(define (rubi-rule-class r) (if (> (length r) 11) (nth r 11) 'neutral))
; (до-правила исключение после-правила) или #f
(define (rubi-split-at-exception l)
  (let loop ((rest l) (acc '()))
    (cond ((null? rest) #f)
          ((rubi-after-gateway-rule? (car rest)) (list (reverse acc) (car rest) (cdr rest)))
          (else (loop (cdr rest) (cons (car rest) acc))))))
; Без исключения — обычный CATCHALL. С исключением (4.7.5 #58 среди кандидатов): частные правила до #58, затем общие
; по порядку файла до шлюза включительно, затем #58, затем частные правила после #58 (в их числе 4.7.5 #65), затем
; остальные общие. Так шлюз (первое правило главы 4) идёт до #58, а #58 — до #65 (R175.K5.2).
; общие правила по порядку файла до шлюза включительно (шлюза нет среди кандидатов — пусто)
(define (rubi-bares-through-gateway bares)
  (if (not (any? rubi-gateway-rule? bares))
      '()
      (let loop ((l bares) (acc '()))
        (cond ((null? l) (reverse acc))
              ((rubi-gateway-rule? (car l)) (reverse (cons (car l) acc)))
              (else (loop (cdr l) (cons (car l) acc)))))))
(define (rubi-catchall-last l)
  (if (any? rubi-catchall-rule? l)
      (let ((sp (rubi-split-at-exception l))
            (nb (lambda (xs) (filter (lambda (r) (not (rubi-catchall-rule? r))) xs))))
        (if (not sp)
            (append (nb l) (filter rubi-catchall-rule? l))
            (let* ((bares (filter (lambda (r) (and (rubi-catchall-rule? r) (not (rubi-after-gateway-rule? r)))) l))
                   (upto (rubi-bares-through-gateway bares))
                   (rest (filter (lambda (r) (not (member? r upto))) bares)))
              (append (nb (car sp)) upto (list (cadr sp)) (nb (caddr sp)) rest))))
      l))
; R175.K4.INERT: головы активных и инертных глав источника не пересекаются (Sin ≠ sin), поэтому в активной фазе
; инертные правила не участвуют, а в фазе DeactivateTrig — активные; внутри фазы — обычный CATCHALL (общие u_ последними).
; R175.K5.2: CATCHALL действует, но не трогает 4.7.5 #58 (см. rubi-catchall-exceptions).
(define (rubi-order-cands l)
  (rubi-catchall-last l))
(define (rubi-phase-key) (if *rubi-gw-inert* (quote inert) (quote active)))
(define (rubi-merged-cands heads)
  (let* ((k (list (rubi-phase-key) (rubi-sig-head-key heads)))
         (hit (hash-ref *rubi-merged-cache* k #f)))
    (if hit
        (car hit)
        (let* ((hs (rubi-unique heads '()))
               (ls (cons (rubi-bucket 'none) (map rubi-bucket hs)))
               (ls (filter (lambda (l) (not (null? l))) ls))
               (v (rubi-order-cands (reverse (rubi-merge-lists ls)))))
          (hash-set! *rubi-merged-cache* k (list v))
          v))))

(define (rubi-candidates e heads)
  (rubi-merged-cands heads))

; RUBI.INDEX: дерево признаков образца и отсев кандидатов по нему.
; Совпадение с правилом возможно, только если в выражении есть все структурные признаки образца:
;   (*node* путь голова арность) — узел с этой головой и арностью на этом пути;
;   (*ac* путь операция)        — узел +/* на этом пути (образец с двумя и более не-переменными аргументами
;                                одиночному аргументу не подходит: ac-mt-ac, ac-fixed);
;   (*pow* путь)                — степень на этом пути; (*pow* путь показатель) — степень с этим показателем;
;   (*any* голова арность)      — узел с этой головой и арностью где угодно.
; Путь — список шагов от корня: голова узла, операция AC-узла, ^ для степени. Порядок аргументов AC-узла в путь
; не входит и дети перебираются как мультимножество — коммутативность и ассоциативность + и * учтены по
; построению (как DiscrTree Mathlib / MatchPy). Переменная образца — джокер: признаков не даёт.
; Признаки консервативные. Если образец может совпасть с выражением другой формы — необязательный показатель
; степени (^ ?u ?n. годится и не-степени), единственный не-переменный аргумент суммы/произведения (узел может
; выродиться в этот аргумент), голова-переменная F_[...], постоянное поддерево (компилируется в K через
; simplify) — путь ниже этого узла недостоверен, и оттуда выдаются только беспутевые признаки (*any*).
; Ложных отсечений быть не должно: проверка — rubi-index-lost (rubi-index-check) и тесты rubi-index.lisp.
(define *rubi-index* #t)            ; флаг для замера: #f — перебор как до RUBI.INDEX
(define *rubi-feats* (make-hash))   ; id правила → список признаков
(define *rubi-p-idxn* 0)            ; профиль: сколько кандидатов отсеял индекс
(define *rubi-index-check* #f)      ; диагностика: каждый отсеянный кандидат проверяется полным сопоставлением
(define *rubi-index-bad* '())       ; найденные ложные отсечения: (id выражение)

; переменная образца в поддереве (ac-has-var? не экспортируется из match)
(define (rubi-pat-has-var? p)
  (cond ((symbol? p) (ac-pattern-var? p))
        ((pair? p) (any? rubi-pat-has-var? (cdr p)))
        (else #f)))

(define (rubi-pat-rigid? a)
  ; не-переменный аргумент AC-узла: обязателен и структурен. Необязательная (?a.) и сегментная (?r...) могут
  ; отсутствовать; обычная переменная под + и * тоже (OneIdentity: ac-skippable? при явной разметке).
  (not (and (symbol? a) (ac-pattern-var? a))))

; узел жёсткой головы: признак с путём — только при достоверном пути
(define (rubi-feat-node path h n certain? acc)
  (let ((acc (cons (list '*any* h n) acc)))
    (if certain? (cons (list '*node* path h n) acc) acc)))

(define (rubi-pat-feats* p path certain? acc)
  (cond
    ((or (symbol? p) (not (pair? p)))
     (if (and (symbol? p) (ac-pattern-var? p))
         acc
         (rubi-feat-node path p 0 certain? acc)))
    ; постоянное поддерево компилируется в K и сравнивается целиком после simplify — структуру не гарантируем
    ((not (rubi-pat-has-var? p)) acc)
    (else
     (let ((h (car p)) (args (cdr p)))
       (cond
         ; голова-переменная F_[...]: голова любая, путь недостоверен
         ((and (symbol? h) (ac-pattern-var? h)) (rubi-pat-feats-any args acc))
         ((or (equal? h '+) (equal? h '*))
          (let* ((rigid (filter rubi-pat-rigid? args))
                 (node? (and certain? (>= (length rigid) 2))))
            (rubi-pat-feats-list rigid (cons h path) node?
                                 (if node? (cons (list '*ac* path h) acc) acc))))
         ((equal? h '^)
          (if (not (= (length args) 2))
              (rubi-pat-feats-any args acc)
              (let ((base (car args)) (ex (cadr args)))
                ; (^ ?u ?n.): показатель необязателен — образец годится и не-степени (единица степени)
                (let ((cert (and certain? (not (and (symbol? ex) (ac-pattern-var? ex) (ac-opt-var? ex))))))
                  (let ((acc1 (if cert (cons (list '*pow* path) acc) acc)))
                    (let ((acc2 (if (and cert (number? ex)) (cons (list '*pow* path ex) acc1) acc1)))
                      ; показатель идёт тем же шагом ^, что и основание: его путь неразличим — только беспутевые признаки
                      (rubi-pat-feats* ex (cons '^ path) #f
                                       (rubi-pat-feats* base (cons '^ path) cert acc2))))))))
         (else
          (rubi-pat-feats-list args (cons h path) certain?
                               (rubi-feat-node path h (length args) certain? acc))))))))

(define (rubi-pat-feats-list l path certain? acc)
  (if (null? l) acc (rubi-pat-feats-list (cdr l) path certain? (rubi-pat-feats* (car l) path certain? acc))))

; аргументы узла с недостоверным путём: только беспутевые признаки
(define (rubi-pat-feats-any l acc)
  (if (null? l) acc (rubi-pat-feats-any (cdr l) (rubi-pat-feats* (car l) '() #f acc))))

(define (rubi-pat-feats p) (rubi-pat-feats* p '() #t '()))

; Признаки выражения — набор всего, что в нём есть; путь каждого узла известен точно.
; RUBI.INERT.HEADS: узел признака ставится и под головами-синонимами (rubi-head-alias: csc ~ i-csc,
; sec ~ i-sec, …): образец инертной главы требует i-имя, а выражение может быть в активной записи.
; Индекс только ослабляется (кандидатов больше) — на корректность не влияет.
(define (rubi-feats-node fh path h arity)
  (hash-set! fh (list '*node* path h arity) #t)
  (hash-set! fh (list '*any* h arity) #t)
  (let ((al (rubi-head-alias h)))
    (if al
        (for-each (lambda (a)
                    (hash-set! fh (list '*node* path a arity) #t)
                    (hash-set! fh (list '*any* a arity) #t))
                  al)))
  fh)
(define (rubi-expr-feats* e path fh)
  (cond
    ((or (symbol? e) (not (pair? e)))
     (rubi-feats-node fh path e 0))
    (else
     (let ((h (car e)) (args (cdr e)))
       (cond
         ((or (equal? h '+) (equal? h '*))
          (hash-set! fh (list '*ac* path h) #t)
          (rubi-expr-feats-list args (cons h path) fh))
         ((and (equal? h '^) (= (length args) 2))
          (hash-set! fh (list '*pow* path) #t)
          (if (number? (cadr args)) (hash-set! fh (list '*pow* path (cadr args)) #t))
          (rubi-expr-feats-list args (cons '^ path) fh))
         (else
          (rubi-feats-node fh path h (length args))
          (rubi-expr-feats-list args (cons h path) fh)))))))

(define (rubi-expr-feats-list l path fh)
  (if (null? l) fh (rubi-expr-feats-list (cdr l) path (rubi-expr-feats* (car l) path fh))))

(define (rubi-expr-feats e)
  (rubi-expr-feats* e '() (make-hash)))

(define (rubi-rule-feats r) (hash-ref *rubi-feats* (nth r 1) '()))

; все признаки образца должны быть в выражении; пустой набор (голые переменные) проходит всегда
(define (rubi-feats-ok? r fh)
  (or (not *rubi-index*)
      (every? (lambda (a) (hash-ref fh a #f)) (rubi-rule-feats r))))

; Диагностика корректности индекса (как rubi-shape-lost): правила, отсеянные индексом, но совпадающие с
; выражением (условие правила не проверяется — это надмножество настоящих совпадений).
; Пусто — индекс ничего не потерял.
(define (rubi-index-lost e)
  (let ((fh (rubi-expr-feats e)))
    (filter (lambda (r)
              (and (not (rubi-feats-ok? r fh))
                   (let ((b (try (ac-match-prepared (rubi-prepared r) e #f) (lambda (err) #f))))
                     (and b #t))))
            (rubi-candidates e (rubi-expr-heads e '())))))

; Под *rubi-index-check* отсеянный кандидат проверяется полным сопоставлением: найденное совпадение — ложное
; отсечение (правило возвращается в перебор, поведение не меняется).
(define (rubi-index-suspect? r ne fh)
  (and *rubi-index-check*
       (let ((b (try (ac-match-prepared (rubi-prepared r) ne (rubi-cond-fn r)) (lambda (err) 'err))))
         (if (and b (not (equal? b 'err)))
             (begin (set! *rubi-index-bad* (cons (list (nth r 1) ne) *rubi-index-bad*)) #t)
             #f))))

; RUBI.SPEED.1: отбор кандидатов — точная функция подписи: (номера голов выражения, известных индексу; класс корня
; выражения — голова и число аргументов; xc; значимые показатели; номера признаков выражения, которые требует
; чей-то образец; три флага индексов). Ровно эти входы читают prefilter / root-ok / shape-ok / feats-ok, поэтому
; одинаковая подпись даёт тот же список в том же порядке. Выражение-атом и режимы диагностики (root-check,
; index-check: у них побочный журнал) идут мимо кэша.
(define (rubi-sig-feat-key fh)
  (and fh
       (let loop ((l (hash-keys fh)) (acc '()))
         (if (null? l)
             (sort acc <)
             (let ((i (hash-ref *rubi-sig-feats* (car l) #f)))
               (loop (cdr l) (if i (cons i acc) acc)))))))

(define (rubi-filter-cands ne hs bcands xc exps ifeats)
  (filter (lambda (r) (and (rubi-prefilter-set? (nth r 6) hs)
                           (or (rubi-root-ok? (rubi-rule-root-key r) ne)
                               (rubi-root-suspect? r ne))
                           (rubi-shape-ok? r xc exps)
                           (or (rubi-feats-ok? r ifeats)
                               (rubi-index-suspect? r ne ifeats))))
          bcands))

; Четыре предиката независимы и без побочных эффектов, поэтому отбор идёт ступенями (головы, корень, форма,
; признаки), и результат каждой ступени кэшируется по ключу своих входов: общие префиксы подписи не пересчитываются.
(define (rubi-sel-memo key thunk)
  (let ((hit (hash-ref *rubi-sel-cache* key #f)))
    (if hit
        (car hit)
        (let ((v (thunk)))
          (if (> (+ *rubi-sel-size* (length v)) rubi-sel-cache-max)
              (begin (set! *rubi-sel-cache* (make-hash)) (set! *rubi-sel-size* 0)))
          (set! *rubi-sel-size* (+ *rubi-sel-size* (length v)))
          (hash-set! *rubi-sel-cache* key (list v))
          v))))

(define (rubi-select-cands ne heads xc exps ifeats)
  (if (or *rubi-root-check* *rubi-index-check* (not (pair? ne)))
      (rubi-filter-cands ne (rubi-head-set heads) (rubi-merged-cands heads) xc exps ifeats)
      (let* ((fl (list *rubi-index* *rubi-shape-index* *rubi-root-filter*))
             (hk (list (rubi-phase-key) (rubi-sig-head-key heads)))
             (rk (cons (car ne) (length (cdr ne))))
             (ek (rubi-sig-exps-key exps))
             (l1 (rubi-sel-memo (list 1 hk fl)
                                (lambda ()
                                  (let ((hs (rubi-head-set heads)))
                                    (filter (lambda (r) (rubi-prefilter-set? (nth r 6) hs))
                                            (rubi-merged-cands heads))))))
             (l2 (rubi-sel-memo (list 2 hk rk fl)
                                (lambda () (filter (lambda (r) (rubi-root-ok? (rubi-rule-root-key r) ne)) l1))))
             (l3 (rubi-sel-memo (list 3 hk rk xc ek fl)
                                (lambda () (let ((hh (rubi-exps-hash exps)))
                                             (filter (lambda (r) (rubi-shape-ok-h? r xc hh exps)) l2))))))
        (rubi-sel-memo (list 4 hk rk xc ek (rubi-sig-feat-key ifeats) fl)
                       (lambda () (filter (lambda (r) (rubi-feats-ok? r ifeats)) l3))))))

(define (rubi-build-index)
  (set! *rubi-sig-heads* (make-hash))
  (set! *rubi-sig-feats* (make-hash))
  (set! *rubi-sig-exps* (make-hash))
  (set! *rubi-merged-cache* (make-hash))
  (set! *rubi-sel-cache* (make-hash))
  (set! *rubi-sel-size* 0)
  (set! *rubi-hindex* (make-hash))
  (set! *rubi-prepared* (make-hash))
  (set! *rubi-fixed* (make-hash))
  (set! *rubi-cond-fns* (make-hash))
  (set! *rubi-root-keys* (make-hash))
  (set! *rubi-feats* (make-hash))
  (for-each (lambda (r)
              ; класс корня и признаки — по нормализованному образцу; нормализация одна на оба индекса.
              ; RUBI.GEN.2: образец пришёл нормализованным (rubi-rules-nf-data) — rubi-nf не нужен
              (let ((np (nth r 2)))
                (hash-set! *rubi-root-keys* (nth r 1) (rubi-pat-root-key np))
                (hash-set! *rubi-feats* (nth r 1) (rubi-pat-feats np))
                (for-each (lambda (f)
                            (if (not (hash-ref *rubi-sig-feats* f #f))
                                (hash-set! *rubi-sig-feats* f (+ 1 (hash-count *rubi-sig-feats*)))))
                          (hash-ref *rubi-feats* (nth r 1) '()))
                (for-each (lambda (h)
                            (if (not (hash-ref *rubi-sig-heads* h #f))
                                (hash-set! *rubi-sig-heads* h (+ 1 (hash-count *rubi-sig-heads*)))))
                          (nth r 6))
                (for-each (lambda (n)
                            (hash-set! *rubi-sig-exps* n #t)
                            (if (number? n) (hash-set! *rubi-sig-exps* (- 0 n) #t)))
                          (nth r 8)))
              (let ((hs (rubi-unique (nth r 6) '())))
                (if (null? hs)
                    (hash-set! *rubi-hindex* 'none (cons r (rubi-bucket 'none)))
                    (for-each (lambda (h)
                                (hash-set! *rubi-hindex* h (cons r (rubi-bucket h))))
                              hs))))
            *rubi-rules*))

(define (rubi-rules-loaded?) *rubi-loaded*)

; Двухступенчатая загрузка. Полная загрузка 199 файлов (5 МБ) занимает 4–6 с и на стенде (таймаут задачи
; 5 с) первая же задача убивалась, процесс перезапускался, и всё повторялось: пилот 6d19a5f дал 83 %
; таймаутов. Глава 1 (алгебра, 67 файлов, 2 МБ) — префикс общего порядка правил, ей хватает ≈1,7 с.
; RUBI.DET: двухступенчатость снята - rubi-ensure грузит все главы (иначе ответ зависел от истории процесса);
; rubi-ensure-full[-until] остались как заглушки (при stage 2 - #t).
(define *rubi-stage* 0)   ; 0 — правила заданы вручную (тесты), 1 — только глава 1, 2 — всё

(define (rubi-stage1-file? f)
  (and (> (string-length f) 2) (equal? (substring f 0 2) "1.")))

; RUBI.CH: утилиты, нужные только своим главам, живут в lib/rubi/utils-<буква>.lisp:
; a — 1.1.2–1.1.4, b — 1.2–1.4, c — 4, d — 2–3. Файл грузится перед правилами своей главы один раз; отсутствующий файл —
; не ошибка (глава ещё без своих утилит), любая другая ошибка загрузки — пробрасывается.
(define rubi-chapter-utils
  '(("1.1.2" "a") ("1.1.3" "a") ("1.1.4" "a") ("1.2" "b") ("1.3" "b") ("1.4" "b") ("4." "c") ("2." "d") ("3." "d")))
(define *rubi-chapter-utils-loaded* '())
(define (rubi-chapter-letter f)
  (let loop ((l rubi-chapter-utils))
    (cond ((null? l) #f)
          ((let ((p (car (car l))))
             (and (>= (string-length f) (string-length p)) (equal? (substring f 0 (string-length p)) p)))
           (cadr (car l)))
          (else (loop (cdr l))))))
(define (rubi-load-chapter-utils files)
  (for-each
   (lambda (f)
     (let ((c (rubi-chapter-letter f)))
       (if (and c (not (member? c *rubi-chapter-utils-loaded*)))
           (begin
             (set! *rubi-chapter-utils-loaded* (cons c *rubi-chapter-utils-loaded*))
             (try (load (string-append lib-dir "rubi/utils-" c ".lisp"))
                  (lambda (e)
                    (if (string-contains? (to-string e) "файл не найден") #f (error (to-string e)))))))))
   files))

(define (rubi-load-files files)
  ; *rubi-rules* хранится по возрастанию порядка; add-rule добавляет в голову — разворачиваем туда и обратно
  (rubi-load-chapter-utils files)
  (set! *rubi-rules* (reverse *rubi-rules*))
  ; RUBI.GEN.2: образцы заменяются предвычисленными для единой формы — нормализации нет
  ; RUBI.GEN.3: отличия копятся во время цикла (каждый .nf.lisp добавляет свои записи) и применяются ОДНИМ
  ; проходом после загрузки всех файлов. Применять до цикла бессмысленно: там список ещё пуст.
  (set! *rubi-nf-overrides* '())
  (for-each (lambda (f)
              (load (string-append lib-dir "rubi/rules/" f ".lisp"))
              (rubi-load-nf-file f))
            files)
  (rubi-apply-nf-overrides)
  (set! *rubi-rules* (reverse *rubi-rules*))
  (rubi-build-index))


; RUBI.SYM.3: флаг ac-norm (match::*ac-trig-recip*) должен быть выставлен ДО загрузки правил и до построения
; индекса: ac-build-prepared нормализует образцы через ac-norm, а флаг выставлялся только в rubi-integrate*,
; то есть ПОСЛЕ rubi-ensure. Иначе первый вызов в процессе (он же загружает правила) строил индекс в чужой
; форме, и задача, требующая шлюза DeactivateTrig (∫sinh x, ∫cosh(a+bx)), получала unknown.
; RUBI.FLAGS.A: форма одна (единая, rubi-nf); переключателя и кэша форм больше нет. Ниже — разовая настройка
; на первый вызов в процессе: ac-norm не переписывает tan/sec/csc в степени sin/cos, производные кэши пересобраны.
(define *rubi-form-ready* #f)
(define (rubi-form-sync)
  (if *rubi-form-ready*
      #f
      (begin
        (set! *rubi-form-ready* #t)
        (ac-trig-recip! #f)
        (set! *rubi-cands2* (make-hash))
        (set! *rubi-flat-forms* (make-hash))
        (set! rubi::*rubi-deact-cache* (make-hash))
        ; RUBI.SYM.4: prepared-образцы таблицы Unify (inert.lisp) зависят от флага ac-norm (ключ в
        ; rubi-inert-prepared): сброс вместе с индексом держит кэш в одной форме.
        (set! *rubi-inert-prep* (make-hash))
        ; Правила, уже загруженные до первого вызова (rubi-ensure, тесты): индекс пересобирается под флаг ac-norm.
        (if *rubi-loaded* (rubi-build-index))
        #t)))

(define (rubi-ensure)
  (if *rubi-loaded*
      #t
      (begin
        (load (string-append lib-dir "rubi/rules/order.lisp"))
        ; RUBI.DET: набор правил не зависит от входа и истории процесса - всегда загружаются все главы
        (rubi-load-files rubi-rule-files)
        (set! *rubi-stage* 2)
        (set! *rubi-loaded* #t)
        #t)))

(define (rubi-ensure-full)
  (rubi-ensure-full-until #f))

; RUBI.S16: полная загрузка (≈ 4,3 с на стенде) не помещается в 5 с задачи: процесс убивался, а следующая
; задача снова платила холодный старт. Теперь догрузка идёт по файлам и останавливается, когда часы
; (clock-us) дошли до until (#f - без предела); недогруженное доделывает следующий вызов, индекс
; перестраивается один раз в конце. Результат: #t - загружено всё, #f - вызывающий возвращает unknown.
(define *rubi-pending-files* #f)
(define (rubi-ensure-full-until until)
  (if (not (equal? *rubi-stage* 1))
      #t
      (begin
        (if (not *rubi-pending-files*)
            (set! *rubi-pending-files* (filter (lambda (f) (not (rubi-stage1-file? f))) rubi-rule-files)))
        (set! *rubi-rules* (reverse *rubi-rules*))
        (let loop ()
          (if (and (pair? *rubi-pending-files*) (or (not until) (< (clock-us) until)))
              (begin
                (rubi-load-chapter-utils (list (car *rubi-pending-files*)))
                (load (string-append lib-dir "rubi/rules/" (car *rubi-pending-files*) ".lisp"))
                (set! *rubi-pending-files* (cdr *rubi-pending-files*))
                (loop))))
        (set! *rubi-rules* (reverse *rubi-rules*))
        (if (null? *rubi-pending-files*)
            (begin (rubi-build-index)
                   (set! *rubi-stage* 2)
                   #t)
            #f))))

; вход целиком из алгебраических операций (глава 1 правил достаточна); подвыражения без x - константы
; (exp(2), pi) и голов не требуют: ∫pi/sqrt(16 - exp(2)) не должен грузить остальные главы (4,3 с)
(define (rubi-algebraic? e)
  (cond ((not (pair? e)) #t)
        ((member? (car e) '(+ * ^ / - sqrt)) (every? rubi-algebraic? (cdr e)))
        (else #f)))
(define (rubi-algebraic-in? e x)
  (cond ((not (pair? e)) #t)
        ((not (contains-sym? e x)) #t)
        ((member? (car e) '(+ * ^ / - sqrt)) (every? (lambda (a) (rubi-algebraic-in? a x)) (cdr e)))
        (else #f)))

(define (rubi-bind-pair b)
  (let* ((s (to-string (car b))) (n (string-length s)))
    (list (string->symbol (substring s 1 n))
          (list 'quote (cadr b)))))

; профиль: собственное время правых частей по правилам (за вычетом вложенных вычислений)
(define *rubi-eval-by-id* (make-hash))
(define *rubi-cur-id* #f)
(define *rubi-last-dt* 0)
(define *rubi-last-self* 0)
; RUBI.SPEED.INV: самые медленные правые части (только под *rubi-prof*): список (собственное время, правило, выражение, глубина)
(define (rubi-rhs-slow-note self id ne)
  (set! *rubi-rhs-slow*
        (take (sort (cons (list self id ne *rubi-depth*) *rubi-rhs-slow*) (lambda (a b) (> (car a) (car b))))
              (min 8 (+ 1 (length *rubi-rhs-slow*))))))
; Sqrt[число] в правой части: встроенный sqrt даёт алгебраическое число root(...), которое не печатается радикалом
; и не вычисляется оракулом; Rubi держит Sqrt[3] как 3^(1/2) - так и здесь.
(define (rubi-num-sqrt u) (if (number? u) (simplify (list '^ u 1/2)) (sqrt u)))
; RUBI.CH3.2: E в правой части записан генератором как (exp 1), а встроенный exp от числа даёт ПЛАВАЮЩЕЕ 2.718...:
; подзадача получала основание (^ 2.718 ...) вместо (^ E ...), правила 2.x с F^(c (a+b x)) к ней не применялись
; (3.1.2 #10: x^m (a+b log(c x^n))^p -> exp(..)(a+b x)^p падала на каждом таком интеграле). E остаётся символом E,
; как во входе (rubi-normalize-heads); E^(рациональное) — тоже символьно.
(define (rubi-num-exp u)
  (cond ((equal? u 1) 'E)
        ((and (number? u) (or (integer? u) (equal? (type-of u) 'rational))) (list '^ 'E u))
        (else (exp u))))
; Log[2] в правой части: встроенный log от точного числа даёт ПЛАВАЮЩЕЕ 0.693… (ответ ∫log(2+x³)/x содержал 0.6931471805599453);
; исходник Rubi держит Log[2] символом — как и здесь: log точного числа остаётся (log n), log 1 = 0.
(define (rubi-num-log u)
  (cond ((equal? u 1) 0)
        ((and (number? u) (or (integer? u) (equal? (type-of u) 'rational)) (> u 0)) (list 'log u))
        (else (log u))))
(define (rubi-eval-binds binds)
  (cons (list 'sqrt (list 'quote rubi-num-sqrt))
        (cons (list 'exp (list 'quote rubi-num-exp))
              (cons (list 'log (list 'quote rubi-num-log))
                    ; RUBI.INERT.HEADS-10: вычислитель исходника вычисляет тригонометрию чисто мнимого аргумента
                    ; (Tan[I z] -> I Tanh[z], Sin[I z] -> I Sinh[z], ...); в языке правил это делают обёртки
                    ; rubi-eval-trig-auto (utils.lisp). Правая часть 4.7.5 #58 строит Tan[v] при v = I(a+bx).
                    (cons (list 'sin (list 'quote rubi-eval-sin))
                          (cons (list 'cos (list 'quote rubi-eval-cos))
                                (cons (list 'tan (list 'quote rubi-eval-tan))
                                      (cons (list 'cot (list 'quote rubi-eval-cot))
                                            (cons (list 'sec (list 'quote rubi-eval-sec))
                                                  (cons (list 'csc (list 'quote rubi-eval-csc))
                                                        (map rubi-bind-pair binds)))))))))))
; RUBI-15: вычислитель источника сразу вычисляет E^(q·i·π) при 2q целом: E^(iπ) = -1, E^(iπ/2) = i, ...
; Правая часть 4.3.10 #2 строит E^(2 i k π)·E^(2 i (e+f x)) при k, кратном 1/4 (условие IntegerQ[4k] — фаза
; tan), и после свёртки оснований показатель становится суммой iπ + 2i(e+f x); без вычисления E^(iπ) = -1
; такая форма не упрощалась и правило 4.3.10 #2 давало тупик (t_4_1_10/336; до RUBI-15 оно не срабатывало
; только потому, что сгруппированная сумма не подходила под образец (+ ?e. (* ?k. pi) (* ?f. x))).
(define (rubi-exp-pi-unit m)
  (let* ((r0 (modulo m 4))
         (r (if (< r0 0) (+ r0 4) r0)))
    (cond ((= r 0) 1) ((= r 1) '%i) ((= r 2) -1) (else (list '* -1 '%i)))))
; q, если слагаемое t показателя = q·i·π (любой порядок множителей), иначе #f
(define (rubi-exp-pi-q t)
  (if (pair? t)
      (let ((fs (rubi-flatten-prod t)))
        (if (and (member? '%i fs) (member? 'pi fs))
            (let ((rest (filter (lambda (f) (and (not (equal? f '%i)) (not (equal? f 'pi)))) fs)))
              (cond ((null? rest) 1)
                    ((and (null? (cdr rest)) (number? (car rest))) (car rest))
                    (else #f)))
            #f))
      #f))
(define (rubi-exp-pi-power p)
  (let* ((terms (if (and (pair? p) (equal? (car p) '+)) (cdr p) (list p)))
         (rest '())
         (phase 1)
         (changed #f))
    (for-each (lambda (t)
                (let ((q (rubi-exp-pi-q t)))
                  (if (and q (integer? (* 2 q)))
                      (begin (set! changed #t)
                             (set! phase (simplify (list '* phase (rubi-exp-pi-unit (* 2 q))))))
                      (set! rest (cons t rest)))))
              terms)
    (if (not changed)
        (list '^ 'E p)
        (let* ((r (reverse rest))
               (pw (simplify (cond ((null? r) 0) ((null? (cdr r)) (car r)) (else (cons '+ r))))))
          (simplify (list '* phase (cond ((equal? pw 0) 1) ((equal? pw 1) 'E) (else (list '^ 'E pw)))))))))
(define (rubi-exp-pi-reduce e)
  (cond ((not (pair? e)) e)
        ((equal? (car e) 'quote) e)
        (else
         (let ((e1 (cons (car e) (map rubi-exp-pi-reduce (cdr e)))))
           (if (and (equal? (car e1) '^) (= (length e1) 3) (equal? (cadr e1) 'E))
               (rubi-exp-pi-power (caddr e1))
               e1)))))
;; RUBI.CH3: условия, записанные simplify при вычислении правой части кандидата (2F1 при z = 1 и т. п.), не условия ответа
(define (rubi-eval-quiet binds rhs)
  (rubi-exp-pi-reduce
   (car (capture-conditions (lambda () (eval (list (quote let) (rubi-eval-binds binds) rhs)))))))
(define (rubi-eval rhs binds)
  (if (not *rubi-prof*)
      (rubi-eval-quiet binds rhs)
      (let* ((c0 *rubi-p-eval-sum*)
             (id *rubi-cur-id*)
             (acc0 *rubi-p-int-acc*)
             (_a (set! *rubi-p-int-acc* 0))
             (t0 (clock-us))
             (v (rubi-eval-quiet binds rhs))
             (dt (- (clock-us) t0))
             (_b (begin (set! *rubi-p-rhs* (+ *rubi-p-rhs* (- dt *rubi-p-int-acc*)))
                        (set! *rubi-p-int-acc* acc0)))
             (nested (- *rubi-p-eval-sum* c0)))
        (hash-set! *rubi-eval-by-id* id (+ (hash-ref *rubi-eval-by-id* id 0) (- dt nested)))
        (set! *rubi-last-dt* dt)
        (set! *rubi-last-self* (- dt nested))
        (set! *rubi-p-eval-self* (+ *rubi-p-eval-self* (- dt nested)))
        (set! *rubi-p-eval-sum* (+ *rubi-p-eval-sum* dt))
        v)))

; Отказ с причиной: причина идёт в журнал (гистограмма — в профиле), результат просто unknown.
(define (rubi-fail why)
  (set! *rubi-last-reason* why)
  (rubi-note-reason why)
  'unknown)

; свежий символ base1, base2, ... которого нет в выражении
(define (rubi-fresh-sym e base)
  (let loop ((i 1))
    (let ((s (string->symbol (string-append base (to-string i)))))
      (if (contains-sym? e s) (loop (+ i 1)) s))))

; одновременная замена символов по списку (старый . новый); головы выражений не трогаются
(define (rubi-rename e alist)
  (cond ((symbol? e) (let ((p (assoc e alist))) (if p (cdr p) e)))
        ((pair? e) (cons (car e) (map (lambda (a) (rubi-rename a alist)) (cdr e))))
        (else e)))

; Головы входного языка приводятся к степеням, как в исходнике Rubi: Sqrt[u] — это Power[u,1/2],
; Exp[u] — Power[E,u]. Без этого правила Rubi не видят радикалов вовсе: `(^ (sqrt u) -1)` не
; сопоставляется с образцом `(^ (+ a (* b x)) 1/2)` — на замере 400 тяжёлых отказов таких 144.
(define (rubi-sqrt-head? e)
  (cond ((not (pair? e)) #f)
        ((equal? (car e) 'sqrt) #t)
        ((equal? (car e) 'exp) #t)
        (else (any? rubi-sqrt-head? (cdr e)))))

(define (rubi-normalize-heads u)
  (cond ((not (pair? u))
         ; RUBI.CH567.2: I в записи исходника Rubi — мнимая единица; в порте это %i. Без перевода
         ; int-check считает I параметром (значение 1,7) и верный ответ отвергается
         ; (t_5_3_6/213: exp(-3*I*atan(a+b*x))/x^3).
         (if (equal? u 'I) '%i u))
        ((equal? (car u) 'sqrt) (list '^ (rubi-normalize-heads (cadr u)) 1/2))
        ((equal? (car u) 'exp) (list '^ 'E (rubi-normalize-heads (cadr u))))
        (else (cons (car u) (rubi-normalize-heads-list (cdr u))))))

(define (rubi-normalize-heads-list l)
  (if (null? l) '() (cons (rubi-normalize-heads (car l)) (rubi-normalize-heads-list (cdr l)))))

; (u^p)^q = u^(p*q) при целом q — верно всегда; simplify оставляет 1/sqrt(u) как (^ (^ u 1/2) -1), и образцы
; вида (^ v n) его не видят.
(define (rubi-collapse-pow e)
  (if (not (pair? e))
      e
      (let ((a (map rubi-collapse-pow (cdr e))))
        (cond
          ((and (equal? (car e) (quote ^)) (= (length a) 2) (integer? (cadr a))
                (pair? (car a)) (equal? (car (car a)) (quote ^)) (= (length (car a)) 3) (number? (caddr (car a))))
           (list (quote ^) (cadr (car a)) (* (caddr (car a)) (cadr a))))
          ; RUBI.E1: (u v)^n = u^n v^n при целом n — верно всегда. Образцы 1/(Sqrt[a+b x] Sqrt[c+d x] Sqrt[e+f x])
          ; (1.1.1.3 #43-#48 и др., EllipticF/E) после sqrt -> ^ 1/2 имели вид (^ (* u^1/2 v^1/2 w^1/2) -1)
          ; и не сопоставлялись со степенями выражения.
          ((and (equal? (car e) (quote ^)) (= (length a) 2) (integer? (cadr a))
                (pair? (car a)) (equal? (car (car a)) (quote *)))
           (cons (quote *) (map (lambda (f) (rubi-collapse-pow (list (quote ^) f (cadr a)))) (cdr (car a)))))
          (else (cons (car e) a))))))

; Сомножители с противоположными основаниями u и -u: основание -u записывается как (* -1 u).
; Тождество -a-b*x = (-1)(a+b*x) — просто перезапись, ветви не меняются; образцы 1.4.1 #29/#30
; (^ (* a v) m) (^ (* b v) n) требуют общего v. Правило применяется только к произведению, где пара есть.
(define (rubi-neg-sum? b1 b2 x)
  (and (pair? b1) (equal? (car b1) (quote +)) (pair? b2) (equal? (car b2) (quote +))
       (contains-sym? b1 x) (contains-sym? b2 x) (not (equal? b1 b2))
       (equal? (simplify (list (quote +) b1 b2)) 0)))

(define (rubi-factor-base f) (if (and (pair? f) (equal? (car f) (quote ^)) (= (length f) 3)) (cadr f) f))

(define (rubi-pair-neg-bases ne x)
  (if (and (pair? ne) (equal? (car ne) (quote *)))
      (let loop ((fs (cdr ne)) (done (quote ())) (changed #f))
        (if (null? fs)
            (if changed (cons (quote *) (reverse done)) ne)
            (let* ((f (car fs))
                   (b2 (rubi-factor-base f))
                   (g (and (pair? f) (equal? (car f) (quote ^))
                           (let find ((l done))
                             (cond ((null? l) #f)
                                   ((rubi-neg-sum? (rubi-factor-base (car l)) b2 x) (rubi-factor-base (car l)))
                                   (else (find (cdr l))))))))
              (if g
                  (loop (cdr fs) (cons (list (quote ^) (list (quote *) -1 g) (caddr f)) done) #t)
                  (loop (cdr fs) (cons f done) changed)))))
      ne))

; RUBI.S8: профиль в собственном времени. *rubi-p-int-acc* копит время прямых вложенных rubi-int
; внутри текущей правой части; rhs-us = время правой части за вычетом вложенных rubi-int
; (её утилиты: simplify, expand, деление многочленов). Включающее eval-us двойным счётом
; считало вложенное сопоставление в «правые части».
(define *rubi-p-int-acc* 0)
(define *rubi-p-rhs* 0)
(define *rubi-p-err* 0)   ; профиль: время от начала вычисления правой части до перехвата ошибки (включая вложенное)
; Rubi.m:477: Int[{u1, u2, ...}, x] := Map[Function[Int[#, x]], {u}] — интеграл списка поэлементно.
; Значение списка выражений в Lisp — пара без символа в голове; обычное выражение так не выглядит.
; Один неизвестный элемент делает неизвестным весь список (иначе теряется отказ вложенного Int).
(define (rubi-expression-list? e)
  (and (pair? e) (not (symbol? (car e)))))
; RUBI.CH567.3: диагностика «tainted» — какой ВЛОЖЕННЫЙ Int вернул unknown. При *rubi-unk-trace* каждый
; отказ подзадачи (глубина > 0) попадает в *rubi-unk-log* вместе с причиной отказа; первый по времени
; элемент задачи — самая глубокая (то есть настоящая) нерешаемая подзадача, внешние лишь пробрасывают unknown.
; Флаг по умолчанию #f, на поведение не влияет (только запись); список чистит вызывающий.
(define *rubi-unk-trace* #f)
(define *rubi-unk-log* '())
(define (rubi-int-note r ne)
  (if (and *rubi-unk-trace* (equal? r 'unknown) (> *rubi-depth* 0))
      (set! *rubi-unk-log* (cons (list ne *rubi-depth* *rubi-last-reason*) *rubi-unk-log*))))
(define (rubi-int-list l x)
  (if (null? l)
      '()
      (let ((r (rubi-int (car l) (car l) x)))
        (if (equal? r 'unknown)
            'unknown
            (let ((rest (rubi-int-list (cdr l) x)))
              (if (equal? rest 'unknown) 'unknown (cons r rest)))))))
(define (rubi-int ne orig x)
  (if (or (null? ne) (rubi-expression-list? ne))
      (rubi-int-list ne x)
  (if *rubi-prof*
      (let ((saved *rubi-p-int-acc*) (t0 (clock-us)))
        (set! *rubi-p-int-acc* 0)
        (let ((r (rubi-int-body ne orig x)))
          (set! *rubi-p-int-acc* (+ saved (- (clock-us) t0)))
          (rubi-int-note r ne)
          r))
      (let ((r (rubi-int-body ne orig x)))
        (rubi-int-note r ne)
        r))))

; RUBI-16: Flat-Times/Plus источника — общий: сопоставитель (MATCH.FLAT) связывает переменную с группой аргументов сам,
; поэтому обход rubi-group-free (перегруппировка x-свободных множителей во вложенное произведение) снят; движок
; сопоставляет образцы с канонической плоской записью (rubi-flat-form = ac-norm) для ВСЕХ образцов.
; RUBI.SYM.4: исходник Rubi сводит отрицательную степень тригонометрической функции к обратной голове
; (1/Cos[u] -> Sec[u], 1/Sin[u] -> Csc[u], 1/Tan[u] -> Cot[u], и обратно: 1/Sec[u] -> Cos[u]), причём
; Sec[u]^2 и 1/Cos[u]^2 — один и тот же объект, поэтому правило не может их различить. Вход задачи
; приходит от упрощателя порта уже в старой форме (sec -> cos^-1), а образцы правил Rubi написаны
; головами sec/csc/cot (tools/rubi/precompute.mjs, единая форма). Без возврата к головам (при *rubi-trig-nf* #f)
; не срабатывало, например, правило 4.5.1.2 для ∫sec^2/(a sec + a) (REPORT-RUBI-SYM4.md).
; A.3: есть ли в выражении тригонометрическая функция с мнимым аргументом — это форма после
; DeactivateTrig гиперболических (sin/cos от i(c+d x)); коэффициент %i сам по себе (a·%i·tan x) не в счёт.
(define (rubi-imag-arg-in? e)
  (cond ((not (pair? e)) #f)
        ((and (member? (car e) '(sin cos tan sec csc cot sinh cosh tanh coth sech csch))
              (pair? (cdr e)) (contains-sym? (cadr e) '%i)) #t)
        (else (any? (lambda (a) (rubi-imag-arg-in? a)) e))))
(define (rubi-recip-heads e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) '^) (= (length e) 3) (integer? (caddr e)) (< (caddr e) 0)
              (pair? (cadr e)) (= (length (cadr e)) 2)
              (member? (car (cadr e)) '(sin cos tan sec csc cot sinh cosh tanh sech csch coth))
              ; A.3: в подзадачах с мнимым аргументом (форма после DeactivateTrig гиперболических)
              ; не переводим cos^-1 -> sec: источник после ActivateTrig даёт активные sin/cos, и правила
              ; 4.x узнают форму; приведение к голове здесь уводит в 9.3 (6.1.1/6.7.1 r175).
              (or (= *rubi-depth* 0) (not (contains-sym? (cadr (cadr e)) '%i))
                  (member? (car (cadr e)) '(sinh cosh tanh sech csch coth))))
         (let* ((h (car (cadr e))) (arg (rubi-recip-heads (cadr (cadr e))))
                (n (- 0 (caddr e)))
                ; CONVEYOR.6.7.1: то же для гиперболических (Cosh[u]^-2 = Sech[u]^2 в системе источника) —
                ; образцы 6.7.7 #24-#27 (F^(c(a+bx))·Sech[d+ex]^n) иначе не узнавали cosh^-2.
                (rh (cond ((equal? h 'sin) 'csc) ((equal? h 'cos) 'sec) ((equal? h 'tan) 'cot)
                          ((equal? h 'csc) 'sin) ((equal? h 'sec) 'cos) ((equal? h 'cot) 'tan)
                          ((equal? h 'sinh) 'csch) ((equal? h 'cosh) 'sech) ((equal? h 'tanh) 'coth)
                          ((equal? h 'csch) 'sinh) ((equal? h 'sech) 'cosh) (else 'tanh))))
           (if (equal? n 1) (list rh arg) (list '^ (list rh arg) n))))
        ((equal? (car e) '*)
         (if (and (> *rubi-depth* 0) (rubi-imag-arg-in? e))
             (cons '* (map rubi-recip-heads (cdr e)))
             (rubi-tan-merge (map rubi-recip-heads (cdr e)))))
        (else (cons (car e) (map rubi-recip-heads (cdr e))))))
; RUBI.AUTOTAN: автовычисление системы источника сворачивает произведение функций ОДНОГО аргумента в Tan/Cot:
; Sin[u] Sec[u] -> Tan[u], Cos[u] Csc[u] -> Cot[u], Sin[u]^2 Sec[u]^3 -> Tan[u]^2 Sec[u], Tan[u] Cos[u] -> Sin[u];
; то же для Sinh/Cosh/Sech/Csch/Tanh/Coth. Правила источника написаны в расчёте на свёрнутую форму: в 4.7.6/6.7.6 нет
; пар Sin·Sec, Cos·Csc, Sinh·Sech, Cosh·Csch, но есть Sec·Tan, Csc·Cot, Sech·Tanh, Csch·Coth (4.3/4.4: Tan^n Sec^m).
; Решение пользователя 2026-12-09 (ядро стирает Tan[u] в sin(u) cos(u)^-1 при math-eval, у Rubi Tan и Sin·Sec — разные формы).
; Границы (только то, что делает система источника): активные головы (инертные и подзадачи с мнимым аргументом —
; в rubi-recip-heads выше не доходят), один и тот же аргумент (equal? в нормальной форме), ЦЕЛЫЕ показатели
; (дробные — не сворачиваем: доказательства поведения системы источника нет), не менее двух множителей одного семейства.
; Показатели: sin = s, cos = c (sec = cos^-1, csc = sin^-1, tan = (1,-1), cot = (-1,1)).
; Для s > 0 > c: k = min(s, -c), результат Tan^k Sin^(s-k) Cos^(c+k); для s < 0 < c: k = min(c, -s), Cot^k Cos^(c-k) Sin^(s+k);
; отрицательная степень Cos — Sec, Sin — Csc (так же для гиперболических). Остальное (s, c одного знака) не трогаем.
(define (rubi-trig-sc-exps f)
  (let* ((pw (and (pair? f) (equal? (car f) '^) (= (length f) 3) (integer? (caddr f))))
         (b (if pw (cadr f) f))
         (k (if pw (caddr f) 1)))
    (if (and (pair? b) (= (length b) 2)
             (member? (car b) '(sin cos sec csc tan cot sinh cosh sech csch tanh coth)))
        (let* ((h (car b))
               (hyp (member? h '(sinh cosh sech csch tanh coth)))
               (hh (cond ((equal? h 'sinh) 'sin) ((equal? h 'cosh) 'cos) ((equal? h 'sech) 'sec)
                         ((equal? h 'csch) 'csc) ((equal? h 'tanh) 'tan) ((equal? h 'coth) 'cot) (else h))))
          (list (cons (if hyp 'hyp 'tri) (cadr b))
                (cond ((member? hh '(sin tan)) k) ((member? hh '(csc cot)) (- 0 k)) (else 0))
                (cond ((equal? hh 'cos) k) ((member? hh '(sec tan)) (- 0 k)) ((equal? hh 'cot) k) (else 0))))
        #f)))
(define (rubi-sc-power hd u n)
  (cond ((equal? n 0) '())
        ((equal? n 1) (list (list hd u)))
        (else (list (list '^ (list hd u) n)))))
(define (rubi-sc-fold-key key s c)
  (let* ((u (cdr key)) (hyp (equal? (car key) 'hyp))
         (sn (if hyp 'sinh 'sin)) (cn (if hyp 'cosh 'cos)) (sec (if hyp 'sech 'sec)) (csc (if hyp 'csch 'csc))
         (tn (if hyp 'tanh 'tan)) (ct (if hyp 'coth 'cot)))
    (cond ; CONVEYOR.6.7.1.D: автовычисление языка правил источника сводит взаимно обратные функции одного
          ; аргумента и тогда, когда второй головы семейства нет: Cosh^a*Sech^b -> Cosh^(a-b) / Sech^(b-a),
          ; Sinh^a*Csch^b -> Sinh^(a-b) / Csch^(b-a) (в т.ч. Cosh*Sech -> 1, Cos*Sec -> 1). Раньше ветви
          ; требовали s и c РАЗНЫХ знаков (свёртка в Tan/Cot), поэтому форма после 6.7.6 #31 не узнавалась.
          ((= s 0)
           (cond ((= c 0) '(1))
                 ((> c 0) (rubi-sc-power cn u c))
                 (else (rubi-sc-power sec u (- 0 c)))))
          ((= c 0)
           (if (> s 0) (rubi-sc-power sn u s) (rubi-sc-power csc u (- 0 s))))
          ((and (> s 0) (< c 0))
           (let ((k (min s (- 0 c))))
             (append (rubi-sc-power tn u k) (rubi-sc-power sn u (- s k)) (rubi-sc-power sec u (- 0 (+ c k))))))
          ((and (< s 0) (> c 0))
           (let ((k (min c (- 0 s))))
             (append (rubi-sc-power ct u k) (rubi-sc-power cn u (- c k)) (rubi-sc-power csc u (- 0 (+ s k))))))
          ; C671D: Tanh/Coth — пара Sinh/Cosh с показателями (1,-1)/(-1,1), поэтому произведение с Cosh^a
          ; (Cosh^a*Tanh -> Cosh^(a-1)*Sinh) система источника тоже держит свёрнутым: возвращаем чистую
          ; пару Sinh^s*Cosh^c (s,c одного знака — множители не взаимно обратны, значение то же).
          (else
           (append (rubi-sc-power (if (> s 0) sn csc) u (if (> s 0) s (- 0 s)))
                   (rubi-sc-power (if (> c 0) cn sec) u (if (> c 0) c (- 0 c))))))))
(define (rubi-tan-merge fs)
  (let* ((info (map rubi-trig-sc-exps fs))
         (keys (rubi-unique (map car (filter (lambda (i) i) info)) '()))
         (folds
          (filter (lambda (kv) (cdr kv))
                  (map (lambda (key)
                         (let* ((es (filter (lambda (i) (and i (equal? (car i) key))) info))
                                (s (apply + (map cadr es)))
                                (c (apply + (map caddr es))))
                           (cons key (and (>= (length es) 2) (rubi-sc-fold-key key s c)))))
                       keys))))
    (if (null? folds)
        (cons '* fs)
        (let loop ((l fs) (is info) (done '()) (acc '()))
          (cond ((null? l)
                 (let ((r (reverse acc))) (if (null? (cdr r)) (car r) (cons '* r))))
                ((and (car is) (assoc (car (car is)) folds))
                 (let ((key (car (car is))))
                   (if (member? key done)
                       (loop (cdr l) (cdr is) done acc)
                       (loop (cdr l) (cdr is) (cons key done)
                             (append (reverse (cdr (assoc key folds))) acc)))))
                (else (loop (cdr l) (cdr is) done (cons (car l) acc))))))))
; RUBI.NF: норма входа одной функцией формы на всём пути Rubi (вход задачи, подзадачи, правые части):
; rubi-nf (автовычисление языка правил Rubi, без тождеств).
(define (rubi-norm-input ne x)
  (let ((n (rubi-nf ne)))
    ; вход ядра cos^-n возвращается к головам исходника (sec). R175.LOSS: результат DeactivateTrig (шлюз) — исключение:
    ; Fix (IUF.m:6376-6446) сводит csc[v]^n и sec[v]^n рядом с суммой по sin/cos к sin[v]^(-n) и cos[v]^(-n), а возврат
    ; к головам превращал их обратно в csc/sec, и шлюз 4.1.0.1 #1 не менял выражение (тупик 4.7.5). В источнике
    ; инертные sin^-n остаются как есть; подзадачи правил, вычисленные ядром (cot -> cos·sin^-1), по-прежнему возвращаются к головам.
    (if (and *rubi-gw-inert* (equal? ne *rubi-gw-inert*)) n (rubi-recip-heads n))))
; RUBI.SYM.2: защита от цикла по паре (выражение, переменная) — как active_integral_hit эталона
; (symbolica-integrate, src/lib.rs:677-691, MIT): Int[v, x] внутри вычисления Int[u, x] при v = u — цикл,
; ответ unknown. Раньше цикл ловила только глубина rubi-max-depth (32) — она же ограничивает законные
; цепочки правил, поэтому порог приходилось держать большим, а самоповтор на другой глубине не ловился.
; RUBI.SYM.2.2: отдельной защиты «этот интеграл уже считается в цепочке» нет (RUBI.FLAGS.D): пилот defd37c
; показал −2 402 (1 702 быстрых потери) — наша нормализация сводит к одному ne разные для Rubi формы, и
; законный шаг правила выглядел циклом. Настоящий цикл ловят таблица «правило + выражение» в rubi-loop*
; (проверка *rubi-stack*) и предел глубины rubi-max-depth, как и в источнике (порядок файлов + окончательность).
; RUBI.SPEED.INV: деление на нулевой коэффициент. У исходника Power[0, -n] = ComplexInfinity (с сообщением Power::infy) и вся
; правая часть вырождается в ComplexInfinity/Indeterminate за микросекунды, Int от неё — не задача. В порте деление
; символа на вычисленный ноль (/ c 0) не бросает «Деление на ноль», а даёт (* (^ 0 -1) c) (так делит и правило 1.2.1.2 #124
; при b² − 4ac = 0: нет условия NeQ — в исходнике его тоже нет). Подзадача с (^ 0 -n) порождала цепочку из ≈ 30
; вложенных вызовов того же правила с показателями, удваивающимися на каждом уровне (c^(2^k)), и ExpandIntegrand/apart
; на уровне k стоил время, пропорциональное 2^k (∫(a+b·atan(c·x))²/x: 24 из 31 с). Подзадача с нулевым полюсом
; отвергается сразу, как правая часть с «Деление на ноль» (complex-infi в rubi-loop*).
(define (rubi-zero-pole? e)
  (and (pair? e)
       (or (and (equal? (car e) '^) (equal? (length e) 3) (equal? (cadr e) 0)
                (number? (caddr e)) (< (caddr e) 0))
           (any? rubi-zero-pole? (cdr e)))))
(define *rubi-inert-tab* '())   ; состояние rubi-sum-int-cancel: ((выражение . слагаемое) ...), не переключатель поведения
(define (rubi-int-body ne orig x)
  (if *rubi-prof* (set! *rubi-p-calls* (+ *rubi-p-calls* 1)))
  (let* ((tn (and *rubi-prof* (clock-us)))
         ; RUBI-15: E^(q·i·π) (2q целое) вычисляется вычислителем исходника сразу (см. rubi-exp-pi-reduce)
         ; RUBI-16: без rubi-group-free — вход в сопоставление плоский, как у источника (Flat)
         (ne (rubi-exp-pi-reduce (rubi-norm-input ne x)))
         ; RUBI.FF.4: самая глубокая подзадача прогона — по ней ставится причина budget (стек к этому
         ; моменту уже размотан исключением, поэтому запоминаем на входе, а не при отказе)
         (_ (if (and *rubi-trace* (> *rubi-depth* *rubi-trace-deep*))
                (begin (set! *rubi-trace-deep* *rubi-depth*)
                       (set! *rubi-trace-deep-rec* (list *rubi-depth* (rubi-trace-chain) ne)))
                #f))
         (_ (if tn (set! *rubi-p-norm* (+ *rubi-p-norm* (- (clock-us) tn))))))
    (cond
      ; RUBI.SPEED.INV: Power[0, -n] — ComplexInfinity, подынтегральное с ним не имеет первообразной; см. rubi-zero-pole?
      ((rubi-zero-pole? ne) (rubi-fail 'zero-pole))
      ; детерминированный бюджет: предел числа попыток сопоставления на задачу
      ((> *rubi-tries* *rubi-tries-limit*) (rubi-fail 'tries))
      ((rubi-steps-over?) (rubi-fail 'budget))
      ((> *rubi-depth* rubi-max-depth) (rubi-fail 'depth))
      ; CONVEYOR.FAST.MIX2: инертный Int слагаемого суммы (см. rubi-sum-int-cancel)
      ((and (pair? *rubi-inert-tab*) (rubi-inert-lookup ne x))
       (list 'integrate (rubi-inert-lookup ne x) x))
      (#t
       (let ((memo (hash-ref *rubi-memo* ne #f)))
         (if memo
             (cdr memo)
             (let ((r (let ((base (rubi-base-int ne x)))
                        (if base
                            base
                            (begin
                              (if *rubi-seen* (set! *rubi-seen* (cons ne *rubi-seen*)))
                              ; RUBI.FLAGS.B: шлюз DeactivateTrig — правилом 4.1.0.1 #1 в общем
                              ; переборе (rubi-loop*; рубрика про шлюз ниже), на своём месте в
                              ; порядке источника. Отдельной фазы движка до и после перебора нет.
                              (rubi-loop ne orig x))))))
               ; RUBI.SYM.2: кэш подзадач на корневой вызов — аналог cached_integral эталона
               ; (symbolica-integrate, src/lib.rs:680, MIT). Успех кэшируется всегда; детерминированный
               ; отказ (нет подходящего правила, цикл, отказ шлюза) — тоже, чтобы повторная подзадача не
               ; пересчитывалась. Отказы по бюджету/лимиту попыток/глубине зависят от контекста и в кэш
               ; не пишутся (прежнее поведение).
               (cond ((not (equal? r 'unknown)) (hash-set! *rubi-memo* ne (cons #t r)))
                     ((member? *rubi-last-reason* '(no-rule cycle gateway gateway-seen))
                      (hash-set! *rubi-memo* ne (cons #f r))))
               r)))))))

; Базовые определения Int из ядра Rubi (Kernel/*.mx, в .m-правилах их нет):
; константа, линейность суммы, вынесение множителя, не зависящего от x.
(define (rubi-base-int e x)
  (cond ((not (contains-sym? e x)) (list '* e x))
        ((and (pair? e) (equal? (car e) '+)) (rubi-sum-int (cdr e) x))
        ((and (pair? e) (equal? (car e) '*)) (rubi-prod-int (cdr e) x))
        ((and (pair? e) (equal? (car e) 'sin)) (rubi-base-trig e x 'cos -1))
        ((and (pair? e) (equal? (car e) 'cos)) (rubi-base-trig e x 'sin 1))
        (else #f)))

; ∫sin(u) = -cos(u)/d и ∫cos(u) = sin(u)/d при линейном u = c + d*x, c и d не зависят от x.
; В Rubi это правила инертных функций после DeactivateTrig (cos сводится к sin(u + Pi/2));
; прямого правила Int[Cos[c_. + d_.*x_]] в IntegrationRules нет.
; RUBI.HYP: коэффициент d берётся PolynomialQ+Coeff (LinearQ, IUF.m:1373), а не ac-match по
; `(+ ?c (* ?d x))`: после гиперболических клауз DeactivateTrigAux (IUF.m:6210-6218) d = I*b —
; произведение из двух множителей, а ?d в ac-match связывается только с одним (lib/match.lisp,
; отдельная карточка) — из-за этого cosh(a+b x) уходил в экспоненциальную форму.
(define (rubi-base-trig e x res sign)
  (and (= (length (cdr e)) 1)
       (let ((u (cadr e)))
         (and (rubi-linearq u x)
              (let ((d (try (coeff u x 1) (lambda (err) #f))))
                (and d (not (contains-sym? d x)) (not (equal? d 0))
                     (list '* (list '/ sign d) (list res u))))))))

(define (rubi-sum-int-plain terms x)
  (if (null? terms)
      0
      (let ((r (rubi-int (car terms) (car terms) x)))
        (if (equal? r 'unknown)
            'unknown
            (let ((rest (rubi-sum-int-plain (cdr terms) x)))
              (cond ((equal? rest 'unknown) 'unknown)
                    ((equal? rest 0) r)
                    (else (list '+ r rest))))))))

; CONVEYOR.FAST.MIX2: у источника невзятый Int остаётся в ответе как Int[u, x], а Plus сводит одинаковые Int[u, x] с
; противоположными знаками: ∫(x√sin + x/sin^(3/2)) = ∫x√sin + (формула 4.1.10 #20 для x/sin^(3/2): R − ∫x√sin) = R
; (4.1.10/66-69, 90-93, 4.2.10/80-96). Порт отказывал при первом же `unknown` вложенного Int. Здесь, когда сумма не взялась
; почленно, слагаемые-отказы ищутся парой: слагаемое t_i интегрируется при условии «Int[t_j] (j ≠ i, ещё не разрешённые
; слагаемые-отказы) — инертный Int» (вложенный вызов на таком выражении возвращает (integrate t_j x); его производная — t_j,
; поэтому проверка кандидатов их принимает), а ни одним правилом не взятое слагаемое входит в сумму своим Int. Итог
; — simplify суммы; если инертные Int не сократились, это прежний отказ.
; ключ инертного Int слагаемого: x-зависимые множители (постоянный множитель IntTerm выносит, IUF.m:7712) в виде вложенного Int
(define (rubi-inert-key u x)
  (simplify (rubi-norm-input (rubi-nonfree-factors u x) x)))
; запись таблицы: (ключ ключ-после-DeactivateTrig слагаемое). Шлюз 4.1.0.1 #1 переводит cos x в sin(x + π/2) и в слагаемом-отказе, и во
; вложенном Int правила — в источнике оба Int стоят в деактивированной записи, поэтому совпадать надо и по ней
(define (rubi-inert-entry u x)
  (let ((k (rubi-inert-key u x)))
    (list k (try (simplify (rubi-deactivate-trig k x)) (lambda (err) k)) u)))
(define (rubi-inert-lookup ne x)
  (let* ((s (simplify ne))
         ; RUBI.INERT.HEADS: индексы бывают в обеих записях. Правая часть правила может собрать Int с
         ; активной головой (в источнике там Sin/Cos), а ключ таблицы — в инертной (cos…); поэтому ключ и
         ; вход сравниваются ещё и после переименования голов (только переименование, без сдвига фазы).
         (di (try (rubi-rename-trig-heads s *rubi-inert-head-alist*) (lambda (err) #f)))
         (ac (try (rubi-activate-trig s) (lambda (err) #f)))
         ; RUBI.INERT.HEADS-9: вложенный Int из правой части правила бывает в активной записи (4.5.10 #8
         ; даёт (i*Csc[i*x])^(1/2), 4.5.10 #13 — (i*Csc[i*x])^(1/2)*Int[(i*Sin[i*x])^(-1/2)]); шлюз 4.1.0.1 #1
         ; (DeactivateTrig — тождество) переводит его в деактивированную запись ключа таблицы, и Int источника
         ; после шлюза совпадает с Int соседнего слагаемого буквально (отмена в Plus).
         (dt (try (simplify (rubi-deactivate-trig ne x)) (lambda (err) #f))))
    (let ((same? (lambda (u) (or (equal? s u) (and di (equal? di u)) (and ac (equal? ac u))
                                 (and dt (equal? dt u))))))
      (let loop ((tab *rubi-inert-tab*))
        (cond ((null? tab) #f)
              ((or (same? (car (car tab))) (same? (cadr (car tab)))) (car (car tab)))
              (else (loop (cdr tab))))))))
(define (rubi-sum-int-cancel terms x)
  (let* ((saved-memo *rubi-memo*) (saved-failed *rubi-failed*) (saved-seen *rubi-gw-seen*) (saved-tab *rubi-inert-tab*))
    (unwind-protect
     (let* ((r1 (map (lambda (t) (cons t (rubi-int t t x))) terms))
            (known (filter (lambda (p) (not (equal? (cdr p) 'unknown))) r1))
            (failed (map car (filter (lambda (p) (equal? (cdr p) 'unknown)) r1))))
       (if (null? (cdr failed))
           'unknown
           (let ((res
                  (let loop ((todo failed) (unresolved failed) (resolved '()))
                    (if (null? todo)
                        (cons unresolved resolved)
                        (let* ((t (car todo))
                               (others (filter (lambda (u) (not (equal? u t))) unresolved))
                               ; отказы, ответы и «шлюз уже срабатывал» первого прохода относились к условиям без инертных Int —
                               ; на каждое слагаемое таблицы свои
                               (_3 (begin (set! *rubi-memo* (make-hash))
                                          (set! *rubi-failed* (make-hash))
                                          (set! *rubi-gw-seen* (make-hash))
                                          (set! *rubi-inert-tab* (map (lambda (u) (rubi-inert-entry u x)) others))))
                               (r (rubi-int t t x)))
                          (set! *rubi-inert-tab* saved-tab)
                          (if (equal? r 'unknown)
                              (loop (cdr todo) unresolved resolved)
                              (loop (cdr todo) others (cons r resolved))))))))
            (let* ((unresolved (car res)) (resolved (cdr res))
                   (total (simplify (cons '+ (append (map cdr known) resolved
                                                     (map (lambda (u) (rubi-int-star (rubi-free-factors u x)
                                                                                     (list 'integrate (rubi-inert-key u x) x)))
                                                          unresolved))))))
              ; 3/5·(… − Int) + 3/5·Int: simplify множитель над суммой не раскрывает — Plus источника сводит Int сразу
              (let ((total (if (contains-sym? total 'integrate) (try (simplify (expand total)) (lambda (err) total)) total)))
                (if (or (contains-sym? total 'integrate) (rubi-tainted? total))
                    'unknown
                    total))))))
     (begin (set! *rubi-memo* saved-memo) (set! *rubi-failed* saved-failed) (set! *rubi-gw-seen* saved-seen)
            (set! *rubi-inert-tab* saved-tab)))))
(define (rubi-sum-int terms x)
  (let ((r (rubi-sum-int-plain terms x)))
    (if (and (equal? r 'unknown) (pair? terms) (pair? (cdr terms)))
        (rubi-sum-int-cancel terms x)
        r)))

; (b*x^n)^p при дробном рациональном p: (b x^n)^p = b^IntPart(p) (b x^n)^FracPart(p) / x^(n FracPart(p)) * x^(n p).
; Правило Rubi 1.1.2.1 #1 / 1.1.2.3, но для сомножителя произведения (образцы правил видят только голую степень).
; Множитель перед интегралом постоянен по x (кусочно), int-check проверяет итог дифференцированием.
(define (rubi-xpow-parts f x)
  (and (pair? f) (equal? (car f) (quote ^)) (= (length f) 3) (rubi-fractionq (caddr f))
       (pair? (cadr f)) (equal? (car (cadr f)) (quote *))
       (let* ((ts (cdr (cadr f)))
              (xs (filter (lambda (t) (contains-sym? t x)) ts))
              (bs (filter (lambda (t) (not (contains-sym? t x))) ts)))
         (and (= (length xs) 1)
              (let ((xp (car xs)))
                (cond ((equal? xp x) #f)   ; (b*x)^p уже берут правила 1.1.1.x
                      ((and (pair? xp) (equal? (car xp) (quote ^)) (equal? (cadr xp) x) (integer? (caddr xp)) (> (caddr xp) 1))
                       (list (if (null? bs) 1 (if (null? (cdr bs)) (car bs) (cons (quote *) bs))) (caddr xp)))
                      (else #f)))))))

(define (rubi-xpow-hit? rest x)
  (any? (lambda (f) (rubi-xpow-parts f x)) rest))

(define (rubi-try-xpow const rest x)
  (let ((hit (let find ((l rest)) (cond ((null? l) #f) ((rubi-xpow-parts (car l) x) (car l)) (else (find (cdr l)))))))
    (and hit
         (let* ((parts (rubi-xpow-parts hit x)) (b (car parts)) (n (cadr parts)) (p (caddr hit))
                (ip (floor p)) (fp (- p (floor p)))
                (others (filter (lambda (f) (not (equal? f hit))) rest))
                (inner (cons (quote *) (cons (list (quote ^) x (* n p)) others)))
                (inner (if (null? others) (list (quote ^) x (* n p)) inner))
                (r (rubi-int inner inner x)))
           (if (equal? r (quote unknown))
               (quote unknown)
               (cons (quote *)
                     (append const
                             (list (list (quote /) (list (quote *) (list (quote ^) b ip) (list (quote ^) (list (quote *) b (list (quote ^) x n)) fp))
                                         (list (quote ^) x (* n fp)))
                                   r))))))))

(define (rubi-prod-int factors x)
  (let loop ((fs factors) (const '()) (rest '()))
    (cond ((null? fs)
           (cond ((null? rest) #f)
                 ((and (pair? rest) (rubi-xpow-hit? rest x)) (rubi-try-xpow const rest x))
                 ; множитель, не зависящий от x, выносится при любом числе x-зависимых:
                 ; иначе ∫3x√(1+x) уходил в перебор правил по всему произведению
                 ((null? const)
                  (if (= (length rest) 1)
                      (rubi-int (car rest) (car rest) x)
                      #f))
                 (else
                  (let* ((inner (if (= (length rest) 1) (car rest) (cons '* rest)))
                         (r (rubi-int inner inner x)))
                    (if (equal? r 'unknown) 'unknown
                        (list '* (cons '* const) r))))))
          ((contains-sym? (car fs) x) (loop (cdr fs) const (cons (car fs) rest)))
          (else (loop (cdr fs) (cons (car fs) const) rest)))))

; профиль: время отсева кандидатов (головы, форма, стек, таблица неудач) без сопоставления
(define *rubi-p-scan* 0)
(define (rubi-scan-skip ts v)
  (if (and v ts) (set! *rubi-p-scan* (+ *rubi-p-scan* (- (clock-us) ts))))
  v)

; ---------- RUBI.FLAGS.B: шлюз DeactivateTrig — правилом 4.1.0.1 #1 на месте источника ----------
; В источнике Int[u,x] := Int[DeactivateTrig[u,x],x] /; FunctionOfTrigOfLinearQ[u,x] — первое правило
; главы 4 (4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:4): оно срабатывает раньше 4.3/4.5/4.7, поэтому
; косинус уходит в синус до распознавателей 4.7.5/3.5. В порте правило есть в таблице
; (lib/rubi/rules/4.1.0.1.lisp), но из перебора его исключали, а шлюз звали отдельной фазой движка
; (RUBI.SYM.2 — после перебора, чтобы 4.5.1.2 видел sec^2/(a sec+a); RUBI.GW.ORDER — до перебора,
; чтобы 4.7.5 не жёг бюджет): одна и та же вещь в двух реализациях. Теперь правило работает в общем
; порядке — ветка шлюза в rubi-loop* по rubi-gateway-rule?; выключателя *rubi-gateway* нет.
(define *rubi-gateway-id* "Rubi 4.1.0.1 #1")
(define (rubi-gateway-rule? r) (equal? (nth r 1) *rubi-gateway-id*))
; R175.K4.INERT: в источнике инертные главы не совпадают с активным входом, поэтому шлюз DeactivateTrig
; стоит перед ними; если DeactivateTrig выражение не меняет, шлюз бесполезен и остаётся общим (последним).
; Проверка «меняет ли» — по той же функции, что и в источнике (IUF.m:6194-6195).
(define *rubi-gw-seen* (make-hash))      ; выражение -> #t: шлюз на нём уже срабатывал (защита от осцилляции)
(define *rubi-gw-inert* #f)              ; результат DeactivateTrig, который сейчас решается (состояние, не переключатель)
; Ответ — «готовая первообразная»: без меток отказа и без невычисленного Int.
(define (rubi-finished-primitive? r)
  (not (or (equal? r 'unknown)
           (rubi-tainted? r)
           (and (pair? r) (equal? (car r) 'integrate)))))
; RUBI.GW.ORDER: локальные копии предикатов utils-c (файл главы 4 грузится лениво, а символы движка
; должны разрешаться при загрузке модуля — ModuleTests): «есть голова тригонометрии» и
; FunctionOfTrigOfLinearQ (IUF.m:4358).
; RUBI.INERT.HEADS: инертные головы (i-sin…i-csc) — тоже тригонометрия: вход движка деактивируется
; целиком, и без их учёта шлюз DeactivateTrig на инертной форме не вызывался бы вовсе (а он и делает
; Fix: i-csc -> 1/i-sin, без чего промежуточные формы тел правил не находятся).
(define (rubi-trig-head-local? u)
  (cond ((not (pair? u)) #f)
        ((or (member? (car u) (rubi-trig-heads)) (member? (car u) (rubi-inert-trig-heads))) #t)
        (else (any? rubi-trig-head-local? (cdr u)))))
; RUBI.13: активная тригонометрия в выражении. В фазе DeactivateTrig (*rubi-gw-inert*) активные головы —
; результат ActivateTrig (ExpandTrig, IUF.m:3362; 4.7.5 #70); в источнике частные активные правила идут до
; общего Int[u_,x] (шлюз), поэтому шлюз не должен опережать их на активной форме и внутри этой фазы.
(define (rubi-active-trig-head-local? u)
  (cond ((not (pair? u)) #f)
        ((member? (car u) (rubi-trig-heads)) #t)
        (else (any? rubi-active-trig-head-local? (cdr u)))))
; RUBI.INERT.HEADS (часть 7): условие шлюза — FunctionOfTrigOfLinearQ (IUF.m:4358) из utils-c: алгебраическая
; функция от тригонометрии линейного аргумента (активные и инертные головы — InertTrigFreeQ исходника их
; различает, а условие шлюза проверяется на форме до/после DeactivateTrig). Ветка шлюза в rubi-loop* его не
; спрашивала (только «есть голова тригонометрии»), и DeactivateTrig срабатывал на atanh(tanh(..))*E^(..):
; произведение экспоненты с обратной функцией не алгебраично по тригонометрии, у источника шлюз такое не
; трогает, 7.3.7 #71 берёт активный tanh.
(define (rubi-trig-of-linear-local? u x)
  (cond ((not (pair? u)) #t)
        ((or (member? (car u) (rubi-trig-heads)) (member? (car u) (rubi-inert-trig-heads)))
         (or (rubi-freeq (cadr u) x) (rubi-linearq (cadr u) x)))
        ((member? (car u) (list '+ '- '* '/ '^))
         (every? (lambda (e) (rubi-trig-of-linear-local? e x)) (cdr u)))
        (else #f)))
(define (rubi-fotlq-local? u x)
  (and (rubi-trig-head-local? u) (rubi-trig-of-linear-local? u x)))
; RUBI.FLAGS.B + C: шлюз DeactivateTrig — правило 4.1.0.1 #1 в общем переборе (B), тело — только переписывание
; DeactivateTrig, как в источнике (IUF.m:6189-6195); прежний перевод sec/csc/cot в степени партнёра и cos → sin(u+pi/2)
; с обратным переводом голов (CH48) удалён (C): источник такого перевода не делает. Один раз на выражение —
; иначе цикл «cos -> sin(x+pi/2) -> cos».
; R175.K4.INERT: в источнике инертные главы не совпадают с активным входом, поэтому шлюз DeactivateTrig
; стоит перед ними; если DeactivateTrig выражение не меняет, шлюз бесполезен и остаётся общим (последним).
; R199.LOSSES: деактивация должна менять СОСТАВ голов (активная Sec -> 1/Cos, IUF.m:6198-6219), а не только
; порядок множителей: Fix/Unify переписывают уже инертную форму в инертную же — (* (* %i a) (sin ..)) ->
; (* %i a (sin ..)). Иначе шлюз поднимается перед инертными главами впустую, и активное правило (4.7.9 #100,
; перевод в экспоненты) перехватывает инертный вход, который в источнике берут 4.1.5 (4.7.2/147, 149, ...).
(define (rubi-same-heads? a b)
  (and (every? (lambda (h) (member? h b)) a)
       (every? (lambda (h) (member? h a)) b)))
(define (rubi-deactivation? d ne)
  (and (not (equal? d ne))
       (not (rubi-same-heads? (rubi-unique (rubi-expr-heads ne '()) '())
                              (rubi-unique (rubi-expr-heads d '()) '())))))
(define (rubi-promote-gateway cands ne x)
  (if (or (and *rubi-gw-inert* (not (rubi-active-trig-head-local? ne)))
          (not (rubi-trig-head-local? ne)))
      cands
      (if (not (rubi-deactivation? (rubi-deactivate-trig ne x) ne))
          cands
          (let ((gws (filter rubi-gateway-rule? cands)))
            (if (null? gws)
                cands
                (let* ((gw (car gws))
                       (rest (filter (lambda (r) (not (equal? (nth r 0) (nth gw 0)))) cands))
                       (bare? rubi-catchall-rule?)
                       (inert? (lambda (r) (equal? (rubi-rule-class r) 'inert)))
                       (left (filter (lambda (r) (not (or (bare? r) (inert? r)))) rest))
                       (afters (filter rubi-after-gateway-rule? rest))
                       (iners (filter (lambda (r) (and (not (bare? r)) (inert? r))) rest))
                       (bares (filter (lambda (r) (and (bare? r) (not (rubi-after-gateway-rule? r)))) rest)))
                  (append left (list gw) afters iners bares)))))))

(define (rubi-gateway ne x)
  (if (hash-ref *rubi-gw-seen* ne #f)
      (rubi-fail 'gateway-seen)
      (let ((d (rubi-deactivate-trig ne x)))
        (cond ((equal? d ne) (rubi-fail 'no-rule))
              (#t
               (hash-set! *rubi-gw-seen* ne #t)
               ; R175.LOSS: результат DeactivateTrig не возвращается к головам (rubi-norm-input) — см. там
               (let ((r (let ((old *rubi-gw-inert*))
                          (set! *rubi-gw-inert* d)
                          (unwind-protect (rubi-int d d x) (set! *rubi-gw-inert* old)))))
                 (if (rubi-finished-primitive? r) r (rubi-fail 'gateway))))))))

; RUBI.S8: отсев по головам и форме зависит только от выражения; список прошедших кэшируется на выражение
; (одно и то же подвыражение ищется повторно, а отсев 2,7 тыс. кандидатов стоил 20-70 мс на проход)
; RUBI.S8 + RUBI.SPEED: отсев по головам и форме зависит только от выражения; список прошедших и
; производные величины (xc, exps) кэшируются на выражение. Головы и кандидаты считаются здесь же:
; раньше rubi-int-body звал rubi-candidates (свой кэш по тому же выражению) — лишний обход и хеш.
(define (rubi-loop ne orig x)
  (let* ((ts (and *rubi-prof* (clock-us)))
         (cached (hash-ref *rubi-cands2* ne #f))
         (ent (or cached
                  (let* ((heads (rubi-expr-heads ne '()))
                         (xc (rubi-expr-xfactors ne x))
                         (exps (rubi-expr-exponents ne '()))
                         ; RUBI.INDEX: набор структурных признаков выражения — один раз на выражение
                         (ifeats (and *rubi-index* (rubi-expr-feats ne)))
                         ; RUBI.SPEED.1: слияние корзин и четыре предиката — по подписи, на весь процесс
                         (cs (rubi-select-cands ne heads xc exps ifeats)))
                    (if (and *rubi-prof* ifeats)
                        (set! *rubi-p-idxn* (+ *rubi-p-idxn* (- (length (rubi-merged-cands heads)) (length cs)))))
                    (hash-set! *rubi-cands2* ne (list cs xc exps))
                    (if *rubi-prof*
                        (begin (set! *rubi-p-candmiss* (+ *rubi-p-candmiss* 1))
                               (set! *rubi-p-candn* (+ *rubi-p-candn* (length cs)))))
                    (list cs xc exps))))
         (cs (car ent)) (xc (cadr ent)) (exps (caddr ent))
         (_ (rubi-scan-skip ts #f)))
    (if *rubi-trace*
        (begin (if (not (hash-ref *rubi-trace-nc* ne #f))
                   (begin (rubi-trace-add (list 'seen ne))
                          ; RUBI.C1: цепочка - правило и родительское выражение, породившие подзадачу
                          (rubi-trace-add (list 'chain ne (if (pair? *rubi-stack*) (car *rubi-stack*) #f)))))
               (hash-set! *rubi-trace-nc* ne (length cs))))
    ; в loop* параметр heads — таблица неудач для этого выражения (id -> #t): хешируется только строка id
    (if (and *rubi-prof* cached) (set! *rubi-p-candhit* (+ *rubi-p-candhit* 1)))
    (rubi-loop* (rubi-promote-gateway cs ne x) ne orig x
                (or (hash-ref *rubi-failed* ne #f)
                    (let ((h (make-hash))) (hash-set! *rubi-failed* ne h) h))
                xc exps)))

; EX.EXPLAIN: рамка шага правила Rubi — только если журнал правил включён (*rubi-step-log*).
; При #f тело выполняется как обычно (стек/глубина/обработка ошибок — в теле), но ни шага, ни попытки нет.
(define (rubi-rule-step id orig x thunk)
  (if *rubi-step-log*
      (with-step ('rubi-step (if (string-contains? id "Rubi ") id (string-append "Rubi " id))
                              ; STEPS.NF: «до» — интеграл (int/dx f), а не подынтегральная f:
                              ; шаг правила — переход к первообразной, checkSteps проверяет
                              ; d/dx(после) = f; иначе проверка сравнивала f с ответом и
                              ; объявляла ложными все шаги Rubi.
                              (list (string->symbol (string-append "int/d" (to-string x))) orig))
                 (thunk))
      (thunk)))


; RUBI.INERT.HEADS: мост «инертная глава ↔ активная запись». Образцы инертных глав источника написаны
; инертными головами (IUF.m: sin…csc, в порте отдельные символы i-sin…i-csc). Пока головы были одним
; символом, такой образец совпадал с активной записью напрямую, и инертные главы служили продолжением
; активных (4.1.0.3 #7 понижает csc^n у (sec)^p·(csc)^m — цепочка trig-losses D2). На отдельных символах
; мост нужен явно: если образец инертной главы не совпал с выражением как есть, он сопоставляется с той же
; записью после переименования шести голов (только имена — без сдвига фазы и без Fix/Unify: это дело шлюза
; 4.1.0.1 #1 и rubi-inert-normalize-trig). rubi-inert-alias — в utils.lisp.
; RUBI-15/RUBI-16: Times/Plus источника — Flat: ac-match-prepared ждёт каноническую плоскую запись (ac-norm), и
; MATCH.FLAT связывает переменную с группой множителей/слагаемых сам. Поэтому образец сопоставляется с `rubi-flat-form`
; (= ac-norm ne, кэш на вызов) для ВСЕХ образцов, без ограничения «только %i» (RUBI-15) и без rubi-group-free (снят).
(define (rubi-flat-form ne)
  (let ((v (hash-ref *rubi-flat-forms* ne #f)))
    (if v v (let ((f (ac-norm ne))) (hash-set! *rubi-flat-forms* ne f) f))))
(define (rubi-match-binds r ne)
  (let* ((fe (rubi-flat-form ne))
         (b (try (ac-match-prepared (rubi-prepared r) fe (rubi-cond-fn r))
                 (lambda (err) 'rubi-match-error))))
    (if (and (not b) (equal? (rubi-rule-class r) 'inert))
        (let ((al (rubi-inert-alias fe)))
          (set! b (or (and al (try (ac-match-prepared (rubi-prepared r) al (rubi-cond-fn r))
                                   (lambda (err) 'rubi-match-error)))
                      b))))
    b))


; sk — вектор из одного элемента: множество (make-hash, ключи по equal?) уже испробованных решений и отвергнутых
; условием образца (повторно условие не считается); решения идут в том же порядке, что и при первом поиске.
; Предел — страховка от комбинаторного перебора, у источника предела нет.
; RUBI-39: было списком с member? по нему — на каждом повторном переборе (Flat/Orderless дают сотни привязок)
; квадратичный проход по всему множеству: 30,6 млн вызовов member? на задаче (865 и 4 соседних — 180 млн шагов
; вместо 15 млн, бюджет 100 млн исчерпан); множество-хеш даёт то же членство за O(1).
(define rubi-max-rebinds 20)
(define (rubi-tried-set b)
  (let ((h (make-hash)))
    (hash-set! h b #t)
    h))
(define (rubi-next-binds r ne sk)
  (let* ((fe (rubi-flat-form ne))
         (cf (rubi-cond-fn r))
         (tried (vref sk 0))
         (w (lambda (b)
              (cond ((hash-ref tried b #f) #f)
                    ((or (not cf) (equal? (cf b) #t)) #t)
                    (else (hash-set! tried b #t) #f))))
         (nb (try (ac-match-prepared (rubi-prepared r) fe w) (lambda (err) #f)))
         ; RUBI.INERT.HEADS: тот же мост, что и в rubi-match-binds — перебор решений инертной главы
         ; идёт по инертной записи выражения, если прямой образец не совпал с активной.
         (nb (or nb
                 (let ((al (if (equal? (rubi-rule-class r) 'inert) (rubi-inert-alias fe) #f)))
                   (and al (try (ac-match-prepared (rubi-prepared r) al w) (lambda (err) #f)))))))
    (if nb (hash-set! tried nb #t))
    nb))

(define (rubi-loop* cands ne orig x heads xc exps)
  (if (rubi-limit-hit)
      (rubi-fail (rubi-limit-hit))
      (rubi-loop*-step cands ne orig x heads xc exps)))
; RUBI-18: шаг перебора кандидатов (вынесен из rubi-loop*, чтобы проверка страховки была только на входе).
(define (rubi-loop*-step cands ne orig x heads xc exps)
  (if (null? cands)
      (begin
        (if *rubi-trace*
            (let ((cf (rubi-trace-cf-of ne)))
              (rubi-trace-add (list 'dead ne (hash-ref *rubi-trace-nc* ne 0) (length cf)))
              (for-each (lambda (c) (rubi-trace-add (list 'cond-fail (car c) (cadr c) (caddr c) ne))) cf)
              (rubi-trace-dead-nested ne)))
        (rubi-fail 'no-rule))
      (let* ((r (car cands))
             (id (nth r 1)) (req (nth r 6))
             (key (list id ne)) (ts (and *rubi-prof* (clock-us))))
        (cond
          ; отсев по головам и форме сделан в rubi-loop (кэш на выражение): здесь только стек и таблица неудач
          
          ; пара «правило + выражение» уже на стеке — правило зацикливается
          ; RUBI.SPEED.PROFILE: member? по стеку — на каждого кандидата; число правил с этим id на стеке ведёт таблица
          ; *rubi-stack-ids* (нет id — ключа на стеке нет), полный поиск только при совпадении id
          ((rubi-scan-skip ts (and (> (hash-ref *rubi-stack-ids* id 0) 0) (member? key *rubi-stack*)))
           (rubi-loop* (cdr cands) ne orig x heads xc exps))
          ; детерминированная неудача этого правила на этом выражении в текущем вызове
          ((rubi-scan-skip ts (hash-ref heads id #f))
           (set! *rubi-cache-hits* (+ *rubi-cache-hits* 1))
           (rubi-loop* (cdr cands) ne orig x heads xc exps))
          ; RUBI.FLAGS.B: правило-шлюз 4.1.0.1 #1 — на своём месте в порядке источника (первое правило
          ; главы 4). Условие источника — FunctionOfTrigOfLinearQ: без головы тригонометрии правило не
          ; срабатывает, поэтому дешёвая проверка головы до вызова шлюза. Ответ шлюза уже прошёл int-check
          ; внутри Int переписанной формы (переписывание — тождество); отказ — следующий кандидат.
          ((rubi-gateway-rule? r)
           (if (not (and (rubi-trig-head-local? ne) (rubi-fotlq-local? ne x)))
               (rubi-loop* (cdr cands) ne orig x heads xc exps)
               (begin
                 (if *rubi-trace* (set! *rubi-trace-ne* ne))
                 (set! *rubi-tries* (+ *rubi-tries* 1))
                 (let ((gw (rubi-gateway ne x)))
                   (if (equal? gw 'unknown)
                       (begin (hash-set! heads id #t)
                              (rubi-loop* (cdr cands) ne orig x heads xc exps))
                       (begin (if *rubi-trace* (rubi-trace-add (list 'fire id ne *rubi-depth* '())))
                              gw))))))
          (#t
           (set! *rubi-tries* (+ *rubi-tries* 1))
           (if *rubi-trace* (set! *rubi-trace-ne* ne))
           (let* ((tm (and *rubi-prof* (clock-us)))
                  (binds0 (rubi-match-binds r ne))
                  ; RUBI.C11.2: совпадение получено групповой привязкой (Flat Times, lib/match.lisp
                  ; ac-group-used?) — к нему «первое правило окончательно» не применяется: правило,
                  ; совпавшее только группировкой, может увести в тупик (rhs-fail «4.1.7 #8» на задаче
                  ; 4.1.7/454 из loss-c11), а следующее правило файла («4.1.7 #30») даёт ответ.
                  (grouped0 (and binds0 (not (equal? binds0 'rubi-match-error)) (ac-group-used?))))

             (if tm
                 (begin (set! *rubi-p-match* (+ *rubi-p-match* (- (clock-us) tm)))
                        (set! *rubi-p-matches* (+ *rubi-p-matches* 1))))
             ; RUBI.WITH.BACKTRACK: правая часть вида With[…, rhs /; cond] при ложном cond отдаёт rubi-no-rule;
             ; у источника это отказ ЭТОЙ привязки образца — сопоставление продолжается со следующим решением
             ; того же правила (Flat/Orderless дают несколько), и только потом идёт следующее правило.
             ; rb — перебор решений: binds/grouped текущей привязки, skip — вектор уже испробованных решений, n — счётчик.
             (let rb ((binds binds0) (grouped grouped0) (skip #f) (nrb 0))
             (if (and binds (not (equal? binds 'rubi-match-error)))
                 (begin (set! *rubi-last-rule* id)
                        (if *rubi-prof* (set! *rubi-matched* (cons id *rubi-matched*)))
                        (if (and *rubi-trace* *rubi-debug-binds* (equal? id *rubi-debug-binds*))
                            (rubi-trace-add (list 'binds id ne (format "~s" binds))))))
             (if (not (and binds (not (equal? binds 'rubi-match-error))))
                 (begin (hash-set! heads id #t)
                        (rubi-loop* (cdr cands) ne orig x heads xc exps))
                 (let* ((te (and *rubi-prof* (clock-us)))
                        (ans
                         (rubi-rule-step id orig x
                          (lambda ()
                           (try
                            (begin
                              (rubi-stack-push! key)
                              (set! *rubi-depth* (+ *rubi-depth* 1))
                              (let ((v (begin (set! *rubi-cur-id* id) (rubi-eval (cdr (rubi-fixed r)) binds))))
                                (set! *rubi-depth* (- *rubi-depth* 1))
                                (rubi-stack-pop!)
                                v))
                            (lambda (err)
                              ; причина привязывается к правилу: по одной ошибке не видно, чья она
                              (if te (set! *rubi-p-err* (+ *rubi-p-err* (- (clock-us) te))))
                              (if *rubi-trace* (set! *rubi-trace-err* (to-string err)))
                              (set! *rubi-depth* (if (> *rubi-depth* 0) (- *rubi-depth* 1) 0))
                              (rubi-stack-pop!)
                              ; RUBI.RULE d: деление на ноль в правой части — у исходника Rubi это ComplexInfinity,
                              ; а не исключение (1.2.2.4 #39: коэффициент содержит 1/(a f^2 (m+1)) при a=0).
                              ; Такой ответ недействителен: правило отвергается, как unknown вложенного Int.
                              (if (string-contains? (to-string err) "Деление на ноль")
                                  'complex-infi
                                  (begin
                                    (let ((m (string-append id " | " (to-string err))))
                                      (hash-set! *rubi-errors* m (+ 1 (hash-ref *rubi-errors* m 0))))
                                    'rubi-eval-error)))))))
                        (sk (and (equal? ans 'rubi-no-rule) (or skip (vector (rubi-tried-set binds)))))
                        (nb (and sk (< nrb rubi-max-rebinds) (rubi-next-binds r ne sk)))
                        (grouped-nb (and nb (ac-group-used?))))
                   (if te
                       (begin (set! *rubi-p-eval* (+ *rubi-p-eval* (- (clock-us) te)))
                              (set! *rubi-p-step* (+ *rubi-p-step* (max 0 (- (- (clock-us) te) *rubi-last-dt*))))
                              (rubi-rhs-slow-note *rubi-last-self* id ne)
                              (set! *rubi-p-evals* (+ *rubi-p-evals* 1))))
                   (cond ((or (equal? ans 'complex-infi) (and (pair? ans) (rubi-tainted? ans))
                               ; RUBI.CH567.2: правая часть свернула метку отказа в ноль — -i/2*Int[u]+i/2*Int[u]
                               ; при Int[u] = unknown даёт 0 (4.1.10 #13, t_6_1_1/38): ответ 0 при ненулевом
                               ; подынтегральном невозможен, это тот же вложенный отказ, только невидимый.
                               (and (number? ans) (= ans 0) (not (equal? ne 0))))
                          ; unknown/unintegrable внутри суммы/произведения правой части (и complex-infi —
                          ; деление на ноль) ответом это быть не может (int-check пропускал `F + unknown`, d/dx = F').
                          ; Как и провал int-check — пробуем следующий кандидат (поведение до RUBI.S1).
                          (rubi-note-reason 'nested-unknown)
                          (if *rubi-chk-trace* (set! *rubi-chk-log* (cons (list id ans ne 'tainted) *rubi-chk-log*)))
                          (rubi-bt-fallback ne id (and (pair? (cdr cands)) (nth (car (cdr cands)) 1)))
                          (if *rubi-trace* (rubi-trace-rhs-fail id ne 'tainted))
                          (hash-set! heads id #t)
                          (rubi-loop* (cdr cands) ne orig x heads xc exps))
                         ((and (not (equal? ans 'unknown))
                               (not (equal? ans 'unintegrable))
                               (not (equal? ans 'rubi-no-rule))
                               (not (equal? ans 'rubi-eval-error)))
                          (let* ((tc (and *rubi-prof* (clock-us)))
                                 ; RUBI.SYM.4: Log[E] в правой части — та же единица, что и в условии
                                 ; (см. rubi-log): без свёртки ответ правила содержал (^ (log E) -1),
                                 ; d/dx его не сходился с входом, и верное правило отвергалось
                                 ; (∫exp(asinh x): 7.1.6 #15 → 6.7.7 #43, ответ с log E).
                                 (ans-f (let ((fl (rubi-fold-log-e ans)))
                                          (if (equal? fl ans) ans (simplify fl))))
                                 ; RUBI.CH3.2: E правой части — символ (rubi-num-exp), а вход верхнего уровня записан exp(..):
                                 ; сверять с ним ответ, где E — параметр (1,7), нельзя; E возвращается к exp, если E нет в orig
                                 (ans-c (if (contains-sym? orig 'E) ans-f (rubi-restore-e ans-f)))
                                 (ok (rubi-int-check-search (if (rubi-has-ell? ans-c) (rubi-ell-convert ans-c) ans-c) orig x)))
                            (if tc
                                (begin (set! *rubi-p-check* (+ *rubi-p-check* (- (clock-us) tc)))
                                       (set! *rubi-p-checks* (+ *rubi-p-checks* 1))))
                            (if ok
                                (begin (rubi-bt-win ne id)
                                       (if *rubi-trace* (rubi-trace-add (list 'fire id ne *rubi-depth* binds)))
                                       ans-f)
                                (begin (rubi-bt-fallback ne id (and (pair? (cdr cands)) (nth (car (cdr cands)) 1)))
                                       (if (step-log-enabled?) (set! *rubi-rejected* (cons (cons id ans) *rubi-rejected*)))
                                       (if *rubi-chk-trace* (set! *rubi-chk-log* (cons (list id ans ne) *rubi-chk-log*)))
                                       (if *rubi-trace* (rubi-trace-rhs-fail id ne 'check))
                                       (hash-set! heads id #t)
                                       (rubi-loop* (cdr cands) ne orig x heads xc exps)))))
                         ; Первое правило окончательно (как в источнике): unknown вложенного Int — окончательный.
                         ; RUBI.C11.2: если правило совпало только групповой привязкой (grouped), неизвестность
                         ; не окончательна — совпадение «формально», следующее правило файла может
                         ; дать ответ (4.1.7/454, 4.1.7/466, 1.2.1.6/52).
                         ((equal? ans 'unknown)
                          (if *rubi-trace* (rubi-trace-rhs-fail id ne 'unknown))
                          (if (not grouped)
                              'unknown
                              (begin (rubi-bt-fallback ne id (and (pair? (cdr cands)) (nth (car (cdr cands)) 1)))
                                     (rubi-loop* (cdr cands) ne orig x heads xc exps))))
                         (nb (rb nb grouped-nb sk (+ nrb 1)))
                         (#t (begin (rubi-bt-fallback ne id (and (pair? (cdr cands)) (nth (car (cdr cands)) 1)))
                                    (if *rubi-trace*
                                        (rubi-trace-rhs-fail id ne (if (equal? ans 'rubi-eval-error) 'error ans)))
                                    (hash-set! heads id #t)
                                      (rubi-loop* (cdr cands) ne orig x heads xc exps)))))))))))))

; RUBI.J3: int-check проверяет в точках x = 0.3 ... 2.2 и параметрах 1.1 ... 3.1; AppellF1 вне единичного круга
; (|b x/a| > 1) eval-num не считает (оставляет форму невычисленной - 'skip), и верный ответ с AppellF1 (1.1.1.2 #39, 1.1.3.3 #61:
; x AppellF1[1,-p,-q,2,-b x/a,-d x/c]) отвергался (1.1.1.2 #39 - первое по частоте «check», 71 задача). Запасная проверка
; ТОЛЬКО для ответов с appell-f1: тот же численный критерий (невязка производной <= 1e-7 (1 + |e|), не менее двух вычислимых
; точек) в точках x = 0.05 ... 0.2, где аргументы AppellF1 внутри круга для отношений параметров до ~ 3.
(define rubi-hyp-points '(1/20 1/10 3/20 1/5 1/4))
; RUBI.CH4.SLOW: те же точки по другую сторону нуля. Ответ AppellF1 с аргументами (1+x)/2, 1+x
; (1.1.1.3 #68, ∫ x^-1 (1+x)^-5/6 (1-x)^-1/2: у источника 1 шаг) при x > 0 лежит на разрезе (аргумент > 1, eval-num
; отвечает skip), а при x < 0 внутри круга сходимости — подынтегральное вещественно и на (-1, 0): проверка
; производной там такая же, как справа. Раньше верный ответ отвергался, и задача уходила в перебор.
(define rubi-hyp-points-neg '(-1/20 -1/10 -3/20 -1/5 -1/4))
(define (rubi-appell-points-ok? f e x)
  (let* ((e1 (simplify e))
         (df (list '- (integrate::int-diff x f) e1))
         (st (lambda (pts) (try (integrate::int-numeric-status-at df e1 x 0.0000001 pts) (lambda (err) 'skip)))))
    (or (equal? (st rubi-hyp-points) 'ok)
        (equal? (st rubi-hyp-points-neg) 'ok)
        (try (rubi-appell-cx-ok? f e x) (lambda (err) #f)))))
; RUBI-38: ответ с appell-f1, у которого аргумент F1 — ограниченная функция x (cos^{-2}(e1+f x) ≥ 1 при всех
; вещественных x: 4.5.7/135, 4.3.7/156, 6.1.7/131, 4.1.1.1/70), на вещественных пробных точках не вычисляется
; (eval-num для appell-f1 считает ряд только при |x|, |y| ≤ 0.9 — lib/specfun.lisp, sf-h-appell) и верный ответ
; правила источника отвергался как «check». Проверяем там, где ряд сходится: x — чисто мнимые точки
; (при x = i·t cos(e1 + f i t) = cos e1 cosh(ft) − i sin e1 sinh(ft), |cos|² = cos²e1 + sinh²(ft) > 1 при t ≥ 1/2,
; так что |cos^{-2}| < 0.9 и F1 считается). Критерий тот же, что у int-numeric-status-at: относительная невязка
; производной ≤ 1e-7·(1 + |f|), не меньше двух вычислимых точек и ни одной точки с расхождением; параметры —
; те же int-test-params (символы — integrate::int-symbols, как в rubi-2f1-check). «Проверить нечем» (меньше
; двух вычислимых точек) — #f, без принятия.
(define rubi-cx-points (list (list '* 1/2 '%i) (list '* -1/2 '%i) (list '* 3/4 '%i) (list '* -3/4 '%i)
                             (list '* 1 '%i) (list '* -1 '%i)))
(define (rubi-appell-cx-ok? f e x)
  (let* ((e1 (simplify e))
         (ps (integrate::int-symbols (list '+ f e1) x))
         (vals (map2 list ps integrate::int-test-params))
         (df (list '- (integrate::int-diff x f) e1))
         (sub (lambda (u) (foldl (lambda (acc pr) (replace-expr acc (car pr) (cadr pr))) u vals)))
         (df1 (sub df)) (e2 (sub e1)))
    (let loop ((l rubi-cx-points) (ok 0) (bad 0))
      (cond ((null? l) (and (>= ok 2) (= bad 0)))
            (else
             (let* ((p (car l))
                    (a (try (eval-num (replace-expr df1 x p)) (lambda (err) #f)))
                    (b (try (eval-num (replace-expr e2 x p)) (lambda (err) #f)))
                    (aa (and a (try (num-abs a) (lambda (err) #f))))
                    (bb (and b (try (num-abs b) (lambda (err) #f)))))
               (if (and aa bb (< aa 1e300) (< bb 1e300))
                   (if (< aa (* 0.0000001 (+ 1 bb)))
                       (loop (cdr l) (+ ok 1) bad)
                       (loop (cdr l) ok (+ bad 1)))
                   (loop (cdr l) ok bad))))))))
(define (rubi-has-head? e h)
  (cond ((not (pair? e)) #f)
        ((equal? (car e) h) #t)
        (else (any? (lambda (a) (rubi-has-head? a h)) (cdr e)))))
; RUBI.K: Hypergeometric2F1 вне единичного круга eval-num не считает; ответы вида (c+d x)^(n+1) 2F1[1,n+1,n+2,1+d x/c]
; (∫(a+b x)^n/x) с положительными параметрами int-check всегда имеют |аргумент| > 1 -> 'skip -> отказ. Запасная проверка
; только для ответов с hypergeometric-2f1: параметры берутся из тех же чисел, но знаки меняются (все +, каждый по одному -,
; все -); проверка ПРИНИМАЕТ при >= 1 раскладке 'ok и ни одной 'bad (раскладки 'skip пропускаются); точки x = 0.05 ... 0.25.
(define (rubi-sign-patterns k)
  (cons (map (lambda (i) 1) (range k))
        (cons (map (lambda (i) -1) (range k))
              (if (<= k 1) '()
                  (map (lambda (i) (map (lambda (j) (if (= i j) -1 1)) (range k))) (range k))))))
(define (rubi-2f1-check f e x)
  (let* ((e1 (simplify e))
         (ps (integrate::int-symbols (list '+ f e1) x))
         (stats (map (lambda (sg)
                       (let* ((vals (map2 list ps (map2 * sg integrate::int-test-params)))
                              (sub (lambda (u) (foldl (lambda (acc pr) (replace-expr acc (car pr) (cadr pr))) u vals)))
                              (f2 (sub f)) (e2 (sub e1)))
                         (try (integrate::int-numeric-status-at (list '- (integrate::int-diff x f2) e2) e2 x 0.0000001 rubi-hyp-points)
                              (lambda (err) 'skip))))
                     (rubi-sign-patterns (length ps)))))
    (and (member? 'ok stats) (not (member? 'bad stats)))))
; RUBI.2F1: запасная проверка ответов с ₂F₁/F₁ при ПСЕВДОСЛУЧАЙНЫХ параметрах. Прежние проверки берут одни и те же
; положительные параметры (1,7; 2,3; …) — аргументы F₁ (−d(a+bx)/(bc−ad), −f(a+bx)/(be−af)) при них то на разрезе [1,∞),
; то вне круга сходимости, и eval-num отказывает (skip:heads). Здесь параметры — детерминированный набор десятых долей
; со знаками (кратные 5 исключены: целые и полуцелые дают вырожденные ₂F₁); производная берётся один раз символьно.
; Принято: нет ни одного набора с невязкой (bad) среди <= 14 наборов и не меньше 3 наборов, где невязка мала в >= 2 точках
; (int-numeric-status-at, допуск 1e-7·(1+|e|)). Ответ, верный лишь при условиях на параметры, на «плохих» наборах даёт bad
; и отвергается (потеря, а не ложный ответ); неверный — bad на первом же наборе.
(define rubi-hyp2-xs '(1/20 1/10 3/20 1/5 1/4 3/10 2/5 1/2))
(define (rubi-hyp2-val i j)
  (let* ((s (modulo (+ 12345 (* 1103515245 (+ (* 31 i) (* 7919 j) 17))) 2147483648))
         (k (+ 3 (modulo (quotient s 65536) 37)))
         (k2 (if (= (modulo k 5) 0) (+ k 1) k))
         (sg (if (= (modulo (quotient s 1024) 2) 0) 1 -1)))
    (/ (* sg k2) 10)))
(define (rubi-hyp2-check f e x)
  (let* ((e1 (simplify e))
         (ps (integrate::int-symbols (list '+ f e1) x))
         (df (list '- (integrate::int-diff x f) e1)))
    (let loop ((j 0) (oks 0))
      (cond ((>= oks 3) #t)
            ((>= j 14) #f)
            (else
             (let* ((vals2 (let numbered ((rest ps) (i 0) (acc '()))
                             (if (null? rest) (reverse acc)
                                 (numbered (cdr rest) (+ i 1) (cons (list (car rest) (rubi-hyp2-val i j)) acc)))))
                    (sub (lambda (u) (foldl (lambda (acc pr) (replace-expr acc (car pr) (cadr pr))) u vals2)))
                    (e2 (sub e1))
                    (st (try (integrate::int-numeric-status-at (sub df) e2 x 0.0000001 rubi-hyp2-xs)
                             (lambda (err) 'skip))))
               (cond ((equal? st 'bad) #f)
                     ((equal? st 'ok) (loop (+ j 1) (+ oks 1)))
                     (else (loop (+ j 1) oks)))))))))
(define (rubi-hyp2-fallback f e x)
  (and (or (rubi-has-head? f 'appell-f1) (rubi-has-head? f 'hypergeometric-2f1))
       (try (rubi-hyp2-check f e x) (lambda (err) #f))))
; RUBI-40: ответ с эллиптическими функциями проверяется ещё и при параметрах, подставленных в порядке
; символов ПОДЫНТЕГРАЛЬНОГО (int-symbols e). int-numeric-scan назначает int-test-params символам в
; порядке первого вхождения в (F′ − f) — а первым идёт производная ответа (её порядок символов свой);
; у эллиптических ответов от знаков параметров зависят ветви коэффициентов √(b g − a h), √(f g − e₁ h),
; и при чужом порядке верный ответ численно расходится: 1.1.1.7/9, ответ правила 1.1.1.7 #18 после
; rubi-ell-convert даёт |F′ − f| = 3,8e-14 при порядке подынтегрального (A B a b c d e1 f g h) и 1,18
; при порядке производной (b a d c f e1 h g A B) (|f| = 0,062). Формальная проверка отвечает 'bad,
; int-cb-status / int-ell-status хороших точек не находит ('skip), правило отвергается, и поиск
; уходит перебирать остальные (1.1.1.7/9: 92 748 попыток, 67 с вместо 6 с).
; Критерий тот же, что у численной сверки (int-numeric-status-at): невязка производной ≤ 1e-7·(1 + |f|)
; в ≥ 2 вычислимых точках и ни одной точки с расхождением — знак ветви ответ не оправдывает.
(define (rubi-ell-order-ok? f e x)
  (and (rubi-has-ell? f)
       (let* ((e1 (simplify e))
              (ps (integrate::int-symbols e1 x))
              (vals (map2 list ps integrate::int-test-params))
              (sub (lambda (u) (foldl (lambda (acc pr) (replace-expr acc (car pr) (cadr pr))) u vals)))
              (dfe (list '- (integrate::int-diff x f) e1))
              (st (try (integrate::int-numeric-status-at (sub dfe) (sub e1) x 0.0000001 integrate::int-test-points)
                       (lambda (err) 'skip))))
         (equal? st 'ok))))
; RUBI.CASE.2.5: финальная приёмка ответа Rubi. Поиск уже принимает ₂F₁/F₁
; запасной численной проверкой rubi-hyp2-fallback; здесь она повторяется,
; иначе верный ответ с аргументом ₂F₁ вне единичного круга отвергается
; стандартными параметрами int-check-F-final-ok?.
(define (rubi-final-check-ok? f e x)
  (or (integrate::int-check-F-final-ok? f e x)
      (try (rubi-hyp2-fallback f e x) (lambda (err) #f))
      ; RUBI-40: то же для эллиптического ответа с «чужим» порядком параметров в численной сверке
      (try (rubi-ell-order-ok? f e x) (lambda (err) #f))))
; RUBI.INERT.HEADS: проверка ответа идёт в активной записи (у инертной головы нет производной).
(define (rubi-int-check f e x)
  (if (or (rubi-inert-head-present? f) (rubi-inert-head-present? e))
      (rubi-int-check-plain (rubi-activate-trig f) (rubi-activate-trig e) x)
      (rubi-int-check-plain f e x)))
(define (rubi-int-check-plain f e x)
  (if *rubi-prof*
      (let ((how (try (int-check-rubi-how f e x) (lambda (err) 'err))))
        (hash-set! *rubi-chk-how* how (+ 1 (hash-ref *rubi-chk-how* how 0)))
        (or (equal? how 'simplify) (equal? how 'together) (equal? how 'numeric)
            (and (rubi-has-head? f 'appell-f1)
                 (rubi-appell-points-ok? f e x))
            (and (rubi-has-head? f 'hypergeometric-2f1)
                 (try (rubi-2f1-check f e x) (lambda (err) #f)))
            (rubi-hyp-exp-check f e x)
            (rubi-hyp2-fallback f e x)))
      (or (int-check-rubi f e x)
          (and (rubi-has-head? f 'appell-f1)
               (rubi-appell-points-ok? f e x))
          (and (rubi-has-head? f 'hypergeometric-2f1)
               (try (rubi-2f1-check f e x) (lambda (err) #f)))
          (rubi-hyp-exp-check f e x)
          (rubi-hyp2-fallback f e x))))

; RUBI.SYM.4: подынтегральное с гиперболическими головами сверяется ещё и в экспоненциальной записи.
; Cosh[u] = (E^u + E^-u)/2, Sinh[u] = (E^u - E^-u)/2 — тождество, которого simplify порта не знает: ответ
; правила 6.7.7 #43 (Int[ExpandTrigToExp[...]]) верный, но d/dx ответа формально не сходился с исходным
; E^x cosh x, и правило отвергалось (∫exp x cosh x, ∫exp(asinh x) через 7.1.6 #15).
(define (rubi-hyp-head? e)
  (cond ((not (pair? e)) #f)
        ((and (member? (car e) (rubi-hyperbolic-heads)) (pair? (cdr e))) #t)
        (else (any? rubi-hyp-head? (cdr e)))))
(define (rubi-hyp-exp-check f e x)
  (and (pair? e) (rubi-hyp-head? e)
       (let ((e2 (try (expand (rubi-trig-to-exp e)) (lambda (err) #f))))
         (and e2 (not (equal? e2 e)) (rubi-int-check-search-1 f e2 x)))))

; INT.NUMCHK: та же проверка для ПОИСКА — без численной проверки самого F (она стоит десятки eval-num на
; кандидата: на срезе 1.1 в цикле это −43 задачи и +15 % времени). Проверка F выполняется на финальной
; приёмке ответа (rubi-integrate*), т.е. каждый выданный ответ ею всё равно покрыт.
; RUBI.CH3: условия, записанные численными вычислителями при проверке КАНДИДАТА (ряд 2F1 при z = 1 расходится и т. п.),
; к ответу не относятся — канал условий проверка не меняет (иначе li(x) получал чужое условие «Гаусс: Re(c−a−b) > 0»)
(define (rubi-int-check-search f e x)
  ; RUBI.INERT.HEADS: производной инертной головы в ядре нет (i-sin — не функция), поэтому проверка идёт в
  ; активной записи: переименование шести имён (IUF.m:6180) значение не меняет.
  (let ((f (if (rubi-inert-head-present? f) (rubi-activate-trig f) f))
        (e (if (rubi-inert-head-present? e) (rubi-activate-trig e) e)))
   (car (capture-conditions (lambda ()
    (or (rubi-int-check-search-1 f e x)
        ; RUBI.SYM.4: под единой формой E — символ, а int-diff/simplify порта понимают (exp u);
        ; ответ и вход сверяются в записи exp, если в входе есть E (см. REPORT-RUBI-SYM4.md).
        (and (contains-sym? e 'E)
             (let ((f2 (rubi-restore-e f)) (e2 (rubi-restore-e e)))
               (and (not (equal? e2 e)) (rubi-int-check-search-1 f2 e2 x))))))))))
(define (rubi-int-check-search-1 f e x)
  (if (and (rubi-has-ell? f) (try (rubi-ell-order-ok? f e x) (lambda (err) #f)))
      ; RUBI-40: эллиптический ответ сверен численно с параметрами в порядке подынтегрального (см.
      ; rubi-ell-order-ok?); формальная проверка с её порядком параметров дала бы 'bad и увела бы
      ; поиск в перебор, а её численная часть (int-cb-status) стоит секунды
      (begin (if *rubi-prof* (hash-set! *rubi-chk-how* 'order (+ 1 (hash-ref *rubi-chk-how* 'order 0))))
             #t)
  (let ((how (try (integrate::int-check-rubi-formal f e x) (lambda (err) 'err))))
    (if *rubi-prof* (hash-set! *rubi-chk-how* how (+ 1 (hash-ref *rubi-chk-how* how 0))))
    (or (equal? how 'simplify) (equal? how 'together) (equal? how 'numeric)
        (and (rubi-has-head? f 'appell-f1)
             (rubi-appell-points-ok? f e x))
        (and (rubi-has-head? f 'hypergeometric-2f1)
             (try (rubi-2f1-check f e x) (lambda (err) #f)))
        (rubi-hyp-exp-check f e x)
        (rubi-hyp2-fallback f e x)
        ; RUBI-16: ответ с эллиптикой и ветвями √ (4.5.2.1 #40: коэффициент из Sqrt[...] и EllipticPi) формальная
        ; численная сверка производной на пробных точках не берёт ('skip — точки вне области вещественности), а
        ; финальная приёмка его принимает (int-check-F-final-ok?: при 'skip не отказ). Раньше поиск отвергал такой
        ; ответ и уходил перебирать остальные правила (4.5.2.1/208: 100 млн шагов). У источника производной сверки
        ; нет; принимаем то же, что примет финальная приёмка.
        (and (equal? how 'skip) (rubi-has-ell? f)
             (try (rubi-final-check-ok? f e x) (lambda (err) #f)))
        (rubi-expand-args-check f e x)))))

; CONVEYOR.6.7.1: Simplify исходника (IUF.m:7459 и т. п.) приводит аргументы функций к одной форме:
; sinh(a c + b c x) и sinh(c (a + b x)) — одно и то же. Порт simplify этого не делает, и верный ответ
; E^(n cosh(c (a+b x)))/(b c n) для E^(n cosh(c (a+b x)))·sinh(a c + b c x) численно переполнялся (NaN, статус bad)
; вместо точного нуля F' - f. Повторная формальная проверка на тех же F и f с раскрытыми аргументами функций
; (тождественное преобразование, ответ не меняется).
; Simplify исходника на ответе (IUF.m:7459 и др.) сворачивает sinh(a c + b c x) / sinh(c (a + b x)) в 1:
; ответ 2.3 #102 для E^(n cosh(c (a+b x)))·sinh(a c + b c x) содержал такое отношение множителем.
; Берём ответ с раскрытыми аргументами функций, только если он короче по LeafCount.
(define (rubi-tidy-args r)
  (if (not (pair? r))
      r
      (let ((r2 (try (simplify (rubi-expand-call-args r)) (lambda (err) r))))
        (if (< (rubi-leaf-count r2) (rubi-leaf-count r)) r2 r))))
; Тот же приём для обратных/частных голов: tanh = sinh/cosh и т. д. (simplify порта этого не знает, и
; d/dx Ei(n sinh(w)) = b·cosh(w)·E^(n sinh w)/sinh(w) не сворачивался с входом E^(n sinh w)·coth(w)).
(define (rubi-ratio-heads u)
  (cond ((not (pair? u)) u)
        ((equal? (car u) 'quote) u)
        ((and (= (length u) 2) (member? (car u) '(tanh coth sech csch tan cot sec csc)))
         (let ((a (rubi-ratio-heads (cadr u))))
           (case (car u)
             ((tanh) (list '/ (list 'sinh a) (list 'cosh a)))
             ((coth) (list '/ (list 'cosh a) (list 'sinh a)))
             ((sech) (list '/ 1 (list 'cosh a)))
             ((csch) (list '/ 1 (list 'sinh a)))
             ((tan) (list '/ (list 'sin a) (list 'cos a)))
             ((cot) (list '/ (list 'cos a) (list 'sin a)))
             ((sec) (list '/ 1 (list 'cos a)))
             (else (list '/ 1 (list 'sin a))))))
        (else (cons (car u) (map rubi-ratio-heads (cdr u))))))
(define (rubi-expand-args-check f e x)
  (let ((f2 (rubi-ratio-heads (rubi-expand-call-args f))) (e2 (rubi-ratio-heads (rubi-expand-call-args e))))
    (and (or (not (equal? f2 f)) (not (equal? e2 e)))
         (let ((how (try (integrate::int-check-rubi-formal f2 e2 x) (lambda (err) 'err))))
           (or (equal? how 'simplify) (equal? how 'together) (equal? how 'numeric))))))
; Ответ, в котором где-либо есть метка отказа (unknown вложенного Int, unintegrable), — не ответ.
; int-check такого не отвергал: символ-метка для int-diff — константа, и слагаемое `+ unknown` или
; множитель `0·unknown` проходили проверку.
(define (rubi-tainted? e)
  (cond ((symbol? e) (or (equal? e 'unknown) (equal? e 'unintegrable) (equal? e 'rubi-no-rule)))
        ((pair? e) (any? rubi-tainted? e))
        (else #f)))

; Вход из математического языка (integrate_rubi): отказ — невычисленная форма integrate, как у integrate,
; иначе статус ответа JSON/MCP принимал голый символ unknown за answer (pretty = "unknown").
; ELL.32: третий аргумент — бюджет вызова в секундах (стенд передаёт свой timeout_s); без него действует
; rubi-time-limit движка. rubi-integrate-within сам возвращает прежний лимит, поэтому остальные вызовы не затронуты.
(define (rubi-integrate-form e x &rest opt)
  (let* ((limit (and (pair? opt) (car opt)))
         (r (if (and (number? limit) (> limit 0))
                (or (rubi-integrate-within e x limit) 'unknown)
                (rubi-integrate e x))))
    (if (equal? r 'unknown) (list 'integrate e x) r)))

; RUBI.NORULE: запись корня в ответе. В .m-правилах Sqrt[Pi] (генератор пишет (sqrt pi)), а остальной порт
; (risch-special, integrate) записывает корень степенью 1/2 — без канонизации один и тот же интеграл (∫e^(x²),
; 2.3 #11, ответ содержит Sqrt[Pi]) получал две разные записи в зависимости от пути решения. Канонизируется
; только корень атома (pi, 2, E): √(1/2·pi) и √(2/pi) в ответах Френеля остаются как есть (их так и ждут).
; RUBI-16: после перевода тригонометрии мнимого аргумента в гиперболическую (ActivateTrig) ответ
; может остаться с внешним множителем %i, который сокращается только после раскрытия по сумме:
; −i·(i·Chi·sinh + i·Shi·cosh) → Chi·sinh + Shi·cosh (sf-real/3b; Simplify системы источника).
; Раскрываем только ответ с %i и принимаем, если %i исчез; иначе — прежняя форма.
(define (rubi-expand-imag-cancel e)
  (if (contains-sym? e '%i)
      (let* ((x (try (expand e) (lambda (err) #f)))
             (y (and x (try (rubi-activate-trig x) (lambda (err) #f))))
             (v (and y (try (simplify y) (lambda (err) #f)))))
        (if (and v (not (contains-sym? v '%i))) v e))
      e))
(define (rubi-sqrt-atom-to-pow e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'sqrt) (equal? (length e) 2) (not (pair? (cadr e))))
         (list '^ (cadr e) 1/2))
        ((equal? (car e) 'quote) e)
        (else (cons (car e) (map rubi-sqrt-atom-to-pow (cdr e))))))
; RUBI.S16: E, появившееся при нормализации голов (exp u -> E^u, rubi-normalize-heads), возвращается к exp:
; int-check считает свободный символ E параметром (значение 1,7), и ответ ∫pi/sqrt(16 - exp(2)) = (* ... x) с E^2
; не проходил проверку против входа с (exp 2) - 2,6 с в проверке и отказ. Если E есть во входе (параметр) - не трогаем.
; RUBI.CH8: правые части пишут постоянную e как (exp 1) и при вычислении получают float 2.718281828459045 (8.1 #3:
; ∫erfi = x·erfi − e^(x²)/√π, ответ шёл с (^ 2.718... (^ x 2))) — float e тоже возвращается к exp.
(define rubi-float-e 2.718281828459045)
; RUBI.NF.2: Log[E] = 1 (автовычисление языка правил Rubi). В правых частях Rubi пишет Log[F] при F = E —
; без этой свёртки единая форма давала ответы Ei(x·log E), erfi(x·√log E): simplify log E не сворачивает.
; Сворачиваем в ГОТОВОМ ответе (а не при вычислении правой части): правка rubi-num-log меняла форму
; промежуточных подзадач и роняла e^(asinh x) в бюджет поиска.
; CONVEYOR.6.7.1: там же — Gamma[n, z] при целом n > 0 вычисляется автоматически: (n-1)! E^-z Sum_{k<n} z^k/k!
; (9.3 #51 для E^(n sinh(w))·sinh(2w) даёт Gamma[2, z], у Рича — элементарный ответ; int-check не знает (gamma a z)).
(define (rubi-gamma-int-expand n z)
  (let loop ((k 0) (fk 1) (terms '()))
    (if (>= k n)
        (list '* (let fact ((i 1) (f 1)) (if (> i (- n 1)) f (fact (+ i 1) (* f i))))
              (list '^ 'E (list '* -1 z))
              (cons '+ (reverse terms)))
        (loop (+ k 1) (* fk (+ k 1)) (cons (list '/ (list '^ z k) fk) terms)))))
(define (rubi-fold-log-e u)
  (cond ((not (pair? u)) u)
        ((and (equal? (car u) 'log) (= (length u) 2) (equal? (cadr u) 'E)) 1)
        ((and (equal? (car u) 'gamma) (= (length u) 3) (integer? (cadr u)) (> (cadr u) 0) (< (cadr u) 12))
         (rubi-gamma-int-expand (cadr u) (rubi-fold-log-e (caddr u))))
        (else (map rubi-fold-log-e u))))

(define (rubi-restore-e r)
  (cond ((equal? r 'E) '(exp 1))
        ((and (number? r) (not (integer? r)) (equal? r rubi-float-e)) '(exp 1))
        ((not (pair? r)) r)
        ; (sqrt pi) из правых частей (erf, Fresnel…) и (^ pi 1/2) из definite — разные записи, simplify их не сводит
        ((equal? r '(sqrt pi)) '(^ pi 1/2))
        ((and (equal? (car r) '^) (= (length r) 3) (or (equal? (cadr r) 'E) (equal? (cadr r) rubi-float-e)))
         (list 'exp (rubi-restore-e (caddr r))))
        (else (map rubi-restore-e r))))

; RUBI.S16: ВЕСЬ вызов (simplify входа, поиск, simplify и int-check ответа) укладывается в один бюджет;
; раньше simplify/int-check после поиска шли вне лимита (int-check ложного ответа - до секунд) и стенд убивал
; задачу на 5 с. Поиск получает бюджет минус запас на обработку ответа; не уложились - unknown.
(define rubi-post-reserve 0.4)
; INT.NAMES.EI: внутри движка символ E — постоянная e (единая форма: exp u -> E^u, правые части правил),
; I в rubi-normalize-heads — мнимая единица. Пользовательский параметр с таким именем — обычный символ:
; на входе он переименовывается в свежий (Ep, Ip), в ответе возвращается. Постоянные пользователя — (exp 1), %i.
(define (rubi-integrate e x)
  (let* ((hasE (contains-sym? e 'E))
         (hasI (contains-sym? e 'I))
         (pe (and hasE (rubi-fresh-sym e "Ep")))
         (pi2 (and hasI (rubi-fresh-sym e "Ip")))
         (fwd (append (if hasE (list (cons 'E pe)) '()) (if hasI (list (cons 'I pi2)) '())))
         (bwd (append (if hasE (list (cons pe 'E)) '()) (if hasI (list (cons pi2 'I)) '()))))
    (if (null? fwd)
        (rubi-integrate-1 e x)
        (let ((r (rubi-integrate-1 (rubi-rename e fwd) (rubi-rename x fwd))))
          (if (pair? r) (rubi-rename r bwd) r)))))
(define (rubi-integrate-1 e x)
  (let ((t0 (clock-us)))
    ; RUBI.SYM.3: форма выставляется до rubi-ensure — индекс правил строится уже в ней
    (rubi-form-sync)
    (rubi-ensure)
    (let ((loaded #t))
      (if (not loaded)
          (rubi-fail 'load)
          ; загрузка правил входит в бюджет вызова: стенд убивает процесс по общему времени задачи
          (let* ((budget (max 1.0 (- rubi-time-limit (/ (- (clock-us) t0) 1000000.0))))
                 (old-end *rubi-step-end*)
                 (old-hit *rubi-steps-hit*)
                 ; STEPS.LIMIT.1: вложенный вызов не продлевает внешний бюджет шагов (берётся меньший конец)
                 (my-end (and rubi-step-limit (+ (cdr (assoc 'total (step-count))) rubi-step-limit)))
                 (_s (begin (set! *rubi-steps-hit* #f)
                            (set! *rubi-step-end* (if (and old-end my-end) (min old-end my-end) (or my-end old-end)))))
                 (rr (unwind-protect
                      ; STEPS.LIMIT.2: бюджет шагов — и в F# (прерывает долгую операцию), не только проверкой при входе
                      ; в подзадачу; rubi-step-limit = #f — только часы, как call-with-time-limit
                      (call-with-limits
                       budget rubi-step-limit
                       (lambda () (rubi-integrate* e x (max (* 0.5 budget) (- budget rubi-post-reserve)))))
                      (set! *rubi-step-end* old-end)))
                 (hit *rubi-steps-hit*))
            (set! *rubi-steps-hit* old-hit)
            (set! match::ac-id-skip #f)
            (if (and (pair? rr) (equal? (car rr) 'ok) (not hit))
                (cadr rr)
                (begin
                  ; RUBI.FF.4: внешний таймаут (вся задача) — та же запись, что и у поиска
                  (if (and *rubi-trace* *rubi-trace-deep-rec*)
                      (rubi-trace-add (cons 'dead-nested (append *rubi-trace-deep-rec* (list 'budget)))))
                  (rubi-fail 'budget))))))))

; Запасная ступень integrate: rubi-integrate со своим бюджетом limit (с); прежний бюджет восстанавливается.
; Отказ — #f (не unknown): вызывающему достаточно проверки на ложь.
(define (rubi-integrate-within e x limit)
  (rubi-integrate-within-steps e x limit rubi-step-limit))     ; бюджет шагов — прежний (унаследованный)

; STEPS.LIMIT.2: то же с бюджетом шагов steps (число или #f); limit тогда — часы-потолок от зависаний. Прежние
; rubi-time-limit и rubi-step-limit восстанавливаются.
(define (rubi-integrate-within-steps e x limit steps)
  (let ((old rubi-time-limit)
        (old-steps rubi-step-limit))
    (unwind-protect
      (begin (set! rubi-time-limit limit)
             (set! rubi-step-limit steps)
             (let ((r (rubi-integrate e x)))
               (if (equal? r 'unknown) #f r)))
      (begin (set! rubi-time-limit old)
             (set! rubi-step-limit old-steps)))))

; RUBI.D5: решение с журналом одной строкой для JSON-хоста (пилот с журналом в qedra-bench, вход rubi_trace).
; input - строка входного языка, var - имя переменной (строка), limit - бюджет движка, с. Возвращает строку без
; id задачи: первая строка «T<TAB>verdict<TAB>мс<TAB>попыток<TAB>причина», далее «R<TAB>запись журнала» (~s) в
; хронологическом порядке - формат tools/rubi/diagnose-run.lisp без первой колонки id. Флаги и бюджет
; восстанавливаются, журнал очищается (воркер стенда долгоживущий).
(define (rubi-trace-run input var limit)
  (let ((e (try (math-read input) (lambda (err) #f)))
        (old-limit rubi-time-limit)
        (old-trace *rubi-trace*))
    (if (not e)
        "T\tparse-error\t0\t0\t-"
        (begin
          (set! rubi-time-limit limit)
          (set! *rubi-trace* #t)
          (let* ((t0 (clock-us))
                 (r (try (rubi-integrate e (string->symbol var)) (lambda (err) 'unknown)))
                 (ms (quotient (- (clock-us) t0) 1000))
                 (head (string-append "T\t" (if (equal? r 'unknown) "unknown" "ok") "\t" (to-string ms) "\t"
                                      (to-string *rubi-tries*) "\t" (to-string *rubi-last-reason*)))
                 (recs (map (lambda (rec) (string-append "R\t" (format "~s" rec))) (reverse *rubi-trace-log*))))
            (set! rubi-time-limit old-limit)
            (set! *rubi-trace* old-trace)
            (set! *rubi-trace-log* '())
            (string-join (cons head recs) (format "~%")))))))

; RUBI.CH-C0c: нормализация входа — DeactivateTrig = DeactivateTrigAux + FixInertTrigFunction + UnifyInertTrigFunction.
; Подробности — REPORT-RUBI-C0C.md; маскировка инертных голов удалена (RUBI.FLAGS.A).
; RUBI.FLAGS.DEF: условия формы C0c (несколько голов / не моном / отрицательная степень головы в сумме)
; сняты — в источнике DeactivateTrig применяет Fix и Unify безусловно (IUF.m:6194-6195). Предикаты
; rubi-inert-multi-heads?, rubi-inert-monomial? с помощниками и rubi-inert-neg-trig-power(-in-sum)?
; удалены вместе с условиями: правил они больше не отбирают.
(define (rubi-simplify-inert e x)
  (if *rubi-prof*
      (let ((t0 (clock-us)))
        (let ((r (rubi-simplify-inert-1 e x)))
          (set! *rubi-p-inert* (+ *rubi-p-inert* (- (clock-us) t0)))
          r))
      (rubi-simplify-inert-1 e x)))
(define (rubi-simplify-inert-1 e x)
  ; RUBI.NF: автовычисление языка правил Rubi не делает тригонометрических тождеств — ни общего simplify
  ; (tan → sin/cos), ни DeactivateTrig/Fix/Unify на входе. Мост к инертной форме остаётся хвостовым
  ; правилом 4.1.0.1 #1 (rubi-deactivate-trig), как в исходнике.
  (rubi-nf e))
; Роль DeactivateTrig (IUF.m:6194-6195) в порте: фаза аргумента (DeactivateTrigAux, 6198-6219), затем
; FixInertTrigFunction (6228-6484) и UnifyInertTrigFunction (6549-7362). Этой же функцией пользуется правило
; 4.1.0.1 #1 (utils.lisp: rubi-deactivate-trig), поэтому повторный вызов её не меняет — самовызова нет.
; RUBI.FLAGS.DEF: условия формы C0c сняты — в источнике DeactivateTrig применяет Fix и Unify безусловно
; (IUF.m:6194-6195: UnifyInertTrigFunction[FixInertTrigFunction[DeactivateTrigAux[u,x],x],x]).
; R175.LOSS: первая клауза DeactivateTrig (IUF.m:6189-6191) — (c+dx)^m (a+b trig[e+fx])^n — идёт ДО общего конвейера.
(define (rubi-inert-normalize-trig u x)
  (or (rubi-deactivate-trig-lin u x)
      (let ((v (rubi-inert-fold-num (rubi-deactivate-trig-aux u x))))
        (rubi-unify-inert-trig-function (rubi-fix-inert-trig-function v x) x))))


; RUBI.D2: нормализованный вход задачи (как его видит rubi-int) - для форм корпуса в диагностике
(define (rubi-norm-form e)
  (let ((e0 (rubi-simplify-inert e 'x)))
    (rubi-exp-pi-reduce (rubi-norm-input e0 'x))))

(define (rubi-integrate* e x budget)
  (let* ((xx 'x)
         ; RUBI.CH8: головы входа — как в образцах и ответах (LambertW → lambert_w …); и финальная приёмка сверяет
         ; ответ с этим же входом (иначе неизвестная голова LambertW делает приёмку невозможной)
         (e (rubi-rename-heads e *rubi-head-alias-in*))
         (e0 (rubi-simplify-inert e x))
         ; правила Rubi записаны для переменной x; чтобы переменная интегрирования не слилась
         ; с параметром x (∫x·y dy), параметр x получает свежий символ, которого нет в выражении
         (collide (and (not (equal? x xx)) (contains-sym? e0 xx)))
         (fresh (and collide (rubi-fresh-sym e0 "x")))
         (ee (cond ((equal? x xx) e0)
                   (collide (rubi-rename e0 (list (cons xx fresh) (cons x xx))))
                   (else (rubi-rename e0 (list (cons x xx))))))
         (back (cond ((equal? x xx) '())
                     (collide (list (cons fresh xx) (cons xx x)))
                     (else (list (cons xx x)))))
         (_skip (set! match::ac-id-skip #t))
         ; RUBI.NF: единая форма — ac-norm не переписывает csc/cot/sec в степени sin/tan/cos
         (_ (rubi-form-sync))
         ; RUBI-41: Simplify/Together с мемоизацией на вызов (utils.lisp, rubi-simplify-memo/rubi-together-memo)
         (saved-simp simplify)
         (saved-tog together)
         (_ (set! simplify rubi::rubi-simplify-memo))
         (_ (set! together rubi::rubi-together-memo))
         (rr (unwind-protect
              (call-with-time-limit
               budget
               (lambda ()
                (set! *rubi-depth* 0)
                (set! *rubi-stack* '())
                (set! *rubi-stack-ids* (make-hash))
                (set! *rubi-failed* (make-hash))
                (set! *rubi-cands2* (make-hash))
                (set! *rubi-flat-forms* (make-hash))
                (set! rubi::*rubi-polyq-cache* (make-hash))
                (set! rubi::*rubi-polyq-full-cache* (make-hash))
                (set! rubi::*rubi-expand-cache* (make-hash))
                (set! rubi::*rubi-zero-cache* (make-hash))
                (set! rubi::*rubi-posq-cache* (make-hash))
                (set! rubi::*rubi-deact-cache* (make-hash))
                (set! rubi::*rubi-simplify-cache* (make-hash))
                (set! rubi::*rubi-together-cache* (make-hash))
                (set! *rubi-gw-seen* (make-hash))
                (set! *rubi-gw-inert* #f)
                (set! *rubi-memo* (make-hash))
                (set! *rubi-fail-reasons* '())
                (if *rubi-trace* (rubi-trace-reset))
                (set! rubi::*rubi-stub-calls* (make-hash))
                (set! *rubi-errors* (make-hash))
                ; счётчик попыток — на задачу, а не на процесс (воркер стенда долгоживущий)
                (set! *rubi-tries* 0)
                (rubi-bt-reset)
                (rubi-int ee ee xx)))
              (begin (set! simplify saved-simp) (set! together saved-tog)))))
    (set! match::ac-id-skip #f)
    (if (not (and (pair? rr) (equal? (car rr) 'ok)))
        (begin
          ; RUBI.FF.4: задача не уложилась в бюджет — записываем форму самой глубокой подзадачи прогона
          (if (and *rubi-trace* *rubi-trace-deep-rec*)
              (rubi-trace-add (cons 'dead-nested (append *rubi-trace-deep-rec* (list 'budget)))))
          (rubi-fail 'budget))
        (let ((r (cadr rr)))
          (cond ((equal? r 'unknown) 'unknown)
                ((rubi-tainted? r) (rubi-fail 'tainted))
                (else
                 ; RUBI.NF.2: под единой формой вход приходит как (^ E u), поэтому E в ответе разворачивается
                 ; всегда (иначе наружу уходили Ei(1+x)/E и т. п.); без флага — прежнее условие, иначе
                 ; ответы вида exp(asinh(x)) теряли форму и проверка упиралась в бюджет.
                 (let* ((raw (let ((r1 (rubi-fold-log-e (rubi-restore-e r))))
                               (if (rubi-has-ell? r1) (rubi-ell-convert r1) r1)))
                        ; RUBI.HYP: гиперболические входы Rubi сводит к тригонометрии мнимого аргумента
                        ; (IUF.m:6210-6218); обратно — как Simplify исходника Rubi на ответе.
                        ; RUBI.INERT.HEADS: ответ возвращается в активные головы (ActivateTrig, IUF.m:6180) —
                        ; инертных имён наружу быть не должно (проверка ответа и печать шагов — в активной записи).
                        (r2 (rubi-tidy-args (simplify (rubi-activate-trig (rubi-hyp-from-imag (rubi-sqrt-atom-to-pow (rubi-rename raw back))))))))
                   ; RUBI.SPEED: ответ уже проверен int-check в rubi-loop* — против того же ee = simplify(e)
                   ; (переменную не переименовывали), — и при восстановлении E/эллиптики и simplify не изменился.
                   ; Вторая проверка того же сравнения время только тратит (на ok-sample — целая проверка на задачу).
                   ; INT.NUMCHK: финальная приёмка — ещё и численная производная самого ответа (ветви √(u²) и
                   ; √(−a)√(−b) проходили формальную проверку); одна проверка на задачу, поиск не затронут.
                   ; RUBI.SYM.4: если ответ развёрнут из E в exp (условие выше), сверять его надо с входом в
                   ; ТОЙ ЖЕ записи — иначе (^ E (* 2 x)) не сходится с (* 1/2 (exp (* 2 x))): ∫E^x*E^x и
                   ; ∫exp(asinh x) отвергались как «другая форма», хотя ответ верный.
                   ; RUBI.SYM.4: под единой формой ответ разворачивается из E в exp (см. выше), поэтому и вход
                   ; для сверки берётся в той же записи: иначе (^ E (* 2 x)) не сходится с (* 1/2 (exp (* 2 x)))
                   ; и готовый ответ отвергался как «другая форма» (∫E^x cosh x, ∫exp(asinh x)).
                   (let* ((ec (rubi-restore-e e))
                          (fast (and (null? back) (equal? r2 r)))
                          (f1 (or fast (rubi-int-check-search r2 ec x)))
                          (f2 (and f1 (car (capture-conditions (lambda () (rubi-final-check-ok? r2 (simplify ec) x)))))))
                     (if (and f1 f2)
                       ; TIDY.4: √u·√v → √c при числовом u·v, только при 'ok численной проверки свёрнутого (api.lisp)
                       ; RUBI-16: форму с %i после ActivateTrig можно раскрыть и привести к вещественной
                       ; (sf-real/3b: −i·(i·Chi·sinh + i·Shi·cosh) → Chi·sinh + Shi·cosh); принимаем её,
                       ; только если она проходит те же две проверки, иначе оставляем r2.
                       (let* ((rc (rubi-expand-imag-cancel r2))
                              (okc (or (equal? rc r2)
                                       (and (rubi-int-check-search rc ec x)
                                            (car (capture-conditions
                                                  (lambda () (rubi-final-check-ok? rc (simplify ec) x))))))))
                         (integrate::int-fold-sqrts-checked (if okc rc r2) (simplify e) x))
                       ; RUBI.CH567.2: диагностика финальной приёмки — какой её шаг отверг ответ
                       ; (form: формальная проверка поиска, F: численная производная самого ответа).
                       (begin
                         (if *rubi-chk-trace*
                             (set! *rubi-chk-log*
                                   (cons (list 'final r2 (simplify e) (if f1 'F-final (quote formal)))
                                         *rubi-chk-log*)))
                         (rubi-fail 'check)))))))))))
