; match.lisp — AC-сопоставление с образцом (шаг AC.1).
;
; Отличие от builtin match/match-bindings (PatternMatching.fs, структурное, одно решение, горячий путь упрощателя):
; здесь + и * — ассоциативно-коммутативные n-арные операции. Аргументы + и * сопоставляются как МУЛЬТИМНОЖЕСТВО,
; решений может быть несколько, порядок слагаемых/множителей и длина не важны.
;
;   ?x       обычная (обязательная) переменная: ровно один аргумент (под + и *) или любое подвыражение (в других местах);
;            отсутствующую часть не заменяет. Исключение — Flat (MATCH.FLAT, образец с ?x. или ac-match-prepared): там
;            любая переменная и составной образец под + и * могут взять ГРУППУ из ≥ 2 аргументов, см. ac-try-group
;   ?x.      необязательная переменная (RUBI.MATCH, как Optional в исходнике Rubi): если части нет — значение по умолчанию
;            головы (0 в +, 1 в *, 1 в показателе степени). Связанное имя — без точки (?x), поэтому условия и правые
;            части правил пишут ?x. В образцах без точек (написаны вручную, шаг AC.2) поведение прежнее: при
;            :identities отсутствие части заменяет нейтральный элемент у любой переменной
;   ?r...    сегментная переменная: остаток аргументов + или * (>= 0 штук; не более одной на узел, только под + и *);
;            значение — (+ ...)/(* ...) из остатка, один аргумент — он сам, пустой остаток — 0 для + и 1 для *
;   прочее   операции кроме + и * (sin, ^, =, ...) — позиционно (голова и число аргументов совпадают), AC — внутри
;
; Образец и выражение НЕ упрощаются simplify (он свернул бы sin^2+cos^2 в 1 и собрал бы подобные члены, т. е. разрушил бы
; то, что ищут); только структурная нормализация: (- a b) и (/ a b) сводятся к +, *, ^, вложенные + и * разворачиваются.
; Выражение разумно подавать в канонической форме (результат simplify). Части образца без переменных упрощаются.
; Повторная переменная — согласованность по equal?. Лимит перебора — счётчик попыток; превышение — это не «нет
; совпадения», а «не знаю»: #f и условие (ac-match-limit лимит) в канал record-condition.
; Опции (шаг AC.2; ключевые слова :имя самовычисляются, квотированная запись ':имя тоже принимается):
;   :identities #t — обычная переменная без аргумента получает нейтральный элемент (под + это 0, под * это 1,
;                    в показателе (^ ?x ?n) против не-степени e это e^1), но только когда аргументов не осталось;
;   :one-identity #t — точная семантика OneIdentity для вырожденного + или * (узел из одного аргумента
;                    выражения): взять его может одна переменная, остальные должны быть необязательными (?x.);
;   :where условие — условие на привязки, проверяется на каждом кандидате; принимается только #t, unknown фиксируется;
;   :limit n или просто число — лимит перебора.
; Внутренний образец: ('K выражение) константа, ('V ?x опц?) переменная, ('N голова п...) позиционный узел,
; ('A оп фиксированные ?r...|#f) AC-узел; сопоставитель идёт в стиле продолжений: (k привязки) → #f = искать дальше.

(module match (export ac-match ac-match-all ac-subst ac-pattern-var? ac-opt-var? ac-segment-var?
                      ac-match-sub ac-replace-sub pattern-from-dag lean-heads
                      ac-build-prepared ac-match-prepared ac-norm ac-strip-units ac-group-used?
                      ac-trig-recip! ac-trig-recip))

(define ac-default-limit 10000)

; RUBI.NF: переписывать ли csc/cot/sec в степени sin/tan/cos при структурной нормализации.
; Под единой формой (rubi-nf, автовычисление языка правил Rubi) — НЕТ: tan/cot/sec/csc остаются
; своими головами и в образце, и в выражении. Движок выставляет флаг на входе (rubi-form-sync).
(define *ac-trig-recip* #t)

; установка флага снаружи модуля (движок Rubi и тесты): set! по квалифицированному имени
; для переменных модуля не работает, поэтому переключаем функцией
(define (ac-trig-recip! v) (set! *ac-trig-recip* v))
; чтение флага снаружи модуля (RUBI.SYM.4): по нему ключуются кэши производных от нормализации
; структур (rubi::*rubi-inert-prep*), иначе результат зависел от истории процесса.
(define (ac-trig-recip) *ac-trig-recip*)

; Профиль сопоставления (RUBI.11): сколько «тиков» перебора тратит попытка и как часто упирается в лимит.
(define ac-prof #f)
(define ac-p-attempts 0)
(define ac-p-ticks 0)
(define ac-p-limit 0)
(define ac-p-max 0)

(define (ac-prof-reset)
  (set! ac-p-attempts 0)
  (set! ac-p-ticks 0)
  (set! ac-p-limit 0)
  (set! ac-p-max 0))

(define (ac-prof-data)
  (list (cons 'attempts ac-p-attempts)
        (cons 'ticks ac-p-ticks)
        (cons 'max-ticks ac-p-max)
        (cons 'limit-hits ac-p-limit)))

(define (ac-prof-note ticks limited)
  (if ac-prof
      (begin
        (set! ac-p-attempts (+ ac-p-attempts 1))
        (set! ac-p-ticks (+ ac-p-ticks ticks))
        (if limited (set! ac-p-limit (+ ac-p-limit 1)))
        (if (> ticks ac-p-max) (set! ac-p-max ticks)))))
; --- Кэш скомпилированных образцов (шаг AC-CACHE) ---
; ac-run/ac-subst/ac-sub-setup на каждый вызов делали (ac-norm pat) + (ac-compile np) + (ac-vars …);
; образцы правил и таблиц постоянны — компиляция кэшируется по самому образцу (поиск через assoc/equal?,
; встроенного eq? и хэш-таблиц по значениям в языке нет: make-table — только имена-символы).
; Лимит 256 записей; при переполнении — сброс (не LRU: просто, без утечки памяти на потоке разных образцов).
; ВАЖНО: ac-compile для подобразцов без переменных зовёт simplify, чей результат зависит от текущих правил
; упрощения (defrule/remove-rule). Поэтому при каждой вставке сверяется снимок (rule-names) — набор имён всех
; правил: изменился (добавление/удаление) — кэш сбрасывается. Переопределение правила с тем же именем снимок
; не меняет — редкий случай, принят как риск (см. журнал замеров). Значение кэша — не #f (тройка/список).
(define ac-cache-limit 256)
(define ac-cache '())          ; ((ключ . значение) ...) — ключ: образец либо (образец partial)
(define ac-cache-rules '())    ; снимок (rule-names) на момент последней вставки

(define (ac-cache-flush) (set! ac-cache '()))

(define (ac-cache-check-rules)
  (let ((ns (rule-names)))
    (if (not (equal? ns ac-cache-rules))
        (begin (set! ac-cache-rules ns) (ac-cache-flush)))))

; ключ → значение либо #f (поиск по equal? — eq? в языке нет)
(define (ac-cache-get key)
  (let ((r (assoc key ac-cache)))
    (and r (cdr r))))

(define (ac-cache-put key val)
  (ac-cache-check-rules)
  (if (>= (length ac-cache) ac-cache-limit) (set! ac-cache '()))
  (set! ac-cache (cons (cons key val) ac-cache)))

; образец → (np ip vars) с кэшированием: нормализация, компиляция и переменные.
; Снимок правил сверяется на КАЖДОМ вызове: get тоже может попасть в устаревший кэш
; (defrule после кэширования меняет упрощение константных подобразцов — K-узлы).
; Цена (rule-names) — список имён (~десятки символов), замер при разработке
(define (ac-compiled pat)
  (ac-cache-check-rules)
  (or (ac-cache-get pat)
      (let* ((np (ac-norm pat))
             (v (list np (ac-compile np) (reverse (ac-vars np '())))))
        (ac-cache-put pat v)
        v)))

; --- Переменные образца ---
; ?x — символ с первым знаком «?» (как в PatternMatching.isPatternVar; проверяем через match-bindings), ?r... — с «...»
(define (ac-pattern-var? s) (and (symbol? s) (pair? (match-bindings s 0))))
(define (ac-segment-var? s) (and (ac-pattern-var? s) (string-contains? (to-string s) "...")))

; RUBI.MATCH: ?x. — необязательная переменная (в исходнике Rubi `x_.` — Optional с Default головы);
; сегментная ?r... тоже кончается точкой, поэтому исключается явно
(define (ac-opt-var? s)
  (and (ac-pattern-var? s)
       (not (ac-segment-var? s))
       (let* ((t (to-string s)) (n (string-length t)))
         (equal? (substring t (- n 1) n) "."))))

; имя привязки: у необязательной переменной точка снята (?a. связывается как ?a — так её пишут условия и правые части)
(define (ac-var-name s)
  (if (ac-opt-var? s)
      (let ((t (to-string s)))
        (string->symbol (substring t 0 (- (string-length t) 1))))
      s))

(define (ac-has-var? p)
  (cond ((symbol? p) (ac-pattern-var? p))
        ((pair? p) (any? ac-has-var? (cdr p)))
        (else #f)))

; переменные образца в порядке первого появления (в обратном порядке накопителя); ?a. даёт имя привязки ?a
(define (ac-vars p acc)
  (cond ((symbol? p) (if (ac-pattern-var? p)
                         (let ((n (ac-var-name p))) (if (member? n acc) acc (cons n acc)))
                         acc))
        ; голова-переменная (?F v) — тоже переменная образца (NV-узел связывает её, условия и правые части её читают)
        ((pair? p) (foldl (lambda (a x) (ac-vars x a)) (if (symbol? (car p)) (ac-vars (car p) acc) acc) (cdr p)))
        (else acc)))

; --- Структурная нормализация (без simplify) ---
(define (ac-negate x) (list '* -1 x))
(define (ac-flatten op args)
  (append-map (lambda (a) (if (and (pair? a) (equal? (car a) op)) (cdr a) (list a))) args))

; RUBI.CH4: головы csc/cot/sec (образцы Rubi, 905/528/400 вхождений) — это обратные sin/tan/cos у выражения:
; упрощатель порта переписывает Csc[x] -> 1/Sin[x], Cot[x] -> 1/Tan[x], Sec[x] -> 1/Cos[x]. Приводим обе
; стороны сопоставления к одной форме степенями (тождество точное, новых совпадений по смыслу не даёт).
; RUBI.INERT.HEADS: инертные головы (i-csc…i-sec) — отдельные символы порта; в старой форме они сводятся
; так же, к степеням i-sin/i-tan/i-cos (в источнике инертные csc/sec ведут себя как обычные).
(define (ac-trig-reciprocal-of h)
  (cond ((or (equal? h 'csc) (equal? h 'i-csc)) (if (equal? h 'i-csc) 'i-sin 'sin))
        ((or (equal? h 'cot) (equal? h 'i-cot)) (if (equal? h 'i-cot) 'i-tan 'tan))
        ((or (equal? h 'sec) (equal? h 'i-sec)) (if (equal? h 'i-sec) 'i-cos 'cos))
        (else #f)))
(define (ac-norm-collapse-pow e)
  ; (^ (^ x a) b) -> (^ x (* a b)) при числовых a и ЦЕЛОМ b (иначе — как есть): при дробном b свёртка неверна для x < 0
  ; ((u²)^(1/2) = |u|, а не u; (1/s)^(1/2) ≠ s^(−1/2)) — пилот c1b8d62: ∫√((5x+3)²) давал (5x+3)²/10 через правило 1.1.1.1 #4
  (if (and (equal? (car e) '^) (= (length e) 3) (pair? (cadr e)) (equal? (car (cadr e)) '^)
           (= (length (cadr e)) 3) (number? (caddr (cadr e))) (integer? (caddr e)))
      (list '^ (cadr (cadr e)) (* (caddr (cadr e)) (caddr e)))
      e))

(define (ac-norm e)
  (if (not (pair? e))
      e
      (let ((h (car e)))
        (cond ((and (equal? h '-) (pair? (cdr e)))
               (if (null? (cddr e))
                   (ac-norm (ac-negate (cadr e)))
                   (ac-norm (cons '+ (cons (cadr e) (map ac-negate (cddr e)))))))
              ((and (equal? h '/) (pair? (cdr e)))
               (if (null? (cddr e))
                   (ac-norm (list '^ (cadr e) -1))
                   (ac-norm (cons '* (cons (cadr e) (map (lambda (x) (list '^ x -1)) (cddr e)))))))
              ; (csc v) -> (^ (sin v) -1) и т.п.; (^ (csc v) n) сворачивается через ac-norm-collapse-pow.
              ; Под единой формой RUBI.NF (*ac-trig-recip* = #f) — не переписываем: у исходника Rubi tan/cot/sec/csc
              ; остаются своими головами, и правило, записанное через Sec[v], не узнаёт cos^-1.
              ((and *ac-trig-recip* (symbol? h) (ac-trig-reciprocal-of h) (pair? (cdr e)) (null? (cddr e)))
               (ac-norm (list '^ (list (ac-trig-reciprocal-of h) (cadr e)) -1)))
              ((or (equal? h '+) (equal? h '*))
               (cons h (ac-flatten h (map ac-norm (cdr e)))))
              (else (ac-norm-collapse-pow (cons h (map ac-norm (cdr e)))))))))

; --- Компиляция образца ---
(define (ac-rank ip) (cond ((equal? (car ip) 'K) 0) ((equal? (car ip) 'V) 2) (else 1)))

(define (ac-compile p)
  (cond ((symbol? p)
         (cond ((ac-segment-var? p) (error "ac-match: сегментная переменная допустима только под + и *:" p))
               ((ac-pattern-var? p) (list 'V (ac-var-name p) (ac-opt-var? p)))
               (else (list 'K p))))
        ((not (pair? p)) (list 'K p))
        ((not (ac-has-var? p)) (list 'K (simplify p)))
        ((or (equal? (car p) '+) (equal? (car p) '*)) (ac-compile-node p))
        ((ac-has-var? (car p)) (list 'NV (ac-compile (car p)) (map ac-compile (cdr p))))
        (else (cons 'N (cons (car p) (map ac-compile (cdr p)))))))

; жёсткие аргументы (константы, затем составные) первыми — они находят пару среди аргументов выражения быстро;
; обычные переменные после; сегментная — последней (берёт остаток). Flat (MATCH.FLAT) — общий, флагов на узле нет:
; любой образец узла может взять группу аргументов (см. ac-try-group).
(define (ac-compile-node p)
  (let ((segs (filter ac-segment-var? (cdr p))))
    (if (> (length segs) 1) (error "ac-match: две сегментные переменные в одном узле:" p))
    (let* ((items (sort (map ac-compile (filter (lambda (a) (not (ac-segment-var? a))) (cdr p)))
                        (lambda (a b) (< (ac-rank a) (ac-rank b)))))
           (op (car p)))
      (list 'A op items (if (null? segs) #f (car segs))))))

; --- Сопоставление ---
; ctx — вектор #(счётчик лимит превышен?)
(define (ac-tick ctx)
  (vset! ctx 0 (+ (vref ctx 0) 1))
  (if (> (vref ctx 0) (vref ctx 1)) (vset! ctx 2 #t))
  (not (vref ctx 2)))

(define (ac-bind name v binds k)
  (let ((b (assoc name binds)))
    (if b
        (and (equal? (cadr b) v) (k binds))
        (k (cons (list name v) binds)))))

(define (ac-build op items)
  (cond ((null? items) (if (equal? op '+) 0 1))
        ((null? (cdr items)) (car items))
        (else (cons op items))))

; единицы (AC.2): (vref ctx 3) — флаг :identities; (vref ctx 4) — явная разметка необязательных (?a. в образце)
(define (ac-identities? ctx) (vref ctx 3))
(define (ac-explicit? ctx) (vref ctx 4))

; может ли узел остаться без аргумента. Строгая разметка (движок Rubi, таблицы инертных клауз, образцы с ?x.) —
; семантика источника (FLAT.COST, решение пользователя 2026-12-15): без аргумента остаётся только необязательная
; `a_.` (Optional: Default головы — 0 в Plus, 1 в Times и в показателе); обязательная `u_` (Blank) пустой не бывает
; ни под Plus/Times, ни в показателе. Прежнее отклонение RUBI.MATCH.3 («обязательный множитель вырождается к 1»)
; снято: с ним `b_.*u_` против одного множителя давало b = множитель, u = 1, и образцы вида (a+b u)^m (c+d u)^n
; перебирали тысячи ложных решений с u = 1 (1.1.1.2 #40, 1.1.1.3 #73: предел ac-match в blake/параметры).
; Без разметки (обычный ac-match, :identities) — прежнее правило AC.2: при :identities любая переменная.
(define (ac-skippable? ctx node op)
  (and (equal? (car node) 'V)
       (if (ac-explicit? ctx)
           (equal? (nth node 2) #t)
           (ac-identities? ctx))))

; MATCH.ONE: OneIdentity исходника Rubi для вырожденного узла + или * — узел из ОДНОГО аргумента выражения.
; В исходнике Rubi `MatchQ[Cos[x], f_.*Cos[x]]` истинно (f = 1), но `MatchQ[Cos[x], a_*u_]` — ложно: один
; аргумент может взять только одна переменная образца, остальные обязаны быть необязательными (?x.).
; Режим включается шестым полем ctx (по умолчанию #f); его использует таблица инертных клауз (lib/rubi/inert.lisp):
; иначе клауза (* ?a ?u) (IUF.m:6228) совпадала с голым cos[x]. С FLAT.COST та же семантика у всех образцов с
; явной разметкой (ac-skippable?: обязательная пустой не бывает), так что режим лишь подтверждает её.
(define (ac-one-identity? ctx) (vref ctx 5))
(define (ac-node-optional? f) (and (equal? (car f) 'V) (equal? (nth f 2) #t)))
; годится ли узел +/* для вырожденного (одноэлементного) вхождения выражения
(define (ac-one-ok? op fixed e)
  (or (and (pair? e) (equal? (car e) op))
      (<= (length fixed) 1)
      (>= (length (filter ac-node-optional? fixed)) (- (length fixed) 1))))
(define (ac-mt ip e binds ctx k)
  (if (not (ac-tick ctx))
      #f
      (let ((tag (car ip)))
        (cond ((equal? tag 'K) (and (equal? (cadr ip) e) (k binds)))
              ((equal? tag 'V) (ac-bind (cadr ip) e binds k))
              ((equal? tag 'N)
               (if (and (pair? e) (equal? (car e) (cadr ip)))
                   (or (and (= (length (cddr ip)) (length (cdr e)))
                            (ac-mt-seq (cddr ip) (cdr e) binds ctx k))
                       (and (not (vref ctx 2)) (ac-mt-recip-pow ip e binds ctx k))
                       ; Optional-показатель в источнике: (g_.+h_.*u_^n_)^p_. против степени B^n — кроме p = n, B
                       ; ещё и p = 1 с основанием B^n целиком (IUF.m правила 1.4.3: (g+h*(d+e*x+f*Sqrt[v])^n)^p. при p = 1)
                       (and (ac-identities? ctx) (equal? (cadr ip) '^) (= (length (cddr ip)) 2)
                            (ac-skippable? ctx (nth (cddr ip) 1) '^)
                            (pair? (nth (cddr ip) 0)) (equal? (car (nth (cddr ip) 0)) 'A)
                            (equal? (cadr (nth (cddr ip) 0)) '+)
                            (ac-mt-seq (cddr ip) (list e 1) binds ctx k)))
                   ; единица степени: (^ P ?n.) при ?n = 1 — это P^1, а P^1 в языке правил сворачивается в P,
                   ; поэтому P сравнивается с e целиком. Для e-степени путь нужен, когда P сам степень:
                   ; образец (F^(g(e+fx)))^n. правил 2.2/3.5 (и 2.1/8.8) против формы F^(c+dx) — там n = 1 и
                   ; внутренняя степень F^(g(e+fx)) должна сравниться с e (RUBI.FF.6: без этого правила 2.2 не
                   ; подходили и подзадачи x·F^(c+dx)/(a+b·F^(c+dx)) упирались в «нет правила»).
                   (and (ac-identities? ctx) (equal? (cadr ip) '^) (= (length (cddr ip)) 2)
                        (ac-skippable? ctx (nth (cddr ip) 1) '^)
                        (or (not (and (pair? e) (equal? (car e) '^)))
                            (and (pair? (nth (cddr ip) 0)) (equal? (car (nth (cddr ip) 0)) '^)))
                        (ac-mt-seq (cddr ip) (list e 1) binds ctx k))))
              ((equal? tag 'NV)
               ; голова-переменная: F_[...] — голова выражения связывается с ?F
               (and (pair? e)
                    (ac-mt (cadr ip) (car e) binds ctx
                           (lambda (b) (and (= (length (caddr ip)) (length (cdr e)))
                                            (ac-mt-seq (caddr ip) (cdr e) b ctx k))))))
              (else (ac-mt-ac ip e binds ctx k))))))

; RUBI.TRIG.4: образец (^ (^ B -1) E) и (^ (* ?d. (^ B -1)) E) — запись `Csc[u]^n_` в форме ядра (csc u = sin(u)^-1) —
; сопоставляется со степенью (^ T m): B с T, E с -m (?d. — с 1). Запасной путь после обычного разбора
; (то же в F#: AcMatchBuiltins.fs mtRecipPow).
(define (ac-recip-m1? ip) (and (equal? (car ip) 'K) (equal? (cadr ip) -1)))
(define (ac-recip-pow-ip? ip)
  (and (equal? (car ip) 'N) (equal? (cadr ip) '^) (= (length (cddr ip)) 2) (ac-recip-m1? (nth (cddr ip) 1))))
; -> (список-ip-основания имя-d или #f) либо #f
(define (ac-recip-base ip)
  (cond ((ac-recip-pow-ip? ip) (list (nth (cddr ip) 0) #f))
        ((and (equal? (car ip) 'A) (equal? (cadr ip) '*) (= (length (caddr ip)) 2) (not (nth ip 3)))
         (let ((x (car (caddr ip))) (y (cadr (caddr ip))))
           (cond ((and (ac-node-optional? x) (ac-recip-pow-ip? y)) (list (nth (cddr y) 0) (cadr x)))
                 ((and (ac-node-optional? y) (ac-recip-pow-ip? x)) (list (nth (cddr x) 0) (cadr y)))
                 (else #f))))
        (else #f)))
(define (ac-mt-recip-pow ip e binds ctx k)
  (and (equal? (cadr ip) '^) (= (length (cddr ip)) 2) (= (length e) 3) (equal? (car e) '^)
       (let ((rb (ac-recip-base (nth (cddr ip) 0))))
         (and rb
              (let* ((m (caddr e))
                     (neg (cond ((number? m) (- 0 m))
                                ((and (pair? m) (equal? (car m) '*) (= (length m) 3) (equal? (cadr m) -1)) (caddr m))
                                (else (list '* -1 m)))))
                (ac-mt (car rb) (cadr e) binds ctx
                       (lambda (b)
                         (let ((kk (lambda (b2) (ac-mt (nth (cddr ip) 1) neg b2 ctx k))))
                           (if (cadr rb) (ac-bind (cadr rb) 1 b kk) (kk b))))))))))

(define (ac-mt-seq ips es binds ctx k)
  (if (null? ips)
      (k binds)
      (ac-mt (car ips) (car es) binds ctx (lambda (b) (ac-mt-seq (cdr ips) (cdr es) b ctx k)))))

; AC-узел: выражение, не являющееся узлом той же операции, — мультимножество из одного аргумента (тогда сегментная
; переменная пуста, а при ровно одном фиксированном аргументе узел вырожден)
(define (ac-mt-ac ip e binds ctx k)
  (let ((op (cadr ip)) (fixed (caddr ip)) (seg (nth ip 3)))
    (let ((items (if (and (pair? e) (equal? (car e) op)) (cdr e) (list e))))
      (if (if (and (vref ctx 5) (not (ac-one-ok? op fixed e)))
              #t
              (if (ac-identities? ctx)
                  ; с единицами необязательные переменные могут остаться без аргумента: хватает аргументов для обязательных
                  (or (< (length items) (length (filter (lambda (f) (not (ac-skippable? ctx f op))) fixed)))
                      ; MATCH.FLAT: лишние аргументы без сегментной переменной берёт группа (Plus/Times — Flat); нет образца,
                      ; способного взять группу, — совпадения нет
                      (and (not seg) (> (length items) (length fixed))
                           (not (any? (lambda (f) (ac-flat-can? f ctx)) fixed))))
                  (if seg (< (length items) (length fixed)) (not (= (length items) (length fixed))))))
          #f
          (ac-fixed op fixed items seg binds ctx k)))))

; единицы: аргументов не осталось — оставшиеся необязательные переменные получают нейтральный элемент (0 для +, 1 для *);
; обязательная переменная без аргумента — неудача
(define (ac-bind-identities op fixed seg binds ctx k)
  (if (null? fixed)
      (if seg (ac-bind seg (ac-build op '()) binds k) (k binds))
      (and (ac-skippable? ctx (car fixed) op)
           (ac-bind (cadr (car fixed)) (ac-build op '()) binds
                    (lambda (b) (ac-bind-identities op (cdr fixed) seg b ctx k))))))

(define (ac-fixed op fixed items seg binds ctx k)
  (cond ((null? fixed)
         (cond (seg (ac-bind seg (ac-build op items) binds k))
               ((null? items) (k binds))
               (else #f)))
        ((and (null? items) (ac-identities? ctx))
         (and (every? (lambda (f) (ac-skippable? ctx f op)) fixed)
              (ac-bind-identities op fixed seg binds ctx k)))
        ((and (not (ac-identities? ctx)) (< (length items) (length fixed))) #f)
        ; TIME.AC: без сегментной и без образца, способного взять группу, каждый образец берёт ≤ 1 аргумента — лишние
        ; аргументы не разобрать, ветвь пуста (то же в F#: fixedF)
        ((and (not seg) (ac-explicit? ctx) (> (length items) (length fixed))
              (not (any? (lambda (f) (ac-group-can? op f ctx)) fixed)))
         #f)
        (else (let ((fx (ac-bound-first op fixed binds ctx)))
                (ac-try op (car fx) (cdr fx) '() items items seg binds ctx k)))))

; FLAT.COST: уже связанная переменная узла сравнивается первой (как константа). Иначе при общем Flat каждый образец
; узла перед ней перебирал одиночные аргументы и группы, а связанная отвергала почти всё в конце (образец 1.1.1.2 #40
; (a+b u)^m (c+d u)^n: второй множитель после выбора u — ~110 тиков на кандидата, 17 тыс. на задачу, предел 10 тыс.).
; Множество решений и их порядок прежние: значение связанной задано, остальные образцы получают те же остатки.
; Условия переноса: связанная не с единицей операции (0 в +, 1 в *: та совпадает вырождением в хвосте); переменные,
; через которые она переносится, не могут выродиться — либо режим движка (ac-id-skip без :one-identity: там вырождение
; возможно в любом месте, ac-try-skip). Иначе вырождение только в хвосте, и перенос дал бы новое решение (rubi/S7).
; То же в F#: AcMatchBuiltins.fs boundFirst.
(define (ac-bound-var? op f binds)
  (and (equal? (car f) 'V)
       (let ((b (assoc (cadr f) binds)))
         (and b (not (equal? (cadr b) (ac-build op '())))))))
(define (ac-bound-first op fixed binds ctx)
  (if (or (null? (cdr fixed)) (ac-bound-var? op (car fixed) binds))
      fixed
      (let ((anywhere (or (ac-explicit? ctx) (and ac-id-skip (not (vref ctx 5))))))
        (let loop ((before (list (car fixed))) (after (cdr fixed)))
          (cond ((null? after) fixed)
                ((and (not anywhere) (ac-skippable? ctx (car before) op)) fixed)
                ((ac-bound-var? op (car after) binds) (cons (car after) (append (reverse before) (cdr after))))
                (else (loop (cons (car after) before) (cdr after))))))))

; before — уже перебранные аргументы выражения (в обратном порядке), after — ещё не перебранные;
; равный уже пробованному аргумент пропускается (нет дублей решений)
; RUBI.S7: при :identities необязательная переменная может остаться без аргумента не только в хвосте: (* ?a. ?v.) против
; одного множителя даёт и (?a=u, ?v=1), и (?a=1, ?v=u). Второй вариант включается флагом ac-id-skip (по умолчанию #f —
; результаты ac-match для прочих пользователей не меняются) и пробуется после перебора всех аргументов.
(define ac-id-skip #f)
; MATCH.FLAT: в исходнике Rubi `Plus` и `Times` — Flat и Orderless, поэтому любой образец узла может взять не один
; аргумент, а ГРУППУ из ≥ 2 аргументов (значение — (+ …)/(* …)): `Px_*(a_+b_.*x_^2)^p_` связывает Px с произведением,
; `a_ + b_.*v_` берёт на v_ сумму нескольких слагаемых, `(f_.*P^p_.)^r_.` при r = 1 — несколько множителей. Одна
; семантика для всех узлов (списка частных случаев нет): после перебора одиночных аргументов образец пробует группы —
; по размеру 2, 3, …, затем по порядку аргументов; остальные образцы узла получают остаток (каждому, кроме ?x., нужен свой
; аргумент). Группы действуют в режиме явной разметки Optional (образец с ?x. и ac-match-prepared — язык правил Rubi), как
; и сами необязательные переменные; обычный ac-match (в том числе :identities) считает аргументы строго по числу.
; Лимит перебора (счётчик попыток) прежний.
; RUBI.C11.2: признак «решение получено групповой привязкой» (ac-try-group). Движок Rubi по нему НЕ применяет
; «первое правило окончательно»: правило, совпавшее только группировкой (u_. в Times = произведение множителей),
; может увести в тупик, а следующее правило файла — дать ответ (4.1.7 #8 vs #30: задачи 4.1.7/454, 4.1.7/466,
; 1.2.1.6/52 из loss-c11; замер — REPORT-C11-2.md). Флаг ставится, только если решение принято (продолжение
; вернуло истину), и сбрасывается в начале каждого ac-search.
(define ac-group-used #f)
(define (ac-group-used?) ac-group-used)

; может ли образец p взять значение-группу (op …): переменная; AC-узел (его аргументы разберутся внутри группы);
; степень с необязательным показателем ((^ P ?r.) при r = 1 — P^1, то есть P целиком)
(define (ac-flat-can? p ctx)
  (and (ac-explicit? ctx)
       (let ((tag (car p)))
         (cond ((equal? tag 'V) #t)
               ((equal? tag 'A) #t)
               ((equal? tag 'N) (and (equal? (cadr p) '^) (= (length (cddr p)) 2)
                                     (ac-skippable? ctx (nth (cddr p) 1) '^)))
               (else #f)))))

; TIME.AC: может ли образец p (аргумент узла op) совпасть со значением-группой (op g1 … gm), m ≥ 2, — надмножество по
; форме (#t при сомнении): отсекаются только заведомо пустые ветви, решения и их порядок прежние. Переменная — да; AC-узел
; той же операции — да; AC-узел другой операции видит группу одним аргументом: его берёт один образец (способный взять
; (op …)), остальные — необязательные, либо сегментная; степень (^ B ?r.) — через B; константа — если сама (op …);
; голова-переменная — да; прочие узлы — нет. То же в F#: AcMatchBuiltins.fs valCan/groupCan.
(define (ac-val-can? op p)
  (let ((tag (car p)))
    (cond ((equal? tag 'V) #t)
          ((equal? tag 'K) (let ((x (cadr p))) (and (pair? x) (equal? (car x) op))))
          ((equal? tag 'N) (and (equal? (cadr p) '^) (= (length (cddr p)) 2)
                                (ac-node-optional? (nth (cddr p) 1))
                                (ac-val-can? op (nth (cddr p) 0))))
          ((equal? tag 'A)
           (let ((fixed (caddr p)))
             (or (equal? (cadr p) op)
                 (if (nth p 3)
                     (every? ac-node-optional? fixed)
                     (let loop ((before '()) (after fixed))
                       (and (pair? after)
                            (or (and (ac-val-can? op (car after))
                                     (every? ac-node-optional? before)
                                     (every? ac-node-optional? (cdr after)))
                                (loop (cons (car after) before) (cdr after)))))))))
          (else #t))))
(define (ac-group-can? op p ctx)
  (and (ac-flat-can? p ctx)
       (or (not (ac-identities? ctx))
           (if (equal? (car p) 'N) (ac-val-can? op (nth (cddr p) 0)) (ac-val-can? op p)))))

; все выборки по k элементов из items (в порядке аргументов): (f выбранные остальные) → #f — искать дальше
(define (ac-each-choice items k chosen rest f ctx)
  (cond ((vref ctx 2) #f)
        ((= k 0) (f (reverse chosen) (append (reverse rest) items)))
        ((< (length items) k) #f)
        (else (or (ac-each-choice (cdr items) (- k 1) (cons (car items) chosen) rest f ctx)
                  (ac-each-choice (cdr items) k chosen (cons (car items) rest) f ctx)))))

; выборки из items, равные по порядку списку target (подпоследовательности), в порядке ac-each-choice:
; сначала «взять», затем «пропустить» (то же в F#: AcMatchBuiltins.fs eachChoiceEq)
(define (ac-each-choice-eq items target chosen rest f ctx)
  (cond ((vref ctx 2) #f)
        ((null? target) (f (reverse chosen) (append (reverse rest) items)))
        ((null? items) #f)
        (else (or (and (equal? (car items) (car target))
                       (ac-each-choice-eq (cdr items) (cdr target) (cons (car items) chosen) rest f ctx))
                  (and (not (vref ctx 2))
                       (ac-each-choice-eq (cdr items) target chosen (cons (car items) rest) f ctx))))))

; all — все оставшиеся аргументы узла (до выбора p); p берёт группу из k ≥ 2 из них, остальное — остаток для rest и seg
(define (ac-try-group op p rest all seg binds ctx k)
  ; TIME.AC: ac-group-can? вместо ac-flat-can? — образец, не совпадающий по форме ни с одной группой, перебор не начинает
  (and (ac-group-can? op p ctx) (pair? all) (pair? (cdr all)) (not (vref ctx 2))
       ; остаток группы: каждому образцу, кроме необязательной переменной (?x. — Default), нужен свой аргумент
       ; (в источнике a_ против пустой подпоследовательности не совпадает; вырожденные обязательные — путь одиночных)
       (let* ((need (length (filter (lambda (f) (not (ac-node-optional? f))) rest)))
              (n (length all))
              ; без сегментной переменной и без образца остатка, способного взять группу, остаток берёт ≤ |rest|
              ; аргументов (TIME.AC): группы меньше n − |rest| не перебираются; при пустом rest группа берёт всё
              (kmin (if (and (not seg) (not (any? (lambda (f) (ac-group-can? op f ctx)) rest)))
                        (max 2 (- n (length rest)))
                        2))
              (kmax (- n need))
              ; FLAT.COST: связанная переменная совпадёт только с группой, равной её значению (op t1 … tm) —
              ; перебираются лишь выборки размера m, равные (t1 … tm) по порядку, в порядке ac-each-choice
              (bv (and (equal? (car p) 'V) (assoc (cadr p) binds)))
              (target (and bv (let ((v (cadr bv))) (if (and (pair? v) (equal? (car v) op)) (cdr v) '())))))
         (let loop ((m kmin))
           (and (<= m kmax) (not (vref ctx 2))
                (or ((lambda (f) (if bv
                                     (and (= (length target) m) (ac-each-choice-eq all target '() '() f ctx))
                                     (ac-each-choice all m '() '() f ctx)))
                      (lambda (grp left)
                        (ac-mt p (ac-build op grp) binds ctx
                               (lambda (b)
                                 (ac-fixed op rest left seg b ctx
                                           (lambda (b2) (let ((r (k b2))) (if r (set! ac-group-used #t)) r)))))))
                    (loop (+ m 1))))))))

(define (ac-try-skip op p rest before seg binds ctx k)
  ; в режиме точной семантики OneIdentity (:one-identity, таблицы инертных клауз) пропускается только необязательная
  ; переменная: обязательная получает ≥ 1 аргумента (иначе вместе с группой (* ?a ?u) совпадало бы как a = 1, u = все)
  ; FLAT.COST: при явной разметке пропуск необязательной — всегда, не только с ac-id-skip: у источника Default
  ; Optional берётся в любом месте образца (u_.*csc[v]^n_.*w_ против csc^n·w: u = 1), а не только в хвосте
  (and (or ac-id-skip (ac-explicit? ctx)) (equal? (car p) (quote V)) (not (vref ctx 2))
       (if (vref ctx 5) (ac-node-optional? p) (ac-skippable? ctx p op))
       (ac-bind (cadr p) (ac-build op (quote ())) binds
                (lambda (b) (ac-fixed op rest (reverse before) seg b ctx k)))))

; before — уже перебранные аргументы выражения (в обратном порядке), after — ещё не перебранные, all — все аргументы;
; равный уже пробованному аргумент пропускается (нет дублей решений)
; RUBI.S7: при :identities необязательная переменная может остаться без аргумента не только в хвосте: (* ?a. ?v.) против
; одного множителя даёт и (?a=u, ?v=1), и (?a=1, ?v=u). Второй вариант включается флагом ac-id-skip (по умолчанию #f —
; результаты ac-match для прочих пользователей не меняются) и пробуется после перебора всех аргументов.
(define (ac-try op p rest before after all seg binds ctx k)
  (cond ((null? after)
         (or (ac-try-skip op p rest before seg binds ctx k)
             (ac-try-group op p rest all seg binds ctx k)))
        ((member? (car after) before) (ac-try op p rest before (cdr after) all seg binds ctx k))
        (else
         (or (ac-mt p (car after) binds ctx
                    (lambda (b) (ac-fixed op rest (append (reverse before) (cdr after)) seg b ctx k)))
             (and (not (vref ctx 2))
                  (ac-try op p rest (cons (car after) before) (cdr after) all seg binds ctx k))))))

(define (ac-order vars binds) (map (lambda (v) (assoc v binds)) vars))

(define (ac-dedupe l acc)
  (cond ((null? l) (reverse acc))
        ((member? (car l) acc) (ac-dedupe (cdr l) acc))
        (else (ac-dedupe (cdr l) (cons (car l) acc)))))

; --- Условия (:where) ---
; выражение: ?x заменяются на (quote значение), результат eval; (lambda (привязки) ...) или функция — вызывается от привязок
(define (ac-where-sub w binds)
  (cond ((symbol? w) (let ((b (assoc w binds))) (if b (list 'quote (cadr b)) w)))
        ((pair? w) (if (equal? (car w) 'quote) w (cons (car w) (map (lambda (x) (ac-where-sub x binds)) (cdr w)))))
        (else w)))

; → значение условия (#t, #f или unknown) и, для unknown, условие для записи
(define (ac-where-value w binds)
  (cond ((equal? w #t) #t)
        ((and (pair? w) (equal? (car w) 'lambda)) ((eval w) binds))
        ((or (pair? w) (symbol? w)) (eval (ac-where-sub w binds)))
        (else (w binds))))

(define (ac-where-ok? w binds)
  (if (not w)
      #t
      (let ((r (ac-where-value w binds)))
        (cond ((equal? r #t) #t)
              ((equal? r 'unknown)
               (record-condition (list 'ac-where-unknown (if (or (pair? w) (symbol? w)) (ac-where-sub-plain w binds) binds))
                                 "ac-match: условие :where не определено (unknown), решение отброшено")
               #f)
              (else #f)))))

; условие с подставленными значениями без quote — читаемая запись для conditions: (positive? (+ x 1))
(define (ac-where-sub-plain w binds)
  (cond ((symbol? w) (let ((b (assoc w binds))) (if b (cadr b) w)))
        ((pair? w) (cons (car w) (map (lambda (x) (ac-where-sub-plain x binds)) (cdr w))))
        (else w)))

; --- Опции: [лимит] [:limit n] [:identities флаг] [:where условие] ---
(define (ac-parse-opts opts limit ident where)
  (cond ((null? opts) (list limit ident where))
        ((number? (car opts)) (ac-parse-opts (cdr opts) (car opts) ident where))
        ((not (and (pair? (cdr opts)) (member? (car opts) '(:limit :identities :where))))
         (error "ac-match: ожидалось [лимит] [:limit n] [:identities флаг] [:where условие], получено:" (car opts)))
        ((equal? (car opts) ':limit) (ac-parse-opts (cddr opts) (cadr opts) ident where))
        ((equal? (car opts) ':identities) (ac-parse-opts (cddr opts) limit (cadr opts) where))
        (else (ac-parse-opts (cddr opts) limit ident (cadr opts)))))

; MATCH.FS: ядро перебора (ac-mt … ac-try) на F# (AcMatchBuiltins.fs); #f — старый Lisp-путь (эталон для сравнения).
; Образец с головой-переменной (NV) F#-ядро не берёт — идёт Lisp-путь
(define *ac-native* #t)

(define (ac-mt-run ip ne ctx k)
  (if (and *ac-native* (ac-native-ok? ip))
      (let ((r (ac-search-native ip ne ctx k ac-id-skip)))
        (set! ac-group-used (ac-native-group-used))
        r)
      (ac-mt ip ne '() ctx k)))

; сопоставление уже подготовленного образца (ip, vars) с нормализованным выражением ne в контексте ctx
(define (ac-search ip vars where ne ctx all?)
  (set! ac-group-used #f)
  (let* ((found '())
         (r (ac-mt-run ip ne ctx
                   (lambda (b)
                     (let ((ob (ac-order vars b)))
                       (cond ((not (ac-where-ok? where ob)) #f)
                             (all? (set! found (cons ob found)) #f)
                             (else ob)))))))
    (if all? (ac-dedupe (reverse found) '()) r)))

(define (ac-limit-condition limit)
  (record-condition (list 'ac-match-limit limit) "ac-match: превышен предел перебора, совпадение не установлено"))

(define (ac-has-optional? p)
  (cond ((symbol? p) (ac-opt-var? p))
        ((pair? p) (any? ac-has-optional? (cdr p)))
        (else #f)))

(define (ac-run pat e opts all?)
  (let* ((one (ac-opt-get opts :one-identity #f))
         (o (ac-parse-opts (ac-opt-drop opts '(:one-identity)) ac-default-limit #f #f))
         (limit (car o))
         (ident (cadr o))
         (where (caddr o))
         (cc (ac-compiled pat))                     ; AC-CACHE: np/ip/vars по кэшу
         (np (car cc))
         (ip (cadr cc))
         (vars (caddr cc))
         ; RUBI.CASE.2.3: ?x. — Optional независимо от :identities. В исходнике Rubi Default головы
         ; (0 для Plus, 1 для Times/показателя) действует и в обычном ac-match; явный режим
         ; разрешает вырождение в Flat-голове, как в ac-match-prepared.
         (explicit (ac-has-optional? np))
         (ident (if explicit #t ident))
         (ctx (vector 0 limit #f (if ident #t #f) explicit one))
         (r (ac-search ip vars where (ac-norm e) ctx all?)))
    (ac-prof-note (vref ctx 0) (vref ctx 2))
    (cond ((vref ctx 2) (ac-limit-condition limit) #f)
          (else r))))

; (ac-prepared образец) → (np ip vars) без кэша; для правил Rubi компиляция при загрузке.
; Единицы 1 в произведении и 0 в сумме убираются: ac-norm превращает (/ 1 X) в (* 1 (^ X -1)),
; а выражение после simplify такой единицы уже не содержит.
(define (ac-strip-units e)
  (if (not (pair? e))
      e
      (let ((op (car e)) (args (map ac-strip-units (cdr e))))
        (cond ((equal? op '*)
               (let ((a (filter (lambda (x) (not (equal? x 1))) args)))
                 (cond ((null? a) 1) ((null? (cdr a)) (car a)) (else (cons '* a)))))
              ((equal? op '+)
               (let ((a (filter (lambda (x) (not (equal? x 0))) args)))
                 (cond ((null? a) 0) ((null? (cdr a)) (car a)) (else (cons '+ a)))))
              (else (cons op args))))))

(define (ac-build-prepared pat)
  (let ((np (ac-strip-units (ac-norm pat))))
    (list np (ac-compile np) (reverse (ac-vars np '())))))

; (ac-match-prepared prepared выражение where) — выражение уже нормализовано (ac-norm) вызывающим.
; Необязательность берётся из разметки образца (?a.), поэтому здесь явный режим: обязательная ?a отсутствующую
; часть не заменяет (в исходнике Rubi: x_ против отсутствующего слагаемого — неудача, x_. — значение по умолчанию).
(define (ac-match-prepared prepared ne where &rest opt)
  (let* ((one (and (pair? opt) (car opt)))
         (all? (and (pair? opt) (pair? (cdr opt)) (cadr opt)))
         (ctx (vector 0 ac-default-limit #f #t #t one))
         (r (ac-search (cadr prepared) (caddr prepared) where ne ctx all?)))
    (ac-prof-note (vref ctx 0) (vref ctx 2))
    (cond ((vref ctx 2) (ac-limit-condition ac-default-limit) #f)
          (else r))))

; (ac-match образец выражение [лимит]) → привязки ((?x значение) ...) в порядке появления переменных в образце,
; () — совпало без переменных, #f — не совпало (или превышен лимит: тогда ещё и условие ac-match-limit)
(define (ac-match pat e &rest opts)
  (ac-run pat e opts #f))

; (ac-match-all образец выражение [лимит]) → список всех решений без дублей (порядок фиксирован), () — решений нет,
; #f — превышен лимит (список не отдаётся: он был бы неполным)
(define (ac-match-all pat e &rest opts)
  (ac-run pat e opts #t))

; --- Подстановка ---
(define (ac-splice op v)
  (cond ((and (pair? v) (equal? (car v) op)) (cdr v))
        ((equal? v (if (equal? op '+) 0 1)) '())
        (else (list v))))

(define (ac-sub p binds)
  ; ?a. ищется по имени привязки ?a (RUBI.MATCH)
  (cond ((symbol? p) (let ((b (assoc (ac-var-name p) binds))) (if b (cadr b) p)))
        ((pair? p) (cons (car p) (ac-sub-args (car p) (cdr p) binds)))
        (else p)))

; сегментная переменная под + и * разворачивается в аргументы узла
(define (ac-sub-args op args binds)
  (append-map (lambda (a)
                (if (and (ac-segment-var? a) (assoc a binds) (or (equal? op '+) (equal? op '*)))
                    (ac-splice op (cadr (assoc a binds)))
                    (list (ac-sub a binds))))
              args))

; (ac-subst образец привязки) → образец с подставленными значениями, упрощённый simplify;
; непривязанные переменные остаются как есть. AC-CACHE: нормализация образца — по кэшу (ac-compiled)
(define (ac-subst pat binds)
  (simplify (ac-sub (car (ac-compiled pat)) binds)))

; --- Поиск образца в подвыражениях (шаг AC.5) ---
; (ac-match-sub образец выражение [опции]) → ((путь привязки) ...) — по одному (первому) решению на каждый узел, где образец
; подошёл; обход в глубину сверху вниз, слева направо (узел раньше своих аргументов), вложенные вхождения тоже входят.
; Путь — список индексов аргументов от корня, с нуля: () — само выражение, (1 0) — первый аргумент второго аргумента.
; Голова узла в путь не входит (аргумент i — (nth узел (+ i 1))). Пути относятся к выражению «как есть» (до ac-norm).
; Опции — как у ac-match плюс :partial (по умолчанию #t) и, для ac-replace-sub, :all.
;
; Под-сумма и под-произведение. Если образец — + или * (после нормализации), он может занимать лишь часть узла той же
; операции: к образцу автоматически добавляется сегментная ?ac-rest... (остаток), так что (+ ?a ?b) находится в (+ x y z)
; с остатком z. Узел другой головы (в том числе одиночный аргумент) такой образец не принимает — иначе ac-match
; «видел» бы в любом выражении сумму из одного слагаемого и (+ ?a ?r...) совпадал бы с каждой вершиной. По умолчанию это
; включено (поиск в подвыражениях ради этого и нужен), :partial #f — образец точно по ac-match: целиком узел, на каждом
; узле, включая одиночные. Своя сегментная переменная на верхнем узле образца отключает автоматическую (остаток —
; она), но ограничение «узел той же операции» остаётся. Остаток из привязок результата убран, замена его хранит.
(define ac-rest-var '?ac-rest...)
(define ac-opt-keys '(:limit :identities :where :partial :all :one-identity))

(define (ac-opt-get opts key default)
  (cond ((null? opts) default)
        ((and (equal? (car opts) key) (pair? (cdr opts))) (cadr opts))
        ((and (pair? (cdr opts)) (member? (car opts) ac-opt-keys)) (ac-opt-get (cddr opts) key default))
        (else (ac-opt-get (cdr opts) key default))))

(define (ac-opt-drop opts keys)
  (cond ((null? opts) '())
        ((and (pair? (cdr opts)) (member? (car opts) keys)) (ac-opt-drop (cddr opts) keys))
        ((and (pair? (cdr opts)) (member? (car opts) ac-opt-keys))
         (cons (car opts) (cons (cadr opts) (ac-opt-drop (cddr opts) keys))))
        (else (cons (car opts) (ac-opt-drop (cdr opts) keys)))))

; подготовка поиска: вектор #(образец vars where ctx операция-узла авто-остаток?)
; AC-CACHE: компиляция образца (с учётом auto-остатка) кэшируется по ключу (образец partial)
(define (ac-sub-setup pat opts)
  (let* ((partial (ac-opt-get opts :partial #t))
         (o (ac-parse-opts (ac-opt-drop opts '(:partial :all)) ac-default-limit #f #f))
         (cc (begin (ac-cache-check-rules) (ac-cache-get (list 'ac-sub pat partial))))
         (cc (or cc
                 (let* ((np0 (ac-norm pat))
                        (need (and partial (pair? np0) (or (equal? (car np0) '+) (equal? (car np0) '*)) (car np0)))
                        (auto (and need (not (any? ac-segment-var? (cdr np0)))))
                        (np (if auto (append np0 (list ac-rest-var)) np0))
                        (v (list need auto (ac-compile np) (reverse (ac-vars np '())))))
                   (ac-cache-put (list 'ac-sub pat partial) v)
                   v)))
         (need (car cc))
         (auto (cadr cc)))
    (vector (caddr cc) (nth cc 3) (caddr o)
            (vector 0 (car o) #f (if (cadr o) #t #f) #f #f) need auto)))

; узел → #f или (привязки остаток), остаток — значение ?ac-rest... или #f
(define (ac-sub-try s n)
  (let ((ctx (vref s 3)))
    (if (vref ctx 2)
        #f
        (let ((nn (ac-norm n)) (need (vref s 4)))
          (if (and need (not (and (pair? nn) (equal? (car nn) need))))
              #f
              (let ((ob (ac-search (vref s 0) (vref s 1) (vref s 2) nn ctx #f)))
                (and ob
                     (let ((r (assoc ac-rest-var ob)))
                       (list (filter (lambda (b) (not (equal? (car b) ac-rest-var))) ob)
                             (if r (cadr r) #f))))))))))

(define (ac-collect s e rpath acc)
  (let* ((m (ac-sub-try s e))
         (acc2 (if m (cons (list (reverse rpath) (car m)) acc) acc)))
    (if (pair? e) (ac-collect-args s (cdr e) 0 rpath acc2) acc2)))

(define (ac-collect-args s args i rpath acc)
  (if (null? args)
      acc
      (ac-collect-args s (cdr args) (+ i 1) rpath (ac-collect s (car args) (cons i rpath) acc))))

; общий лимит перебора на весь обход: превышен — #f и условие (ac-match-limit n), неполный список не отдаётся
(define (ac-match-sub pat e &rest opts)
  (let* ((s (ac-sub-setup pat opts))
         (r (reverse (ac-collect s e '() '()))))
    (if (vref (vref s 3) 2)
        (begin (ac-limit-condition (vref (vref s 3) 1)) #f)
        r)))

; замена вхождения: подстановка в замену и, для авто-остатка, пришивание остатка к замене в узле той же операции
(define (ac-apply-repl s repl m)
  (let ((r (ac-subst repl (car m))) (rest (cadr m)) (op (vref s 4)))
    (if rest
        (simplify (ac-build op (append (ac-splice op r) (ac-splice op rest))))
        r)))

; предки заменённого узла не пересчитываются simplify, только разворачиваются вложенные + и *
(define (ac-rebuild e new-args)
  (if (equal? new-args (cdr e))
      e
      (cons (car e) (if (or (equal? (car e) '+) (equal? (car e) '*)) (ac-flatten (car e) new-args) new-args))))

(define (ac-replace-walk s repl e all? st)
  (if (and (not all?) (> (vref st 0) 0))
      e
      (let ((m (ac-sub-try s e)))
        (cond (m (vset! st 0 (+ (vref st 0) 1)) (ac-apply-repl s repl m))
              ((pair? e) (ac-rebuild e (ac-replace-args s repl (cdr e) all? st '())))
              (else e)))))

(define (ac-replace-args s repl args all? st acc)
  (if (null? args)
      (reverse acc)
      (ac-replace-args s repl (cdr args) all? st (cons (ac-replace-walk s repl (car args) all? st) acc))))

; (ac-replace-sub образец замена выражение [опции]) → выражение с заменённым первым (или, с :all #t, каждым из
; непересекающихся, сверху вниз) вхождением. Замена — ac-subst (simplify только заменённого узла); остаток под-суммы
; сохраняется: (+ новое остаток). Нет вхождений — выражение без изменений. Лимит — общий; превышен — #f и условие.
(define (ac-replace-sub pat repl e &rest opts)
  (let* ((s (ac-sub-setup pat opts))
         (st (vector 0))
         (r (ac-replace-walk s repl e (ac-opt-get opts :all #f) st)))
    (if (vref (vref s 3) 2)
        (begin (ac-limit-condition (vref (vref s 3) 1)) #f)
        r)))

; --- Образец теоремы из DAG фактов mathlib (задел для шага M) ---
; Таблица голов Lean → наши операции (ассоциативный список «голова строкой» → символ). Неизвестная голова остаётся символом
; с тем же именем. Числовые литералы — головы-числа (Datalog-движок типизирует ячейку 2 как число); OfNat не разворачивается.
(define lean-heads
  '(("Eq" =) ("Ne" !=) ("LT.lt" <) ("LE.le" <=) ("GT.gt" >) ("GE.ge" >=)
    ("HAdd.hAdd" +) ("HSub.hSub" -) ("HMul.hMul" *) ("HDiv.hDiv" /) ("HPow.hPow" ^) ("Neg.neg" -)
    ("Real.sqrt" sqrt) ("Real.exp" exp) ("Real.log" log) ("Real.sin" sin) ("Real.cos" cos) ("Real.tan" tan)
    ("Real.arctan" atan) ("Real.pi" pi) ("abs" abs) ("Inv.inv" inv)))

(define (ac-head-name h) (if (symbol? h) (to-string h) h))

(define (ac-translate-head h heads)
  (if (number? h)
      h
      (let ((r (assoc (ac-head-name h) heads)))
        (cond (r (cadr r))
              ((symbol? h) h)
              (else (string->symbol h))))))

; (pattern-from-dag корень node-fn arg-fn heads [var-fn]) → S-выражение образца для ac-match/ac-match-sub.
;   (node-fn id) → (голова арность), как строка node(Id, Head, Arity); (arg-fn id поз) → id дочернего, как arg(Id, Pos, Child),
;   позиции с 0; heads — таблица (lean-heads или своя); (var-fn id) → K, номер переменной телескопа (по умолчанию сам id).
; Голова #var → ?v<K>; одна переменная телескопа — одно имя (повторная переменная образца). Бинарные + и * сливаются в n-арные.
; Равные поддеревья DAG разворачиваются в равные подобразцы. Голова #bvar (связанные переменные) не поддерживается:
; остаётся символом (образцы с binder'ами — вне AC.5).
(define (pattern-from-dag root node-fn arg-fn heads &rest more)
  (ac-dag-build root node-fn arg-fn heads (if (null? more) (lambda (id) id) (car more))))

(define (ac-dag-build id node-fn arg-fn heads var-fn)
  (let* ((nd (node-fn id)) (h (car nd)) (n (cadr nd)))
    (if (equal? (ac-head-name h) "#var")
        (string->symbol (string-append "?v" (to-string (var-fn id))))
        (if (= n 0)
            (ac-translate-head h heads)
            (let* ((op (ac-translate-head h heads))
                   (kids (map (lambda (i) (ac-dag-build (arg-fn id i) node-fn arg-fn heads var-fn)) (range n))))
              (cons op (if (or (equal? op '+) (equal? op '*)) (ac-flatten op kids) kids)))))))
