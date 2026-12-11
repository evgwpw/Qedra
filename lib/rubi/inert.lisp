; rubi/inert.lisp — RUBI.NF.2: инертная тригонометрия по исходнику Rubi.
;
; В исходнике Rubi инертные головы (sin..csc строчными) — отдельные символы от Sin..Csc: DeactivateTrig
; переводит выражение в инертную форму, правила главы 4 написаны через неё, ActivateTrig возвращает
; обратно (IUF.m:6180 — подстановка шести имён). В порте головы правил уже строчные (генератор переводит
; Sin -> sin), поэтому инертная и активная формы здесь — ОДНА И ТА ЖЕ: ActivateTrig/DeactivateTrig не
; переименовывают символы, а дают нормализацию инертной тригонометрии (Aux -> Fix -> Unify, IUF.m:6195).
;
; Клаузы FixInertTrigFunction (IUF.m:6228-6484, 57 шт.) и UnifyInertTrigFunction (IUF.m:6549-7362, 75 шт.)
; не написаны руками, а СГЕНЕРИРОВАНЫ tools/rubi/inert.mjs в lib/rubi/inert-rules.lisp — по записи на
; клаузу с номером строки источника. Применение — ac-match + вычисление условия, в порядке источника;
; рекурсия клауз идёт через сами правые части (они зовут rubi-fix-inert-trig-function) и терминальна,
; потому что последняя клауза таблицы возвращает выражение без изменений (6484 / 7294).
; Четыре клаузы с образцом-головой-переменной (f_[v_], 6466-6479) не портированы: сопоставитель порта
; не связывает головы — они помечены в таблице как unsupported.
(module rubi)

(define *rubi-inert-tables* (make-hash))
; RUBI.FLAGS.A: таблица клауз действует всегда (раньше — флаг *rubi-inert-generated*, #t с MATCH.ONE: сопоставитель
; умеет вырожденные узлы + и * (OneIdentity, как в исходнике Rubi), поэтому клаузы (a_.+b_.*cos[e_.+f_.*x_])^n_.
; совпадают и с голым cos[x]^n). Ручной порт клауз Fix удалён; ручной обход аргументов Unify остался как
; продолжение таблицы (rubi-unify-inert-trig-function). Клаузы написаны на языке инертных голов — форма
; автовычисления языка правил Rubi (единая форма, nf.lisp).

; регистрация таблицы из lib/rubi/inert-rules.lisp (вызывается при загрузке файла)
(define (rubi-inert-clauses name entries) (hash-set! *rubi-inert-tables* name entries))

(define (rubi-inert-table name) (hash-ref *rubi-inert-tables* name))

; --- вспомогательные предикаты клауз ---
(define (rubi-integersq &rest xs) (every? integer? xs))

; PowerOfInertTrigSumQ[u,func,x] — IUF.m:6487: u — степень суммы, в которой func встречается
; только как (c*func[w])^n: (a+b*(c*f[w])^n)^p либо (a+b*(d*f[w])^p+c*(d*f[w])^q)^n.
(define (rubi-inert-func-power? e func x)
  ; (c*func[w])^n или func[w]^n или func[w] — с c,n, свободными от x
  (cond ((not (pair? e)) (and (null? e) #f))
        ; R175.LOSS: слагаемое b_.*(c_.*func[w_])^n_. (IUF.m:6488) — x-свободные множители и ОДНА степень func:
        ; b·sin[w]² в (a+b sin²)^p раньше не узнавалось (первый множитель b брал только голую голову), и клаузы
        ; Fix 6376-6446 не срабатывали на csc^n·(a+b sin²)^p (4.1.7, 6.1.7).
        ((equal? (car e) '*)
         (let ((dep (filter (lambda (f) (not (rubi-freeq f x))) (cdr e))))
           (and (= (length dep) 1) (rubi-inert-func-power? (car dep) func x))))
        ((equal? (car e) '^)
         (and (= (length e) 3) (rubi-power-of-func? (cadr e) func x) (rubi-freeq (caddr e) x)))
        (else (rubi-power-of-func? e func x))))
(define (rubi-power-of-func? e func x)
  (cond ((not (pair? e)) #f)
        ((equal? (car e) func)
         ; IUF.m:6488-6489: w_ — любой аргумент (FreeQ только для {a,b,c,n,p}); прежнее «w свободно от x» было
         ; ошибкой порта и отключало клаузы 6347-6446 для линейного аргумента (RUBI.FLAGS.C)
         (= (length e) 2))
        ((and (equal? (car e) '*) (= (length e) 3) (rubi-freeq (cadr e) x))
         (rubi-power-of-func? (caddr e) func x))
        (else #f)))
(define (rubi-inert-terms u)
  (if (and (pair? u) (equal? (car u) '+)) (map rubi-inert-split-term (cdr u)) (list (cons 1 u))))
; (коэффициент . основа) для слагаемого a_.*t_ (+ необязательный числовой множитель)
(define (rubi-inert-split-term t)
  (cond ((and (pair? t) (equal? (car t) '*) (= (length t) 3) (number? (cadr t))) (cons (cadr t) (caddr t)))
        ((and (pair? t) (equal? (car t) '*) (> (length t) 2)
              (every? (lambda (f) (or (number? f) (rubi-freeq f 'x))) (cdr t)))
         (cons 0 t))
        ((rubi-freeq t 'x) (cons 0 t))
        (else (cons 1 t))))
(define (rubi-power-of-inert-trig-sumq u func x)
  (if (not (and (pair? u) (equal? (car u) '^) (= (length u) 3))) #f
      (let* ((base (cadr u)) (p (caddr u))
             (ts (rubi-inert-terms base))
             (var (filter (lambda (pr) (not (rubi-freeq (cdr pr) x))) ts))
             (con (filter (lambda (pr) (rubi-freeq (cdr pr) x)) ts)))
        (cond ((not (rubi-freeq p x)) #f)
              ; (a+b*(c*f[w])^n)^p: ровно одно x-слагаемое, оно степень func
              ((and (= (length var) 1) (null? (cdr var)) (rubi-inert-func-power? (cdr (car var)) func x))
               (let ((a (if (null? con) 0 (cdr (car con)))))
                 (not (and (rubi-eqq a 0)
                           (or (rubi-integerq p)
                               (and (pair? (cdr (car var))) (equal? (car (cdr (car var))) '^)
                                    (rubi-eqq (caddr (cdr (car var))) 1)))))))
              ; (a+b*(d*f[w])^p+c*(d*f[w])^q)^n: два x-слагаемых с одной головой
              ((and (= (length var) 2) (every? (lambda (pr) (rubi-inert-func-power? (cdr pr) func x)) var)) #t)
              (else #f)))))


; --- применение таблицы ---
; Образцы клауз скомпилированы один раз (ac-build-prepared) и сопоставляются в явном режиме разметки
; (как правила Rubi: ac-match-prepared), с точной семантикой OneIdentity (:one-identity #t, MATCH.ONE):
; узел + или * из одного аргумента выражения может взять одна переменная образца, остальные обязаны быть
; необязательными (?x.). Без этого клаузы вида (a_.+b_.*cos[e_.+f_.*x_])^n_. не совпадают с голым cos[x]^n,
; а клауза (* ?a ?u) (IUF.m:6228) совпадала бы со всем подряд и уводила правую часть в рекурсию саму в себя.
(define *rubi-inert-prep* (make-hash))
; RUBI.SYM.4: ключ включает флаг ac-norm (*ac-trig-recip*): ac-build-prepared нормализует образец
; через ac-norm, поэтому в старой форме (?a сводится к cos^-1) и в единой (?a остаётся головой)
; prepared-образцы РАЗНЫЕ. Без флага в ключе первый вычисленный вариант переиспользовался в другой
; форме — результат FixInertTrigFunction зависел от истории процесса (см. REPORT-RUBI-SYM3.md, §5.6).
(define (rubi-inert-prepared pat)
  (let ((key (list pat (ac-trig-recip))))
    (or (hash-ref *rubi-inert-prep* key)
        (let ((p (ac-build-prepared pat)))
          (hash-set! *rubi-inert-prep* key p)
          p))))
(define (rubi-inert-norm u) (ac-strip-units (ac-norm u)))

; bindings ac-match: (?имя значение). В сгенерированных клаузах правые части и условия написаны
; именами без знака вопроса (как в IUF.m), поэтому переменные let — имя без ведущего ? и без точки
; (точка в образце — признак необязательности, ?a.).
(define (rubi-inert-var name)
  (let* ((s (to-string name)) (n (string-length s))
         (s (if (and (> n 0) (equal? (substring s 0 1) "?")) (substring s 1 n) s))
         (n (string-length s)))
    (string->symbol (if (and (> n 1) (equal? (substring s (- n 1) n) ".")) (substring s 0 (- n 1)) s))))

(define (rubi-inert-eval binds x expr)
  ; привязка имени x (переменная образца ?x) не должна затенять переменную интегрирования x:
  ; в IUF.m образец пишется как (a_.+b_.*Cos[e_.+f_.*x_])^n_. с параметром x_ — в исходнике Rubi это ОДНО
  ; имя, т.е. ?x обязана совпасть с x интегрирования (см. rubi-inert-x-ok?); в правой части и условии
  ; x — переменная интегрирования.
  (eval (list 'let (cons (list 'x (list 'quote x))
                         (cons (list 'pi (list 'quote 'pi))
                               (map (lambda (b) (list (rubi-inert-var (car b)) (list 'quote (cadr b))))
                                    (filter (lambda (b) (not (equal? (rubi-inert-var (car b)) 'x))) binds))))
              expr)))

; R175.LOSS: правая часть клаузы Fix/Unify вычисляется языком порта, а его * ^ + — арифметика ядра: она стирает
; tan/cot/sec/csc (tan -> sin·cos^-1, sec^-5 -> cos^5, (a+tan) -> a+sin·cos^-1). У источника инертные головы
; (tan, cot, sec, csc строчными) вычислению не поддаются: sec[v]^(-n) в 6372-6446 так и остаётся sec[v]^(-n), а
; tan[v] внутри суммы — tan[v]. Поэтому на время вычисления правой части эти четыре головы заменены
; непрозрачными (ядро их не знает), а после — возвращены; рекурсивные вызовы Fix/Unify принимают и отдают
; непрозрачную форму. Условия клауз вычисляются по настоящим головам (PowerOfInertTrigSumQ их различает).
(define (rubi-ih-tan v) (list 'rubi::rubi-ih-tan v))
(define (rubi-ih-cot v) (list 'rubi::rubi-ih-cot v))
(define (rubi-ih-sec v) (list 'rubi::rubi-ih-sec v))
(define (rubi-ih-csc v) (list 'rubi::rubi-ih-csc v))
(define rubi-ih-on-alist
  '((tan . rubi::rubi-ih-tan) (cot . rubi::rubi-ih-cot) (sec . rubi::rubi-ih-sec) (csc . rubi::rubi-ih-csc)
    (rubi::rubi-fix-inert-trig-function . rubi::rubi-fix-inert-opaque)
    (rubi::rubi-unify-inert-trig-function . rubi::rubi-unify-inert-opaque)))
(define rubi-ih-off-alist
  '((rubi::rubi-ih-tan . tan) (rubi::rubi-ih-cot . cot) (rubi::rubi-ih-sec . sec) (rubi::rubi-ih-csc . csc)))
(define (rubi-ih-walk e alist)
  (if (not (pair? e))
      e
      (let ((hit (and (symbol? (car e)) (assoc (car e) alist))))
        (cons (if hit (cdr hit) (rubi-ih-walk (car e) alist))
              (map (lambda (a) (rubi-ih-walk a alist)) (cdr e))))))
(define (rubi-ih-on e) (rubi-ih-walk e rubi-ih-on-alist))
(define (rubi-ih-off e) (rubi-ih-walk e rubi-ih-off-alist))
; C671F: у источника автовычисление не раскрывает степень Tan/Cot (`Tan[u]^n` остаётся степенью головы),
; арифметика ядра порта раскрывает (`tan^2` -> `cos^-2·sin^2`). Поэтому правая часть правила считается при
; непрозрачных tan/cot: голый cot — всегда (иначе 4.5.10 #5 отдаёт `x·cos/sin` и `∫x²·csch²` упирается),
; tan — только в основании степени, где ровно ОДНА голова tan/cot (образец `(b*Tan)^n` правила 4.3.10 #5).
; Произведение двух tan (`(c*tan[a]*tan[2a])^(3/2)`, t_4_7_7/610) и сумма в основании (`(sin+tan)^(-2)`, /344)
; остаются как в автовычислении — маска там теряла задачи 400-выборки глав 4/6. Маска снимается в одной
; точке — на входе rubi-int/rubi-int-hide (engine.lisp).
(define rubi-ih-tan-cot-alist '((tan . rubi::rubi-ih-tan) (cot . rubi::rubi-ih-cot)))
(define (rubi-ih-tan-cot-on e) (rubi-ih-walk e rubi-ih-tan-cot-alist))
(define (rubi-ih-count-heads e h)
  (cond ((not (pair? e)) 0)
        ((equal? (car e) h) (+ 1 (apply + (map (lambda (a) (rubi-ih-count-heads a h)) (cdr e)))))
        (else (apply + (map (lambda (a) (rubi-ih-count-heads a h)) e)))))
(define (rubi-ih-mask-head b)
  (if (or (and (pair? b) (equal? (car b) '+))
          (> (+ (rubi-ih-count-heads b 'tan) (rubi-ih-count-heads b 'cot)) 1))
      (rubi-ih-tan-cot-pow-on b)
      (if (or (rubi-ih-count-heads b 'tan) (rubi-ih-count-heads b 'cot))
          (rubi-ih-tan-cot-on b)
          (rubi-ih-tan-cot-pow-on b))))
(define (rubi-ih-cot-only e)
  (if (not (pair? e))
      e
      (cons (if (and (symbol? (car e)) (equal? (car e) 'cot)) 'rubi::rubi-ih-cot (rubi-ih-cot-only (car e)))
            (map rubi-ih-cot-only (cdr e)))))
(define (rubi-ih-tan-cot-pow-on e)
  (cond ((not (pair? e)) e)
        ((equal? (car e) '^) (list '^ (rubi-ih-mask-head (cadr e)) (rubi-ih-tan-cot-pow-on (caddr e))))
        (else (rubi-ih-cot-only (cons (rubi-ih-tan-cot-pow-on (car e))
                                      (map (lambda (a) (rubi-ih-tan-cot-pow-on a)) (cdr e)))))))
(define rubi-ih-head-list '(rubi::rubi-ih-tan rubi::rubi-ih-cot rubi::rubi-ih-sec rubi::rubi-ih-csc))
(define (rubi-ih-present? e) (any? (lambda (h) (contains-sym? e h)) rubi-ih-head-list))

(define (rubi-fix-inert-opaque u x) (rubi-ih-on (rubi-fix-inert-trig-function (rubi-ih-off u) x)))
(define (rubi-unify-inert-opaque u x) (rubi-ih-on (rubi-unify-inert-trig-function (rubi-ih-off u) x)))
(define (rubi-inert-eval-rhs binds x expr)
  (rubi-ih-off
   (rubi-inert-eval (map (lambda (b) (list (car b) (rubi-ih-on (cadr b)))) binds) x (rubi-ih-on expr))))

(define rubi-inert-depth 0)
(define rubi-inert-depth-max 48)

; ?x в клаузах IUF.m — то же имя, что параметр x_ функции (в исходнике Rubi: повторная именованная образец-
; переменная требует равенства). Значит клауза применима, только если её ?x связалась с x интегрирования;
; иначе (cos y) дал бы sin(x+Pi/2) вместо sin(y+Pi/2).
(define (rubi-inert-x-ok? binds x)
  (let ((b (assoc '?x binds)))
    (or (not b) (equal? (cadr b) x))))

; Привязки, при которых условие клаузы истинно. исходник Rubi при ложном Condition продолжает перебор
; решений образца (Flat/Orderless даёт их несколько: (cos x) против (* ?f. ?x) даёт и (?f x, ?x 1),
; и (?f 1, ?x x)), а порт раньше брал ПЕРВОЕ решение ac-match и при ложном условии отбрасывал клаузу
; целиком — из-за этого Unify не переводил cos[v] в sin[v+Pi/2] (IUF.m:6588): условие FreeQ[{a,b,e,f,n},x]
; на первом решении ложно. Теперь: первое решение проверяется сразу (быстрый путь), при неудаче —
; перебор всех решений по порядку (ac-match-all) до первого, где условие истинно.
(define (rubi-inert-cond-ok? binds x cnd)
  (car (capture-conditions (lambda () (not (equal? (rubi-inert-eval binds x cnd) #f))))))

(define (rubi-inert-first-binds prep ne x cnd)
  (let ((b (ac-match-prepared prep ne #f #t)))
    (cond ((not b) #f)
          ((and (rubi-inert-x-ok? b x) (rubi-inert-cond-ok? b x cnd)) b)
          (else
           ; перебор всех решений: с ac-id-skip необязательная переменная может остаться без аргумента
           ; не только в хвосте, поэтому один элемент попадает в разные переменные образца
           ; (исходник Rubi перебирает и так: (* ?f. ?x) против x даёт и (?f x, ?x 1), и (?f 1, ?x x))
           (let ((old match::ac-id-skip))
             (set! match::ac-id-skip #t)
             (let* ((all (try (ac-match-prepared prep ne #f #t #t) (lambda (e) #f)))
                    (hit (let loop ((bs all))
                           (cond ((not (pair? bs)) #f)
                                 ((and (rubi-inert-x-ok? (car bs) x) (rubi-inert-cond-ok? (car bs) x cnd))
                                  (car bs))
                                 (else (loop (cdr bs)))))))
               (set! match::ac-id-skip old)
               hit))))))

; INT.LI.36: только аргументы вызовов функций с одним аргументом и только слагаемые-произведения с ≥ 2 x-свободными
; множителями, один из которых мнимый ((* 2 %i x) → (* (* 2 %i) x)); суммы и остальной узел не трогаются — иначе меняется
; сопоставление в тригонометрических главах (замер: 4.5.x у края бюджета). Проверка дешёвая и ничего не копирует, если
; группировать нечего.
(define (rubi-inert-flat-term? t x)
  (and (pair? t) (equal? (car t) '*)
       (let ((free (filter (lambda (f) (not (contains-sym? f x))) (cdr t))))
         (and (pair? free) (pair? (cdr free))
              (any? (lambda (f) (contains-sym? f x)) (cdr t))
              ; только мнимый коэффициент (форма после DeactivateTrig гиперболических): для вещественных коэффициентов
              ; поведение тригонометрических глав не меняется (замер slice-4: sec/tan у края бюджета теряли 3 задачи)
              (any? (lambda (f) (contains-sym? f '%i)) free)))))
(define (rubi-inert-flat-arg? a x)
  (if (and (pair? a) (equal? (car a) '+))
      (any? (lambda (t) (rubi-inert-flat-term? t x)) (cdr a))
      (rubi-inert-flat-term? a x)))
(define (rubi-inert-group-args u x)
  (cond ((not (pair? u)) u)
        ((and (symbol? (car u)) (not (member? (car u) '(+ * ^))) (pair? (cdr u)) (null? (cddr u))
              (rubi-inert-flat-arg? (cadr u) x))
         (list (car u)
               (if (equal? (car (cadr u)) '+)
                   (cons '+ (map (lambda (t) (rubi-group-term t x)) (cdr (cadr u))))
                   (rubi-group-term (cadr u) x))))
        (else (cons (car u) (map (lambda (a) (rubi-inert-group-args a x)) (cdr u))))))

; Применяет первую подходящую клаузу таблицы (порядок — как в IUF.m). Это переписывание ОДНОГО узла:
; рекурсию по подвыражениям делают сами правые части (они зовут rubi-fix-inert-trig-function).
(define (rubi-inert-apply table u x)
  (let ((entries (hash-ref *rubi-inert-tables* table))
        ; RUBI.SPEED.TREE: rubi-inert-norm u — один раз на вызов, а не на каждую клаузу (u не меняется).
        ; INT.LI.36: x-свободные множители в аргументах вызовов группируются (rubi-inert-group-args): `sec[e_.+f_.*x_]`
        ; источника берёт f = 2·i / i·d (Times — Flat; IUF.m:6549-7294, клаузы Unify), а ac-match связывает ?f. с одним
        ; множителем — sech(c + d·x) после DeactivateTrig не переходил в csc(π/2 + …) (кроме коэффициента 1).
        (nu #f))
    (if (or (null? entries) (> rubi-inert-depth rubi-inert-depth-max))
        u
        (let loop ((es entries))
          (cond ((null? es) u)
                ((equal? (car (car es)) 'unsupported) (loop (cdr es)))
                (else
                 (let* ((e (car es))
                        (binds (rubi-inert-first-binds (rubi-inert-prepared (nth e 1))
                                                       (or nu (begin (set! nu (rubi-inert-group-args (rubi-inert-norm u) x)) nu)) x (nth e 2))))
                   (if binds
                       (let ((r (try (car (capture-conditions
                                           (lambda ()
                                             (set! rubi-inert-depth (+ rubi-inert-depth 1))
                                             (rubi-inert-eval-rhs binds x (nth e 3)))))
                                     (lambda (err) u))))
                         (set! rubi-inert-depth (- rubi-inert-depth 1))
                         r)
                       (loop (cdr es))))))))))
