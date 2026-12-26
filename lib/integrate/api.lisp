; integrate/api.lisp — публичный интерфейс integrate, несобственные и определённые интегралы (часть бывшего lib\integrate.lisp,
; шаг 21h'). Загружается последним из частей integrate (после integrate/check.lisp).
(module integrate
  (export integrate without-rubi without-rubi-after-proof))

; ---------- публичный интерфейс ----------

; (a²)^(±1/2) → a^(±1) для параметра a без x (параметры считаются положительными — см. соглашения)
; чётность: cos(−2x) → cos(2x), sin(−2x) → −sin(2x)
(define (int-neg-arg? a)
  (and (op-expr? a) (equal? (car a) '*) (real-numeric? (cadr a)) (< (cadr a) 0)))
(define (int-neg-arg a) (cons '* (cons (- 0 (cadr a)) (cdr (cdr a)))))

; Шаг TIDY.4: √u·√v → √c, когда u·v после together — положительное число c (√(1−x²)·√(1+x²/(1−x²)) = 1).
; Свёртка верна не всегда: при u, v < 0 оба корня мнимые, а произведение равно −√c (√(x−1)·√(1/(x−1)) = ±1).
; Поэтому свёрнутый ответ — только кандидат: он принимается, если численная проверка самого F′ против f
; (int-check-F-status при *check-numeric-F* = #t) даёт именно 'ok; иначе остаётся несвёрнутый ответ.
(define (int-sqrt-base f)
  (and (op-expr? f) (equal? (car f) '^) (= (length f) 3) (equal? (caddr f) 1/2) (cadr f)))
(define (int-sqrt-const-prod u v)
  (let ((p (try (together (list '* u v)) (lambda (err) #f))))
    (and p (real-numeric? p) (> p 0) p)))
; Страховка поточечно: eval-num суммарного произведения √(−a)·√(−b) даёт +√(ab) (главное значение теряется), поэтому
; корни считаются ПО ОТДЕЛЬНОСТИ как комплексные числа; в точках int-sqrt-pts (где подынтегральное вещественно, ставит
; int-fold-sqrts-checked) произведение обязано равно √c (≥ 2 вычислимых точки); параметры (кроме x) — отказ
(define int-sqrt-pts '())
; главное значение √ подкоренного u в точке p как (re . im): значение u берётся числом, а затем √ (eval-num от
; (u⁻¹)^(1/2) сворачивает степени и путает ветвь)
(define (int-sqrt-cx u x p)
  (let ((w (try (eval-num (replace-expr u x p)) (lambda (err) #f))))
    (and w (real-numeric? w)
         (if (>= w 0) (cons (eval-num (list '^ w 1/2)) 0.0) (cons 0.0 (eval-num (list '^ (- 0 w) 1/2)))))))
(define (int-sqrt-pair-ok? u v c x)
  (and (null? (int-symbols (list '+ u v) x))
       (let* ((sc (eval-num (list '^ c 1/2)))
              (rs (map (lambda (p)
                         (let ((a (int-sqrt-cx u x p)) (b (int-sqrt-cx v x p)))
                           (if (and a b)
                               (let ((re (- (* (car a) (car b)) (* (cdr a) (cdr b))))
                                     (im (+ (* (car a) (cdr b)) (* (cdr a) (car b)))))
                                 (and (< (abs (- re sc)) 0.000000001) (< (abs im) 0.000000001)))
                               'skip)))
                       int-sqrt-pts))
              (ok (filter (lambda (r) (not (equal? r 'skip))) rs)))
         (and (>= (length ok) 2) (every? (lambda (r) r) ok)))))
(define (int-sqrt-find-mate u fs x)
  (if (null? fs)
      #f
      (let* ((v (int-sqrt-base (car fs)))
             (c0 (and v (not (x-free? v x)) (int-sqrt-const-prod u v)))
             (c (and c0 (int-sqrt-pair-ok? u v c0 x) c0)))
        (if c
            (cons c (cdr fs))
            (let ((r (int-sqrt-find-mate u (cdr fs) x)))
              (and r (cons (car r) (cons (car fs) (cdr r)))))))))
(define (int-sqrt-fold fs x)
  (if (null? fs)
      '()
      (let* ((u (int-sqrt-base (car fs)))
             (m (and u (not (x-free? u x)) (int-sqrt-find-mate u (cdr fs) x))))
        (if m
            (int-sqrt-fold (cons (list '^ (car m) 1/2) (cdr m)) x)
            (cons (car fs) (int-sqrt-fold (cdr fs) x))))))

; то же рекурсивно по всему ответу (кандидат, без проверки)
(define (int-fold-sqrts-deep e x)
  (if (op-expr? e)
      (let ((args (map (lambda (a) (int-fold-sqrts-deep a x)) (cdr e))))
        (if (and (equal? (car e) '*) (< (length (int-sqrt-fold args x)) (length args)))
            (simplify (cons '* (int-sqrt-fold args x)))
            (cons (car e) args)))
      e))

; свёртка с приёмкой: f — подынтегральное; кандидат принимается только при 'ok численной проверки F′ = f
(define (int-fold-sqrts-checked F f x)
  (let ((cand (begin
                (set! int-sqrt-pts (try (int-numchk-points f x) (lambda (err) '())))
                (let ((c (try (int-fold-sqrts-deep F x) (lambda (err) F))))
                  (set! int-sqrt-pts '())
                  c))))
    (if (equal? cand F)
        F
        (let* ((old *check-numeric-F*)
               (_s (set! *check-numeric-F* #t))
               (st (try (int-check-F-status cand f x) (lambda (err) 'skip)))
               (_r (set! *check-numeric-F* old)))
          (if (equal? st 'ok) cand F)))))

(define (int-tidy e x)
  (if (op-expr? e)
      (let ((args (map (lambda (a) (int-tidy a x)) (cdr e))))
        (cond ; Шаг 21k.6: log(exp u) → u, exp(u)^k → exp(k·u) для числа k (u вещественно: интегратор — вещественный анализ)
              ((and (equal? (car e) 'log) (= (length args) 1) (op-expr? (car args)) (equal? (car (car args)) 'exp)
                    (= (length (car args)) 2))
               (cadr (car args)))
              ((and (equal? (car e) '^) (= (length args) 2) (real-numeric? (cadr args)) (op-expr? (car args))
                    (equal? (car (car args)) 'exp) (= (length (car args)) 2))
               (list 'exp (list '* (cadr args) (cadr (car args)))))
              ((and (equal? (car e) '^) (= (length args) 2) (member? (cadr args) '(1/2 -1/2))
                    (op-expr? (car args)) (equal? (car (car args)) '^) (equal? (caddr (car args)) 2)
                    (x-free? (cadr (car args)) x))
               (list '^ (cadr (car args)) (* 2 (cadr args))))
              ((and (member? (car e) '(cos cosh)) (= (length args) 1) (int-neg-arg? (car args)))
               (list (car e) (int-neg-arg (car args))))
              ((and (member? (car e) '(sin sinh tanh atan asin)) (= (length args) 1) (int-neg-arg? (car args)))
               (list '* -1 (list (car e) (int-neg-arg (car args)))))
              (else (cons (car e) args))))
      e))

; Шаг S.3: перестановка слагаемых/множителей или иная запись той же печати — не шаг (шум): совпадают печать или наборы
; листьев и голов
(define (int-leaves e) (if (op-expr? e) (cons (car e) (append-map int-leaves (cdr e))) (list e)))
(define (int-trivial-rewrite? a b)
  (or (equal? (int-mp a) (int-mp b))
      (let ((la (int-leaves a)) (lb (int-leaves b)))
        (and (every? (lambda (t) (member? t lb)) la) (every? (lambda (t) (member? t la)) lb)))))

; Свёртка знака логарифма: башня Риша выносит знак из аргумента (log(−P) → log(−1)+log P).
; Как значение log(−1) = iπ — константа, но внутри другого логарифма или знаменателя
; разница константой не является, и ответ верен только на одной ветви (hebisch, 44 и 794).
; Свёртка возвращает знак в аргумент: k·log(−1) + log u → log((−1)^k·u).
(define (int-neg-log-coef t)
  (cond ((and (pair? t) (equal? (car t) 'log) (equal? (cadr t) -1)) 1)
        ((and (pair? t) (equal? (car t) '*))
         (let ((k (simplify (list '/ t (list 'log -1)))))
           (and (integer? k) k)))
        (else #f)))

(define (int-log-arg? t)
  (and (pair? t) (equal? (car t) 'log) (not (equal? (cadr t) -1))))

; Знак вынесен из аргумента одного логарифма — партнёр должен быть ровно один; при нескольких
; кандидатах неизвестно, к какому из них относится знак, и свёртка отказывается (INT.FIX2.a).
; Убираются ВСЕ члены log(−1): коэффициент k — их сумма, иначе свёртка меняет значение на iπ.
(define (int-fold-log-sum e)
  (let* ((ts (cdr e))
         (ks (filter (lambda (t) (int-neg-log-coef t)) ts))
         (ls (filter int-log-arg? ts)))
    (if (or (null? ks) (not (pair? ls)) (pair? (cdr ls)))
        e
        (let* ((k (foldl + 0 (map int-neg-log-coef ks)))
               (lg (car ls))
               (u (cadr lg))
               (folded (if (even? k) (list 'log u) (list 'log (list '* -1 u))))
               (rest (filter (lambda (t) (not (int-neg-log-coef t))) ts))
               (rest2 (filter (lambda (t) (not (equal? t lg))) rest)))
          (simplify (cons '+ (cons folded rest2)))))))

; INT.FIX2.a: свёртка допустима только в аддитивном контексте (сумма верхнего уровня или слагаемое с постоянными
; коэффициентами): -log(-1)+log u и log(-u) отличаются на константу, но внутри произведения с x-зависимым
; множителем (или под log/exp/степенью) эта разница умножается на x-зависимое и меняет производную (t_7_6_1/47: acsch).
(define (int-fold-log-sign e x) (int-fold-log-sign-ctx e x #t))
(define (int-fold-log-sign-ctx e x lin?)
  (if (not (pair? e))
      e
      (let* ((h (car e))
             (sub (cdr e))
             (lin2 (cond ((equal? h '+) lin?)
                         ((equal? h '*)
                          (and lin? (<= (length (filter (lambda (b) (not (x-free? b x))) sub)) 1)))
                         (else #f)))
             (e2 (cons h (map (lambda (a) (int-fold-log-sign-ctx a x lin2)) sub))))
        (if (and lin? (equal? h '+)) (int-fold-log-sum e2) e2))))

; INT.FIX2.c: страховка — ответ не зависит от x (константа, в том числе 0), а подынтегральное
; не равно нулю тождественно. Проверка численная: точка годится, если f вычислилось и ≠ 0.
(define int-guard-pts '(1/2 3/4 -1/3 2 7/5))
(define (int-integrand-nonzero? e x)
  (any? (lambda (p)
          (let ((v (try (eval-num (subst (list (list x p)) e)) (lambda (err) #f))))
            (and (number? v) (not (= v 0)))))
        int-guard-pts))

; INT.FIX3.c: у предпроверки Риша свой бюджет времени. Без него `rs-precheck-ne` съедал весь бюджет
; integrate (20 с, в корпусе — 5 с), каскад не запускался и задача падала в TIMEOUT. Не уложилась —
; считаем «не доказано» (#f) и идём обычным каскадом: верный ответ не теряется, NE не подменяется.
(define int-precheck-limit 2.5)
; RISCH.LW.PL: ответы класса (log/atan/обратные функции над ℚ(x), Li₂…Li₄; куб в знаменателе) — до вердикта
; «неэлементарен»: предпроверка Риша честно доказывает неэлементарность, но ответ в классе полилогарифмов есть
(define (int-plc-answer n x)
  (and (or (contains-sym? n 'polylog) (contains-sym? n 'atan) (contains-sym? n 'asec)
           (contains-sym? n 'acsc) (contains-sym? n 'asech) (contains-sym? n 'acsch)
           (and (contains-sym? n 'log) (risch::rs-cubic-den? n x)))
       (int-guard (lambda () (risch::plc-answer n x)))))
; SPEED.CASCADE: int-antiderivative в одной задаче идёт до трёх раз (окно короткой попытки, проход INT.ORDER, полный каскад), и
; каждый раз int-precheck начинал с rs-precheck-clear! и считал Риш заново (профиль r251: «w:precheck» + «precheck» — 9 % времени
; TIMEOUT). Завершённая предпроверка без вердикта (#f: не доказано, не ответ) запоминается на задачу: (форма x кэш-Риша); тот же
; вызов в рамке задачи (int-task-work-end) возвращает #f и возвращает кэш ответа для int-risch без пересчёта. Прерванная по бюджету
; предпроверка не запоминается (результата нет); с журналом шагов (нужны шаги Риша) и вне рамки задачи (определённые интегралы,
; прямые вызовы int-antiderivative) память не используется. Начало новой задачи (int-task-budget) память сбрасывает.
(define int-precheck-memo #f)
(define (int-precheck-memo-ok?) (and int-task-work-end (not (step-log-enabled?))))
(define (int-precheck n x)
  (if (and int-precheck-memo (int-precheck-memo-ok?)
           (equal? (car int-precheck-memo) n) (equal? (cadr int-precheck-memo) x))
      (begin (set! risch::rs-precheck-cache (caddr int-precheck-memo)) #f)
      (begin
        (risch::rs-precheck-clear!)
        (let ((r (unwind-protect
                   (int-call-with-budget int-precheck-limit
                                         (lambda () (int-guard-raw (lambda () (risch::rs-precheck-ne n x)))))
                   #f)))
          (if (and (pair? r) (equal? (car r) 'ok))
              (begin (if (and (not (cadr r)) (int-precheck-memo-ok?))
                         (set! int-precheck-memo (list n x risch::rs-precheck-cache)))
                     (cadr r))
              (begin (attempt-fail (string-append "предпроверка Риша не уложилась в "
                                                  (to-string int-precheck-limit) " с"))
                     #f))))))

; INT.FIX3.b: логарифмическая ветвь. Ответ с логарифмом может быть верен только при x > 0
; (log(x²) → 2log x, log(a·b) → log a + log b, знак из аргумента). Проверяем невязку F′ − f численно:
;   отрицательные точки — есть ли ветвь; положительные — верен ли ответ хоть на одной стороне.
; Возвращает #t — ответ верен (условие не нужно), 'cond — верен только при x > 0, #f — неверен и там:
; тогда ответ не выдаётся (unknown), иначе в корпус уходит заведомо неверная ветвь.
(define int-branch-neg-pts '(-267/100 -17/10 -123/100 -41/50 -3/4 -1/3))
(define int-branch-pos-pts '(1/3 3/4 41/50 123/100 17/10 267/100))
(define (int-log-has-neg-one? e)
  (or (and (pair? e) (equal? (car e) 'log) (equal? (cadr e) -1))
      (and (pair? e) (any? int-log-has-neg-one? (cdr e)))))
(define (int-log-branch-state F e0 x)
  (if (not (contains-sym? F 'log))
      #t
      (let ((d (list '- (int-diff x F) e0))
            (pos (int-numeric-status-at (list '- (int-diff x F) e0) e0 x 1e-6 int-branch-pos-pts)))
        (cond ; log(−1) в ответе при невязке — заведомо неверная ветвь на вещественной оси: отказ
              ((and (equal? pos 'bad) (int-log-has-neg-one? F)) #f)
              ((and (equal? pos 'ok)
                    (equal? (int-numeric-status-at d e0 x 1e-6 int-branch-neg-pts) 'bad))
               (record-condition (list '> x 0)
                                 "integrate: ответ верен при x > 0 (ветвь логарифма)")
               'cond)
              (else #t)))))

; Шаг N1: финальная доводка первообразной — форма короче и привычнее, значения не меняются:
;   1) expand + simplify (сбор подобных), если результат короче (по узлам);
;   2) trigsimp, если короче;
;   3) половинные углы внутри log/atan (только если int-check нового ответа проходит — иначе прежний).
; F — первообразная (после int-tidy), e0 — подынтегральное (для проверки), x — переменная
(define (int-final F e0 x)
  ; частичный ответ Риша (с невычисленным интегралом) — как прежде: expand ломает его структуру
  (if (int-has-integrate? F)
      (simplify F)
      (let* ((base (int-fold-log-sign (simplify (int-fold-sqrts-checked F e0 x)) x))
             (ex (int-fold-log-sign (simplify (expand base)) x))
             (c1 (if (< (trigsimp-size ex) (trigsimp-size base)) ex base))
             (c2 (trigsimp c1))
             (best (if (< (trigsimp-size c2) (trigsimp-size c1)) c2 c1))
             (ha (trigsimp-half-angle best))
             (res (cond ((and (x-free? best x) (int-integrand-nonzero? e0 x))
                         ; константа при ненулевом подынтегральном — ошибка интегратора: ответ не выдаётся,
                         ; причина остаётся в журнале попыток
                         (attempt-fail "ответ — константа при ненулевом подынтегральном (ошибка интегратора)")
                         #f)
                        ((equal? ha best) best)
                        ((int-check ha e0 x) ha)
                        (else best))))
        (cond ((not res) #f)
              ((not (int-log-branch-state res e0 x))
               (attempt-fail "ответ не проходит численную проверку (ветвь логарифма) — отказ")
               #f)
              ; INT.NUMCHK: численная производная самого ответа (одна проверка на задачу; в поиске — не зовётся)
              ((not (int-check-F-final-ok? res e0 x))
               (attempt-fail "ответ не проходит численную проверку самого F (ветвь/знак) — отказ")
               #f)
              ; DOMAIN.ALL: ответ определён и F′ = f на ВСЕЙ области вещественности подынтегральной (одна приёмка для ступеней
              ; каскада; ответ Rubi — int-rubi-first / поиск движка — не судится: это ответ источника, правило сверки с ним — отдельное решение)
              ((not (try (int-domain-ok? res e0 x) (lambda (err) #t)))
               (attempt-fail "ответ не определён или не верен на части области вещественности подынтегральной — отказ")
               #f)
              (else res)))))

; Доказанный отказ верхней формы стратегией, не входившей в int-go напрямую (кружной путь каскада: Чебышёв, алгебраика
; из int-try-strategies): условие risch-nonelementary для ровно этой формы уже записано. Только при включённом журнале:
; int-refusal-kept — рамка integration (с ключевыми шагами причины отказа) остаётся в журнале; результат рамки —
; 'int%refused, снаружи int-antiderivative возвращает #f (ответ integrate тот же, что и без журнала)
(define int-refusal-kept #f)
(define (int-note-refusal n x)
  (set! int-refusal-kept (and (step-log-enabled?) (not integrate::int-none-proved) (int-none-cond? n x) #t)))

; Шаг S.3: верхняя рамка integration («Интегрирование по x»: ∫ f dx ⇒ F); внутри — приведение входа (simplify-integrand),
; применённая стратегия каскада и упрощение результата (simplify-result); нет первообразной — рамка отбрасывается
(define (int-antiderivative e x)
  (if (step-log-enabled?) (set! int-avoid (cons x (int-symbols e x))))
  (let ((f (lambda ()
             (let* ((n (int-norm e))
                    (r (begin
                         (if (and (step-log-enabled?) (not (equal? n e)) (not (int-trivial-rewrite? e n)))
                             (record-step 'simplify-integrand "Упрощение подынтегральной функции" ""
                                          (int-form e x) (int-form n x) 'detail))
                         (set! integrate::int-top-form n)
                         (set! integrate::int-none-proved #f)
                         (set! integrate::int-refusal-kept #f)
                         ; INT.UX: пока идёт предпроверка, int-phase помнит форму — при исчерпании бюджета int-budgeted
                         ; запишет в журнал попыток рамку «Предпроверка Риша» с причиной (шаги самой предпроверки
                         ; остаются на своём месте в дереве)
                         (let ((pc (begin (set! integrate::int-phase (list n x))
                                          ; шаг PL: формы с Li_s/W — до предпроверки (Риш доказывает неэлементарность
                                          ; log(1+x)/x, а ответ через Li₂ проверяется дифференцированием)
                                          (let ((v (or (int-polylog-first n x) (int-plc-answer n x) (int-precheck n x))))
                                            (set! integrate::int-phase #f)
                                            v))))   ; 21k.7b: #t | частичный ответ | #f
                           (cond ((equal? pc #t) (begin (attempt-fail "интеграл неэлементарен: доказано алгоритмом Риша") #f)) (pc pc) (else (let ((r (int-go n x 0))) (if r r (let ((r2 (int-go-rewritten n x))) (if r2 r2 (begin (int-note-refusal n x) (attempt-fail "нет подходящего приёма интегрирования") #f)))))))))))
              ; R1.1: алгебраическая стратегия доказала неэлементарность всей формы —
              ; частичный ответ (elliptic-f и т. п.) не подменяет вердикт
              (and (or r integrate::int-none-proved integrate::int-refusal-kept)
                   (cond ((and (not r) integrate::int-refusal-kept) 'int%refused)
                         (integrate::int-none-proved
                          (int-unevaluated-final n x))
                         (else
                          (or (let ((res (int-final-capped r e x)))
                                (if (and (step-log-enabled?) res (not (equal? res r)) (not (int-trivial-rewrite? r res)))
                                    (record-step 'simplify-result "Упрощение результата" "" r res 'detail))
                                res)
                              ; WRONG.1: кандидат отвергнут финальной проверкой (ветвь/знак: ответ верен лишь
                              ; при x > 0) — пробуем Rubi (его ответы проверены int-check) до honest unknown
                              (int-rubi-fallback n x)
                              ; INT.FIX2.c: страховка int-final сработала — константа при ненулевом f
                              (int-unevaluated-final n x)))))))))
    (let ((r (with-step ('integration (string-append "Интегрирование по " (to-string x)) (int-form e x)
                         :after (lambda (v) (if (equal? v 'int%refused) (int-unevaluated e x '()) (int-p v))))
               (int-guard f))))
      (if (equal? r 'int%refused) #f r))))

(define (int-unevaluated e x lims)
  (append (list 'integrate (simplify e) x) lims))

; Шаг 21k.4: невычисленная форма неопределённого интеграла; если алгоритм Риша доказал неэлементарность подынтегральной
; (таблица risch::rs-ne-known?), пишется условие (risch-nonelementary форма) — по нему статус JSON/MCP «nonelementary»
(define (int-unevaluated-final f x)
  (let* ((u (int-unevaluated f x '()))
         (n (int-norm f))
         ; RISCH.LW.PL: сертификат класса («элементарные + W / + Li») несёт класс явно (заметка rs-ne-class-note),
         ; а не выглядит обычным «неэлементарен» — иначе для пользователя это ложное «нельзя» при наличии Ei/erf
         (cn (int-guard (lambda () (risch::rs-ne-class-note n x)))))
    (if (int-guard (lambda () (risch::rs-ne-known? n x)))
        (record-condition (list 'risch-nonelementary u)
                          (if cn cn
                              (string-append "интеграл неэлементарен: алгоритм Риша (теорема Лиувилля) доказал, что первообразной в элементарных функциях нет"
                                             (or (int-guard (lambda () (risch::rs-special-hint n x))) ""))))
        ; INT.ANSATZ.8: f = S(x)·√q(x) — эрмитова редукция (integrate/ansatz-cert.lisp): ненулевой остаток при нулевых вычетах
        (if (int-guard (lambda () (int-ansatz-ne f x)))
            (record-condition (list 'risch-nonelementary u) int-ansatz-ne-note)))
    u))

(define int-ansatz-ne-note
  "интеграл неэлементарен: у f dx = S(x)·√q(x) dx нет вычетов (логарифмов нет), а после эрмитовой редукции остаётся ненулевой остаток степени ≤ deg q − 2 — он не интегрируется в алгебраических функциях (теорема Лиувилля, метод Блейка, часть II)")

; Q.1: доказанный отказ Риша виден при вызове через integrate — верхняя рамка risch
; (рамка интегрирования и дерево попыток не трогаются, ответ не меняется)
; в определённых интегралах шаг не пишется: там свои рамки int-definite/int-limits (П2 карточки)
(define int-no-refusal-steps #f)
(define (int-note-refusal-steps f x)
  (if (and (step-log-enabled?) (not int-no-refusal-steps))
      (cond ((int-guard (lambda () (risch::rs-ne-known? (int-norm f) x)))
             (with-step ('risch "Алгоритм Риша" (int-form f x)
                                :comment "проверка на элементарную первообразную (теорема Лиувилля)"
                                :after int-p)
               (record-step 'risch-nonelementary "Алгоритм Риша: интеграл неэлементарен"
                            (or (int-guard (lambda () (risch::rs-ne-class-note (int-norm f) x)))
                                (string-append "интеграл неэлементарен: теорема Лиувилля — элементарной первообразной нет"
                                               (or (int-guard (lambda () (risch::rs-special-hint (int-norm f) x))) "")))
                            (int-form f x) 'неэлементарно 'main)
               'неэлементарно))
            ((int-guard (lambda () (int-ansatz-ne f x)))
             (with-step ('risch "Алгоритм Риша" (int-form f x)
                                :comment "проверка на элементарную первообразную (теорема Лиувилля)"
                                :after int-p)
               (record-step 'risch-nonelementary "Алгоритм Риша: интеграл неэлементарен"
                            "интеграл неэлементарен: теорема Лиувилля — элементарной первообразной нет"
                            (int-form f x) 'неэлементарно 'main)
               'неэлементарно))
            (else #f))
      #f))

; частичный ответ Риша F + (integrate r x): определённый интеграл подстановкой пределов не берётся
(define (int-has-integrate? e)
  (and (op-expr? e) (or (equal? (car e) 'integrate) (any? int-has-integrate? (cdr e)))))

; ---------- несобственные интегралы (Шаг 20): пределы первообразной ----------

; числовое значение границы (±inf — очень большие числа) или #f (символ)
(define (int-bound-num v)
  (cond ((equal? v 'inf) 1000000000000) ((equal? v '-inf) -1000000000000) (else (int-num v))))

(define (int-inf? v) (or (equal? v 'inf) (equal? v '-inf)))

; вещественный корень знаменателя СТРОГО внутри (a, b) (для символьных границ — любой корень)
(define (int-singular-inside? e x a b)
  (let ((den (try (denom e) (lambda (err) 1))) (na (int-bound-num a)) (nb (int-bound-num b)))
    (and (not (x-free? den x))
         (numeric-poly? den x)
         (any? (lambda (r) (or (not (and na nb))
                               (and (< (int-lo na nb) r) (< r (int-hi na nb)))))
               (real-roots den x)))))
(define (int-lo a b) (if (< a b) a b))
(define (int-hi a b) (if (> a b) a b))

; шаги S.4: внутренние пределы интеграла (int-improper) в журнал не пишутся
(define (int-finite? r)
  (let ((v (int-guard (lambda () (eval-num r))))) (and v (number? v))))

; INT.DEF3: atan(u), у которого u → ±∞ в точке p (нуль знаменателя — алгебраическое число, подстановка даёт 0/0): заменяется
; на ±π/2 (знак u — численно слева/справа от p); остальное — обычным пределом
(define (int-atan-blow e x p side)
  (cond ((not (op-expr? e)) e)
        ((and (equal? (car e) 'atan) (= (length e) 2))
         ; символьный конец (∫₀^a x²/√(a²−x²)): параметры — пробные положительные числа (соглашение «параметры
         ; положительны», условие записывает integrate); без этого предел давал atan(a/0) — деление на нуль в ответе
         (let* ((vals (map2 list (int-symbols (list '+ (cadr e) p) x) int-test-params))
                (sv (lambda (z) (foldl (lambda (acc pr) (replace-expr acc (car pr) (cadr pr))) z vals)))
                (pn (or (int-bound-num p) (int-guard (lambda () (let ((q (eval-num (sv p)))) (and (real-numeric? q) q))))))
                (h (if (equal? side 'minus) -1e-7 1e-7))
                (v (and pn (int-guard (lambda () (eval-num (sv (subst (list x (+ pn h)) (cadr e)))))))))
           (if (and v (number? v) (> (abs v) 1e4))
               (if (> v 0) '(* 1/2 pi) '(* -1/2 pi))
               e)))
        (else (cons (car e) (map (lambda (u) (int-atan-blow u x p side)) (cdr e))))))

; WRONG.3: квадратура tanh–sinh (двойная экспонента) — надёжна для интегрируемых особенностей на концах
; (1/√(1−x²) и т. п.), где панельная Гаусса–Лежандра систематически занижает. h = 0,125, |j| ≤ 24: 49 точек.
(define (int-quad-ts e x a b)
  (let* ((lo (int-bound-num a)) (hi (int-bound-num b)) (h 0.125) (n 24)
         (c (/ (+ lo hi) 2.0)) (r (/ (- hi lo) 2.0))
         (fn (definite::di-fun e x))
         (half-pi 1.5707963267948966))
    (let loop ((j (- 0 n)) (acc 0.0))
      (if (> j n)
          (* acc r h)
          (let* ((t (* j h)) (u (* half-pi (sinh t))) (cu (cosh u)) (th (tanh u)))
            (if (< (* cu cu) 1e-300)
                (loop (+ j 1) acc)
                (let ((v (int-guard (lambda () (fn (+ c (* r th)))))))
                  (loop (+ j 1)
                        (if (and v (number? v))
                            (+ acc (* (* half-pi (cosh t)) (/ v (* cu cu))))
                            acc)))))))))

; INT.DEF3: сверка значения v определённого интеграла с квадратурой Гаусса — Лежандра (панели 0,05); #t, если совпало с
; точностью 1e-6 или сверить нечем (границы не числа / a ≥ b)
; pts — точки возможного разрыва подынтегральной внутри (a, b): квадратура идёт по частям
(define (int-quad-agrees? e x a b v pts)
  (let ((lo (int-bound-num a)) (hi (int-bound-num b)) (vf (int-guard (lambda () (eval-num v)))))
    (cond ((not (and lo hi (< lo hi) (not (int-inf? a)) (not (int-inf? b)))) #t)
          ((not (and vf (number? vf))) #f)
          (else
           (let* ((h (definite::di-fun e x))
                  (ps (append (list (* 1.0 lo)) (map (lambda (p) (* 1.0 (int-bound-num p))) pts) (list (* 1.0 hi))))
                  ; WRONG.3: на длинном отрезке шаг 0,05 даёт десятки тысяч панелей (пример 460: 81 000);
                  ; не больше ~2000 панелей — иначе проверка сама становится таймаутом
                  (w (max 0.05 (/ (- hi lo) 2000.0)))
                  (q (int-guard (lambda ()
                                  (let loop ((ps ps) (acc 0.0))
                                    (if (null? (cdr ps)) acc (loop (cdr ps) (+ acc (definite::di-quad h (car ps) (cadr ps) w))))))))
                  (close? (lambda (q) (and q (number? q) (< (abs (- q vf)) (* 1e-6 (+ 1 (abs q))))))))
             (or (close? q)
                 ; панельная квадратура занижает у интегрируемой особенности на конце — tanh–sinh
                 (close? (int-guard (lambda () (int-quad-ts e x a b))))))))))

; WRONG.3: обязательная сверка определённого интеграла с квадратурой по ИСХОДНОЙ подынтегральной.
; Проверяется только вещественное числовое значение (символьные/комплексные ответы — как раньше): верная
; первообразная с неверной ветвью/разрывом на [a, b] даёт число, которое квадратура отвергает. Несверяемое
; значение (eval-num не дал числа) не отвергается — иначе пострадали бы ответы с параметрами.
(define (int-definite-value-ok? e x a b r pts)
  (if (int-unevaluated? r)
      #t
      (let ((vf (int-guard (lambda () (eval-num r)))))
        (or (not (real-numeric? vf))
            (not (= vf vf))                     ; NaN
            (int-quad-agrees? e x a b r pts)))))


(define (int-lim-end F x p side)
  (let* ((r0 (int-guard (lambda () (if (step-log-enabled?) (call-quietly (lambda () (limit F x p side))) (limit F x p side)))))
         ; limit вернул выражение с неопределённостью (0/0 в точных радикалах): повтор с atan(±∞)
         (r (if (and (contains-sym? F 'atan) (not (int-inf? p)) (or (not (int-lim-ok? r0)) (not (int-finite? r0))))
                (let* ((F2 (int-atan-blow F x p side))
                       (r2 (and (not (equal? F2 F))
                                (int-guard (lambda () (if (step-log-enabled?) (call-quietly (lambda () (limit F2 x p side))) (limit F2 x p side)))))))
                  (if (and r2 (int-lim-ok? r2) (int-finite? r2)) r2 r0))
                r0)))
    ; шаг PL: предел F с полилогарифмом на конце — подстановка (limit не знает polylog), см. ipl-endpoint
    (if (and (not (int-lim-ok? r)) (contains-sym? F 'polylog))
        (or (int-guard (lambda () (ipl-endpoint F x p side))) r)
        r)))
; есть ли в выражении 0 в отрицательной степени (деление на нуль)
(define (int-zero-div? e)
  (cond ((not (op-expr? e)) #f)
        ((and (equal? (car e) '^) (= (length e) 3) (equal? (cadr e) 0)
              (let ((k (caddr e))) (or (not (number? k)) (< k 0))))
         #t)
        (else (any? int-zero-div? (cdr e)))))
(define (int-lim-ok? r)(and r (not (equal? r 'undefined)) (not (and (op-expr? r) (equal? (car r) 'limit)))))
(define (int-neg-lim v) (if (int-inf? v) (if (equal? v 'inf) '-inf 'inf) (simplify (list '* -1 v))))

; F(hi) − F(lo) через пределы (hi — слева, lo — справа); нижняя граница больше верхней — меняем местами
; Расходящийся интеграл по конечному отрезку (особенность в конце) — невычисленная форма (#f)
(define (int-by-limits F x a b)
  (let* ((na (int-bound-num a)) (nb (int-bound-num b))
         (swap (and na nb (> na nb)))
         (lo (if swap b a)) (hi (if swap a b))
         (Fh (int-lim-end F x hi 'minus)) (Fl (int-lim-end F x lo 'plus)))
    (if (and (int-lim-ok? Fh) (int-lim-ok? Fl))
        (let ((d (lim-add Fh (int-neg-lim Fl))))
          (cond ((not d) #f)
                ((int-bad-log? d) #f)
                ; деление на нуль в значении (0^(−k)) — не ответ
                ((int-zero-div? d) #f)
                ((and (int-inf? d) (not (int-inf? a)) (not (int-inf? b))) #f)
                (else (if swap (int-neg-lim d) d))))
        #f)))

; INT.SF3: S(0) = C(0) = 0 (правил нуля у fresnel_s/fresnel_c в simplify нет — словарь шагов закрыт): после подстановки
; концов в определённом интеграле голова от нуля заменяется нулём и значение пересчитывается
(define (int-fresnel-zero e)
  (cond ((not (pair? e)) e)
        ((and (member? (car e) '(fresnel_s fresnel_c)) (equal? (cdr e) '(0))) 0)
        (else (map int-fresnel-zero e))))
(define (int-simplify-ends r)
  (if (or (contains-sym? r 'fresnel_s) (contains-sym? r 'fresnel_c)) (simplify (int-fresnel-zero r)) r))

(define (int-direct F e x a b)
  (let ((r (int-guard (lambda ()
                        (int-simplify-ends
                         (simplify (list '+ (subst (list '= x b) F)
                                         (list '* -1 (subst (list '= x a) F)))))))))
    (and r (not (int-bad-log? r)) (int-endpoints-continuous? F x a b) r)))

; Подстановка F(b) − F(a) верна, только если F в концах равна своему одностороннему пределу. Ответ вида
; √(1−x²)·√(1+x²/(1−x²))·asin x (на (−1, 1) это asin x) при x = 1 даёт 0·∞ → 0, а предел — π/2: ∫₋₁¹ √(1+x²/(1−x²)) dx
; получался 0 вместо π. Проверка: значение подстановкой против значения чуть внутри отрезка; расхождение → #f
; (тогда работают пределы первообразной). Нечисловые концы/значения — без проверки (как раньше).
(define (int-endpoints-continuous? F x a b)
  (let ((an (int-bound-num a)) (bn (int-bound-num b)))
    (or (not (and an bn (not (int-inf? a)) (not (int-inf? b)) (< an bn)))
        (let ((close? (lambda (p q)
                        (let ((v0 (int-guard (lambda () (eval-num (subst (list '= x p) F)))))
                              (v1 (int-guard (lambda () (eval-num (subst (list '= x q) F))))))
                          (or (not (and v0 v1 (number? v0) (number? v1)))
                              (< (abs (- v0 v1)) (* 1e-3 (+ 1 (abs v0)))))))))
          (and (close? a (+ an 1e-9)) (close? b (- bn 1e-9)))))))

; ---------- первообразная с суммой по корням (root-sum): определённый интеграл F(b) − F(a) ----------
; Σ α·log S(α, x) — комплексные логарифмы главной ветви; разность F(b) − F(a) верна, лишь если путь x ∈ [a, b] не пересекает
; разрез (отрицательную полуось) для каждого корня α. Если коэффициенты S при x^k (k ≥ 1) от t не зависят (например S = x + c(t),
; x² − 12t), то Im S(α, x) — константа ≠ 0 для невещественных α (для вещественных α особенность — нуль знаменателя, её
; отсекает проверка особенностей) — безопасно. Иначе, при числовых Q и границах, непрерывность Im(log S(α, x)) проверяется
; по 200 точкам; в прочих случаях — невычисленная форма.

(define (int-log-args e)
  (cond ((not (op-expr? e)) '())
        ((and (equal? (car e) 'log) (= (length e) 2)) (cons (cadr e) (int-log-args (cadr e))))
        (else (append-map int-log-args (cdr e)))))

(define (int-rootsums e)
  (cond ((not (op-expr? e)) '())
        ((equal? (car e) 'root-sum) (list e))
        (else (append-map int-rootsums (cdr e)))))

; мнимая часть результата eval-num: число, (+ re (* im %i)) или (* im %i)
(define (int-imag-of z)
  (cond ((not (list? z)) 0)
        ((equal? (car z) '*) (cadr z))
        ((equal? (car z) '+) (int-imag-of (caddr z)))
        (else 0)))

; мнимый коэффициент значения eval-num, если он выделяется в простой форме (* im %i) | (+ re (* im %i)); иначе #f
(define (int-imag-part z)
  (cond ((and (op-expr? z) (equal? (car z) '*) (= (length z) 3)
              (equal? (caddr z) '%i) (real-numeric? (cadr z)))
         (cadr z))
        ((and (op-expr? z) (equal? (car z) '+) (= (length z) 3)
              (op-expr? (caddr z)) (equal? (car (caddr z)) '*) (= (length (caddr z)) 3)
              (equal? (caddr (caddr z)) '%i) (real-numeric? (cadr (caddr z))))
         (cadr (caddr z)))
        (else #f)))

; значение численно комплексное с ЗАМЕТНОЙ мнимой частью. Малый мнимый остаток округления комплексностью не считаем:
; в WASM Math.Log/Math.Atan2 отличаются от настольных на 1 ulp, и мнимые части сопряжённых слагаемых суммы по корням
; не сокращаются точно (5e-17 вместо 0), из-за чего верный вещественный ответ отбрасывался как комплексный
; ответ r комплексен в точке вещественной оси, где ответ F вещественен (параметров нет — иначе не проверяем);
; для полилогарифмического ответа (класс LW.PL) точки, где само f комплексно (ветвь log/sqrt вне вещественной области),
; не в счёт — там и Li₂ принимает комплексные значения (у прочих спецфункций запрет прежний)
(define (int-rubi-loses-realness? r F x f)
  (let ((pl (contains-sym? r 'polylog)))
    (and (null? (int-symbols r x))
         (any? (lambda (p)
                 (let ((vF (try (eval-num (replace-expr F x p)) (lambda (er) #f)))
                       (vr (try (eval-num (replace-expr r x p)) (lambda (er) #f)))
                       (vf (and f (try (eval-num (replace-expr f x p)) (lambda (er) #f)))))
                   (and vF vr
                        (or (not pl) (not vf) (not (int-complex-valued? vf)))
                        (not (int-complex-valued? vF)) (int-complex-valued? vr))))
               '(-5/2 -7/10 3/10 11/10 37/10)))))

(define (int-complex-valued? r)
  (let* ((z (try (eval-num r) (lambda (er) 0)))
         (im (int-imag-part z))
         (m (try (num-abs z) (lambda (er) #f))))
    (cond ((not (contains-sym? z '%i)) #f)
          ((not im) #t)                     ; форма не разобрана — считаем комплексным (осторожно)
          ((not m) #t)
          (else (>= (abs im) (* 1e-12 (+ 1 m)))))))   ; замечание ревью: порог — шум округления (~1e-16), не 1e-6

; Im S(α, x) постоянна по x: все коэффициенты при x^k, k ≥ 1, не зависят от t (вещественны)
(define (int-rs-const-im? u tv x)
  (let* ((tg (together u)) (n (numer tg)) (dn (denom tg)))
    (and (x-free? dn x) (polynomial? n x)
         (every? (lambda (k) (x-free? (together (list '/ (coeff n x k) dn)) tv))
                 (map (lambda (k) (+ k 1)) (range (degree n x)))))))

(define (int-rs-arg-ok? u tv Q x na nb)
  (or (int-rs-const-im? u tv x)
      (and na nb (numeric-poly? Q tv)
           (every? (lambda (r)
                     (let ((vals (map (lambda (j)
                                        (int-imag-of (eval-num (list 'log (replace-expr (replace-expr u tv r) x
                                                                                       (+ na (* (- nb na) (/ j 200.0))))))))
                                      (range 201))))
                       (every? (lambda (pr) (< (abs (- (car pr) (cadr pr))) 3.0))
                               (map2 list (take vals 200) (cdr vals)))))
                   (nroots Q tv)))))

(define (int-rootsum-ok? F x a b)
  (let ((na (if (int-inf? a) #f (int-num a))) (nb (if (int-inf? b) #f (int-num b))))
    (every? (lambda (rs)
              (every? (lambda (u) (int-rs-arg-ok? u (cadr rs) (caddr rs) x na nb))
                      (int-log-args (nth rs 3))))
            (int-rootsums F))))

; Шаг S.3: определённый интеграл — рамка int-definite: первообразная (рамка integration), затем подстановка пределов
; (int-limits: F(b) − F(a)) либо пределы первообразной (int-improper); невычисленная форма — рамка отбрасывается
(define (int-unevaluated? v) (and (op-expr? v) (equal? (car v) 'integrate)))

(define (int-direct-step F e x a b)
  (with-step ('int-limits "Подстановка пределов: F(b) − F(a)"
              (list '+ (replace-expr F x b) (list '* -1 (replace-expr F x a)))
              :comment "формула Ньютона–Лейбница: ∫_a^b f dx = F(b) − F(a)")
    (int-direct F e x a b)))

(define (int-limits-step F x a b)
  (with-step ('int-improper "Несобственный интеграл: пределы первообразной"
              (list '+ (list 'limit F x b) (list '* -1 (list 'limit F x a)))
              :comment "∫_a^b f dx = lim F(x) при x → b − lim F(x) при x → a (с односторонними пределами у особых точек)")
    (int-by-limits F x a b)))

; INT.DEF2: первообразная с функциями, дающими скачок/деление на нуль (atan, tan, …) — проверяется на разрывы внутри [a, b]
(define (int-jump-gate? F a b)
  (and (not (int-inf? a)) (not (int-inf? b))
       (any? (lambda (h) (contains-sym? F h)) '(atan acot tan cot sec csc))))

; сумма односторонних пределов по частям [a, p1], [p1, p2], …, [pn, b]: F — первообразная на каждой открытой части
(define (int-jump-sum F x a b pts)
  (with-step ('int-improper "Несобственный интеграл: пределы первообразной"
              (list '+ (list 'limit F x b) (list '* -1 (list 'limit F x a)))
              :comment "первообразная разрывна внутри отрезка: отрезок разбит в точках разрыва, на каждой части — односторонние пределы")
    (let loop ((ps (append (list a) pts (list b))) (acc 0))
      (if (null? (cdr ps))
          (simplify acc)
          (let ((v (int-by-limits F x (car ps) (cadr ps))))
            (and v (not (int-inf? v)) (not (int-bad-log? v)) (int-finite? v)
                 (loop (cdr ps) (+ acc v))))))))

; MIT.BEE.OFF: F с log(u(x)) → F с log|u(x)| (вещественная первообразная, d/dx log|u| = u'/u = d/dx log u). Только для вещественной
; подынтегральной и F без мнимых/root-sum; нет логарифмов с x — #f (замены нет)
(define (int-abs-logs t x)
  (cond ((not (pair? t)) t)
        ((and (equal? (car t) 'log) (= (length t) 2) (not (x-free? (cadr t) x)))
         (if (and (pair? (cadr t)) (equal? (car (cadr t)) 'abs)) t (list 'log (list 'abs (cadr t)))))
        (else (cons (car t) (map (lambda (s) (int-abs-logs s x)) (cdr t))))))
(define (int-real-logs F e x)
  (and (not (contains-sym? e '%i)) (not (contains-sym? F '%i)) (not (contains-sym? F 'root-sum))
       (contains-sym? F 'log)
       (let ((F2 (int-abs-logs F x)))
         (and (not (equal? F2 F)) F2))))

(define (int-definite-core e x a b)
  (let* ((F (begin (int-guard (lambda () (risch::rs-tan-flag-clear!))) (int-antiderivative e x)))
         (tanf (and F (int-guard (lambda () (risch::rs-tan-flag?)))))
         (gate (and F (not (int-has-integrate? F)) (int-jump-gate? F a b)))
         (pts (if gate (or (int-guard (lambda () (definite::definite-split-points F x a b))) '()) '()))
         ; (Ньютон — Лейбниц) первообразная годна, если непрерывна на [a, b]: closed — подстановка, open — пределы
         (cont (and F (not (int-has-integrate? F)) (or tanf gate) (null? pts)
                    (int-guard (lambda () (definite::definite-continuous? F x a b))))))
    (cond ((not F) (int-unevaluated e x (list a b)))
          ((int-has-integrate? F) (int-unevaluated e x (list a b)))
          ; INT.DEF2: разрыв первообразной внутри отрезка — разбиение и односторонние пределы (иначе скачок теряется)
          ((and (pair? pts) (not (int-guard (lambda () (int-singular-inside? e x a b)))))
           ; ложный ответ хуже отказа: сумма по частям сверяется с квадратурой (#f — несовпадение → невычисленная форма)
           (let ((v (int-guard (lambda () (int-jump-sum F x a b pts)))))
             (if (and v (int-quad-agrees? e x a b v pts))
                 v
                 (int-unevaluated e x (list a b)))))
          ; 21k″: первообразная через tan(w) разрывна — подстановка пределов может дать неверное число
          ((and tanf (not cont)) (int-unevaluated e x (list a b)))
          ((not (int-guard (lambda () (int-rootsum-ok? F x a b)))) (int-unevaluated e x (list a b)))
          ((int-guard (lambda () (int-singular-inside? e x a b))) (int-unevaluated e x (list a b)))
          (else
           (or (and (not (int-inf? a)) (not (int-inf? b)) (not (equal? cont 'open))
                    (not (int-guard (lambda () (int-singular? e x a b))))
                    (int-direct-step F e x a b))
               (int-limits-step F x a b)
               ; MIT.BEE.OFF: log(u) от отрицательного вещественного u на отрезке — первообразная log|u| (производная та же)
               (let ((F2 (int-real-logs F e x)))
                 (and F2
                      (or (and (not (int-inf? a)) (not (int-inf? b)) (not (equal? cont 'open))
                               (not (int-guard (lambda () (int-singular? e x a b))))
                               (int-direct-step F2 e x a b))
                          (int-limits-step F2 x a b))))
               (int-unevaluated e x (list a b)))))))

; классический путь: первообразная + подстановка пределов / пределы первообразной (его же зовёт definite как запасной)
(define (int-definite-classic e x a b)
  (if (step-log-enabled?) (set! int-avoid (cons x (int-symbols e x))))
  (let ((r (with-step ('int-definite "Определённый интеграл" (int-form-def e x a b)
                       :comment "∫_a^b f dx = F(b) − F(a), где F — первообразная f" :after int-p)
             (let ((v (int-definite-core e x a b))) (and (not (int-unevaluated? v)) v)))))
    (or r (int-unevaluated e x (list a b)))))

; DI.3: модуль definite — бесконечные пределы (сначала он), особенность внутри промежутка / отказ первообразной (после классики).
; (divergent …) → невычисленная форма + условие (divergent форма причина) (MCP: статус unknown, note «интеграл расходится»);
; unknown → классический результат / невычисленная форма. Рекурсии нет: definite зовёт (integrate f x a b 'classic).
(define (int-definite-new e x a b)
  (let ((v (int-guard (lambda () (definite-integral e x a b)))))
    (cond ((not v) #f)
          ((equal? v 'unknown) #f)
          ((and (pair? v) (equal? (car v) 'divergent))
           ; расходимость к ±∞ классика отдаёт значением inf/-inf (прежнее поведение: ∫₁^∞ 1/x = inf) — оно сохранено
           (let ((c (int-definite-classic e x a b)))
             (if (member? c '(inf -inf))
                 c
                 (let ((u (int-unevaluated e x (list a b))))
                   (record-condition (list 'divergent u (cadr v)) (string-append "интеграл расходится: " (cadr v)))
                   u))))
          (else v))))

; особые точки: шаги пробных пределов пишутся лишь при успехе (значение); пусто / unknown / divergent — рамка отброшена
(define (int-scan e x a b)
  (let ((res #f))
    (with-step ('int-scan "Особые точки внутри отрезка" (int-form-def e x a b)
                :comment "нули знаменателя, ветви log и степеней; интегрируемые — разбиение отрезка")
      (set! res (int-guard (lambda () (definite-interior e x a b))))
      (and res (not (equal? res 'unknown)) (not (and (pair? res) (equal? (car res) 'divergent))) res))
    res))

;; DEFINT (перенесён из ветки ds/DEFINT, только первый механизм): нет элементарной первообразной — пробуем
;; risch-special (сам проверяет производную) и подставляем пределы. Только конечные пределы и без особых точек
;; внутри отрезка; расходящееся не подменяется. Численный интервал как ответ integrate НЕ возвращается
;; (для гарантированного числа — certified_integral).
(define (int-definite-special e x a b)
  (and (not (int-inf? a)) (not (int-inf? b))
       (not (int-guard (lambda () (int-singular-inside? e x a b))))
       (not (int-guard (lambda () (int-singular? e x a b))))
       (let ((G (int-guard (lambda () (risch-special e x)))))
         (and G
              (not (int-has-integrate? G))
              ; INT.DEF3: G с atan/tan разрывна внутри отрезка — подстановка теряет скачок (∫₀^π dx/(1+sin²x) = 0): отказ
              (or (not (int-jump-gate? G a b))
                  (null? (or (int-guard (lambda () (definite::definite-split-points G x a b))) '())))
              ; подстановка, а если G в конце разрывна (0·∞ и т. п., int-endpoints-continuous?) — пределы первообразной
              (let ((v (or (int-guard (lambda () (int-direct-step G e x a b)))
                           (int-guard (lambda () (int-limits-step G x a b))))))
                (and v
                     (not (int-unevaluated? v))
                     (or (not (int-jump-gate? G a b))
                         (int-quad-agrees? e x a b v (quote ())))
                     (or (contains-sym? e '%i) (not (int-complex-valued? v)))
                     v))))))

;; Шаг CA.b: запасной путь для (−inf, inf) и (0, inf) — Жордан / замочная скважина (complex-analysis); ответ только после
;; численной сверки (definite-by-residues), полюса на вещественной оси без устранимости (главное значение) → #f
;; Шаг CA.c: ещё (−inf, 0) и период тригонометрии ([0, 2π], [−π, π], [0, π] при чётности) — те же правила: ответ только после сверки
(define (int-definite-residues e x a b)
  (and (or (and (equal? a '-inf) (equal? b 'inf)) (and (equal? a 0) (equal? b 'inf)) (and (equal? a '-inf) (equal? b 0))
           (and (not (int-inf? a)) (not (int-inf? b))))
       (let ((v (int-guard (lambda () (definite-by-residues e x a b)))))
         (and v (not (equal? v 'unknown)) v))))

; DEF.PARAM: последняя ступень определённого интеграла — дифференцирование по параметру (lib/definite-param.lisp;
; ответ только после сверки с квадратурой). Зовётся из int-definite-nofloor после int-dimensional-step, лишь когда весь прежний путь оставил
; невычисленную форму (в т. ч. после отказа от значения с 0^(−k)) и расходимость не доказана; вложенные integrate
; внутри ступени её не повторяют.
(define (int-definite-param-stage e x a b r)
  (if (and (int-unevaluated? r)
           (not (let ((cv (int-guard (lambda () (definite-convergence e x a b))))) (and (pair? cv) (equal? (car cv) 'divergent)))))
      (let ((v (int-guard (lambda () (definite-param e x a b)))))
        (if v
            (begin
              (if (step-log-enabled?)
                  (record-step 'di-method "Выбор метода" "приём Фейнмана (дифференцирование по параметру)"
                               (list 'integral e x a b) v 'main))
              v)
            r))
      r))

(define (int-definite-raw e x a b)
  (let ((r (int-definite-raw1 e x a b)))
    (if (and (not (int-inf? a)) (not (int-inf? b)) (int-unevaluated? r))
        (or (int-definite-residues e x a b) r)
        (if (and (not (int-inf? a)) (not (int-inf? b))
                 (not (int-guard (lambda ()
                                   (let ((pts (try (definite::definite-split-points e x a b) (lambda (err) '()))))
                                     (int-definite-value-ok? e x a b r (if (pair? pts) pts '())))))))
            (int-unevaluated e x (list a b))
            r))))

(define (int-definite-raw1 e x a b)
  (if (or (int-inf? a) (int-inf? b))
      ; доказанно сходящийся (definite-convergence = convergent: абсолютно, без особенностей) — классика даёт верное значение
      ; пределами первообразной (и шаги int-improper); иначе (условная сходимость, параметры, расходимость) — definite первым
      (let ((r (if (equal? (int-guard (lambda () (definite-convergence e x a b))) 'convergent)
                   (let ((r0 (int-definite-classic e x a b)))
                     (if (int-unevaluated? r0) (or (int-definite-new e x a b) r0) r0))
                   (or (int-definite-new e x a b) (int-definite-classic e x a b)))))
        (if (int-unevaluated? r) (or (int-definite-residues e x a b) r) r))
      ; DI.4: сначала особые точки внутри отрезка (тригонометрия, ветви, нули знаменателя): без них — классика
      (let ((sp (int-scan e x a b)))
        (cond ((not sp)
               (let ((r (int-definite-classic e x a b)))
                 (cond ((int-unevaluated? r)
                        (or (int-definite-new e x a b)
                            ; элементарной первообразной нет — форма со специальными функциями (li, Ei, erf, Si, Ci)
                            (int-definite-special e x a b)
                            r))
                       ; вещественная подынтегральная, а значение комплексное (главная ветвь (-1)^{2/3} и т. п.) — не значение
                       ((and (not (contains-sym? e '%i)) (int-complex-valued? r))
                        (int-unevaluated e x (list a b)))
                       (else r))))
              ((equal? sp 'unknown) (int-unevaluated e x (list a b)))
              ((and (pair? sp) (equal? (car sp) 'divergent))
               (let ((u (int-unevaluated e x (list a b))))
                 (record-condition (list 'divergent u (cadr sp)) (string-append "интеграл расходится: " (cadr sp)))
                 u))
              (else sp)))))

; Q.1: в определённых интегралах шаг отказа Риша не пишется (свои рамки int-definite/int-limits)
(define (int-definite e x a b)
  ; INT.FLOOR: floor/ceiling в подынтегральной — разбиение по точкам скачков (floor.lisp); при отказе — невычисленная форма
  (let ((kv (or (int-guard (lambda () (tp-try e x a b)))     ; MIT.BEE.OFF: sin^p·cos^q между кратными π/2 (trigpow.lisp)
                (int-guard (lambda () (kg-try e x a b))))))  ; MIT.BEE.OFF: f(x) + f∘φ(x) = const (king.lisp)
    (cond (kv kv)
          ((ifl-has? e) (ifl-definite e x a b))
          ; MIT.BEE.OFF: abs — разбиение по нулям аргумента (pwabs.lisp); отказ — прежний путь
          ((pw-has? e) (let ((r (pw-definite e x a b))) (if (int-unevaluated? r) (int-definite-nofloor e x a b) r)))
          (else (int-definite-nofloor e x a b)))))

(define (int-definite-nofloor e x a b)
  (let ((old int-no-refusal-steps))
    (set! int-no-refusal-steps #t)
    ; значение с делением на нуль (0^(−k), например atan(a/0) из подстановки) — не ответ: невычисленная форма
    (unwind-protect (int-definite-param-stage
                     e x a b
                     (int-dimensional-step e x a b (let ((r (int-definite-raw e x a b)))
                                                     (if (int-zero-div? r) (list 'integrate e x a b) r))))
                    (set! int-no-refusal-steps old))))

(define (int-parse-args e more)
  (if (and (symbol? e) (not (null? more)) (not (symbol? (car more))))
      (cons (car more) (cons e (cdr more)))
      (cons e more)))

; Запасная ступень каскада: правила Rubi (модуль rubi, грузится после integrate — вызов по имени во время работы).
; Только неопределённый интеграл, только когда весь каскад ничего не вернул. Порядок: каскад, доказательство Риша, потом Rubi.
; RUBI.6.5: Rubi зовётся и после доказанной неэлементарности (решение пользователя: ответ через спецфункции лучше, чем «не берётся»):
;  — ответ со спецфункцией (₂F₁, AppellF1, erf, Ei, эллиптические, ...) — обычный ответ: условие risch-nonelementary снимается
;    (иначе статус остался бы «неэлементарен»), в шагах — «элементарной первообразной нет (Риш) → ответ через спецфункции (Rubi)»;
;  — элементарный ответ при доказанной неэлементарности — противоречие: ответ (он прошёл int-check) возвращается, но пишется
;    условие-дефект risch-rubi-conflict.
; Бюджет — свой (int-rubi-time-limit; для доказанной неэлементарности int-rubi-ne-time-limit), сверх int-time-limit каскада.
; Ответ проходит int-check по исходной переменной внутри rubi-integrate (запасные проверки с AppellF1/₂F₁ — только для ответов с ними).
; int-rubi-on-nonelementary — #f отключает Rubi после доказанной неэлементарности (прежнее поведение).
(define int-rubi-time-limit 6)
(define int-rubi-ne-time-limit 6)
(define int-rubi-enabled #t)
(define int-rubi-on-nonelementary #t)

; Помощники для тестов: ответ Rubi зависит от бюджета времени, тесты «нет ответа» / «неэлементарно» / «два вызова равны» от него плавают.
; (without-rubi thunk) — thunk без запасной ступени Rubi; (without-rubi-after-proof thunk) — Rubi не зовётся только после доказанной
; неэлементарности. Флаги восстанавливаются даже при ошибке.
(define (without-rubi thunk)
  (let ((old int-rubi-enabled))
    (set! int-rubi-enabled #f)
    (unwind-protect (thunk) (set! int-rubi-enabled old))))
(define (without-rubi-after-proof thunk)
  (let ((old int-rubi-on-nonelementary))
    (set! int-rubi-on-nonelementary #f)
    (unwind-protect (thunk) (set! int-rubi-on-nonelementary old))))

(define int-special-heads
  '(hypergeometric-2f1 hypergeometric_pfq appell-f1 erf erfc erfi Ei li Si Ci Shi Chi fresnel_s fresnel_c
    elliptic-f elliptic-e elliptic-pi elliptic-k elliptic-ec polylog lambert_w gamma-inc gamma_incomplete
    exp_integral_e exp_integral_ei log_integral sin_integral cos_integral sinh_integral cosh_integral log_gamma poly_gamma))
(define (int-has-special? e)
  (and (pair? e)
       (or (and (symbol? (car e)) (member? (car e) int-special-heads))
           ; RUBI.CH2: неполная гамма Γ(a, z) — тоже спецфункция: ответы правил 2.1/2.2 отдают (gamma m+1 z),
           ; и ответ через неё не «элементарная первообразная при доказанной неэлементарности»
           ; (∫dx/ln x = −Γ(0, −ln x)); без этой ветви писалось ложное условие risch-rubi-conflict.
           (and (equal? (car e) 'gamma) (= (length e) 3))
           (any? int-has-special? (cdr e)))))

; доказана ли неэлементарность f (рамка, условие или таблица Риша)
(define (int-ne-proved? f x)
  (or int-none-proved
      int-refusal-kept
      ; отказ записан условием risch-nonelementary (Чебышёв, алгебраика, эллиптика, смешанный случай)
      (int-guard-raw (lambda () (int-none-cond? (int-norm f) x)))
      ; отказ Риша (таблица) — в том числе доказанный предпроверкой
      (int-guard-raw (lambda () (risch::rs-ne-known? (int-norm f) x)))))

; снять условия risch-nonelementary (остальные условия остаются в прежнем порядке)
(define (int-drop-ne-conditions)
  (let ((cs (conditions)))
    (if (any? (lambda (c) (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary))) cs)
        (begin (conditions-clear)
               (for-each (lambda (c)
                           (if (not (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary)))
                               (record-condition (car c) (cadr c))))
                         cs)))))

; INT.SF2: головы Rubi sin_integral/cos_integral/sinh_integral/cosh_integral — в ответе integrate канонические Si/Ci/Shi/Chi
; (их знают печать, LaTeX, таблица Риша и прежние тесты); значения и производные у обоих имён одни и те же
(define int-sf-head-alist '((sin_integral . Si) (cos_integral . Ci) (sinh_integral . Shi) (cosh_integral . Chi)))
(define (int-sf-canon e)
  (if (not (pair? e))
      e
      (let ((h (and (symbol? (car e)) (assoc (car e) int-sf-head-alist))))
        (cons (cond (h (cdr h)) ((pair? (car e)) (int-sf-canon (car e))) (else (car e)))
              (map int-sf-canon (cdr e))))))
; STEPS.LIMIT.2: бюджет Rubi каскада в шагах (детерминированный, не зависит от нагрузки машины). #f (умолчание) — только
; часы int-rubi-time-limit, как раньше. Число — шагов на вызов Rubi при «обычном» лимите int-rubi-time-limit (для другого лимита
; пропорционально: вложенный вызов, доказанная неэлементарность), часы становятся потолком от зависаний
; int-rubi-time-ceiling (#f — в 5 раз больше лимита вызова). Пороги — research/tests/STEPS-LIMIT.md.
; Решение пользователя 2026-12-03: включено — 100 млн шагов (замер STEPS.LIMIT.2: 96 млн, округлено), потолок 30 с.
(define int-rubi-step-limit 100000000)
(define int-rubi-time-ceiling 30)
(define (int-rubi-steps-for limit)
  (and int-rubi-step-limit (* int-rubi-step-limit (/ limit int-rubi-time-limit))))
(define (int-rubi-within f x limit)
  (if int-rubi-step-limit
      (rubi-integrate-within-steps f x (or int-rubi-time-ceiling (* 5 limit)) (int-rubi-steps-for limit))
      (rubi-integrate-within f x limit)))
(define (int-rubi-call-raw f x limit)
  (let ((r (int-rubi-within f x limit)))
    (and r (int-sf-canon (int-sf-prefer-table r f x)))))

; RUBI.STEPS: при включённом журнале шаги правил (рамки rubi-step движка) собираются отдельно и переносятся в журнал только
; при ответе — без неудачных попыток: правила с отказом (rubi-no-rule/unknown/…) и с ответом, отвергнутым проверкой, не показываются
; (движок пишет рамку до проверки; отвергнутые ответы — rubi::*rubi-rejected*). Цепочка длиннее int-rubi-steps-cap правил
; сжимается в одну запись «ещё N правил: #a ×k, …». Без журнала — прямой вызов (ни времени, ни поведения не меняется).
(define int-rubi-steps-cap 40)
(define int-rs-left 0)
(define int-rs-omit '())

(define (int-rubi-call f x limit)
  (if (not (step-log-enabled?))
      (int-rubi-call-raw f x limit)
      (begin
        (set! rubi::*rubi-rejected* '())
        (let ((cap (capture-step-log (lambda () (int-rubi-call-raw f x limit)))))
          (set! int-rs-left int-rubi-steps-cap)
          (set! int-rs-omit '())
          (set! int-rs-var x)
          (for-each int-rs-replay-one (cadr cap))
          (int-rs-flush-omitted)
          (set! rubi::*rubi-rejected* '())
          (car cap)))))

(define (int-rs-rule? st) (equal? (nth st 0) 'rubi-step))

(define (int-rs-failed? st)
  (and (int-rs-rule? st)
       (let ((title (nth st 1)) (a (nth st 4)))
         (or (and (symbol? a) (member? a '(rubi-no-rule unknown unintegrable rubi-eval-error complex-infi)))
             (and (pair? a) (rubi::rubi-tainted? a))
             (any? (lambda (rj) (and (equal? (cdr rj) a)
                                     (or (equal? (car rj) title) (equal? (string-append "Rubi " (car rj)) title))))
                   rubi::*rubi-rejected*)))))

; «Rubi 1.2.1.2 #93» → пояснение со ссылкой на источник: раздел и номер правила в его файле
(define (int-rs-comment title)
  "правило таблицы Rubi (порядок правил — как в источнике); «стало» — результат правила с уже найденными вложенными интегралами")

(define (int-rs-omit-node! st)
  (if (int-rs-rule? st)
      (set! int-rs-omit
            (if (assoc (nth st 1) int-rs-omit)
                (map (lambda (p) (if (equal? (car p) (nth st 1)) (cons (car p) (+ (cdr p) 1)) p)) int-rs-omit)
                (append int-rs-omit (list (cons (nth st 1) 1))))))
  (for-each int-rs-omit-node! (nth st 6)))

(define (int-rs-flush-omitted)
  (if (pair? int-rs-omit)
      (record-step 'rubi-omitted
                   (string-append "Rubi: ещё " (to-string (foldl (lambda (acc p) (+ acc (cdr p))) 0 int-rs-omit)) " правил")
                   (string-join (map (lambda (p) (string-append (nth (string-split (car p) " ") 2)
                                                                " раздела " (nth (string-split (car p) " ") 1)
                                                                (if (> (cdr p) 1) (string-append " ×" (to-string (cdr p))) "")))
                                     int-rs-omit)
                                ", ")
                   "" "" 'detail)))

; «до»/«после» правила — во внутренней записи движка (E как символ, эллиптические функции с параметром m, переменная x):
; те же возвраты, что делает rubi-integrate* с ответом (rubi-restore-e, rubi-fold-log-e, rubi-ell-convert), и имя переменной вызова
(define int-rs-var 'x)
(define (int-rs-out e)
  (let ((r1 (rubi::rubi-fold-log-e (rubi::rubi-restore-e e))))
    (if (rubi::rubi-has-ell? r1) (rubi::rubi-ell-convert r1) r1)))
(define (int-rs-fix e)
  (let ((o (try (int-rs-out e) (lambda (err) e))))
    (if (equal? int-rs-var 'x) o (try (rubi::rubi-rename o (list (cons 'x int-rs-var))) (lambda (err) o)))))
(define (int-rs-fix-before b)
  (if (and (pair? b) (= (length b) 2) (symbol? (car b)))
      (list (string->symbol (string-append "int/d" (to-string int-rs-var))) (int-rs-fix (cadr b)))
      b))

(define (int-rs-replay-one st)
  (cond ((int-rs-failed? st) #f)
        ; не рамка правила (проверки int-check — differentiation, внутренние решатели движка): сама в журнал не идёт,
        ; правила Rubi внутри неё поднимаются на уровень выше
        ((not (int-rs-rule? st)) (for-each int-rs-replay-one (nth st 6)))
        ((<= int-rs-left 0) (int-rs-omit-node! st))
        (else
         (set! int-rs-left (- int-rs-left 1))
         ; пояснение «что такое шаг rubi-step» — только у первого правила вызова (на каждом оно только шумит)
         (let ((cm (if (= int-rs-left (- int-rubi-steps-cap 1)) (int-rs-comment (nth st 1)) ""))
               (b (int-rs-fix-before (nth st 3))) (a (int-rs-fix (nth st 4))))
           (if (null? (nth st 6))
               (record-step (nth st 0) (nth st 1) cm b a (nth st 5))
               (call-with-step (nth st 0) (nth st 1) b
                               (lambda () (for-each int-rs-replay-one (nth st 6)) a)
                               cm (nth st 5)))))))
; ответ Rubi в комплексной записи (%i, e^(±iπ/2)·Γ(0, ±i·u) вместо Ci/Si) — если таблица спецфункций Риша (Ei, li, Si, Ci)
; даёт вещественный ответ на ту же задачу и он проходит int-check, берётся он (∫cos 3x/x = Ci(3x), а не сумма Γ(0, ±3ix))
(define (int-sf-prefer-table r f x)
  (if (and (pair? r) (contains-sym? r '%i))
      (let ((m (int-guard-raw (lambda () (simplify (risch::sp-replace (list 'integrate f x) x))))))
        (if (and m (not (int-has-integrate? m)) (not (contains-sym? m '%i))
                 (int-guard-raw (lambda () (int-check m f x))))
            m
            r))
      r))

; SPEED.CASCADE: потолок запасного Rubi в работе — 4/3 лимита (8 номинальных секунд при 6), потолок часов ×1,25 (10 с). Профиль r251
; (579 TIMEOUT, ступень «rubi-fb»): с ответом — не дольше 7,6 с по часам, без ответа до 19,9 с (шаги Rubi — не вся работа: F#-алгебра
; в шагах не учитывается, часы-потолок int-rubi-time-ceiling = 30 с); потолок в работе от нагрузки не зависит.
(define int-rubi-cap-factor 4/3)
(define int-rubi-cap-wall-factor 1.25)
; Холодный процесс (правила Rubi ещё не загружены): загрузка — разовая плата процесса и в потолок не входит (на Debug, ≈ 5 раз
; медленнее, она одна занимала 10+ с: вложенный integrate внутри Блейка терял ответ, blake-auto/x⁶−1), вызов — как прежде.
(define (int-rubi-capped f x limit)
  (if (not (rubi::rubi-rules-loaded?))
      (int-rubi-call f x limit)
      (let ((v (int-call-with-budget-f (* int-rubi-cap-factor limit) int-rubi-cap-wall-factor
                                       (lambda () (int-rubi-call f x limit)))))
        (and (pair? v) (equal? (car v) 'ok) (cadr v)))))

(define (int-rubi-fallback f x)
  (and int-rubi-enabled
       (let* ((proved (int-ne-proved? f x)))
         (and (or int-rubi-on-nonelementary (not proved))
              (let ((r (with-step ('rubi "Правила Rubi" (int-form f x)
                                         :comment "запасная стратегия: поиск правила интегрирования по таблице Rubi, ответ проверен дифференцированием"
                                         :after (lambda (v) (if v (int-p v) "")))
                         (int-guard-raw (lambda () (int-rubi-capped f x (if proved int-rubi-ne-time-limit int-rubi-time-limit)))))))
                (and r (not (equal? r 'unknown)) (not (int-has-integrate? r))
                     (begin (if proved (int-rubi-after-proof f x r)) r)))))))

; INT.SF2: частичный ответ каскада F (в нём (integrate g x)) — Rubi с полным ответом через спецфункции (Γ(a, z), Ei, erfi, Shi/Chi, ₂F₁)
; заменяет его: ответ уже проверен int-check и численно (rubi-integrate*), здесь добавлено только условие вещественности.
; Неудача Rubi частичный ответ не трогает. int-rubi-complete-on = #f — прежнее поведение.
(define int-rubi-complete-on #t)
(define (int-rubi-complete F f x)
  (if (not (and int-rubi-enabled int-rubi-complete-on F (pair? F) (int-guard-raw (lambda () (int-has-integrate? F)))))
      F
      (let ((r (with-step ('rubi "Правила Rubi" (int-form f x)
                                 :comment "частичный ответ каскада: поиск полного ответа по таблице Rubi (спецфункции), ответ проверен дифференцированием"
                                 :after (lambda (v) (if v (int-p v) "")))
                 (int-guard-raw (lambda () (int-rubi-call f x int-rubi-time-limit))))))
        (if (and r (not (equal? r 'unknown)) (not (int-has-integrate? r)) (null? (int-rootsums r))
                 ; F — частичный/невычисленный ответ (есть integrate), а ответ r — полилогарифмический (класс LW.PL):
                 ; комплексность Li₂ вне вещественной области подынтегральной (ветви log/sqrt) не запрет — терять
                 ; вещественность нечего; прочие спецфункции (erfi, elliptic-f …) — прежний запрет
                 (or (not (int-rubi-loses-realness? r F x f))
                     (and (int-has-integrate? F) (contains-sym? r 'polylog))))
            (begin (if (int-ne-proved? f x) (int-rubi-after-proof f x r)) r)
            F))))

; INT.ANSATZ.1: последняя ступень после Rubi — анзац (integrate/ansatz.lisp): ответ ищется в виде многочлена от кирпичиков
; f (exp, log, степени, спецфункции) с неизвестными коэффициентами; не зовётся после доказанной неэлементарности
; (элементарного ответа нет); бюджет int-ansatz-time-limit, ответ проверен int-check; без-ansatz — помощник without-ansatz.
; INT.ANSATZ.6: после доказанной неэлементарности анзац разрешён, но ответ принимается только через спецфункции
; (erf/erfi/Ei/…): элементарного ответа нет, а ответ в спецфункциях — не противоречие доказательству; условие
; risch-nonelementary при этом снимается (как у Rubi).
; Только для подынтегральных с параметрами или со спецфункциями: канонические отказы без параметров (∫e^(x²), ∫eˣ/x, ∫1/log x,
; ∫x²e^(−x²)) остаются «неэлементарно» (сертификаты, шаги, примеры документации) — их ответ в erfi/Ei/li берёт Rubi/таблицы по запросу.
(define int-ansatz-on-nonelementary #t)
(define (int-ansatz-after-proof? f x)
  (and int-ansatz-on-nonelementary
       (or (pair? (int-symbols f x)) (int-has-special? f))))
(define (int-ansatz-fallback f x)
  (and int-ansatz-enabled
       (let* ((proved (int-ne-proved? f x)))
         ; INT.SF.2: после доказанной неэлементарности — только кирпичики Ei(c(x−ρ)) по полюсам знаменателя (f = Σ R(x)·e^(cx+d),
         ; sin/cos/sinh/cosh линейного аргумента): ответ в Ei/Si/Ci/Shi/Chi, неэлементарность не опровергается; тот же переключатель
         ; «ответ в спецфункциях после доказанной неэлементарности», что и у Rubi (without-rubi, without-rubi-after-proof возвращают отказ Риша)
         (or (not proved) (int-ansatz-after-proof? f x)
             (and int-rubi-enabled int-rubi-on-nonelementary (int-guard-raw (lambda () (int-sf-poles-applicable? f x))))))
       (let* ((proved (int-ne-proved? f x))
              (poles-only (and proved (not (int-ansatz-after-proof? f x))))
              (r (with-step ('ansatz "Анзац" (int-form f x)
                                    :comment "запасная стратегия: ответ — многочлен от кирпичиков подынтегрального с неизвестными коэффициентами, F' = f"
                                    :after (lambda (v) (if v (int-p v) "")))
                  (int-guard-raw (lambda () (if poles-only (int-sf-poles f x) (int-ansatz f x)))))))
         (and r (not (equal? r 'unknown)) (not (int-has-integrate? r))
              (or (not proved) (int-has-special? r))
              ; ANSATZ.DOMAIN: ответ любого пути анзаца (полюса, Эрмит, √параметра) — на всей области вещественности f
              (int-domain-ok? r f x)
              (begin (if proved (int-drop-ne-conditions)) r)))))

; INT.ANSATZ.7: метод Блейка (integrate/blake.lisp) — радикал от многочлена степени > 2: подстановка Лорана u = s(x)/x^k сводит
; к радикалу от квадратного трёхчлена; после Rubi, до анзаца; не после доказанной неэлементарности; бюджет int-blake-time-limit.
(define (int-blake-fallback f x)
  (and int-blake-enabled
       (bk-applicable? f x)
       (not (int-ne-proved? f x))
       (let ((r (with-step ('blake "Метод Блейка" (int-form f x)
                                   :comment "запасная стратегия: подстановка Лорана u = s(x)/x^k приводит радикал от многочлена к радикалу от квадратного трёхчлена, ответ проверен дифференцированием"
                                   :after (lambda (v) (if v (int-p v) "")))
                  (int-guard-raw (lambda () (int-blake f x))))))
         (and r (not (equal? r 'unknown)) (not (int-has-integrate? r)) r))))

; INT.SUBST: скрытая подстановка (integrate/subst.lisp) — u из кирпичиков f с f/u′ = R(u), R рациональна: ∫R(u) du, обратная
; подстановка; после Блейка, до анзаца; не после доказанной неэлементарности; бюджет int-subst-time-limit.
(define (int-subst-fallback f x)
  (and int-subst-enabled
       (su-applicable? f x)
       (not (int-ne-proved? f x))
       (let ((r (with-step ('subst "Подстановка" (int-form f x)
                                   :comment "запасная стратегия: найдена u(x), для которой f/u′ — рациональная функция от u; интеграл сведён к ∫R(u) du, ответ проверен дифференцированием"
                                   :after (lambda (v) (if v (int-p v) "")))
                  (int-guard-raw (lambda () (int-hidden-subst f x))))))
         (and r (not (equal? r 'unknown)) (not (int-has-integrate? r)) r))))

; INT.SUBST.1: вложенный радикал от линейного (integrate/nested.lisp): t = (a + b·(c+dx)^(1/m))^(1/n) делает f рациональной по t;
; после скрытой подстановки, до приёма по структуре; не после доказанной неэлементарности; бюджет int-nested-time-limit.
(define (int-nested-fallback f x)
  (and (nb-applicable? f x)
       (not (int-ne-proved? f x))
       (let ((r (with-step ('nested-subst "Подстановка вложенного радикала" (int-form f x)
                                   :comment "запасная стратегия: все радикалы — степени N = (a + b·(c+dx)^(1/m))^(1/n) и (c+dx)^(1/m); замена t = N делает подынтегральное рациональным по t, ответ проверен дифференцированием и численно"
                                   :after (lambda (v) (if v (int-p v) "")))
                  (int-guard-raw (lambda () (int-nested-subst f x))))))
         (and r (not (equal? r 'unknown)) (not (int-has-integrate? r)) r))))

; INT.HEUR: приёмы «как у модели» (integrate/heur.lisp): e^(n·обратная гиперболическая) → алгебраическое, подстановка обратной
; функцией x = φ(t); после скрытой подстановки, до анзаца; не после доказанной неэлементарности; бюджет int-heur-time-limit.
(define (int-heur-fallback f x)
  (int-heur-reset)
  (and int-heur-enabled
       (he-applicable? f x)
       (not (int-ne-proved? f x))
       (let ((r (with-step ('heur "Приём по структуре" (int-form f x)
                                  :comment "запасная стратегия: e^(обратная функция) заменена алгебраическим выражением или сделана подстановка x = φ(t) обратной функцией; ответ проверен дифференцированием и численно"
                                  :after (lambda (v) (if v (int-p v) "")))
                  (int-guard-raw (lambda () (int-heur-capped f x))))))
         (and r (not (equal? r 'unknown)) (not (int-has-integrate? r)) r))))

; SPEED.CASCADE: у всей ступени heur потолок 5/4 лимита ветки (10 номинальных секунд при 8; внутри — 2 лимита, 16 с), часы ×1,25.
; Профиль r251 (579 TIMEOUT): с ответом — не дольше 9,3 с, без ответа до 20,4 с (356 с на 83 задачах, 11 % безответного времени).
(define int-heur-cap-factor 5/4)
(define int-heur-cap-wall-factor 1.25)
(define (int-heur-capped f x)
  (let ((v (int-call-with-budget-f (* int-heur-cap-factor int-heur-time-limit) int-heur-cap-wall-factor
                                   (lambda () (int-heur f x 'gated)))))
    (and (pair? v) (equal? (car v) 'ok) (cadr v))))

; SF.1: невычисленный остаток частичного ответа (integrate g x) отдаётся полному каскаду integrate
; (g ≠ f — защита от цикла; глубина 1: остатки внутри g больше не раскрываются; бюджет — общий,
; вложенный вызов идёт внутри текущего int-guard). Условия вложенного вызова изолированы
; capture-conditions и переносятся только при приёмке ответа; глобальные признаки верхней формы
; восстанавливаются. Ответ с оставшимся integrate не принимается.
(define int-resid-full-on #f)
; SF.1: общий бюджет задачи. Верхний integrate ставит границу; остаток тратит из него же,
; а не получает новый 20-секундный лимит (int-ansatz-complete идёт уже вне int-budgeted).
; STEPS.LIMIT.3: граница — в работе (int-task-work-end, core.lisp), не по часам; каждая ступень каскада (int-in-task)
; получает не больше остатка задачи — сумма ступеней больше не превышает int-time-limit (r235: 499 TIMEOUT — сумма ступеней > 20 с).
(define (int-task-budget thunk)
  (if int-task-work-end
      (thunk)
      (let ((old int-task-work-end) (old-wall int-task-wall-end))
        (set! int-task-work-end (and int-time-limit (+ (work-count) (* int-time-limit int-work-per-second))))
        (set! int-task-wall-end (and int-time-limit (+ (clock-us) (* int-time-limit 1000000))))
        (set! int-precheck-memo #f)
        (unwind-protect (thunk) (begin (set! int-task-work-end old) (set! int-task-wall-end old-wall) (set! int-precheck-memo #f))))))

; TIMEOUT.CASCADE: необязательная ступень после готового проверенного ответа (уточнение Rubi: ответ короче, но и без него верен).
; Бюджет — свой (secs, номинальные), но не больше того, что осталось у задачи по работе и по стене (за вычетом int-optional-reserve); нет времени —
; ступень не запускается; исчерпан — default (готовый ответ). Часы нужны здесь потому, что работа на тяжёлых задачах недоучтена.
(define int-optional-reserve 1.5)
(define (int-optional secs thunk default)
  (let* ((left (int-wall-left))
         (s (if left (min secs (/ (- left int-optional-reserve) int-clock-ceiling-factor)) secs)))
    (if (<= s 0.2)
        default
        (let ((r (int-call-with-budget s thunk)))
          (if (and (pair? r) (equal? (car r) 'ok)) (cadr r) default)))))

; TIMEOUT.CASCADE: ограниченная ступень (secs — номинальные секунды, не больше остатка задачи): исчерпан — #f
(define (int-capped secs thunk)
  (let ((r (int-call-with-budget secs thunk)))
    (and (pair? r) (equal? (car r) 'ok) (cadr r))))

; TIMEOUT.CASCADE: быстрые распознаватели формы (подстановка, анзац, Блейк, вложенный радикал) до Rubi: в r245 берутся за
; 0,05–1,1 с (редко 4–7 с), но стояли после Rubi, который на таких входах без ответа держит 10–20 с. Каждая — не больше
; int-quick-wall секунд по часам (работа — int-quick-work номинальных: у Блейка работа идёт 100 млн/с, и предел в 1 номинальную
; секунду обрывал его на 0,25 с при решении за 0,6–0,9 с); после отказа/исчерпания остаются на прежних местах с полным
; бюджетом. Не после доказанной неэлементарности (там ответ в спецфункциях берёт Rubi/таблица, порядок не меняем).
(define int-quick-work 6)
(define int-quick-wall 2.5)
(define (int-quick thunk)
  (let ((r (int-call-with-budget-f int-quick-work (/ int-quick-wall (* 1.0 int-quick-work)) thunk)))
    (and (pair? r) (equal? (car r) 'ok) (cadr r))))
(define (int-quick-fallbacks f x)
  (and (not (int-ne-proved? f x))
       (or (int-quick (lambda () (int-subst-fallback f x)))
           (int-quick (lambda () (int-ansatz-fallback f x)))
           (int-quick (lambda () (int-blake-fallback f x)))
           (int-quick (lambda () (int-nested-fallback f x)))
           ; MIT.FAST: сумма произведений как полная производная V·B (prodguess.lisp); последней — дёшево и только при отказе остальных
           (int-quick (lambda () (int-prod-fallback f x))))))

; TIMEOUT.CASCADE: доводка ответа стратегии (упрощение, проверки) — свой бюджет: на больших рациональных ответах с параметрами
; (rubi/14: ответ стратегии на 2,4 с, доводка > 39 с) она съедала всю задачу, и Rubi, берущий ту же задачу за 2 с, не запускался.
; Исчерпан — #f (как отказ: каскад идёт дальше). Самая долгая доводка среди взятых r245 (выборка 100 при ≥ 12 с) — 11 с.
(define int-final-time-limit 8)
(define (int-final-capped r e x)
  (let ((v (int-call-with-budget int-final-time-limit (lambda () (int-final (int-tidy (simplify r) x) e x)))))
    (if (and (pair? v) (equal? (car v) 'ok))
        (cadr v)
        (begin (attempt-fail (string-append "доводка ответа не уложилась в " (to-string int-final-time-limit) " с")) #f))))

; остаток бюджета задачи в номинальных секундах (#f — бюджета задачи нет)
(define (int-task-remaining) (int-task-left-seconds))

; thunk — ступень каскада в остатке бюджета задачи: исчерпан — default (ответ, полученный раньше, не теряется)
(define (int-in-task-or thunk default)
  (let ((r (int-call-with-budget #f thunk)))
    (if (and (pair? r) (equal? (car r) 'ok)) (cadr r) default)))
(define (int-in-task thunk) (int-in-task-or thunk #f))

(define (int-resid-budget thunk) (int-in-task thunk))

(define (int-resid-conditions cs)
  (for-each (lambda (c) (record-condition (car c) (cadr c))) cs)
  #t)

(define (int-resid-full g f x)
  (and (not int-resid-full-on)
       (not (equal? (int-norm g) (int-norm f)))
       (let ((old-on int-resid-full-on)
             (old-top int-top-form)
             (old-ne int-none-proved)
             (old-ref int-refusal-kept))
         (set! int-resid-full-on #t)
         (let ((cc (unwind-protect
                      (capture-conditions
                       (lambda ()
                         (int-resid-budget
                          (lambda ()
                            ; шаги вложенной попытки не подмешиваются в журнал верхней задачи:
                            ; в ответ попадает только итог (принятый после int-check)
                            (call-quietly (lambda () (int-guard-raw (lambda () (integrate g x)))))))))
                    (begin
                      (set! int-resid-full-on old-on)
                      (set! int-top-form old-top)
                      (set! int-none-proved old-ne)
                      (set! int-refusal-kept old-ref)))))
           (let ((r (car cc)) (cs (cadr cc)))
             (and r (not (equal? r 'unknown)) (not (int-has-integrate? r))
                  (begin (int-resid-conditions cs) r)))))))

; INT.ANSATZ.6: невычисленные остатки частичного ответа F (каждый (integrate g x)) — полный integrate (SF.1),
; а если он не взял — анзац; все взяты — подставить (итог проверен int-check по f), иначе F как был.
(define (int-subst-integrals e x f)
  (cond ((not (op-expr? e)) e)
        ((and (equal? (car e) 'integrate) (= (length e) 3) (equal? (nth e 2) x))
         (or (int-resid-full (nth e 1) f x)
             (int-ansatz-fallback (nth e 1) x)
             #f))
        (else
         (let loop ((l (cdr e)) (acc '()))
           (if (null? l)
               (cons (car e) (reverse acc))
               (let ((v (int-subst-integrals (car l) x f)))
                 (and v (loop (cdr l) (cons v acc)))))))))

; SF.1 (замер r179): полный каскад для остатка дорог — он идёт после Rubi по целой f, а не до него
; (иначе t_3_2_2, где Rubi берёт задачу целиком, тратил на остатки весь бюджет). Порядок в integrate:
; анзац по остаткам без полного каскада → Rubi по f → если ответ ещё частичный — остатки полным каскадом.
(define int-rubi-complete-tried #f)

(define (int-ansatz-complete-cheap F f x)
  (let ((old int-resid-full-on))
    (set! int-resid-full-on #t)                                   ; блокирует int-resid-full (как во вложенном вызове)
    (unwind-protect (int-ansatz-complete F f x) (set! int-resid-full-on old))))

(define (int-resid-complete G f x)
  (if (and G (int-partial-open? G))
      (let ((old int-rubi-complete-tried))
        (set! int-rubi-complete-tried #t)                         ; Rubi по f уже пробовали — не повторять
        (unwind-protect (int-ansatz-complete G f x) (set! int-rubi-complete-tried old)))
      G))

(define (int-ansatz-complete F f x)
  (if (and int-ansatz-enabled F (int-guard-raw (lambda () (int-has-integrate? F))))
      (let ((G (int-guard-raw (lambda () (int-subst-integrals F x f)))))
        (if (and G (not (int-has-integrate? G))
                 (int-guard-raw (lambda () (int-check (simplify G) f x))))
            ; SF.1: если остаток дал спецфункции, сначала пробуем полный ответ Rubi по исходной f —
            ; он даёт каноническую форму (Shi/Chi, Ei) и не подменяет уже найденный элементарный ответ
            (let ((R (and (int-has-special? G) (not int-rubi-complete-tried) (int-rubi-complete F f x))))
              (if (and R (not (equal? R F)) (not (int-has-integrate? R)))
                  R
                  (simplify G)))
            F))
      F))

; ответ Rubi r после доказанной неэлементарности f: спецфункция — снять risch-nonelementary и записать шаг;
; элементарный ответ — условие-дефект risch-rubi-conflict
; RUBI.STEPS: кто доказал неэлементарность — по причине условия risch-nonelementary (Трагер — алгебраическая ступень,
; Чебышёв — биномиальные дифференциалы, Лиувилль — эллиптика первого рода); без условия (таблица Риша, предпроверка) — Риш
(define (int-ne-prover-name)
  (let ((cs (filter (lambda (c) (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary))) (conditions))))
    (let ((why (if (pair? cs) (to-string (cadr (car (reverse cs)))) "")))     ; последнее условие — от текущего вызова
      (cond ((string-contains? why "Трагер") "Трагер")
            ((string-contains? why "Чебышёв") "Чебышёв")
            ((string-contains? why "Лиувилль") "Лиувилль")
            (else "Риш")))))

(define (int-rubi-after-proof f x r)
  (if (int-has-special? r)
      (let ((who (int-ne-prover-name)))
        (int-drop-ne-conditions)
        (record-step 'rubi "Правила Rubi"
                     (string-append "элементарной первообразной нет (" who ") → ответ через спецфункции (Rubi)")
                     (int-form f x) r 'main))
      (record-condition (list 'risch-rubi-conflict (int-unevaluated f x '()))
                        "Rubi нашёл элементарную первообразную, хотя неэлементарность доказана — проверить доказательство")))

; RUBI.6.6: Rubi и когда ответ каскада сомнителен. Ответ F каскада сомнителен, если (а) в нём root-sum, (б) он громоздок:
; размер > int-rubi-doubt-size узлов и > 3 размеров подынтегрального, (в) int-check принял его только численно
; (проверка — лишь для ответов размером > int-rubi-check-size: короткие не стоят лишнего дифференцирования).
; Rubi (бюджет int-rubi-doubt-time-limit) заменяет F, только если вернул ответ без root-sum и интегралов, строго меньше F (если в F есть
; root-sum — не больше 1.5 размера F: ответ без RootSum проверяем и читаем лучше). Численная проверка (в) — только без параметров.
; Неудача Rubi ответ каскада не трогает.
; SPEED.CASCADE: 1 номинальная секунда работы (было 3). Профиль r251: после готового проверенного ответа уточнение съедало 341 с на
; 140 из 200 взятых за 10–20 с (13 % времени, медиана 3,2 с), исход тот же; то же значение — число шагов Rubi (int-rubi-steps-for)
; и бюджет int-optional (работа, потолок по часам ×1,5).
(define int-rubi-doubt-time-limit 1)
; Холодный старт: первый вызов Rubi в процессе загружает правила (≈ 3–4 с, считаются в работу), и в 1 с он не помещается —
; ∫x²√(1−x²) в свежем процессе остался бы длинной формой (151 узел вместо 34 у прогретого Rubi). Пока правила не загружены,
; уточнение получает прежние 3 с (загрузка — разовая плата процесса); в прогретом процессе (стенд, MCP после первого вызова) — 1 с.
(define (int-refine-secs)
  (if (rubi::rubi-rules-loaded?) int-rubi-doubt-time-limit (* 3 int-rubi-doubt-time-limit)))
(define int-rubi-doubt-size 60)
(define int-rubi-check-size 25)

(define (int-doubtful-why F f x)
  (let ((sf (int-size F)))
    (cond ((pair? (int-rootsums F)) "с RootSum")
          ((and (> sf int-rubi-doubt-size) (> sf (* 3 (int-size f)))) "громоздкий")
          ((and (> sf int-rubi-check-size) (null? (int-symbols f x))
                (equal? (int-guard-raw (lambda () (int-check-how F f x))) 'numeric))
           "проверен только численно")
          (else #f))))

(define (int-refine-by-rubi F f x)
  (if (not (and int-rubi-enabled F (pair? F) (not (int-guard-raw (lambda () (int-has-integrate? F))))))
      F
      (let ((why (int-guard-raw (lambda () (int-doubtful-why F f x)))))
        (if (not why)
            F
            (let ((r (with-step ('rubi "Правила Rubi" (int-form f x)
                                       :comment "ответ каскада сомнителен: поиск более короткого ответа по таблице Rubi"
                                       :after (lambda (v) (if v (int-p v) "")))
                       (int-guard-raw (lambda () (int-rubi-call f x (int-refine-secs)))))))
              (if (and r (not (equal? r 'unknown)) (not (int-has-integrate? r)) (null? (int-rootsums r))
                       ; ответ через спецфункции элементарный ответ каскада не заменяет
                       (or (int-has-special? F) (not (int-has-special? r)))
                       ; комплексная запись (%i) вещественного ответа не заменяет (∫(x+1)/(x³+2): Rubi даёт корни с %i)
                       (or (contains-sym? f '%i) (contains-sym? F '%i) (not (contains-sym? r '%i)))
                       ; и ответ с комплексными значениями на вещественной оси (log отрицательного) — вещественный не заменяет
                       (not (int-rubi-loses-realness? r F x f))
                       (< (int-size r) (if (null? (int-rootsums F)) (int-size F) (+ 1 (quotient (* 3 (int-size F)) 2)))))
                  (begin (record-step 'rubi "Правила Rubi"
                                      (string-append "ответ каскада " why " → короче по правилам Rubi")
                                      (int-form f x) r 'main)
                         r)
                  F))))))

; ---------- INT.SFREAL: вещественная форма ответов со спецфункциями ----------
; Ответ со спецфункцией может быть комплексным там, где подынтегральное вещественно: ∫dx/ln x = −Γ(0, −ln x) при x > 1
; равен li(x) + iπ (верная первообразная, но мнимая постоянная iπ — ветвь, а не часть ответа). Ответ переписывается
; таблицей тождеств, отбрасывающих ТОЛЬКО постоянное слагаемое (на каждом интервале вещественной оси); принятие —
; int-check по f, вещественность в тех же точках и численная проверка самого ответа (int-check-F-status = 'ok).
; Таблица (источник — DLMF, https://dlmf.nist.gov):
; (номера формул DLMF записаны по памяти; где номер не уверен — указан только раздел, сверить при ревью)
;   Γ(0, z) = E₁(z)                              — DLMF 8.4.15
;   E₁(−u) = −Ei(u) ∓ iπ (u > 0), E₁(−u) = −Ei(u) (u < 0) — DLMF §6.2(i) (связь E₁ и Ei); итог Γ(0, z) → −Ei(−z),
;                                                  отбрасывается постоянное ∓iπ (на каждом интервале оси)
;   Ei(ln u) = li(u), u > 0                      — DLMF 6.2.8;  Ei(k·ln u) = li(u^k), k не зависит от x (u^k = e^(k·ln u))
;   Γ(a, z) = (Γ(a+1, z) − z^a·e^(−z)) / a       — DLMF 8.8.2, целое a < 0 → Γ(0, z); точное, без отбрасывания
;   erf(i·z) = i·erfi(z), erfi(i·z) = i·erf(z)   — DLMF §7.4 (определение erfi z = −i·erf(iz)); точное
;   erfc(i·z) = 1 − i·erfi(z)                    — DLMF §7.4 (erfc = 1 − erf); точное
;   (−p)^(±1/2) = ±i·p^(±1/2), p > 0 — параметр без x (главная ветвь; параметры положительны): точное, нужно для erf(i·s·x)
;   e (число с плавающей точкой из E правил Rubi) → exp(1), e^u → exp(u)
(define int-sf-points '(3/10 71/100 137/100 2 3 -3/10 -3/2))

(define (int-sf-intify e)   ; 5.0 → 5, 0.5 → 1/2 (после Subst правил Rubi остаются вещественные записи целых и двоичных дробей)
  (cond ((and (number? e) (equal? (type-of e) 'float) (= e 2.718281828459045)) '(exp 1))   ; e из E ответов Rubi (RUBI.CH2)
        ((and (number? e) (equal? (type-of e) 'float) (= (* e 1024) (floor (* e 1024))))
         (/ (floor (* e 1024)) 1024))
        ((and (op-expr? e) (equal? (car e) '^) (= (length e) 3) (equal? (type-of (cadr e)) 'float) (= (cadr e) 2.718281828459045))
         (list 'exp (int-sf-intify (caddr e))))   ; e^u из E ответов Rubi → exp(u)
        ((op-expr? e) (cons (car e) (map int-sf-intify (cdr e))))
        (else e)))

(define (int-sf-neg-i z)   ; z = %i·w → w, иначе #f
  (let ((q (simplify (list '/ z '%i))))
    (and (not (contains-sym? q '%i)) q)))

; (−p)^(±1/2) = ±i·p^(±1/2) для не зависящего от x p > 0 (параметры положительны, главная ветвь) — чтобы erf(i·s·x)
; сворачивался в erfi(s·x); точное тождество на главной ветви
(define (int-sf-neg-sqrt e v)
  (and (equal? (car e) '^) (= (length e) 3) (member? (caddr e) '(1/2 -1/2))
       (op-expr? (cadr e)) (equal? (car (cadr e)) '*) (real-numeric? (nth (cadr e) 1)) (< (nth (cadr e) 1) 0)
       (let ((p (simplify (cons '* (cons (- 0 (nth (cadr e) 1)) (cddr (cadr e)))))))
         (and (not (contains-sym? p v)) (not (contains-sym? p '%i)) (pair? (int-symbols p v))
              (list '* (if (equal? (caddr e) 1/2) '%i (list '* -1 '%i)) (list '^ p (caddr e)))))))

(define (int-sf-rule e int-sf-var)
  (or (int-sf-neg-sqrt e int-sf-var) (int-sf-rule1 e int-sf-var)))

; аргумент z = i·q с вещественным q (q не содержит %i) — q, иначе #f
(define (int-sf-imag-arg z)
  (let ((q (try (simplify (expand (list '/ z '%i))) (lambda (err) #f))))
    (and q (not (contains-sym? q '%i)) (not (equal? q 0)) q)))

(define (int-sf-rule1 e int-sf-var)
  (cond((and (equal? (car e) 'gamma) (= (length e) 3) (equal? (cadr e) 0))
         (list '* -1 (list 'Ei (list '* -1 (caddr e)))))
        ; Γ(a, z) = (Γ(a+1, z) − z^a·e^(−z)) / a, целое a < 0 (DLMF 8.8.2) — сводит к Γ(0, z); точное тождество
        ((and (equal? (car e) 'gamma) (= (length e) 3) (integer? (cadr e)) (< (cadr e) 0) (> (cadr e) -9))
         (let ((a (cadr e)) (z (caddr e)))
           (list '* (/ 1 a)
                 (list '- (list 'gamma (+ a 1) z) (list '* (list '^ z a) (list 'exp (list '* -1 z)))))))
        ((and (member? (car e) '(Ei exp_integral_ei)) (= (length e) 2) (op-expr? (cadr e)) (equal? (car (cadr e)) 'log) (= (length (cadr e)) 2))
         (list 'li (cadr (cadr e))))
        ; Ei(k·ln u) = li(u^k): ровно один множитель ln u, остальные k не зависят от x (u > 0 — область li)
        ((and (member? (car e) '(Ei exp_integral_ei)) (= (length e) 2) (op-expr? (cadr e)) (equal? (car (cadr e)) '*))
         (let* ((fs (cdr (cadr e)))
                (lgs (filter (lambda (t) (and (op-expr? t) (equal? (car t) 'log) (= (length t) 2))) fs)))
           (and (= (length lgs) 1)
                (let ((k (simplify (cons '* (filter (lambda (t) (not (equal? t (car lgs)))) fs)))))
                  (and (not (contains-sym? k int-sf-var))
                       (list 'li (list '^ (cadr (car lgs)) k)))))))
        ((and (member? (car e) '(Si Ci Shi Chi)) (= (length e) 2))
         (let ((q (int-sf-imag-arg (cadr e))))
           (and q
                (cond ((equal? (car e) 'Si) (list '* '%i (list 'Shi q)))
                      ; Ci(i·q) = Chi(q) + iπ/2; постоянную iπ/2 опускаем — она не влияет на производную,
                      ; иначе в ответе остаётся ложная мнимая постоянная на вещественной оси (sf-real/3b)
                      ((equal? (car e) 'Ci) (list 'Chi (list 'abs q)))
                      ((equal? (car e) 'Shi) (list '* '%i (list 'Si q)))
                      (else (list 'Ci (list 'abs q)))))))
        ; cos(i·q) = ch q, sin(i·q) = i·sh q: вместе с Si/Ci выше убирает мнимую запись ответа Rubi
        ((and (member? (car e) '(cos sin)) (= (length e) 2))
         (let ((q (int-sf-imag-arg (cadr e))))
           (and q (if (equal? (car e) 'cos)
                      (list 'cosh q)
                      (list '* '%i (list 'sinh q))))))
        ((and (member? (car e) '(erf erfi erfc)) (= (length e) 2))
         (let ((w (int-sf-neg-i (cadr e))))
           (and w
                (cond ((equal? (car e) 'erf) (list '* '%i (list 'erfi w)))
                      ((equal? (car e) 'erfi) (list '* '%i (list 'erf w)))
                      (else (list '- 1 (list '* '%i (list 'erfi w))))))))
        (else #f)))

(define (int-sf-walk e x)
  (if (op-expr? e)
      (let* ((e2 (cons (car e) (map (lambda (a) (int-sf-walk a x)) (cdr e)))) (r (int-sf-rule e2 x)))
        (if r (int-sf-walk r x) e2))
      e))

(define (int-sf-rewrite F x)
  (simplify (expand (simplify (int-sf-walk (simplify (int-sf-walk (int-sf-intify F) x)) x)))))

; точки вещественной оси, где подынтегральное вещественно, а F комплексно
(define (int-sf-vals F f x)
  (map2 list (int-symbols (list '+ F f) x) int-test-params))
; INT.SF2: аргумент erf/erfc/erfi/Si/Ci/Shi/Chi комплексен (или не вычисляется) в точке p — запись с мнимой единицей внутри
; ответа, даже если значение ответа вещественно (раньше erf с мнимым аргументом у eval-num не считался вообще)
(define (int-sf-cx-arg? F x p vals)
  (cond ((not (pair? F)) #f)
        ((and (member? (car F) '(erf erfc erfi Si Ci Shi Chi)) (= (length F) 2))
         (let ((a (int-cx-at (cadr F) x p vals)))
           (or (not a) (> (abs (cdr a)) 0.000000000001) (int-sf-cx-arg? (cadr F) x p vals))))
        (else (any? (lambda (g) (int-sf-cx-arg? g x p vals)) (cdr F)))))

(define (int-sf-imag-pts F f x)
  (let ((vals (int-sf-vals F f x)))
    (filter (lambda (p)
              (let ((fv (int-cx-at f x p vals)) (Fv (int-cx-at F x p vals)))
                ; F комплексно или не вычисляется (или erf с комплексным аргументом внутри) там, где f вещественно
                (and fv (< (abs (cdr fv)) 0.000000000001)
                     (or (not Fv) (> (abs (cdr Fv)) 0.000000001) (int-sf-cx-arg? F x p vals)))))
            int-sf-points)))

(define (int-sf-num-ok? G f x)
  (let ((old *check-numeric-F*))
    (set! *check-numeric-F* #t)
    (let ((st (unwind-protect (try (int-check-F-status G f x) (lambda (err) 'skip))
                              (set! *check-numeric-F* old))))
      (equal? st 'ok))))

; RUBI.UTIL.2: короткие имена спецфункций — канон порта (engine.lisp: (Ei . exp_integral_ei), (li . log_integral));
; ответы правил Rubi приходят длинными именами (rubi-exp-integral-ei → exp_integral_ei). Тесты и risch/special.lisp
; ждут (Ei …) / (li …), поэтому нормализуем головы перед возвратом.
(define (int-sf-short-names e)
  (cond ((not (pair? e)) e)
        ((member? (car e) '(Ei exp_integral_ei)) (cons 'Ei (map int-sf-short-names (cdr e))))
        ((member? (car e) '(li log_integral)) (cons 'li (map int-sf-short-names (cdr e))))
        (else (cons (car e) (map int-sf-short-names (cdr e))))))

; RUBI.UTIL.2: Ei(ln u) = li(u) и Ei(k·ln u) = li(u^k) — точные тождества (DLMF 6.2.8), а не «убирание мнимой
; части»: после того как правило Rubi 2.1 #3 ожило ($UseGamma определён), ∫dx/ln x приходит как
; ExpIntegralEi[Log[x]] — запись вещественная, и прежняя ветка int-sf-real-final (только для комплексных F)
; её не трогала. Каноничная форма проекта — li (шаг INT.SFREAL), поэтому переписываем и без мнимости.
(define (int-sf-ei-log? e x)
  (if (pair? e)
      (or (and (member? (car e) '(Ei exp_integral_ei)) (= (length e) 2)
               (pair? (int-sf-rule1 e x)))
          (any? (lambda (a) (int-sf-ei-log? a x)) (cdr e)))
      #f))

; F — ответ integrate, f — подынтегральное; вещественная форма или F как был
(define int-sf-real-on #t)   ; #f — переписывание выключено (замеры «до/после», класс ответов в скриптах)
(define (int-sf-real-final F f x)
  (if (not (and int-sf-real-on (pair? F) (int-has-special? F) (not (int-has-integrate? F))))
      F
      (let* ((F (try (simplify (int-sf-short-names F)) (lambda (err) (int-sf-short-names F))))
             (G (try (int-sf-rewrite F x) (lambda (err) #f))))
        (if (not (and G (not (equal? G F))
                      (not (equal? (simplify G) (simplify F)))))
            F
            (let ((bad (try (int-sf-imag-pts F f x) (lambda (err) '()))))
              (cond
               ; (1) прежний случай: F комплексно там, где f вещественно, — убираем мнимую часть
               ((and (pair? bad)
                     (null? (try (int-sf-imag-pts G f x) (lambda (err) bad)))
                     (try (int-check G f x) (lambda (err) #f))
                     (int-sf-num-ok? G f x))
                (if (step-log-enabled?)
                    (record-step 'simplify-result "Вещественная форма ответа"
                                 "тождества Γ(0, z) = −Ei(−z), Ei(ln u) = li(u): ответ отличается постоянной (ветвь), мнимая часть на вещественной оси убрана"
                                 F G 'detail))
                G)
               ; (2) RUBI.UTIL.2: форма Ei(ln u) (F уже вещественно) — каноничная запись li(u)
               ((and (null? bad)
                     (int-sf-ei-log? F x)
                     (try (int-check G f x) (lambda (err) #f))
                     (int-sf-num-ok? G f x))
                (if (step-log-enabled?)
                    (record-step 'simplify-result "Каноническая форма ответа"
                                 "тождество Ei(ln u) = li(u) (DLMF 6.2.8): ответ Rubi ExpIntegralEi[Log[x]] переписан в li(x)"
                                 F G 'detail))
                G)
               (else F)))))))

; частичный ответ каскада: в ответе остался невычисленный интеграл (не доказанный отказ — для него int-ne-proved? гасит ступени)
(define (int-partial-open? G)
  (and (pair? G) (int-guard-raw (lambda () (int-has-integrate? G)))))

; RUBI.FIRST: короткий проход Rubi после короткой попытки каскада. Rubi берёт большинство своих задач за доли секунды (p90 0,7 с),
; а каскад до него (предпроверка Риша, стратегии, доводка) держал их до 20-44 с (TIMEOUT.CASCADE, класс «а»). Порядок:
; (1) int-antiderivative (таблица, Риш, стратегии int-go) не дольше int-rubi-first-work номинальных секунд работы (потолок по
; часам — int-rubi-first-wall-factor раз больше; работа детерминирована, от нагрузки не зависит) — что он берёт быстро
; (в том числе все «табличные» задачи с шагами), берёт как прежде; отказ или доказанная неэлементарность за это время — результат как есть;
; (2) бюджет исчерпан — проход Rubi не дольше int-rubi-first-limit (номинальные секунды, не больше остатка задачи): ответ есть —
; остальной каскад не запускается; (3) нет — int-antiderivative заново и каскад как прежде (полный Rubi остаётся на своём месте:
; int-rubi-fallback). Ответ Rubi проверен int-check внутри rubi-integrate.
(define int-rubi-first-limit 1)
(define int-rubi-first-work 1)          ; номинальные секунды работы (детерминированно, от нагрузки не зависит)
; Потолок по часам здесь — настоящий предел, а не страховка: на радикальных задачах (t_1_3_2: sqrt(-a+b x³) со степенями a^(1/3))
; работа идёт 2 млн/с вместо номинальных 24 (F#-алгебра не учитывается в work-count), и 24 млн работы — это 12 с по часам. Потолок ×2
; режет такую попытку на 2 с, и Rubi берёт задачу за доли секунды; ×10 (замер RUBI.FIRST.STEPS, 150 задач) — +10 с на задачу
; (mean 3,2 → 4,6 с, p90 9,1 → 10,7 с, приобретений 0). Следствие: в Debug (≈ 5 раз медленнее) тяжёлый вход (пример 11 туториала,
; 10 млн работы: 0,5 с Release, 2,7 с Debug) режется потолком, и исход зависит от сборки — тесты, которым нужен исход Release,
; поднимают множитель на время вычисления (risch.lisp, rubi-first/5). Корень — недоучёт работы в F#, не в этом блоке.
(define int-rubi-first-wall-factor 2)
; CASCADE.PRE: вход с ≥ 4 свободными параметрами (поле ℚ(параметры)) — первый проход Rubi вдвое длиннее (2 с = 33 млн шагов). Риш и стратегии
; каскада на таком входе идут в F#-алгебре с 6–9 символами (3.2.1/242: предпроверка 4 с, стратегия Риша 10 с — без ответа и без учёта работы),
; а Rubi с его параметрическими правилами берёт класс за 22–24 млн шагов (запасной Rubi 1,7–1,9 с); на 1 с (16,7 млн) первый проход не
; дотягивал и ответ приходил на 25–38 с. Числовые входы — прежние 1 с.
(define int-rubi-first-params 4)
(define int-rubi-first-limit-params 2)
(define (int-free-param-count f x)
  (length (filter (lambda (s) (not (equal? s x))) (const-free-syms f))))
(define (int-rubi-first-limit-for f x)
  (if (>= (int-free-param-count f x) int-rubi-first-params) int-rubi-first-limit-params int-rubi-first-limit))
(define (int-rubi-first f x)
  (and int-rubi-enabled
       (let ((r (with-step ('rubi "Правила Rubi" (int-form f x)
                                  :comment "короткий проход: поиск правила интегрирования по таблице Rubi до каскада, ответ проверен дифференцированием"
                                  :after (lambda (v) (if v (int-p v) "")))
                  ; вход — после того же приведения int-norm, что у каскада (log(exp(sin x)) → sin x), иначе ответ по сырой форме
                  ; расходится с подынтегральным в точках, где сырая форма не определена
                  (int-guard-raw (lambda () (int-rubi-call (int-norm f) x (int-rubi-first-limit-for f x)))))))
         ; как и ответ стратегии каскада (int-final), ответ прохода проходит численную проверку самого F (ветвь/знак, вырожденный 0/0)
         (and r (not (equal? r 'unknown)) (not (int-has-integrate? r))
              (int-guard-raw (lambda () (int-check-F-final-ok? r (int-norm f) x)))
              r))))

; → (cascade F) | (rubi R)
; Внутри определённого интеграла (int-no-refusal-steps — признак int-definite-nofloor) прохода нет: первообразная Rubi
; (₂F₁, ветви) в подстановке пределов даёт ложные значения (WRONG.3: mit_bee_official/415 → ₂F₁(…, 1)).
(define (int-antiderivative-or-rubi f x)
  (if int-no-refusal-steps
      (list 'cascade (int-antiderivative f x))
      (int-antiderivative-or-rubi* f x)))
; INT.ORDER: после прохода Rubi — ещё один короткий проход: (а) Риш (risch-only), (б) башня радикалов (nested), только для формы
; башни (nb-tower-shape?, без вычисления). Бюджеты — номинальные секунды работы (детерминированно), потолок часов — вдвое. Берутся только
; ответы (проверены int-check внутри и int-check-F-final-ok? здесь); «неэлементарно» и частичные ответы проход не засчитывает — их
; решает каскад как прежде. Не нашёл — каскад с начала (int-antiderivative заново).
(define int-order-risch-work 3)
(define int-order-nested-work 6)
(define int-order-wall-factor 2)
(define (int-order-accept r f x)
  (and r (pair? r) (not (equal? r 'unknown)) (not (int-has-integrate? r))
       (int-guard-raw (lambda () (int-check-F-final-ok? r (int-norm f) x)))
       r))
; INT.ORDER.TRIG (пилот r252): на входах с тригонометрией/гиперболикой от x проход Риша ответа не даёт (приобретения r252 — только башни
; exp/log и радикалы), но съедает до 3–6 с — задачи Rubi гл. 4 и 6, бравшиеся за 15–18 с, ушли в TIMEOUT (t_6_1_1 −55, t_4_1_10 −20).
; На таких входах проход Риша не запускается (Риш остаётся в каскаде на своём месте).
(define int-order-trig-heads '(sin cos tan cot sec csc sinh cosh tanh coth sech csch))
(define (int-order-trig? e x)
  (and (pair? e)
       (or (and (member? (car e) int-order-trig-heads) (contains-sym? e x))
           (any? (lambda (a) (int-order-trig? a x)) (cdr e)))))
(define (int-order-risch f x)
  (and (not (int-order-trig? f x)) (int-order-risch* f x)))
; CASCADE.PRE: числовое поле констант (в подынтегральном нет свободных символов, кроме x) — Риш решает такие входы за 3–7 номинальных
; секунд (профиль r254: 51 из 111 TIMEOUT hebisch — risch-integrate отдельно за 0,3–14 с), а в проходе на 3 с он обрывался и повторялся трижды
; (предпроверка, проход, стратегия каскада: 15,7 с Риша на hebisch/5615 при ответе за 6 с); поле ℚ(параметры) — прежние 3 с: Риш с 6–9
; символами идёт в F#-алгебре без учёта работы (3.2.1/242: base-интеграл 10 с при 6,5 млн работы), и бюджет работы его не ограничивает.
(define int-order-risch-numeric-factor 2)      ; 3 × 2 = 6 номинальных секунд работы; бюджет 0 (тест int-order/4) остаётся 0
(define (int-order-risch-budget f x)
  (if (= (int-free-param-count f x) 0)
      (* int-order-risch-work int-order-risch-numeric-factor)
      int-order-risch-work))
(define (int-order-risch* f x)
  (let ((cc (capture-conditions
             (lambda ()
               (let ((v (int-call-with-budget-f
                         (int-order-risch-budget f x) int-order-wall-factor
                         (lambda ()
                           (with-step ('risch "Алгоритм Риша" (int-form f x)
                                              :comment "короткий проход: полный алгоритм Риша (рациональная часть, трансцендентная башня, алгебраическая часть) до остальных стратегий каскада, ответ проверен дифференцированием"
                                              :after (lambda (v) (if (and (pair? v) (not (int-has-integrate? v))) (int-p v) "")))
                             (int-guard-raw (lambda () (risch-only f x))))))))
                 (and (pair? v) (equal? (car v) 'ok) (int-order-accept (cadr v) f x)))))))
    (and (car cc) (begin (int-resid-conditions (cadr cc)) (car cc)))))
(define (int-order-nested f x)
  (and (int-guard-raw (lambda () (nb-tower-shape? (int-norm f) x)))
       (let ((v (int-call-with-budget-f int-order-nested-work int-order-wall-factor
                                        (lambda () (int-nested-fallback f x)))))
         (and (pair? v) (equal? (car v) 'ok) (int-order-accept (cadr v) f x)))))
; SPEED.CASCADE: Блейк в проходе — только для формы, которую bk-applicable? разбирает без поиска (R(x)·r(x)^(j/m)); бюджет — работа
; int-order-blake-work (= int-blake-time-limit, свой потолок Блейка не выше) и часы int-order-blake-wall с. Блейк берёт свои башни за 2–6 с
; (TO.DEEP: blake/1559 — 5,6 с, 2086 — 3,7 с), но в быстром проходе его режет int-quick-wall = 2,5 с, а в каскаде он стоит после
; int-antiderivative (22 с на тех же входах).
(define int-order-blake-work 8)
(define int-order-blake-wall 6)
(define (int-order-blake f x)
  (and (int-guard-raw (lambda () (bk-applicable? f x)))
       (let ((v (int-call-with-budget-f int-order-blake-work (/ int-order-blake-wall (* 1.0 (max int-order-blake-work 1)))
                                        (lambda () (int-blake-fallback f x)))))
         (and (pair? v) (equal? (car v) 'ok) (int-order-accept (cadr v) f x)))))
(define (int-order-pass f x)
  (or (int-in-task (lambda () (int-order-risch f x)))
      (int-in-task (lambda () (int-order-nested f x)))
      (int-in-task (lambda () (int-order-blake f x)))))

(define (int-antiderivative-or-rubi* f x)
  (let ((v (int-call-with-budget-f int-rubi-first-work int-rubi-first-wall-factor
                                   (lambda () (int-antiderivative f x)))))
    (if (and (pair? v) (equal? (car v) 'ok))
        (list 'cascade (cadr v))
        (let ((r (int-in-task (lambda () (int-rubi-first f x)))))
          (if r
              (list 'rubi r)
              (let ((o (int-order-pass f x)))
                (if o (list 'rubi o) (list 'cascade (int-antiderivative f x)))))))))

(define (integrate e &rest more)
  (let* ((args (int-parse-args e more)) (f (car args)) (x (cadr args)) (lims (cdr (cdr args))))
    (cond ((not (symbol? x)) (error "integrate: переменная интегрирования — символ"))
          ((object? f) (let ((r (try-method 'integrate (list f) (list f x)))) (if r (car r) (list 'integrate f x))))
          ((null? lims) (int-task-budget
                         (lambda ()
                          (int-sf-real-final
                         ; STEPS.LIMIT.3: каждая ступень — в остатке бюджета задачи (int-in-task); уточняющие ступени
                         ; (refine/complete) при исчерпании возвращают прежний ответ
                         (or (let ((P (int-in-task (lambda () (int-param-integrate f x)))))
                               (and P (int-optional (int-refine-secs) (lambda () (int-refine-by-rubi P f x)) P)))
                             (let* ((A (int-antiderivative-or-rubi f x))
                                    (F (and (equal? (car A) 'cascade) (cadr A)))
                                    (F1 (and F (int-optional (int-refine-secs) (lambda () (int-refine-by-rubi F f x)) F)))
                                    (F2 (and F1 (int-in-task-or (lambda () (int-ansatz-complete-cheap F1 f x)) F1)))
                                    (F3 (and F2 (int-in-task-or (lambda () (int-rubi-complete F2 f x)) F2)))
                                    ; SPEED.CASCADE: частичный ответ — сначала быстрые распознаватели по целой f (подстановка, анзац, Блейк,
                                    ; вложенный радикал: int-quick, ≤ 2,5 с каждый), потом дорогой int-resid-complete (полный integrate по
                                    ; остаткам: профиль r251 — 249 с на 31 задаче с частичным ответом, до 24 с на задачу, в среднем 8 с;
                                    ; после него на quick не оставалось бюджета, а 16 из 57 взятых TIMEOUT брал именно quick, со старта на 22,8 с)
                                    (Q (and F3 (int-partial-open? F3) (int-in-task (lambda () (int-quick-fallbacks f x)))))
                                    (G (and F3 (not Q) (int-in-task-or (lambda () (int-resid-complete F3 f x)) F3))))
                               (or (and (equal? (car A) 'rubi) (cadr A))   ; RUBI.FIRST: ответ короткого прохода Rubi
                                   Q
                                   (and G (not (int-partial-open? G)) G)
                                   ; INT.HEUR.2: частичный ответ с невзятым остатком раньше обрывал каскад (оставались только
                                   ; Блейк, подстановка и приём по структуре — они не пробовались); теперь они идут по целому f,
                                   ; а частичный ответ возвращается, только если и они отказали
                                   (and G (or (int-in-task (lambda () (int-blake-fallback f x)))
                                              (int-in-task (lambda () (int-subst-fallback f x)))
                                              (int-in-task (lambda () (int-nested-fallback f x)))
                                              (int-in-task (lambda () (int-heur-fallback f x))) G))
                                   (int-in-task (lambda () (int-quick-fallbacks f x)))
                                   (int-in-task (lambda () (int-rubi-fallback (int-pre-trig f) x)))
                                   (int-in-task (lambda () (int-hz-fallback f x)))
                                   (int-in-task (lambda () (int-pg-fallback f x)))
                                   (int-in-task (lambda () (int-blake-fallback f x)))
                                   (int-in-task (lambda () (int-subst-fallback f x)))
                                   (int-in-task (lambda () (int-nested-fallback f x)))
                                   (int-in-task (lambda () (int-heur-fallback f x)))
                                   (int-in-task (lambda () (int-invsub-fallback f x)))
                                   (int-in-task (lambda () (int-trigalg-fallback f x)))
                                   (int-in-task (lambda () (int-mixed-fallback f x)))
                                   (int-in-task (lambda () (int-powsubst-fallback f x)))
                                   ; TIMEOUT.CASCADE: у анзаца своего бюджета не было (до остатка задачи, на hebisch/10123 36 с при 3 с лимита)
                                   (int-capped (* 2 int-ansatz-time-limit) (lambda () (int-ansatz-fallback f x)))
                                   (int-in-task (lambda () (int-partial-fallback f x)))
                                   (begin (int-note-refusal-steps f x)
                                          (int-unevaluated-final f x)))))
                         f x))))
          ((= (length lims) 2) (int-definite f x (car lims) (cadr lims)))
          ; внутренний пятый аргумент 'classic (его ставит definite): только первообразная и пределы, без обращения к definite
          ((and (= (length lims) 3) (equal? (nth lims 2) 'classic)) (int-definite-classic f x (car lims) (cadr lims)))
          (else (error "integrate: ожидается (integrate e x) или (integrate e x a b)")))))
