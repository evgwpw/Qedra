; integrate/powsubst.lisp — INT.UNINT.2a (A1): подстановка для дробных степеней линейного выражения L = a + b·x (в т. ч. L = x).
; Если все дробные степени в подынтегральном — степени одного L (x^(p/q), √(1+c·x), (d+e1·x)^(2/3), …),
; замена L = t^Q (Q = НОК знаменателей) убирает радикалы: x = (t^Q − a)/b, dx = Q·t^(Q−1)·dt/b;
; интегрируем по t обычным каскадом, ответ возвращаем подстановкой t = L^(1/Q). Доказательство неэлементарности
; по t переносится на x: элементарная первообразная F(x) дала бы элементарную F(x(t)).

(module integrate
  (export))

(define int-powsubst-time-limit 12)

; дробные степени: список (основание . знаменатель показателя) с основанием, зависящим от x
(define (ips-fracs e x)
  (cond ((not (pair? e)) '())
        ((and (equal? (car e) '^) (= (length e) 3) (contains-sym? (cadr e) x)
              (rational-number? (caddr e)) (not (integer? (caddr e))))
         (cons (cons (cadr e) (denom (caddr e)))
               (ips-fracs (cadr e) x)))
        ((and (equal? (car e) 'sqrt) (= (length e) 2) (contains-sym? (cadr e) x))
         (cons (cons (cadr e) 2) (ips-fracs (cadr e) x)))
        (else (apply append (map (lambda (a) (ips-fracs a x)) (cdr e))))))

(define (ips-has-frac? e v)                                          ; остались ли дробные степени выражения с v
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) '^) (= (length e) 3) (contains-sym? (cadr e) v)
              (rational-number? (caddr e)) (not (integer? (caddr e)))) #t)
        ((and (equal? (car e) 'sqrt) (= (length e) 2) (contains-sym? (cadr e) v)) #t)
        (else (any? (lambda (a) (ips-has-frac? a v)) (cdr e)))))

(define (ips-other-conds cs)
  (filter (lambda (c) (not (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary)))) cs))

; L = (A·x + B)/(C·x + D0) (дробно-линейная, включая линейную при C = 0, D0 = 1) →
; (A B C D0 det), det = A·D0 − B·C ≠ 0 | #f
(define (ips-mobius L x)
  (let ((tg (try (together L) (lambda (e) L))))
    (let ((n (numer tg)) (d (denom tg)))
      (and (try (and (polynomial? n x) (<= (degree n x) 1)
                     (polynomial? d x) (<= (degree d x) 1))
                (lambda (e) #f))
           (let* ((A (if (= (degree n x) 1) (simplify (coeff n x 1)) 0))
                  (B (simplify (coeff n x 0)))
                  (C (if (= (degree d x) 1) (simplify (coeff d x 1)) 0))
                  (D0 (simplify (coeff d x 0)))
                  (det (simplify (list '- (list '* A D0) (list '* B C)))))
             (and (x-free? A x) (x-free? B x) (x-free? C x) (x-free? D0 x) (x-free? det x)
                  (not (equal? det 0))
                  (or (not (equal? A 0)) (not (equal? B 0)))
                  (or (not (equal? C 0)) (not (equal? D0 0)))
                  (list A B C D0 det)))))))

; замена дробных степеней L^r на t^(Q·r)
(define (ips-replace-pows e L t Q)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) '^) (= (length e) 3) (equal? (cadr e) L)
              (rational-number? (caddr e)) (not (integer? (caddr e))))
         (list '^ t (simplify (list '* Q (caddr e)))))
        (else (cons (car e) (map (lambda (a) (ips-replace-pows a L t Q)) (cdr e))))))

; (int-powsubst f x) → первообразная F(x) по f или #f; при доказанной неэлементарности форма f попадает в rs-ne-table
(define (int-powsubst f x)
  (let* ((fr (ips-fracs f x))
         (bases (let loop ((rs fr) (acc '()))
                  (cond ((null? rs) acc)
                        ((member? (car (car rs)) acc) (loop (cdr rs) acc))
                        (else (loop (cdr rs) (cons (car (car rs)) acc))))))
         (L (and (= (length bases) 1) (car bases)))
         (mb (and L (ips-mobius L x)))
         (Q (if (null? fr) 1 (foldl lcm 1 (map cdr fr)))))
    (and mb (> Q 1) (<= Q 16)
         (let* ((A (nth mb 0)) (B (nth mb 1)) (C (nth mb 2)) (D0 (nth mb 3)) (det (nth mb 4))
                (t (int-fresh-t f x))
                (u (list '^ t Q))
                (den (simplify (list '- (list '* C u) A)))
                (xexpr (simplify (list '/ (list '- B (list '* D0 u)) den)))
                (dx (simplify (list '/ (list '* Q (list '^ t (- Q 1)) det) (list '^ den 2))))
                (g (simplify (list '* dx (replace-expr (ips-replace-pows f L t Q) x xexpr)))))
           (and (not (contains-sym? g x)) (not (ips-has-frac? g t))
                (let* ((cc (capture-conditions
                            (lambda ()
                              (let ((r (try (integrate g t) (lambda (e) 'err))))
                                (and (pair? r) (not (equal? r 'unknown)) (not (int-has-integrate? r)) r)))))
                       (r (car cc)) (conds (ips-other-conds (cadr cc)))
                       (dcond (and (not (number? det)) (list '/= det 0))))
                  (cond ((and r (not (int-has-integrate? r)))
                         (let* ((F0 (simplify (replace-expr r t (list '^ L (/ 1 Q)))))
                                (F (he-accept F0 f x)))
                           (and F (begin
                                    (if dcond (record-condition dcond "integrate: подстановка t^Q = (A·x+B)/(C·x+D) — определитель A·D−B·C не ноль"))
                                    (for-each (lambda (c) (record-condition (car c) (cadr c))) conds)
                                    F))))
                        ((risch::rs-ne-known? (simplify (int-norm g)) t)
                         (if dcond (record-condition dcond "integrate: подстановка t^Q = (A·x+B)/(C·x+D) — определитель A·D−B·C не ноль"))
                         (for-each (lambda (c) (record-condition (car c) (cadr c))) conds)
                         (risch::rs-ne-add! (int-norm f) x)
                         #f)
                        (else #f))))))))

(define (int-powsubst-fallback f0 x)
  (let ((f (int-norm f0)))
    (and (not (int-ne-proved? f x))
         (or (with-step ('int-substitution "Подстановка t^Q = L(x) (радикалы дробно-линейного выражения)"
                      (int-form f x)
                      :comment "t^Q = (A·x+B)/(C·x+D) (Q — НОК знаменателей дробных степеней L): радикалы уходят, интеграл по t берётся каскадом, ответ и доказательство переносятся обратно"
                      :after (lambda (v) (if v (int-p v) "")))
           ; бюджет ступени — в работе, в остатке задачи (STEPS.LIMIT.3, как у прочих ступеней каскада)
           (let* ((rr (int-call-with-budget int-powsubst-time-limit
                                            (lambda () (int-guard-raw (lambda () (int-powsubst f x)))))))
             (let ((r (and (pair? rr) (equal? (car rr) 'ok) (cadr rr))))
               (and r (not (equal? r 'unknown)) r))))
             ; USUB.VERDICT: после отказа — перенос вердикта через замену x = ψ(u) (ответа не даёт, только условие)
             (int-usub-verdict f0 f x)))))

; ---------- USUB.VERDICT: перенос вердикта неэлементарности через замену переменной ----------
; Замена u = φ(x) с обратной x = ψ(u) переводит ∫f dx в ∫g du, g(u) = f(ψ(u))·ψ′(u). Если для g доказано «элементарной первообразной
; нет», то её нет и у f: F элементарна ⇒ F(ψ(u)) — элементарная первообразная g (ψ элементарна). Обратная ψ строится только для φ из
; списка (uv-inv): x; c + φ₁, c·φ₁ (c ∈ ℚ); φ₁^r (r ∈ ℚ, r ≠ 0, 1, не чётное целое); √φ₁; exp φ₁; log φ₁; дробно-линейная (C ≠ 0).
; Остальные φ — переноса нет. Проверки — общие с mx-transfer-ne! (mixed.lisp): g без x, константы ℚ (mx-flag-consts-h?), отображение
; численно (mx-map-ok?); сверх них — точное равенство f = g(φ)·φ′ символьно (simplify до 0) и вердикт для ровно этой формы g
; (условие risch-nonelementary от внутреннего integrate по u либо таблица Риша). Только условие: ответа ступень не даёт.
(define uv-heads '(+ * ^ sqrt exp log sin cos tan cot sec csc sinh cosh tanh coth asin acos atan acot asinh acosh atanh acoth))
(define int-usub-verdict-time-limit 5)   ; секунд на один кандидат
(define uv-max-cands 3)
(define uv-busy #f)                      ; защита от вложения: внутренний integrate по u ступень не запускает

(define (uv-rat? c) (and (number? c) (rational-number? c)))

(define (uv-inv-mobius phi x w)
  (let ((mb (and (pair? phi) (member? (car phi) '(* ^)) (ips-mobius phi x))))
    (and mb
         (let ((A (nth mb 0)) (B (nth mb 1)) (C (nth mb 2)) (D0 (nth mb 3)))
           (and (every? uv-rat? (list A B C D0)) (not (= C 0))
                (simplify (list '/ (list '- B (list '* D0 w)) (list '- (list '* C w) A))))))))

; x как выражение от w (φ(x) = w) или #f
(define (uv-inv phi x w)
  (cond ((equal? phi x) w)
        ((or (not (pair? phi)) (x-free? phi x)) #f)
        (else (or (uv-inv-mobius phi x w) (uv-inv-step phi x w)))))

(define (uv-inv-step phi x w)
  (let ((h (car phi)))
    (cond ((member? h '(+ *))
           (let ((cs (filter (lambda (t) (x-free? t x)) (cdr phi)))
                 (vs (filter (lambda (t) (not (x-free? t x))) (cdr phi))))
             (and (= (length vs) 1)
                  (let ((c (simplify (cons h (cons (if (equal? h '+) 0 1) cs)))))
                    (and (uv-rat? c) (or (equal? h '+) (not (= c 0)))
                         (uv-inv (car vs) x (simplify (if (equal? h '+) (list '- w c) (list '/ w c)))))))))
          ((and (equal? h '^) (= (length phi) 3) (x-free? (caddr phi) x))
           (let ((r (caddr phi)))
             (and (uv-rat? r) (not (= r 0)) (not (= r 1))
                  (not (and (integer? r) (= (modulo r 2) 0)))
                  (uv-inv (cadr phi) x (list '^ w (/ 1 r))))))
          ((and (equal? h 'sqrt) (= (length phi) 2)) (uv-inv (cadr phi) x (list '^ w 2)))
          ((and (equal? h 'exp) (= (length phi) 2)) (uv-inv (cadr phi) x (list 'log w)))
          ((and (equal? h 'log) (= (length phi) 2)) (uv-inv (cadr phi) x (list 'exp w)))
          (else #f))))

; причина вердикта для g по u: текст условия внутреннего integrate | таблица Риша | #f
(define (uv-proof-reason g u conds)
  (let* ((key (list 'risch-nonelementary (int-unevaluated g u '())))
         (hit (filter (lambda (c) (equal? (car c) key)) conds)))
    (cond ((pair? hit) (cadr (car hit)))
          ((int-guard-raw (lambda () (risch::rs-ne-known? (simplify (int-norm g)) u)))
           "таблица Риша")
          (else #f))))

; приведение аргументов функций (и оснований степеней) к общему знаменателю: sin(1/(1 + (1−w)/w)) → sin(w) — simplify такого
; не сворачивает; преобразование тождественное (рациональные аргументы), на проверку равенства f = g(φ)φ′ не влияет
(define (uv-tog a) (if (pair? a) (try (simplify (together a)) (lambda (e) a)) a))
(define (uv-canon e)
  (if (pair? e)
      (let* ((as (map uv-canon (cdr e)))
             (n (simplify (cons (car e) (if (member? (car e) '(+ *)) as (map uv-tog as))))))
        (if (equal? (car e) '+) (uv-tog n) n))
      e))

; проверки отображения: g без x, константы ℚ, f = g(φ)·φ′ — символьно (разность упрощается в 0) и численно (общий mx-map-ok?)
(define (uv-map-ok? f x phi u g)
  (and (mx-flag-xfree? g u x 'risch)
       (mx-flag-consts-h? f x 1 g u uv-heads)
       (equal? (try (simplify (uv-canon (list '+ f (list '* -1 (replace-expr g u phi) (diff x phi))))) (lambda (e) #f)) 0)
       (mx-map-ok? f x 1 g u phi)))

(define (uv-try f0 f x phi)
  (let* ((u (int-fresh-t f x))
         (psi (uv-inv phi x u))
         (g (and psi (try (int-norm (uv-canon (simplify (list '* (replace-expr f x psi) (diff u psi))))) (lambda (e) #f)))))
    (and g
         (uv-map-ok? f x phi u g)
         (let* ((rr (int-call-with-budget
                     int-usub-verdict-time-limit
                     (lambda ()
                       (set! uv-busy #t)
                       (unwind-protect
                         (capture-conditions (lambda () (int-guard-raw (lambda () (integrate g u)))))
                         (set! uv-busy #f)))))
                (cc (and (pair? rr) (equal? (car rr) 'ok) (cadr rr)))
                (why (and cc (uv-proof-reason g u (cadr cc)))))
           (and why
                (begin
                  (record-step 'mx-transfer "Перенос отказа на исходный интеграл"
                               (string-append "замена " (to-string u) " = " (alg-mp phi) " (обратная x = " (alg-mp psi)
                                              " элементарна): ∫ f dx = ∫ " (alg-mp g) " d" (to-string u)
                                              "; для g доказано, что первообразной нет; " why)
                               (int-form f x) 'nonelementary)
                  (record-condition
                   (list 'risch-nonelementary (int-unevaluated f0 x '()))
                   (string-append "замена переменной " (to-string u) " = " (alg-mp phi) " (обратная x = " (alg-mp psi)
                                  " элементарна): ∫ f dx = ∫ " (alg-mp g) " d" (to-string u) ", внутренний вердикт для интеграла по "
                                  (to-string u) " — "
                                  why "; f = g(φ(x))·φ′(x) проверено символьно и численно, константы ℚ — "
                                  "элементарной первообразной нет (если бы F была элементарной, F(ψ(u)) была бы элементарной первообразной g)"))
                  #t))))))

(define (int-usub-verdict f0 f x)
  (and (not uv-busy)
       (mx-leaves-ok-h? f (list x) uv-heads)
       (let ((cands (take (filter (lambda (g) (and (not (int-slope g x)) (uv-inv g x 'uv-w)))
                                  (int-sort-by-size (int-dedupe (int-subexprs f x))))
                          uv-max-cands)))
         (and (int-first (lambda (phi) (int-guard-raw (lambda () (uv-try f0 f x phi)))) cands) #f))))
