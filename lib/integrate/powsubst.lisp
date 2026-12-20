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
         (with-step ('int-substitution "Подстановка t^Q = L(x) (радикалы дробно-линейного выражения)"
                      (int-form f x)
                      :comment "t^Q = (A·x+B)/(C·x+D) (Q — НОК знаменателей дробных степеней L): радикалы уходят, интеграл по t берётся каскадом, ответ и доказательство переносятся обратно"
                      :after (lambda (v) (if v (int-p v) "")))
           ; бюджет ступени — в работе, в остатке задачи (STEPS.LIMIT.3, как у прочих ступеней каскада)
           (let* ((rr (int-call-with-budget int-powsubst-time-limit
                                            (lambda () (int-guard-raw (lambda () (int-powsubst f x)))))))
             (let ((r (and (pair? rr) (equal? (car rr) 'ok) (cadr rr))))
               (and r (not (equal? r 'unknown)) r)))))))
