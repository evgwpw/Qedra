; integrate/nested.lisp — ступень каскада «вложенный радикал от линейного» (шаг INT.SUBST.1)
;
; f = R(x, N), где N = (a + b·(c+d·x)^(1/m))^(1/n), a, b, c, d — числа или параметры (без x), R рациональна; все радикалы f — степени
; N и L = (c+d·x)^(1/m) (L может стоять и вне N), остальное рационально по x. Замена t = N: L = w = (tⁿ − a)/b, x = (wᵐ − c)/d,
; f·dx/dt — рациональная функция t; ∫ по t — обычный каскад (рациональный интегратор), обратная подстановка t = N, int-check по
; ИСХОДНОМУ f и численная проверка самой F. Распознавание точное и дешёвое (обход дерева): иная форма — отказ без перебора.
; Место в каскаде: после скрытой подстановки (int-subst-fallback), до приёма по структуре и анзаца; бюджет int-nested-time-limit.
; Внутренние имена: nb-.
(module integrate
  (export int-nested-subst int-nested-stats))

(define int-nested-time-limit 8)
(define nb-t 'nb-t)
(define nb-depth 0)
(define nb-why #f)
(define (int-nested-stats) nb-why)

; радикал: (^ B r), r рациональное нецелое, или (sqrt B), B содержит x → (B . r), иначе #f
(define (nb-rad e x)
  (cond ((not (op-expr? e)) #f)
        ((and (equal? (car e) 'sqrt) (= (length e) 2) (contains-sym? (cadr e) x)) (cons (cadr e) 1/2))
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e)) (equal? (type-of (caddr e)) 'rational)
              (not (integer? (caddr e))) (contains-sym? (cadr e) x))
         (cons (cadr e) (caddr e)))
        (else #f)))

(define nb-heads '(+ - * / ^ sqrt neg))

; все радикалы на любой глубине (в том числе внутри оснований): список (B . r); 'bad — в f есть что-то кроме + − · / ^ sqrt от x
(define (nb-collect e x)
  (cond ((not (op-expr? e)) '())
        ((not (contains-sym? e x)) '())
        ((not (member? (car e) nb-heads)) 'bad)
        (else
         (let* ((r (nb-rad e x))
                (sub (if r (cadr e) #f))
                (kids (let loop ((l (cdr e)) (acc '()))
                        (cond ((null? l) acc)
                              (else (let ((c (nb-collect (car l) x)))
                                      (if (equal? c 'bad) 'bad (loop (cdr l) (append acc c)))))))))
           (cond ((equal? kids 'bad) 'bad)
                 ((and (equal? (car e) '^) (= (length e) 3) (not (nb-rad e x)) (contains-sym? (caddr e) x)) 'bad)
                 (r (cons r kids))
                 (else kids))))))

(define (nb-den r)   ; знаменатель рационального r > 0 (наименьшее n с n·r целым)
  (let loop ((n 1)) (if (integer? (* n r)) n (loop (+ n 1)))))
(define (nb-den-all rs) (foldl (lambda (acc r) (lcm acc (nb-den r))) 1 rs))

; многочлен первой степени c + d·x: (c d) или #f
(define (nb-linear B x)
  (let* ((c (try (simplify (subst (list '= x 0) B)) (lambda (e) #f)))
         (d (and c (try (simplify (list '- (subst (list '= x 1) B) c)) (lambda (e) #f)))))
    (and c d (not (contains-sym? c x)) (not (contains-sym? d x)) (not (equal? d 0))
         (equal? (try (simplify (list '- B c (list '* d x))) (lambda (e) 'err)) 0)
         (list c d))))

; замена радикалов: N-ветвь — t^(n·r), L-ветвь — w^(m·r), x — xt; прочее радикалы — отказ (#f через 'nb-fail)
(define (nb-rewrite e x Bo n L0 m tv wt xt)
  (cond ((equal? e x) xt)
        ((not (op-expr? e)) e)
        ((not (contains-sym? e x)) e)
        (else
         (let ((r (nb-rad e x)))
           (cond ((and r (equal? (car r) Bo)) (list '^ tv (* n (cdr r))))
                 ((and r (equal? (car r) L0)) (list '^ wt (* m (cdr r))))
                 (r 'nb-fail)
                 (else
                  (let ((kids (map (lambda (a) (nb-rewrite a x Bo n L0 m tv wt xt)) (cdr e))))
                    (if (member? 'nb-fail kids) 'nb-fail (cons (car e) kids)))))))))

; разбор формы: (Bo n L0 m a b c d) или #f
(define (nb-analyze f x)
  (let ((rs (nb-collect f x)))
    (and (pair? rs) (not (equal? rs 'bad))
         (let* ((outer (filter (lambda (r) (pair? (let ((c (nb-collect (car r) x))) (if (equal? c 'bad) '(bad) c)))) rs))
                (obases (su-dedup (map car outer))))
           (and (= (length obases) 1)
                (let* ((Bo (car obases))
                       (inner (nb-collect Bo x))
                       (ibases (su-dedup (map car inner))))
                  (and (not (equal? inner 'bad)) (= (length ibases) 1)
                       (let* ((L0 (car ibases))
                              (lin (nb-linear L0 x))
                              (exps (map cdr inner))
                              (m (nb-den (car exps))))
                         (and lin
                              (equal? (car exps) (/ 1 m))
                              (every? (lambda (r) (equal? r (car exps))) exps)
                              (let* ((w 'nb-w)
                                     (Bw (nb-rewrite Bo x 'nb-none 1 L0 m 'nb-none w x))
                                     ; w — просто w^1: L0^(1/m) → w^(m·1/m)
                                     (a (and (not (equal? Bw 'nb-fail)) (try (simplify (subst (list '= w 0) Bw)) (lambda (e) #f))))
                                     (b (and a (try (simplify (list '- (subst (list '= w 1) Bw) a)) (lambda (e) #f)))))
                                (and a b (not (contains-sym? Bw x)) (not (equal? b 0))
                                     (not (contains-sym? a x)) (not (contains-sym? b x))
                                     (equal? (try (simplify (list '- Bw a (list '* b w))) (lambda (e) 'err)) 0)
                                     (let* ((others (filter (lambda (r) (not (member? r outer))) rs))
                                            (n (nb-den-all (map cdr outer)))
                                            (mm (nb-den-all (append (map cdr others) exps))))
                                       (and (every? (lambda (r) (or (equal? (car r) L0) (equal? (car r) Bo))) rs)
                                            (equal? mm m)
                                            (list Bo n L0 m a b (car lin) (cadr lin)))))))))))))))

(define (nb-applicable? f x)
  (and (= nb-depth 0) (= su-depth 0) (= he-depth 0)
       (let ((rs (nb-collect f x)))
         (and (pair? rs) (not (equal? rs 'bad))
              (any? (lambda (r) (pair? (let ((c (nb-collect (car r) x))) (if (equal? c 'bad) '() c)))) rs)))))

(define (nb-run f x)
  (let ((an (nb-analyze f x)))
    (if (not an)
        (begin (set! nb-why 'form) #f)
        (let* ((Bo (nth an 0)) (n (nth an 1)) (L0 (nth an 2)) (m (nth an 3)) (a (nth an 4)) (b (nth an 5))
               (c (nth an 6)) (d (nth an 7)) (tv nb-t)
               (wt (list '/ (list '- (list '^ tv n) a) b))
               (xt (list '/ (list '- (list '^ wt m) c) d))
               (fr (nb-rewrite f x Bo n L0 m tv wt xt))
               (dx (and (not (equal? fr 'nb-fail)) (try (diff tv xt) (lambda (e) #f))))
               (g (and dx (try (together (simplify (list '* fr dx))) (lambda (e) #f)))))
          (cond ((not g) (set! nb-why 'rewrite) #f)
                ((contains-sym? g x) (set! nb-why 'not-rational) #f)
                (else
                 (set! nb-depth (+ nb-depth 1))
                 (let ((G (unwind-protect
                            (try (integrate g tv) (lambda (e) #f))
                            (set! nb-depth (- nb-depth 1)))))
                   (cond ((or (not G) (equal? G 'unknown) (int-has-integrate? G)) (set! nb-why 'integral-fails) #f)
                         (else
                          (let* ((F0 (replace-expr G tv (list '^ Bo (/ 1 n))))
                                 (F (try (simplify F0) (lambda (e) F0))))
                            (cond ((and (not (contains-sym? F tv)) (not (he-piecewise-new? F f))
                                        (int-check F f x) (su-num-ok? F f x))
                                   (set! nb-why #f) F)
                                  (else (set! nb-why 'check-fails) #f))))))))))))

; (int-nested-subst f x) → F (F′ = f, int-check + численная проверка F) или #f; причина — (int-nested-stats)
(define (int-nested-subst f x)
  (set! nb-why 'form)
  (let ((r (call-with-time-limit int-nested-time-limit
                                 (lambda () (try (nb-run f x) (lambda (e) (set! nb-why 'error) #f))))))
    (cond ((and (pair? r) (equal? (car r) 'ok)) (cadr r))
          (else (set! nb-why 'timeout) #f))))
