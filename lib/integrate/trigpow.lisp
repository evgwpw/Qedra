; trigpow.lisp — ∫ c·sin^p x·cos^q x dx между кратными π/2 (шаг MIT.BEE.OFF; интегралы Валлиса)
;
; p, q — целые ≥ 0. На четверти [kπ/2, (k+1)π/2] подстановка x = kπ/2 + t сводит интеграл к ±W(p, q) с
;   W(p, q) = ∫_0^{π/2} sin^p t cos^q t dt = (p−1)!!·(q−1)!!/(p+q)!! · (π/2, если p и q чётны; иначе 1)   ((−1)!! = 1),
; знак четверти σ_k: k mod 4 = 0 → +1, 1 → (−1)^q, 2 → (−1)^(p+q), 3 → (−1)^p ((sin, cos)(kπ/2 + t) = (sin t, cos t),
; (cos t, −sin t), (−sin t, −cos t), (−cos t, sin t)). Ответ c·W·Σ σ_k точен, без разложения по формуле понижения степени
; (cos^2020 по [0, 2π]: 1010 шагов рекуррентности — минуты). До 60 в степени ответ сверяется квадратурой. Внутренние имена: tp-.

(module integrate
  (export))

(define (tp-dfact n)
  (let loop ((k n) (acc 1))
    (if (<= k 1) acc (loop (- k 2) (* acc k)))))

; разбор e → (c p q) | #f: c — число, множители sin(x), cos(x), их натуральные степени
(define (tp-parse e x)
  (let loop ((fs (if (and (pair? e) (equal? (car e) '*)) (cdr e) (list e))) (c 1) (p 0) (q 0))
    (cond ((null? fs) (and (> (+ p q) 0) (list c p q)))
          ((number? (car fs)) (loop (cdr fs) (* c (car fs)) p q))
          ((equal? (car fs) (list 'sin x)) (loop (cdr fs) c (+ p 1) q))
          ((equal? (car fs) (list 'cos x)) (loop (cdr fs) c p (+ q 1)))
          ((and (pair? (car fs)) (equal? (car (car fs)) '^) (= (length (car fs)) 3)
                (integer? (caddr (car fs))) (> (caddr (car fs)) 0))
           (let ((b (cadr (car fs))) (n (caddr (car fs))))
             (cond ((equal? b (list 'sin x)) (loop (cdr fs) c (+ p n) q))
                   ((equal? b (list 'cos x)) (loop (cdr fs) c p (+ q n)))
                   (else #f))))
          (else #f))))

; число четвертей π/2 от нуля до границы (целое) | #f
(define (tp-quarters v)
  (let ((n (and (not (int-inf? v)) (int-num v))))
    (and n (let* ((k (/ n 1.5707963267948966)) (m (floor (+ k 0.5))))
             (and (< (abs (- k m)) 0.000000001) (< (abs m) 100000) m)))))

(define (tp-even? n) (= (modulo n 2) 0))

(define (tp-sigma k p q)
  (let ((r (modulo k 4)))
    (cond ((= r 0) 1)
          ((= r 1) (if (tp-even? q) 1 -1))
          ((= r 2) (if (tp-even? (+ p q)) 1 -1))
          (else (if (tp-even? p) 1 -1)))))

(define (tp-try e x a b)
  (let ((pr (and (not (x-free? e x)) (tp-parse (simplify e) x))))
    (and pr
         (let ((m1 (tp-quarters a)) (m2 (tp-quarters b)))
           (and m1 m2
                (let* ((c (car pr)) (p (cadr pr)) (q (caddr pr))
                       (lo (min m1 m2)) (hi (max m1 m2))
                       (n (let loop ((k lo) (acc 0)) (if (>= k hi) acc (loop (+ k 1) (+ acc (tp-sigma k p q))))))
                       (w (/ (* (tp-dfact (- p 1)) (tp-dfact (- q 1))) (tp-dfact (+ p q))))
                       (w2 (if (and (tp-even? p) (tp-even? q)) (list '* w (list '/ 'pi 2)) w))
                       (v (simplify (list '* (if (< m2 m1) -1 1) c n w2))))
                  (and (or (> (+ p q) 60) (int-quad-agrees? e x a b v '())) v)))))))
