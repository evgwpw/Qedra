; EVALNUM.NEGZERO: численные elliptic-f/e при |амплитуде| > π/2 (сведение φ = φ₀ + nπ)

(define en-simpson
  (lambda (g a b n)
    (let ((h (/ (- b a) n)))
      (let loop ((i 1) (s (+ (g a) (g b))))
        (if (>= i n) (* s (/ h 3))
            (loop (+ i 1) (+ s (* (if (odd? i) 4 2) (g (+ a (* i h)))))))))))

(define en-k 0.6)
(define (en-fint t) (/ 1 (sqrt (- 1 (* en-k en-k (sin t) (sin t))))))
(define (en-eint t) (sqrt (- 1 (* en-k en-k (sin t) (sin t)))))
(define (en-num e) (let ((v (eval-num e))) (if (pair? v) (car v) v)))
(define (en-close? a b) (< (abs (- a b)) 1e-9))

(deftest "evalnum-zero/1: elliptic-f(φ, k) при φ = 2,5; 4,0; −3,0 — квадратура и сумма F(φ₀) + 2nK"
  (let ((K (en-num (list 'elliptic-k en-k))))
    (for-each
      (lambda (pr)
        (let ((phi (car pr)) (n (cdr pr)))
          (assert-true (en-close? (en-num (list 'elliptic-f phi en-k)) (en-simpson en-fint 0 phi 4000)))
          (assert-true (en-close? (en-num (list 'elliptic-f phi en-k))
                                  (+ (en-num (list 'elliptic-f (- phi (* n 3.141592653589793)) en-k)) (* 2 n K))))))
      '((2.5 . 1) (4.0 . 1) (-3.0 . -1)))))

(deftest "evalnum-zero/2: elliptic-e(φ, k) при φ = 2,5; 4,0; −3,0 — квадратура и сумма E(φ₀) + 2nE"
  (let ((E (en-num (list 'elliptic-ec en-k))))
    (for-each
      (lambda (pr)
        (let ((phi (car pr)) (n (cdr pr)))
          (assert-true (en-close? (en-num (list 'elliptic-e phi en-k)) (en-simpson en-eint 0 phi 4000)))
          (assert-true (en-close? (en-num (list 'elliptic-e phi en-k))
                                  (+ (en-num (list 'elliptic-e (- phi (* n 3.141592653589793)) en-k)) (* 2 n E))))))
      '((2.5 . 1) (4.0 . 1) (-3.0 . -1)))))

; int-check ответы с elliptic-f пропускает ('skip), поэтому проверяем сами: центральная разность F против f
(deftest "evalnum-zero/3: ∫dx/√(1+x⁴) — численная производная ответа равна подынтегральному при x = 0,5 и 1,5 (амплитуда > π/2)"
  (let* ((f (math-eval "1/sqrt(1+x^4)"))
         (F (math-eval "integrate(1/sqrt(1+x^4), x)")))
    (for-each
      (lambda (p)
        (let* ((h 1e-5)
               (fv (lambda (q) (en-num (replace-expr F 'x q))))
               (d (/ (- (fv (+ p h)) (fv (- p h))) (* 2 h)))
               (fp (en-num (replace-expr f 'x p))))
          (assert-true (< (abs (- d fp)) 1e-6))))
      '(0.5 1.2 1.5))))

; ---------- −0.0 в мнимой части eval-num: вещественный вход — главная ветвь вещественного числа ----------
(define (en-im v) (if (and (pair? v) (equal? (car v) '+)) (cadr (caddr v)) (if (and (pair? v) (equal? (car v) '*)) (cadr v) 0)))
(define (en-ev s) (eval-num (math-read s)))

(deftest "evalnum-zero/4: деление и произведение на отрицательное вещественное — результат вещественный, log с +iπ"
  (assert-true (number? (en-ev "2/(-1.6)")))
  (assert-true (number? (en-ev "-(1.25)")))
  (assert-true (number? (en-ev "3*(-0.5)/2")))
  (assert-true (< (abs (- (en-im (en-ev "log(2/(-1.6))")) 3.141592653589793)) 1e-12))
  (assert-true (< (abs (- (en-im (en-ev "log(-1.25)")) 3.141592653589793)) 1e-12))
  (assert-true (equal? (en-ev "log(2/(-1.6))") (en-ev "log(-1.25)")))
  (assert-true (equal? (en-ev "log(-3*0.5)") (en-ev "log(-1.5)"))))

(deftest "evalnum-zero/5: sqrt и дробная степень отрицательного вещественного — одна ветвь независимо от записи"
  (assert-true (equal? (en-ev "sqrt(2/(-1.6))") (en-ev "sqrt(-1.25)")))
  (assert-true (> (en-im (en-ev "sqrt(2/(-1.6))")) 0))
  (assert-true (equal? (en-ev "(2/(-1.6))^(1/3)") (en-ev "(-1.25)^(1/3)")))
  (assert-true (> (en-im (en-ev "(2/(-1.6))^(1/3)")) 0)))

(deftest "evalnum-zero/6: atanh и log на отрицательных вещественных — запись не меняет значение"
  (assert-true (equal? (en-ev "atanh(2/(-1.6))") (en-ev "atanh(-1.25)")))
  (assert-true (equal? (en-ev "log(-1.25)-log(2/(-1.6))") 0.0)))

(deftest "evalnum-zero/7: hebisch/9688 — int-check в x = 0,5 и x = 3 принимает верный ответ и отвергает log(−1) с неверным знаком"
  (let* ((s "(((-16*x*log(2)+8*x^2)*exp(x)+4*(8*x^3-8*x^2)*log(2)^2+2*(-16*x^4+16*x^3)*log(2)+8*x^5-8*x^4)*log((exp(x)+2*(-x^2+x)*log(2)+x^3-x^2)/(2*log(2)-x))+(2*(20*x^2+8*x)*log(2)-20*x^3-12*x^2)*exp(x)+4*(-24*x^4+24*x^3+4*x^2)*log(2)^2+2*(48*x^5-48*x^4-8*x^3)*log(2)-24*x^6+24*x^5+4*x^4)/((10*log(2)-5*x)*exp(x)+4*(-5*x^2+5*x)*log(2)^2+2*(10*x^3-10*x^2)*log(2)-5*x^4+5*x^3)")
         (f (math-eval s))
         (good (math-eval "4/5*x^2+8/5*x^3-4/5*x^2*log(-1)+4/5*x^2*log(x-2*log(2))-4/5*x^2*log(x^3-x^2+2*x*log(2)-2*x^2*log(2)+exp(x))"))
         (bad (math-eval "4/5*x^2+8/5*x^3+4/5*x^2*log(-1)+4/5*x^2*log(x-2*log(2))-4/5*x^2*log(x^3-x^2+2*x*log(2)-2*x^2*log(2)+exp(x))"))
         (resid (lambda (F p)
                  (let ((a (eval-num (replace-expr (diff 'x F) 'x p))) (b (eval-num (replace-expr f 'x p))))
                    (num-abs (eval-num (list '- a b)))))))
    (for-each (lambda (p) (assert-true (< (resid good p) 1e-6)) (assert-true (> (resid bad p) 1))) '(1/2 3))
    (assert-true (int-check good f 'x))
    (assert-true (not (int-check bad f 'x)))))

; INT.FIX2.e: на разрезе atanh = ½[ln(1+x) − ln(1−x)] (e^atanh x = √(1+x)/√(1−x)); знак не зависит от записи аргумента
(deftest "evalnum-zero/8: atanh на разрезе — x > 1: −iπ/2, x < −1: +iπ/2 (знак не зависит от −0.0 деления); acoth через atanh(1/z)"
  (assert-true (< (abs (- (en-im (en-ev "atanh(2)")) -1.5707963267948966)) 1e-12))
  (assert-true (< (abs (- (en-im (en-ev "atanh(-2)")) 1.5707963267948966)) 1e-12))
  (assert-true (< (abs (- (en-im (en-ev "atanh(4/2)")) -1.5707963267948966)) 1e-12))
  (assert-true (equal? (en-ev "atanh(3/(-1.5))") (en-ev "atanh(-2)")))
  (assert-true (< (abs (- (en-im (en-ev "acoth(0.5)")) -1.5707963267948966)) 1e-12))
  (assert-true (< (abs (- (en-im (en-ev "acoth(-0.5)")) 1.5707963267948966)) 1e-12)))

(deftest "evalnum-zero/9: exp(atanh) = √(1+x)/√(1−x) на обеих сторонах разреза (основа ответов Rubi с (1−a·x)^p·e^(2p·atanh))"
  (for-each
    (lambda (z)
      (let ((l (en-ev (string-append "exp(atanh(" z "))")))
            (r (en-ev (string-append "sqrt(1+(" z "))/sqrt(1-(" z "))"))))
        (assert-true (< (num-abs (eval-num (list '- l r))) 1e-9))))
    '("2" "-2" "3/2" "-5/2" "0.3" "-0.3")))

(deftest "evalnum-zero/10: INT.FIX2.e — x·exp(atanh(a·x)): ответ принимается int-check, верен по обе стороны |a·x| = 1"
  (let* ((f (math-eval "x*exp(atanh(a*x))"))
         (F (integrate f 'x)))
    (assert-true (pair? F))
    (assert-true (not (contains-sym? F 'integrate)))
    (assert-true (int-check F f 'x))
    (for-each
      (lambda (pr)
        (let* ((a (car pr)) (p (cdr pr)) (h 1e-6)
               (ev (lambda (e q) (eval-num (replace-expr (replace-expr e 'a a) 'x q))))
               (d (lambda (q) (ev F q)))
               (dd (/ (eval-num (list '- (d (+ p h)) (d (- p h)))) (* 2 h))))
          (assert-true (< (num-abs (eval-num (list '- dd (ev f p)))) 1e-5))))
      '((1.0 . -3.0) (1.0 . -0.4) (1.0 . 1.5) (0.7 . 3.0) (-2.3 . -3.0) (-2.3 . 0.4)))))
