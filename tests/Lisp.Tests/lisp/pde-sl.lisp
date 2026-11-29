; pde-sl.lisp — задача Штурма–Лиувилля, нули Бесселя, собственные функции (PDE.1).

(define slt-eq '(= (+ (diff (diff (X x) x) x) (* lambda (X x))) 0))
(define (slt-d0 p) (list '= (list 'at (list 'diff '(X x) 'x) (list '= 'x p)) 0))   ; X′(p) = 0
(define slt-xd0 '(= (X 0) 0))
(define slt-xdL '(= (X L) 0))
(define slt-n0 (slt-d0 0))
(define slt-nL (slt-d0 'L))
(define slt-dom '(x 0 L))
(define slt-robin-L '(= (+ (at (diff (X x) x) (= x L)) (* h (X L))) 0))
(define slt-lam-n '(/ (* (^ n 2) (^ pi 2)) (^ L 2)))
(define slt-lam-half '(/ (* (^ (+ n -1/2) 2) (^ pi 2)) (^ L 2)))

(define (slt-solve &rest bcs) (apply sturm-liouville (append (list slt-eq '(X x)) bcs)))
(define (slt-fam r i) (nth (pde-field r :families) i))
(define (slt-same? a b) (equal? (simplify (list '- a b)) 0))
(define (slt-chk phi lam &rest more)
  (apply sturm-liouville-check (append (list slt-eq '(X x) phi lam) more)))

(deftest "PDE.1: Дирихле — λn = (nπ/L)², φn = sin(nπx/L), норма L/2"
  (let* ((r (slt-solve slt-xd0 slt-xdL slt-dom)) (f (slt-fam r 0)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :kind) 'dirichlet)
    (assert-equal (length (pde-field r :families)) 1)
    (assert-equal (pde-field f :from) 1)
    (assert-true (slt-same? (pde-field f :lambda) slt-lam-n))
    (assert-true (slt-same? (pde-field f :function) '(sin (/ (* n pi x) L))))
    (assert-true (slt-same? (pde-field f :norm) '(/ L 2)))
    (assert-equal (sturm-liouville-orthogonality r) 'numeric)
    ; условия списком [X(0) = 0, X(L) = 0] и другой порядок аргументов
    (assert-equal (pde-field (slt-solve (list slt-xd0 slt-xdL) slt-dom) :kind) 'dirichlet)
    (assert-equal (pde-field (slt-solve slt-dom slt-xdL slt-xd0) :kind) 'dirichlet)))

(deftest "PDE.1: отрезок [a, b] со сдвигом и коэффициент при λ"
  (let* ((r (slt-solve '(= (X 1) 0) '(= (X 3) 0) '(x 1 3))) (f (slt-fam r 0)))
    (assert-true (slt-same? (pde-field f :function) '(sin (/ (* n pi (- x 1)) 2))))
    (assert-true (slt-same? (pde-field f :lambda) '(/ (^ (* n pi) 2) 4)))
    (assert-true (slt-same? (pde-field f :norm) 1))
    (assert-equal (sturm-liouville-orthogonality r) 'numeric))
  ; X″ + 4λX = 0: λ = μ²/4
  (let* ((r (sturm-liouville '(= (+ (diff (diff (X x) x) x) (* 4 lambda (X x))) 0) '(X x) slt-xd0 slt-xdL slt-dom))
         (f (slt-fam r 0)))
    (assert-true (slt-same? (pde-field f :lambda) '(/ (* (^ n 2) (^ pi 2)) (* 4 (^ L 2)))))
    (assert-equal (sturm-liouville-check '(= (+ (diff (diff (X x) x) x) (* 4 lambda (X x))) 0) '(X x)
                                         (pde-field f :function) (pde-field f :lambda) slt-xd0 slt-xdL slt-dom)
                  #t))
  ; -X″ = λX и другое имя параметра
  (let* ((r (sturm-liouville '(= (* -1 (diff (diff (X x) x) x)) (* nu (X x))) '(X x) slt-xd0 slt-xdL slt-dom :lambda 'nu)))
    (assert-equal (pde-status r) 'ok)
    (assert-true (slt-same? (pde-field (slt-fam r 0) :lambda) slt-lam-n))))

(deftest "PDE.1: Нейман — cos, λ0 = 0 отдельно (n = 0), норма piecewise по n"
  (let* ((r (slt-solve slt-n0 slt-nL slt-dom)) (f (slt-fam r 0)))
    (assert-equal (pde-field r :kind) 'neumann)
    (assert-equal (pde-field f :from) 0)
    (assert-true (slt-same? (pde-field f :function) '(cos (/ (* n pi x) L))))
    (assert-true (slt-same? (pde-field f :lambda) slt-lam-n))
    (assert-equal (pde-field f :norm) '(piecewise (((= n 0) L) (#t (* 1/2 L)))))
    (assert-equal (simplify (subst '((n 0)) (pde-field f :lambda))) 0)
    (assert-equal (sturm-liouville-orthogonality r) 'numeric)))

(deftest "PDE.1: смешанные условия — (n − 1/2)π/L"
  (let* ((r1 (slt-solve slt-xd0 slt-nL slt-dom)) (f1 (slt-fam r1 0))
         (r2 (slt-solve slt-n0 slt-xdL slt-dom)) (f2 (slt-fam r2 0)))
    (assert-equal (pde-field r1 :kind) 'mixed)
    (assert-true (slt-same? (pde-field f1 :lambda) slt-lam-half))
    (assert-true (slt-same? (pde-field f1 :function) '(sin (/ (* (- n 1/2) pi x) L))))
    (assert-true (slt-same? (pde-field f1 :norm) '(/ L 2)))
    (assert-true (slt-same? (pde-field f2 :lambda) slt-lam-half))
    (assert-true (slt-same? (pde-field f2 :function) '(cos (/ (* (- n 1/2) pi x) L))))
    (assert-equal (sturm-liouville-orthogonality r1) 'numeric)
    (assert-equal (sturm-liouville-orthogonality r2) 'numeric)))

(deftest "PDE.1: периодические условия на [−π, π] — пары cos nx / sin nx"
  (let* ((r (slt-solve '(= (X (* -1 pi)) (X pi))
                       '(= (at (diff (X x) x) (= x (* -1 pi))) (at (diff (X x) x) (= x pi)))
                       '(x (* -1 pi) pi)))
         (c (slt-fam r 0)) (s (slt-fam r 1)))
    (assert-equal (pde-field r :kind) 'periodic)
    (assert-equal (length (pde-field r :families)) 2)
    (assert-equal (pde-field c :from) 0)
    (assert-equal (pde-field c :function) '(cos (* n x)))
    (assert-equal (pde-field s :function) '(sin (* n x)))
    (assert-equal (pde-field c :lambda) '(^ n 2))
    (assert-equal (pde-field c :norm) '(piecewise (((= n 0) (* 2 pi)) (#t pi))))
    (assert-equal (pde-field s :norm) 'pi)
    (assert-equal (sturm-liouville-orthogonality r) 'numeric)
    ; на [0, 2π] — тот же результат с учётом периода
    (assert-equal (pde-field (slt-fam (slt-solve '(= (X 0) (X (* 2 pi))) '(= (at (diff (X x) x) (= x 0)) (at (diff (X x) x) (= x (* 2 pi)))) '(x 0 (* 2 pi))) 1) :function)
                  '(sin (* n x)))))

(deftest "PDE.1: Робен — голова eigen-root, уравнение, числа против бисекции 1e-10"
  (let* ((r (slt-solve slt-xd0 slt-robin-L slt-dom)) (f (slt-fam r 0))
         (eqn (pde-field f :equation)))
    (assert-equal (pde-field r :kind) 'robin)
    (assert-equal (car (pde-field f :mu)) 'eigen-root)
    (assert-equal (caddr (pde-field f :mu)) 'n)
    (assert-true (slt-same? (cadr eqn) '(+ (* h (sin (* mu L))) (* mu (cos (* mu L))))))
    (assert-equal (pde-field f :lambda) (simplify (list '^ (pde-field f :mu) 2)))
    ; числа: L = 1, h = 2; независимая бисекция g(μ) = h sin μ + μ cos μ на ((k − 1/2)π, kπ)
    (let ((g (lambda (m) (eval-num (list '+ (list '* 2 (list 'sin m)) (list '* m (list 'cos m))))))
          (pi* 3.141592653589793))
      (for-each
       (lambda (k)
         (let ((root (eigen-root-num eqn k '((L 1) (h 2))))
               (ref (let loop ((lo (* (- k 0.5) pi*)) (hi (* k pi*)) (i 0))
                      (if (= i 100)
                          (/ (+ lo hi) 2)
                          (let ((mid (/ (+ lo hi) 2)))
                            (if (< (* (g lo) (g mid)) 0) (loop lo mid (+ i 1)) (loop mid hi (+ i 1))))))))
           (assert-true (< (abs (- root ref)) 1e-10))))
       '(1 2 3)))
    ; форма tan μ = −μ/h (полюса отбрасываются): корни те же
    (let ((e1 (eigen-root-num '(= (tan mu) (/ (* -1 mu) 2)) 1)) (e2 (eigen-root-num '(= (tan mu) (/ (* -1 mu) 2)) 2)))
      (assert-true (< (abs (- e1 2.2889297281034)) 1e-9))
      (assert-true (< (abs (- e2 5.0869850941023)) 1e-9)))
    ; значение выражения с головой: условие на правом конце выполнено
    (let ((m (pde-field f :mu)))
      (assert-true (< (abs (eigen-root-eval (list '+ (list '* 'h (list 'sin (list '* 'L m))) (list '* m (list 'cos (list '* 'L m))))
                                            '((L 1.7) (h 0.6) (n 2))))
                      1e-9)))
    (assert-equal (sturm-liouville-orthogonality r) 'numeric)))

(deftest "PDE.1: Робен на обоих концах и Нейман–Робен — ортогональность и условия"
  (let* ((rr (slt-solve '(= (+ (at (diff (X x) x) (= x 0)) (* -1 a (X 0))) 0) slt-robin-L slt-dom))
         (nr (slt-solve slt-n0 slt-robin-L slt-dom))
         (rd (slt-solve '(= (+ (at (diff (X x) x) (= x 0)) (* -1 a (X 0))) 0) slt-xdL slt-dom)))
    (assert-equal (pde-field rr :kind) 'robin)
    (assert-equal (sturm-liouville-orthogonality rr) 'numeric)
    (assert-equal (sturm-liouville-orthogonality nr) 'numeric)
    (assert-equal (sturm-liouville-orthogonality rd) 'numeric)
    (let ((f (slt-fam rr 0)))
      (assert-equal (sturm-liouville-check slt-eq '(X x) (pde-field f :function) (pde-field f :lambda)
                                           '(= (+ (at (diff (X x) x) (= x 0)) (* -1 a (X 0))) 0) slt-robin-L slt-dom)
                    #t))))

(deftest "PDE.1: нули Бесселя — j_{0,1}, j_{1,1}, j_{0,3}, голова, eval-num, полуцелые"
  (assert-true (< (abs (- (bessel-zero-num 0 1) 2.404825557695773)) 1e-10))
  (assert-true (< (abs (- (bessel-zero-num 1 1) 3.8317059702075125)) 1e-10))
  (assert-true (< (abs (- (bessel-zero-num 0 3) 8.653727912911012)) 1e-9))
  (assert-true (< (abs (- (bessel-zero-num 2 1) 5.135622301840683)) 1e-9))
  (assert-equal (bessel-zero 0 1) '(bessel-zero 0 1))
  (assert-true (< (abs (- (eval-num '(bessel-zero 0 1)) 2.404825557695773)) 1e-10))
  (assert-true (< (abs (- (eval-num '(+ (bessel-zero 1 1) 1)) 4.8317059702075125)) 1e-10))
  ; J_ν(j_{ν,k}) = 0
  (assert-true (< (abs (eval-num (list 'bessel-j 0 (bessel-zero-num 0 5)))) 1e-9))
  ; ν = ±1/2: нули элементарны
  (assert-equal (bessel-zero 1/2 3) (simplify '(* 3 pi)))
  (assert-equal (bessel-zero -1/2 2) (simplify '(* 3/2 pi)))
  (assert-true (< (abs (- (bessel-zero-num 1/2 2) (* 2 3.141592653589793))) 1e-12))
  (assert-equal (bessel-zero-num 0 0) #f)
  ; входной язык
  (assert-equal (math-eval "bessel_zero(0, 1)") '(bessel-zero 0 1)))

(deftest "PDE.1: собственные функции Бесселя J_ν(j r/R) — норма R²/2·J_{ν+1}²"
  (let* ((b (bessel-eigen 0 'n 'r 'R)))
    (assert-equal (pde-field b :function) '(bessel-j 0 (* (^ R -1) r (bessel-zero 0 n))))
    (assert-equal (pde-field b :lambda) '(* (^ R -2) (^ (bessel-zero 0 n) 2)))
    (assert-equal (pde-field b :norm) '(* 1/2 (^ R 2) (^ (bessel-j 1 (bessel-zero 0 n)) 2)))
    (assert-equal (bessel-eigen-check 0 'n 'r 'R (pde-field b :lambda) (pde-field b :function)) 'numeric)
    (assert-equal (bessel-eigen-check 0 'n 'r 'R (pde-field b :lambda) (pde-field b :function) :norm (pde-field b :norm)) 'numeric)
    ; подделки
    (assert-equal (bessel-eigen-check 0 'n 'r 'R '(/ (bessel-zero 0 n) R) (pde-field b :function)) #f)
    (assert-equal (bessel-eigen-check 0 'n 'r 'R (pde-field b :lambda) (pde-field b :function) :norm '(* 1/2 (^ R 2))) #f)
    (assert-equal (bessel-eigen-check 0 'n 'r 'R '(^ (/ 3/2 R) 2) '(bessel-j 0 (/ (* 3/2 r) R))) #f)
    (assert-equal (bessel-eigen-check 1 'n 'r 'R (pde-field b :lambda) (pde-field b :function)) #f))
  (let ((b1 (bessel-eigen 1 'n 'r 'R)))
    (assert-equal (bessel-eigen-check 1 'n 'r 'R (pde-field b1 :lambda) (pde-field b1 :function) :norm (pde-field b1 :norm)) 'numeric))
  ; ν = 1/2 — элементарно
  (let ((bh (bessel-eigen 1/2 'n 'r 'R)))
    (assert-equal (bessel-eigen-check 1/2 'n 'r 'R (pde-field bh :lambda) (pde-field bh :function) :norm (pde-field bh :norm)) 'numeric)))

(deftest "PDE.1: собственные функции Лежандра P_n(cos θ) — λ = n(n+1), норма 2/(2n+1)"
  (let ((l2 (legendre-eigen 2 'th)) (l3 (legendre-eigen 3 'th)))
    (assert-equal (pde-field l2 :lambda) 6)
    (assert-equal (pde-field l2 :norm) 2/5)
    (assert-equal (pde-field l3 :lambda) 12)
    (assert-equal (pde-field l3 :norm) 2/7)
    (assert-equal (legendre-eigen-check 2 'th 6 (pde-field l2 :function) :norm 2/5) 'numeric)
    (assert-equal (legendre-eigen-check 3 'th 12 (pde-field l3 :function) :norm 2/7) 'numeric)
    ; подделки: λ, норма, функция
    (assert-equal (legendre-eigen-check 2 'th 5 (pde-field l2 :function)) #f)
    (assert-equal (legendre-eigen-check 2 'th 6 (pde-field l2 :function) :norm 1/5) #f)
    (assert-equal (legendre-eigen-check 3 'th 12 (pde-field l2 :function)) #f)))

(deftest "PDE.1: сертификат — верные ответы (#t точно, numeric при корне и норме)"
  (let ((phi '(sin (/ (* n pi x) L))))
    (assert-equal (slt-chk phi slt-lam-n slt-xd0 slt-xdL slt-dom) #t)
    (assert-equal (slt-chk phi slt-lam-n slt-xd0 slt-xdL slt-dom :norm '(/ L 2)) 'numeric)
    (assert-equal (slt-chk '(cos (/ (* n pi x) L)) slt-lam-n slt-n0 slt-nL slt-dom) #t)
    (assert-equal (slt-chk '(sin (/ (* (+ n -1/2) pi x) L)) slt-lam-half slt-xd0 slt-nL slt-dom) #t)
    (assert-equal (slt-chk '(cos (* n x)) '(^ n 2) '(= (X (* -1 pi)) (X pi))
                           '(= (at (diff (X x) x) (= x (* -1 pi))) (at (diff (X x) x) (= x pi))) '(x (* -1 pi) pi))
                  #t))
  ; Робен: условие с корнем — по определению корня (точно), норма — численно
  (let* ((f (slt-fam (slt-solve slt-xd0 slt-robin-L slt-dom) 0)))
    (assert-equal (slt-chk (pde-field f :function) (pde-field f :lambda) slt-xd0 slt-robin-L slt-dom) #t)
    (assert-equal (slt-chk (pde-field f :function) (pde-field f :lambda) slt-xd0 slt-robin-L slt-dom
                           :norm (pde-field f :norm))
                  'numeric)))

(deftest "PDE.1: сертификат — 12 подделок → #f"
  (let ((phi '(sin (/ (* n pi x) L))) (lam slt-lam-n))
    ; 1. не та λ (нет квадрата L)
    (assert-equal (slt-chk phi '(/ (* (^ n 2) (^ pi 2)) L) slt-xd0 slt-xdL slt-dom) #f)
    ; 2. не тот знак λ
    (assert-equal (slt-chk phi '(* -1 (/ (* (^ n 2) (^ pi 2)) (^ L 2))) slt-xd0 slt-xdL slt-dom) #f)
    ; 3. нарушено условие: cos вместо sin на Дирихле
    (assert-equal (slt-chk '(cos (/ (* n pi x) L)) lam slt-xd0 slt-xdL slt-dom) #f)
    ; 4. нулевая функция
    (assert-equal (slt-chk 0 lam slt-xd0 slt-xdL slt-dom) #f)
    ; 5. не та норма
    (assert-equal (slt-chk phi lam slt-xd0 slt-xdL slt-dom :norm 'L) #f)
    ; 6. не та частота функции
    (assert-equal (slt-chk '(sin (/ (* n pi x) (* 2 L))) lam slt-xd0 slt-xdL slt-dom) #f)
    ; 7. sin для условий Неймана
    (assert-equal (slt-chk phi lam slt-n0 slt-nL slt-dom) #f)
    ; 8. n вместо n − 1/2 для смешанных
    (assert-equal (slt-chk phi lam slt-xd0 slt-nL slt-dom) #f)
    ; 9. λ от n − 1/2 при частоте n
    (assert-equal (slt-chk phi slt-lam-half slt-xd0 slt-xdL slt-dom) #f)
    ; 10. Робен: условие Дирихле на правом конце вместо Робена
    (let ((f (slt-fam (slt-solve slt-xd0 slt-robin-L slt-dom) 0)))
      (assert-equal (slt-chk (pde-field f :function) (pde-field f :lambda) slt-xd0 slt-xdL slt-dom) #f)
      ; 11. Робен: удвоенная λ
      (assert-equal (slt-chk (pde-field f :function) (list '* 2 (pde-field f :lambda)) slt-xd0 slt-robin-L slt-dom) #f)
      ; 12. Робен: другой знак h в условии
      (assert-equal (slt-chk (pde-field f :function) (pde-field f :lambda) slt-xd0
                             '(= (+ (at (diff (X x) x) (= x L)) (* -1 h (X L))) 0) slt-dom)
                    #f))
    ; ненулевое значение в нуле
    (assert-equal (slt-chk '(+ 1 (sin (/ (* n pi x) L))) lam slt-xd0 slt-xdL slt-dom) #f)))

(deftest "PDE.1: отказы — честный unknown с причиной, без «решения нет»"
  (let ((nh (slt-solve '(= (X 0) 1) slt-xdL slt-dom))
        (d1 (sturm-liouville '(= (+ (diff (diff (X x) x) x) (diff (X x) x) (* lambda (X x))) 0) '(X x) slt-xd0 slt-xdL slt-dom))
        (neg (slt-solve slt-xd0 '(= (+ (at (diff (X x) x) (= x L)) (* -1 (X L))) 0) slt-dom))
        (one (slt-solve slt-xd0 slt-dom))
        (nodom (slt-solve slt-xd0 slt-xdL))
        (nol (sturm-liouville '(= (+ (diff (diff (X x) x) x) (X x)) 0) '(X x) slt-xd0 slt-xdL slt-dom)))
    (for-each (lambda (r) (assert-equal (pde-status r) 'unknown) (assert-true (string? (pde-field r :comment))))
              (list nh d1 neg one nodom nol))
    (assert-true (string-contains? (pde-field neg :comment) "λ ≤ 0"))
    (assert-error (sturm-liouville slt-eq 'X slt-xd0 slt-xdL slt-dom))))

(deftest "PDE.1: входной язык — sturm_liouville, sturm_liouville_check, bessel_zero"
  (let ((r (math-eval "sturm_liouville(X'' + lambda*X = 0, X(x), X(0) = 0, X(L) = 0, [x, 0, L])"))
        (rn (math-eval "sturm_liouville(X'' + lambda*X = 0, X(x), [X'(0) = 0, X'(L) = 0], [x, 0, L])"))
        (rp (math-eval "sturm_liouville(X'' + lambda*X = 0, X(x), X(-pi) = X(pi), X'(-pi) = X'(pi), [x, -pi, pi])"))
        (rr (math-eval "sturm_liouville(X'' + lambda*X = 0, X(x), X(0) = 0, X'(L) + h*X(L) = 0, [x, 0, L])")))
    (assert-equal (pde-field r :kind) 'dirichlet)
    (assert-true (slt-same? (pde-field (slt-fam r 0) :function) '(sin (/ (* n pi x) L))))
    (assert-equal (pde-field rn :kind) 'neumann)
    (assert-equal (pde-field rp :kind) 'periodic)
    (assert-equal (pde-field rr :kind) 'robin))
  (assert-equal (math-show (math-eval "sturm_liouville_check(X'' + lambda*X = 0, X(x), sin(n*pi*x/L), (n*pi/L)^2, X(0) = 0, X(L) = 0, [x, 0, L])")) "true")
  (assert-equal (math-show (math-eval "sturm_liouville_check(X'' + lambda*X = 0, X(x), sin(n*pi*x/L), -(n*pi/L)^2, X(0) = 0, X(L) = 0, [x, 0, L])")) "false")
  (assert-equal (math-eval "bessel_zero(0, 2)") '(bessel-zero 0 2))
  (assert-true (< (abs (- (eval-num (math-eval "bessel_zero(0, 2)")) 5.520078110286311)) 1e-9)))

(deftest "PDE.1: шаг pde-eigen — brief, ru и en"
  (let* ((th (lambda () (sturm-liouville slt-eq '(X x) slt-xd0 slt-xdL slt-dom)))
         (cr (capture-step-log th 'brief 'ru))
         (ce (capture-step-log th 'brief 'en))
         (sr (steps-text (cadr cr) (caddr cr) 'ru))
         (se (steps-text (cadr ce) (caddr ce) 'en)))
    (assert-true (member? 'pde-eigen (step-rules (cadr (capture-step-log th)))))
    (assert-true (string-contains? sr "Собственные значения и функции"))
    (assert-true (string-contains? sr "тип условий: Дирихле"))
    (assert-true (string-contains? se "Eigenvalues and eigenfunctions"))
    (assert-true (string-contains? se "type of conditions: Dirichlet"))
    (assert-true (string-contains? se "squared norm"))
    (assert-true (not (string-contains? se "Собственные")))
    (assert-true (not (string-contains? se "норма")))))
