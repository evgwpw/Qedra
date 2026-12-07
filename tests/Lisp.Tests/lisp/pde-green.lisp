; pde-green.lisp — функции Грина (PDE.5): каталог, отражения, Штурм — Лиувилль, билинейный ряд, pdsolve.

(define pgr-eps 1e-9)
(define (pgr-ok? v) (member? v '(#t numeric partial)))
(define (pgr-near? a b) (< (abs (- a b)) (* pgr-eps (+ 1 (abs b)))))
(define (pgr-val e rules) (eval-num (subst rules e)))
(define (pgr-rhs r) (caddr (car (pde-solutions r))))
(define (pgr-has? e s) (or (equal? e s) (and (pair? e) (any? (lambda (z) (pgr-has? z s)) e))))
(define (pgr-ss r) (list (pde-status r) (pde-field r :check)))

; ---------- каталог фундаментальных решений ----------

(deftest "PDE.5: каталог — Лаплас ℝ² и ℝ³: −log r/(2π), 1/(4πr), L G = 0 и поток = 1 точно"
  (let ((g2 (green-fundamental 'laplace 2)) (g3 (green-fundamental 'laplace 3)) (g4 (green-fundamental 'laplace 4)))
    (assert-equal (green-status g2) 'ok)
    (assert-equal (green-certificate g2) #t)
    (assert-equal (green-certificate g3) #t)
    (assert-equal (green-certificate g4) #t)
    (assert-true (pgr-near? (pgr-val (green-kernel g2) '((r 0.5))) (/ (- (log 0.5)) (* 2 3.141592653589793))))
    (assert-true (pgr-near? (pgr-val (green-kernel g3) '((r 0.5))) (/ 1 (* 4 3.141592653589793 0.5))))
    (assert-true (pgr-near? (pgr-val (green-kernel g4) '((r 2.0))) (/ 1 (* 4 (^ 3.141592653589793 2) 4.0))))))

(deftest "PDE.5: каталог — Гельмгольц 3D e^{ikr}/(4πr) точно, 2D (i/4)H₀⁽¹⁾(kr) численно"
  (let ((g3 (green-fundamental 'helmholtz 3 'k)) (g2 (green-fundamental 'helmholtz 2 'k)))
    (assert-equal (green-status g3) 'ok)
    (assert-equal (green-certificate g3) #t)
    (assert-equal (green-status g2) 'ok)
    (assert-true (pgr-ok? (green-certificate g2)))
    ; Re (i/4)H₀⁽¹⁾ = −Y₀/4
    (assert-true (pgr-near? (car (pgr-parts (green-kernel g2) '((k 1.0) (r 0.8)))) (* -0.25 (eval-num '(bessel-y 0 0.8)))))))

(define (pgr-parts e rules)
  (let ((v (eval-num (subst rules e))))
    (cond ((number? v) (list v 0))
          ((and (pair? v) (equal? (car v) '+) (= (length v) 3)) (list (cadr v) (cadr (caddr v))))
          (else (list 0 0)))))

(deftest "PDE.5: каталог — тепло 1D/3D (e^{−r²/4kt}/(4πkt)^{n/2}) и волна 1D θ(ct − |x|)/(2c)"
  (let ((h1 (green-fundamental 'heat 1 'k)) (h3 (green-fundamental 'heat 3 'k)) (w (green-fundamental 'wave 1 'c)))
    (assert-equal (green-status h1) 'ok)
    (assert-true (pgr-ok? (green-certificate h1)))
    (assert-equal (green-status h3) 'ok)
    (assert-true (pgr-ok? (green-certificate h3)))
    (assert-true (pgr-near? (pgr-val (green-kernel h1) '((r 0.4) (t 0.7) (k 1.3)))
                            (/ (exp (/ (- 0.16) (* 4 1.3 0.7))) (sqrt (* 4 3.141592653589793 1.3 0.7)))))
    (assert-equal (green-status w) 'ok)
    (pgr-assert-near (pgr-val (green-kernel w) '((r 0.2) (t 1.0) (c 2.0))) 0.25)
    (pgr-assert-near (pgr-val (green-kernel w) '((r 3.0) (t 1.0) (c 2.0))) 0.0)))

(define (pgr-assert-near a b) (assert-true (< (abs (- a b)) 1e-9)))

(deftest "PDE.5: подделки каталога → #f (1/(2πr) вместо 1/(4πr), знак, log без 2π, 1/r², ядро без нормировки, e^{−r²/2kt}, 1/c)"
  (assert-equal (green-fundamental-check 'laplace 3 '(/ 1 (* 2 pi r))) #f)
  (assert-equal (green-fundamental-check 'laplace 3 '(/ -1 (* 4 pi r))) #f)
  (assert-equal (green-fundamental-check 'laplace 2 '(/ (log r) (* 2 pi))) #f)
  (assert-equal (green-fundamental-check 'laplace 2 '(/ (* -1 (log r)) pi)) #f)
  (assert-equal (green-fundamental-check 'laplace 3 '(/ 1 (* 4 pi (^ r 2)))) #f)
  (assert-equal (green-fundamental-check 'helmholtz 3 '(/ (exp (* %i k r)) (* 2 pi r)) 'k) #f)
  (assert-equal (green-fundamental-check 'heat 1 '(* 2 (^ (* 4 pi k t) -1/2) (exp (/ (* -1 (^ r 2)) (* 4 k t)))) 'k) #f)
  (assert-equal (green-fundamental-check 'heat 1 '(* (^ (* 4 pi k t) -1/2) (exp (/ (* -1 (^ r 2)) (* 2 k t)))) 'k) #f)
  (assert-equal (green-fundamental-check 'wave 1 '(* (/ 1 c) (heaviside (- (* c t) (abs r)))) 'c) #f)
  ; верное ядро проходит
  (assert-true (pgr-ok? (green-fundamental-check 'laplace 3 '(/ 1 (* 4 pi r))))))

; ---------- отражения ----------

(deftest "PDE.5: отражения на полупрямой — тепло и волна, Дирихле (нечётное) и Нейман (чётное продолжение)"
  (let ((hd (green-reflection 'heat 'half-line 'dirichlet 'k)) (hn (green-reflection 'heat 'half-line 'neumann 'k))
        (wd (green-reflection 'wave 'half-line 'dirichlet 'c)) (wn (green-reflection 'wave 'half-line 'neumann 'c))
        (pt '((x 0.6) (xi 1.1) (t 0.7) (k 1.3))))
    (assert-equal (green-status hd) 'ok)
    (assert-true (pgr-ok? (green-certificate hd)))
    (assert-equal (green-status hn) 'ok)
    (assert-equal (green-status wd) 'ok)
    (assert-equal (green-status wn) 'ok)
    ; G_D(0) = 0, G_N′(0) = 0
    (assert-true (pgr-near? (pgr-val (subst '((x 0)) (green-kernel hd)) pt) 0.0))
    (assert-true (pgr-near? (pgr-val (subst '((x 0)) (diff 'x (green-kernel hn))) pt) 0.0))
    ; G_D = K(x − ξ) − K(x + ξ)
    (let* ((K (lambda (s) (/ (exp (/ (* -1 s s) (* 4 1.3 0.7))) (sqrt (* 4 3.141592653589793 1.3 0.7)))))
           (d (pgr-val (green-kernel hd) pt)))
      (assert-true (pgr-near? d (- (K -0.5) (K 1.7)))))))

(deftest "PDE.5: отражения — полуплоскость (Дирихле, Нейман), ядро Пуассона y/(π((x−ξ)²+y²))"
  (let ((hp (green-reflection 'laplace 'half-plane 'dirichlet)) (hn (green-reflection 'laplace 'half-plane 'neumann)))
    (assert-equal (green-status hp) 'ok)
    (assert-true (pgr-ok? (green-certificate hp)))
    (assert-equal (green-status hn) 'ok)
    (assert-equal (green-field hp :poisson-kernel) '(/ y (* pi (+ (^ (- x xi) 2) (^ y 2)))))
    (assert-true (pgr-near? (pgr-val (subst '((y 0)) (green-kernel hp)) '((x 0.3) (xi -0.4) (eta 0.5))) 0.0))
    (assert-true (> (pgr-val (green-kernel hp) '((x 0.3) (y 0.8) (xi -0.4) (eta 0.5))) 0))))

(deftest "PDE.5: отражения — шар, инверсия Кельвина ξ* = R²ξ/ρ²: G = 1/(4πd) − (R/ρ)/(4πd*), на сфере 0"
  (let ((b (green-reflection 'laplace 'ball 'dirichlet 'R)))
    (assert-equal (green-status b) 'ok)
    (assert-true (pgr-ok? (green-certificate b)))
    (assert-true (pgr-near? (pgr-val (subst '((r 2.0)) (green-kernel b)) '((rho 0.7) (gamma 1.1) (R 2.0))) 0.0))
    (let ((b2 (green-reflection 'laplace 'ball 'dirichlet 3)))
      (assert-equal (green-status b2) 'ok))))

(deftest "PDE.5: подделки отражений → #f (не та отражённая точка, знак, множитель, R/ρ пропущен)"
  ; полупрямая: точка x + 2ξ вместо x + ξ; сложение при Дирихле
  (assert-equal (green-reflection-check 'heat 'half-line 'dirichlet
                  '(+ (* (^ (* 4 pi k t) -1/2) (exp (/ (* -1 (^ (- x xi) 2)) (* 4 k t))))
                      (* -1 (^ (* 4 pi k t) -1/2) (exp (/ (* -1 (^ (+ x (* 2 xi)) 2)) (* 4 k t))))) 'k) #f)
  (assert-equal (green-reflection-check 'heat 'half-line 'dirichlet
                  '(+ (* (^ (* 4 pi k t) -1/2) (exp (/ (* -1 (^ (- x xi) 2)) (* 4 k t))))
                      (* (^ (* 4 pi k t) -1/2) (exp (/ (* -1 (^ (+ x xi) 2)) (* 4 k t))))) 'k) #f)
  ; полуплоскость: 1/(2π) вместо 1/(4π); плюс вместо минуса; η → 2η
  (assert-equal (green-reflection-check 'laplace 'half-plane 'dirichlet
                  '(* (/ -1 (* 2 pi)) (log (/ (+ (^ (- x xi) 2) (^ (- y eta) 2)) (+ (^ (- x xi) 2) (^ (+ y eta) 2)))))) #f)
  (assert-equal (green-reflection-check 'laplace 'half-plane 'dirichlet
                  '(* (/ 1 (* 4 pi)) (log (/ (+ (^ (- x xi) 2) (^ (- y eta) 2)) (+ (^ (- x xi) 2) (^ (+ y eta) 2)))))) #f)
  (assert-equal (green-reflection-check 'laplace 'half-plane 'dirichlet
                  '(* (/ -1 (* 4 pi)) (log (/ (+ (^ (- x xi) 2) (^ (- y eta) 2)) (+ (^ (- x xi) 2) (^ (- y (* 2 eta)) 2)))))) #f)
  ; шар: без множителя R/ρ
  (assert-equal (green-reflection-check 'laplace 'ball 'dirichlet
                  '(- (/ 1 (* 4 pi (sqrt (+ (^ r 2) (^ rho 2) (* -2 r rho (cos gamma))))))
                      (/ 1 (* 4 pi (sqrt (+ (^ r 2) (/ (^ R 4) (^ rho 2)) (* -2 r (/ (^ R 2) rho) (cos gamma))))))) 'R) #f))

; ---------- Штурм — Лиувилль ----------

(deftest "PDE.5: Грин Штурма — Лиувилля: −u″ = f на [0, 1], Дирихле → G = x<(1 − x>)"
  (let* ((g (green-sl 1 0 '(x 0 1) 'dirichlet 'dirichlet)) (k (green-kernel g)))
    (assert-equal (green-status g) 'ok)
    (assert-equal (green-certificate g) #t)
    (assert-equal (green-field g :wronskian) 1)
    (assert-true (pgr-near? (pgr-val (green-field g :left) '((x 0.3) (xi 0.8))) (* 0.3 0.2)))
    (assert-true (pgr-near? (pgr-val (green-field g :right) '((x 0.8) (xi 0.3))) (* 0.3 0.2)))
    (assert-equal (car k) 'piecewise)))

(deftest "PDE.5: Грин Штурма — Лиувилля: −u″ + k²u = f на [0, L] — sinh(kx<)sinh(k(L−x>))/(k sinh kL); −(x u′)′ на [1, 2]"
  (let* ((g (green-sl 1 '(^ k 2) '(x 0 L) 'dirichlet 'dirichlet))
         (pt '((x 0.3) (xi 0.8) (k 1.7) (L 1.4)))
         (expect (/ (* (sinh (* 1.7 0.3)) (sinh (* 1.7 (- 1.4 0.8)))) (* 1.7 (sinh (* 1.7 1.4)))))
         (e (lambda (z) (/ (- (exp z) (exp (- z))) 2)))
         (g2 (green-sl 'x 0 '(x 1 2) 'dirichlet 'dirichlet)))
    (assert-equal (green-status g) 'ok)
    (assert-true (pgr-ok? (green-certificate g)))
    (assert-true (pgr-near? (pgr-val (green-field g :left) pt) (/ (* (e (* 1.7 0.3)) (e (* 1.7 (- 1.4 0.8)))) (* 1.7 (e (* 1.7 1.4))))))
    (assert-equal (green-certificate g2) #t)
    ; G = log x<·(log 2 − log x>)/log 2
    (assert-true (pgr-near? (pgr-val (green-field g2 :left) '((x 1.3) (xi 1.6)))
                            (/ (* (log 1.3) (- (log 2.0) (log 1.6))) (log 2.0))))))

(deftest "PDE.5: Грин Штурма — Лиувилля: Нейман — Дирихле, Робен; резонанс (Нейман — Нейман) — отказ с причиной"
  (let ((nd (green-sl 1 0 '(x 0 1) 'neumann 'dirichlet))
        (rb (green-sl 1 0 '(x 0 1) '(robin 1 2) 'dirichlet))
        (nn (green-sl 1 0 '(x 0 1) 'neumann 'neumann))
        (res (green-sl 1 0 '(x 0 1) '(robin 1 1) 'dirichlet)))
    (assert-equal (green-status nd) 'ok)
    (assert-true (pgr-near? (pgr-val (green-field nd :left) '((x 0.3) (xi 0.8))) 0.2))
    (assert-equal (green-status rb) 'ok)
    (assert-equal (green-certificate rb) #t)
    (assert-equal (green-status nn) 'unknown)
    (assert-true (string-contains? (green-field nn :comment) "резонанс"))
    (assert-equal (green-status res) 'unknown)
    (assert-true (string-contains? (green-field res :comment) "резонанс"))))

(deftest "PDE.5: подделки Грина Штурма — Лиувилля → #f (знак, пропущенный вронскиан, p = 2, множитель)"
  (let ((ok '(piecewise (((<= x xi) (* x (- 1 xi))) ((> x xi) (* xi (- 1 x)))))))
    (assert-equal (green-sl-check ok 1 0 '(x 0 1) 'dirichlet 'dirichlet) #t)
    (assert-equal (green-sl-check '(piecewise (((<= x xi) (* -1 x (- 1 xi))) ((> x xi) (* -1 xi (- 1 x))))) 1 0 '(x 0 1) 'dirichlet 'dirichlet) #f)
    (assert-equal (green-sl-check ok 2 0 '(x 0 1) 'dirichlet 'dirichlet) #f)
    (assert-equal (green-sl-check '(piecewise (((<= x xi) (* 2 x (- 1 xi))) ((> x xi) (* 2 xi (- 1 x))))) 1 0 '(x 0 1) 'dirichlet 'dirichlet) #f)
    ; «пропущенный вронскиан»: для p·W ≠ 1 (отрезок [0, 2]) функция без деления на p·W
    (assert-equal (green-sl-check '(piecewise (((<= x xi) (* x (- 2 xi))) ((> x xi) (* xi (- 2 x))))) 1 0 '(x 0 2) 'dirichlet 'dirichlet) #f)
    (assert-equal (green-sl-check '(piecewise (((<= x xi) (/ (* x (- 2 xi)) 2)) ((> x xi) (/ (* xi (- 2 x)) 2)))) 1 0 '(x 0 2) 'dirichlet 'dirichlet) #t)))

; ---------- решение краевой задачи ----------

(deftest "PDE.5: green-solve-sl — −u″ = 1 → x(1−x)/2, −u″ = x, с краевыми данными, Робен"
  (let ((r1 (green-solve-sl 1 0 1 '(x 0 1) 'dirichlet 'dirichlet))
        (r2 (green-solve-sl 1 0 'x '(x 0 1) 'dirichlet 'dirichlet))
        (r3 (green-solve-sl 1 0 1 '(x 0 1) 'dirichlet 'dirichlet :values '(1 2)))
        (r4 (green-solve-sl 1 0 1 '(x 0 1) 'dirichlet '(robin 1 1))))
    (assert-equal (pde-status r1) 'ok)
    (assert-equal (pde-field r1 :method) 'green)
    (assert-equal (pde-field r1 :check) #t)
    (assert-true (pgr-near? (pgr-val (pgr-rhs r1) '((x 0.3))) (* 0.5 0.3 0.7)))
    (assert-true (pgr-near? (pgr-val (pgr-rhs r2) '((x 0.3))) (/ (- 0.3 (* 0.3 0.3 0.3)) 6)))
    (assert-true (pgr-near? (pgr-val (pgr-rhs r3) '((x 0.3))) (+ (* 0.5 0.3 0.7) 1 (* 0.3 1))))
    (assert-equal (pde-status r4) 'ok)))

(deftest "PDE.5: green-solve-sl — −u″ + k²u = f на [0, L] и −(x u′)′ = 1 на [1, 2]"
  (let ((r1 (green-solve-sl 1 '(^ k 2) 1 '(x 0 L) 'dirichlet 'dirichlet))
        (r2 (green-solve-sl 'x 0 1 '(x 1 2) 'dirichlet 'dirichlet)))
    (assert-equal (pde-status r1) 'ok)
    (assert-true (pgr-ok? (pde-field r1 :check)))
    ; u = (1 − (sinh(kx) + sinh(k(L−x)))/sinh(kL))/k²
    (assert-true (pgr-near? (pgr-val (pgr-rhs r1) '((x 0.4) (k 1.5) (L 1.2)))
                            (/ (- 1 (/ (+ (sinh 0.6) (sinh (* 1.5 0.8))) (sinh 1.8))) 2.25)))
    (assert-equal (pde-status r2) 'ok)
    (assert-equal (pde-field r2 :check) #t)
    ; −(x u′)′ = 1: u = −x + 1 + log x/log 2 ... проверка уравнением и условиями
    (assert-true (pgr-near? (pgr-val (pgr-rhs r2) '((x 1.0))) 0.0))
    (assert-true (pgr-near? (pgr-val (pgr-rhs r2) '((x 2.0))) 0.0))))

(deftest "PDE.5: green-solve-sl — интеграл не берётся: ответ-интеграл, численная проверка"
  (let ((r (green-solve-sl 1 0 '(exp (sin x)) '(x 0 1) 'dirichlet 'dirichlet)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'integral)
    (assert-equal (pde-field r :check) 'numeric)
    (assert-true (pgr-has? (pgr-rhs r) 'integrate))))

; ---------- билинейный ряд ----------

(deftest "PDE.5: билинейный ряд на отрезке (Дирихле — Дирихле, Дирихле — Нейман) — совпадает с замкнутой формой в 5 точках"
  (let ((s1 (green-series 'interval 1 'dirichlet 'dirichlet))
        (s2 (green-series 'interval 'L 'dirichlet 'neumann)))
    (assert-equal (green-status s1) 'ok)
    (assert-equal (green-certificate s1) 'numeric)
    (assert-equal (car (green-kernel s1)) 'sum)
    (assert-equal (green-status s2) 'ok)
    (assert-equal (green-series-check (green-kernel s1) 'interval 1 'dirichlet 'dirichlet) 'numeric)))

(deftest "PDE.5: подделки ряда → #f (λ без π², множитель 2, не тот индекс); резонанс Нейман — Нейман"
  (assert-equal (green-series-check '(sum (/ (* 2 (sin (* n pi x)) (sin (* n pi xi))) (* (^ n 2) (^ pi 2))) n 1 inf) 'interval 1 'dirichlet 'dirichlet) 'numeric)
  (assert-equal (green-series-check '(sum (/ (* 2 (sin (* n pi x)) (sin (* n pi xi))) (* 2 (^ n 2) (^ pi 2))) n 1 inf) 'interval 1 'dirichlet 'dirichlet) #f)
  (assert-equal (green-series-check '(sum (/ (* 2 (sin (* n pi x)) (sin (* n pi xi))) (* n pi)) n 1 inf) 'interval 1 'dirichlet 'dirichlet) #f)
  (assert-equal (green-series-check '(sum (/ (* 2 (sin (* n pi x)) (sin (* n pi xi))) (* (^ n 2) pi)) n 1 inf) 'interval 1 'dirichlet 'dirichlet) #f)
  (assert-equal (green-status (green-series 'interval 1 'neumann 'neumann)) 'unknown))

(deftest "PDE.5: билинейный ряд на прямоугольнике — двойной ряд против ряда с замкнутым множителем sinh по y"
  (let ((s (green-series 'rectangle 1 2)))
    (assert-equal (green-status s) 'ok)
    (assert-equal (green-certificate s) 'numeric)
    ; λ с лишним слагаемым → #f
    (assert-equal (green-series-check
                   '(sum (sum (/ (* (sin (* m pi x)) (sin (* m pi xi)) (sin (* 1/2 n pi y)) (sin (* 1/2 n pi eta))) (* (+ (* (^ m 2) (^ pi 2)) (* (^ n 2) (^ pi 2))) 1/2 1)) n 1 inf) m 1 inf)
                   'rectangle 1 2) #f)))

; ---------- pdsolve ----------

(deftest "PDE.5: pdsolve — краевая задача −u″ = f(x) → ∫G f: замкнуто и с краевыми данными; Робен записью u′ + h u"
  (let ((r1 (pdsolve '(= (* -1 (diff (diff (u x) x) x)) 1) '(u x) '(= (u 0) 0) '(= (u 1) 0) '(x 0 1)))
        (r2 (pdsolve '(= (diff (diff (u x) x) x) (* -1 x)) '(u x) '(= (u 0) 0) '(= (u 1) 0) '(x 0 1)))
        (r3 (pdsolve '(= (* -1 (diff (diff (u x) x) x)) 1) '(u x) '(= (u 0) 0) '(= (+ (u_x 1) (* 2 (u 1))) 0) '(x 0 1)))
        (r4 (pdsolve '(= (* -1 (diff (diff (u x) x) x)) 1) '(u x) '(= (u_x 0) 0) '(= (u_x 1) 0) '(x 0 1))))
    (assert-equal (pde-status r1) 'ok)
    (assert-equal (pde-field r1 :method) 'green)
    (assert-true (pgr-near? (pgr-val (pgr-rhs r1) '((x 0.3))) 0.105))
    (assert-equal (pde-status r2) 'ok)
    (assert-true (pgr-near? (pgr-val (pgr-rhs r2) '((x 0.3))) (/ (- 0.3 0.027) 6)))
    (assert-equal (pde-status r3) 'ok)
    (assert-true (pgr-near? (pgr-val (pgr-rhs r3) '((x 1.0))) (/ 1 6.0)))
    ; Нейман — Нейман: резонанс, отказ
    (assert-equal (pde-status r4) 'unknown)
    (assert-true (string-contains? (pde-field r4 :comment) "резонанс"))))

(deftest "PDE.5: pdsolve — ответ-интеграл для краевой задачи, когда интеграл не берётся (u′(0) = 0, u(1) = 0)"
  (let ((r (pdsolve '(= (* -1 (diff (diff (u x) x) x)) (sin (exp x))) '(u x) '(= (u_x 0) 0) '(= (u 1) 0) '(x 0 1))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'integral)
    (assert-true (pgr-has? (pgr-rhs r) 'integrate))))

(deftest "PDE.5: pdsolve — Пуассон с точечным источником: ℝ³ → 1/(4πr), ℝ² → −q log r/(2π), диполь; поток — по каталогу"
  (let ((r3 (pdsolve '(= (+ (diff (diff (u x y z) x) x) (diff (diff (u x y z) y) y) (diff (diff (u x y z) z) z))
                         (* -1 (dirac x) (dirac y) (dirac z))) '(u x y z)))
        (r2 (pdsolve '(= (+ (diff (diff (u x y) x) x) (diff (diff (u x y) y) y)) (* -2 (dirac (+ x -1)) (dirac y))) '(u x y)))
        (rd (pdsolve '(= (+ (diff (diff (u x y z) x) x) (diff (diff (u x y z) y) y) (diff (diff (u x y z) z) z))
                         (+ (* -1 (dirac x) (dirac y) (dirac (+ z -1))) (* (dirac x) (dirac y) (dirac (+ z 1))))) '(u x y z))))
    (assert-equal (pde-status r3) 'ok)
    (assert-equal (pde-field r3 :method) 'green)
    (assert-true (member? (pde-field r3 :check) '(partial numeric)))
    (assert-true (pgr-near? (pgr-val (pgr-rhs r3) '((x 0.3) (y 0.4) (z 1.2))) (/ 1 (* 4 3.141592653589793 1.3))))
    (assert-equal (pde-status r2) 'ok)
    (assert-true (pgr-near? (pgr-val (pgr-rhs r2) '((x 1.3) (y 0.4))) (/ (* -2 (log 0.5)) (* 2 3.141592653589793))))
    (assert-equal (pde-status rd) 'ok)
    (assert-true (pgr-near? (pgr-val (pgr-rhs rd) '((x 0.0) (y 0.0) (z 0.0))) 0.0))))

(deftest "PDE.5: pdsolve — тепло на полупрямой с δ-началом (Дирихле/Нейман) → K(x − x₀) ∓ K(x + x₀)"
  (let ((heat '(= (diff (u x t) t) (diff (diff (u x t) x) x)))
        (d (pdsolve '(= (diff (u x t) t) (diff (diff (u x t) x) x)) '(u x t) '(= (u x 0) (dirac (+ x -1))) '(= (u 0 t) 0) '(x 0 inf)))
        (n (pdsolve '(= (diff (u x t) t) (diff (diff (u x t) x) x)) '(u x t) '(= (u x 0) (dirac (+ x -1))) '(= (at (diff (u x t) x) (= x 0)) 0) '(x 0 inf)))
        (K (lambda (s t) (/ (exp (/ (* -1 s s) (* 4 t))) (sqrt (* 4 3.141592653589793 t))))))
    (assert-equal (pde-status d) 'ok)
    (assert-equal (pde-field d :method) 'green)
    (assert-true (pgr-near? (pgr-val (pgr-rhs d) '((x 0.6) (t 0.7))) (- (K -0.4 0.7) (K 1.6 0.7))))
    (assert-equal (pde-status n) 'ok)
    (assert-true (pgr-near? (pgr-val (pgr-rhs n) '((x 0.6) (t 0.7))) (+ (K -0.4 0.7) (K 1.6 0.7))))))

(deftest "PDE.5: pdsolve — тепло на полупрямой с общими данными: ответ-интеграл ∫₀^∞ f(ξ)G dξ, сертификат partial; подделки → #f"
  (let* ((heat '(= (diff (u x t) t) (diff (diff (u x t) x) x)))
         (r (pdsolve heat '(u x t) '(= (u x 0) (exp (* -1 x))) '(= (u 0 t) 0) '(x 0 inf)))
         (sol (car (pde-solutions r)))
         (G1 '(* (^ (* 4 pi t) -1/2) (exp (/ (* -1 (^ (- x xi) 2)) (* 4 t)))))
         (G2 '(* (^ (* 4 pi t) -1/2) (exp (/ (* -1 (^ (+ x xi) 2)) (* 4 t)))))
         (mk (lambda (a b) (list '= '(u x t) (list 'integrate (list '* '(exp (* -1 xi)) (list '+ a b)) 'xi 0 'inf))))
         (chk (lambda (s) (pdsolve-check heat s '(u x t) '(= (u x 0) (exp (* -1 x))) '(= (u 0 t) 0) '(x 0 inf)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'integral)
    (assert-equal (pde-field r :check) 'partial)
    (assert-equal (chk sol) 'partial)
    ; сложение вместо вычитания (не нулевое условие на границе), множитель 2 (не то начальное данное), 2kt → 8t
    (assert-equal (chk (mk G1 G2)) #f)
    (assert-equal (chk (mk G1 (list '* -1 G2))) 'partial)
    (assert-equal (chk (list '= '(u x t) (list 'integrate (list '* '(* 2 (exp (* -1 xi))) (list '+ G1 (list '* -1 G2))) 'xi 0 'inf))) #f)))

(deftest "PDE.5: отказы с причиной — ненулевой поток Неймана h(t) на полупрямой; отказ не ложь (g(t) Дирихле — PDE.6b.2)"
  (let ((r (pdsolve '(= (diff (u x t) t) (diff (diff (u x t) x) x)) '(u x t) '(= (u x 0) (dirac (+ x -1))) '(= (u_x 0 t) (h t)) '(x 0 inf))))
    (assert-equal (pde-status r) 'unknown)
    (assert-true (string? (pde-field r :comment)))))

(deftest "PDE.5: шаги pde-green — ru и en"
  (let* ((th (lambda () (green-sl 1 0 '(x 0 1) 'dirichlet 'dirichlet)))
         (cr (capture-step-log th 'brief 'ru))
         (ce (capture-step-log th 'brief 'en))
         (sr (steps-text (cadr cr) (caddr cr) 'ru))
         (se (steps-text (cadr ce) (caddr ce) 'en)))
    (assert-true (member? 'pde-green (step-rules (cadr (capture-step-log th)))))
    (assert-true (string-contains? sr "Функция Грина"))
    (assert-true (string-contains? se "Green's function"))
    (assert-true (string-contains? se "Wronskian"))))

; ---------- PDE.8: проверка чужого ответа с точечным источником и краевая задача одной переменной ----------

(deftest "PDE.8: pdsolve-check — точечный источник: поток; верный ответ принят, множитель (2π вместо 4π, π вместо 2π) и сдвиг центра → #f"
  (let ((e2 '(= (+ u_xx u_yy) (* -1 (dirac x) (dirac y))))
        (e3 '(= (+ u_xx u_yy u_zz) (* -1 (dirac x) (dirac y) (dirac z))))
        (e2s '(= (+ u_xx u_yy) (* -1 (dirac (- x 1)) (dirac y)))))
    (assert-true (member? (pdsolve-check e2 '(= (u x y) (/ (* -1 (log (sqrt (+ (^ x 2) (^ y 2))))) (* 2 pi))) '(u x y)) '(#t numeric)))
    (assert-equal (pdsolve-check e2 '(= (u x y) (/ (* -1 (log (sqrt (+ (^ x 2) (^ y 2))))) pi)) '(u x y)) #f)
    (assert-true (member? (pdsolve-check e3 '(= (u x y z) (/ 1 (* 4 pi (sqrt (+ (^ x 2) (^ y 2) (^ z 2)))))) '(u x y z)) '(#t numeric)))
    (assert-equal (pdsolve-check e3 '(= (u x y z) (/ 1 (* 2 pi (sqrt (+ (^ x 2) (^ y 2) (^ z 2)))))) '(u x y z)) #f)
    (assert-true (member? (pdsolve-check e2s '(= (u x y) (/ (* -1 (log (sqrt (+ (^ (- x 1) 2) (^ y 2))))) (* 2 pi))) '(u x y)) '(#t numeric)))
    (assert-equal (pdsolve-check e2s '(= (u x y) (/ (* -1 (log (sqrt (+ (^ x 2) (^ y 2))))) (* 2 pi))) '(u x y)) #f)))

(deftest "PDE.8: pdsolve-check — краевая задача −u″ = 1 с одной переменной (u x): ответ x(1−x)/2 верен, x(1−x²)/3 → #f"
  (let ((eq '(= (* -1 (diff (diff (u x) x) x)) 1)))
    (assert-true (member? (pdsolve-check eq '(= (u x) (/ (* x (- 1 x)) 2)) '(u x) '(= (u 0) 0) '(= (u 1) 0) '(x 0 1)) '(#t numeric)))
    (assert-equal (pdsolve-check eq '(= (u x) (/ (* x (- 1 (^ x 2))) 3)) '(u x) '(= (u 0) 0) '(= (u 1) 0) '(x 0 1)) #f)))
