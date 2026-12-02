; pde-curv.lisp — операторы по метрике (laplace-beltrami, grad-metric, div-metric) и УрЧП в круге, шаре, цилиндре (PDE.6).

(define pcv-sph '(r th ph))
(define (pcv-val e rules) (eval-num (subst rules e)))
(define (pcv-near? a b) (< (abs (- a b)) 1e-8))
(define (pcv-same? e1 e2 pts) (every? (lambda (p) (pcv-near? (pcv-val e1 p) (pcv-val e2 p))) pts))
(define pcv-pts3 '(((r 0.7) (th 0.9) (ph 0.4) (z 0.3)) ((r 1.6) (th 2.1) (ph 1.3) (z 1.1))))
(define pcv-pts2 '(((r 0.7) (phi 0.4) (x 0.5) (y 0.2)) ((r 1.6) (phi 1.3) (x 1.1) (y 0.8))))

; ---------- операторы ----------

(deftest "PDE.6: laplace-beltrami — Δ(1/r) = 0, Δ(r²) = 6 в сферических; встроенные метрики"
  (assert-equal (laplace-beltrami '(^ r -1) 'spherical pcv-sph) 0)
  (assert-equal (laplace-beltrami '(^ r 2) 'spherical pcv-sph) 6)
  (assert-equal (laplace-beltrami '(^ r 2) 'polar '(r phi)) 4)
  (assert-equal (laplace-beltrami '(+ (^ r 2) (^ z 2)) 'cylindrical '(r phi z)) 6)
  (assert-equal (laplace-beltrami '(log r) 'polar '(r phi)) 0)
  (assert-equal (laplace-beltrami '(* r (cos th)) 'spherical pcv-sph) 0)
  ; метрика явной матрицей = встроенная
  (assert-equal (laplace-beltrami '(^ r 2) '((1 0) (0 (^ r 2))) '(r phi)) 4)
  (assert-equal (coord-metric 'polar '(r phi)) '((1 0) (0 (^ r 2))))
  (assert-error (coord-metric 'torus '(r phi))))

(deftest "PDE.6: laplace-beltrami — неизвестная функция: Δu в полярных и сферических координатах"
  (let ((lp (laplace-beltrami '(u r phi) 'polar '(r phi))))
    (assert-true (equal? (simplify (expand (list '- lp '(+ (diff (diff (u r phi) r) r) (/ (diff (u r phi) r) r) (/ (diff (diff (u r phi) phi) phi) (^ r 2))))))
                         0))))

(deftest "PDE.6: laplace-beltrami совпадает с декартовым Δ после замены (5 функций, полярные и сферические)"
  (let ((polar-sub (lambda (e) (subst '((x (* r (cos phi))) (y (* r (sin phi)))) e)))
        (sph-sub (lambda (e) (subst '((x (* r (sin th) (cos ph))) (y (* r (sin th) (sin ph))) (z (* r (cos th)))) e))))
    (for-each
     (lambda (f)
       (let ((cart (vf-laplacian f '(x y))) (pol (laplace-beltrami (polar-sub f) 'polar '(r phi))))
         (assert-true (pcv-same? (polar-sub cart) pol pcv-pts2))))
     '((* x y) (^ (+ (^ x 2) (^ y 2)) 2) (* (exp x) (sin y)) (+ (^ x 3) (* 2 (^ y 2))) (cos (+ x y))))
    (for-each
     (lambda (f)
       (let ((cart (vf-laplacian f '(x y z))) (sp (laplace-beltrami (sph-sub f) 'spherical pcv-sph)))
         (assert-true (pcv-same? (sph-sub cart) sp pcv-pts3))))
     '((* x y z) (^ (+ (^ x 2) (^ y 2) (^ z 2)) 2) (* (exp x) (sin z)) (+ (^ x 3) (* 2 (^ y 2)) z) (* (cos y) (^ z 2))))))

(deftest "PDE.6: laplace-beltrami совпадает с Ходжем ∗d∗d f (метрика g)"
  (let* ((g (coord-metric 'spherical pcv-sph))
         (f '(* (^ r 2) (sin th) (cos ph)))
         (hodge (forms::frm-scalar (form-hodge (form-d (form-hodge (form-d (form f pcv-sph)) g)) g))))
    (assert-true (pcv-same? hodge (laplace-beltrami f g pcv-sph) pcv-pts3)))
  (let* ((g (coord-metric 'polar '(r phi)))
         (f '(* (^ r 3) (cos (* 3 phi))))
         (hodge (forms::frm-scalar (form-hodge (form-d (form-hodge (form-d (form f '(r phi))) g)) g))))
    (assert-true (pcv-same? hodge (laplace-beltrami f g '(r phi)) pcv-pts2))))

(deftest "PDE.6: grad-metric и div-metric — контравариантный и ортонормированный репер, div ∇ = Δ"
  (let ((f '(* (^ r 2) (cos th))))
    (assert-equal (grad-metric f 'spherical pcv-sph) '((* 2 r (cos th)) (* -1 (sin th)) 0))
    (assert-equal (grad-metric f 'spherical pcv-sph 'orthonormal) '((* 2 r (cos th)) (* -1 r (sin th)) 0))
    ; div в ортонормированном репере: радиальное поле r·ê_r имеет div = 3; (div-metric (grad f)) = Δf
    (assert-equal (div-metric '(r 0 0) 'spherical pcv-sph 'orthonormal) 3)
    (assert-true (pcv-same? (div-metric (grad-metric f 'spherical pcv-sph) 'spherical pcv-sph)
                            (laplace-beltrami f 'spherical pcv-sph) pcv-pts3))
    (assert-true (pcv-same? (div-metric (grad-metric f 'spherical pcv-sph 'orthonormal) 'spherical pcv-sph 'orthonormal)
                            (laplace-beltrami f 'spherical pcv-sph) pcv-pts3)))
  ; неортогональная метрика — ортонормированный репер не определён
  (assert-error (grad-metric '(* x y) '((1 1) (1 2)) '(x y) 'orthonormal)))

(deftest "PDE.6: входной язык — laplace_beltrami(f, spherical, [r, theta, phi])"
  (assert-equal (math-eval "laplace_beltrami(r^2, spherical, [r, theta, phi])") 6)
  (assert-equal (math-eval "laplace_beltrami(1/r, spherical, [r, theta, phi])") 0)
  (assert-equal (math-eval "laplace_beltrami(r^2, polar, [r, phi])") 4))

; ---------- круг ----------

(define pcv-polar '(= (+ u_rr (/ u_r r) (/ u_phiphi (^ r 2))) 0))
(define pcv-uv '(u r phi))
(define (pcv-ok? v) (member? v '(#t numeric partial)))
(define (pcv-rhs r) (caddr (car (pde-solutions r))))
(define (pcv-has? e s) (or (equal? e s) (and (pair? e) (any? (lambda (z) (pcv-has? z s)) e))))
(define (pcv-rep e from to) (cond ((equal? e from) to) ((pair? e) (map (lambda (z) (pcv-rep z from to)) e)) (else e)))
(define pcv-dpts '(((R 1.3) (r 0.7) (phi 0.4)) ((R 2.1) (r 1.5) (phi 2.3))))

(deftest "PDE.6: Лаплас в круге — u(R,φ) = cos 2φ → (r/R)² cos 2φ, замкнуто, сертификат без partial"
  (let ((r (pdsolve pcv-polar pcv-uv '(= (u R phi) (cos (* 2 phi))) '(r 0 R))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :method) 'separation-curvilinear)
    (assert-equal (pde-field r :check) #t)
    (assert-true (pcv-same? (pcv-rhs r) '(* (^ (/ r R) 2) (cos (* 2 phi))) pcv-dpts))
    ; та же задача, уравнение записано через laplace-beltrami
    (let ((r2 (pdsolve (list '= (laplace-beltrami pcv-uv 'polar '(r phi)) 0) pcv-uv '(= (u R phi) (cos (* 2 phi))) '(r 0 R))))
      (assert-equal (pde-status r2) 'ok)
      (assert-true (pcv-same? (pcv-rhs r2) (pcv-rhs r) pcv-dpts)))))

(deftest "PDE.6: Лаплас в круге — многочлен Фурье, вне круга (ограниченность на ∞), sin² и константа"
  (let ((in (pdsolve pcv-polar pcv-uv '(= (u R phi) (+ 2 (* 3 (sin phi)) (^ (cos phi) 2))) '(r 0 R)))
        (out (pdsolve pcv-polar pcv-uv '(= (u R phi) (+ 1 (* 3 (sin phi)) (cos (* 2 phi)))) '(r R inf))))
    ; cos² φ = (1 + cos 2φ)/2: данные раскрыты в гармоники
    (assert-equal (pde-status in) 'ok)
    (assert-true (pcv-ok? (pde-field in :check)))
    (assert-true (pcv-same? (pcv-rhs in) '(+ 5/2 (* 3 (/ r R) (sin phi)) (* 1/2 (^ (/ r R) 2) (cos (* 2 phi)))) pcv-dpts))
    (assert-equal (pde-status out) 'ok)
    (assert-true (pcv-ok? (pde-field out :check)))
    (assert-true (pcv-same? (pcv-rhs out) '(+ 1 (* 3 (/ R r) (sin phi)) (* (^ (/ R r) 2) (cos (* 2 phi)))) pcv-dpts))
    (assert-true (member? '(pde-bounded (u r phi)) (pde-field out :conditions)))))

(deftest "PDE.6: Лаплас в круге — общие данные f(φ): интеграл Пуассона, сертификат partial; без области — отказ с причиной"
  (let ((r (pdsolve pcv-polar pcv-uv '(= (u R phi) (f phi)) '(r 0 R)))
        (e (pdsolve pcv-polar pcv-uv '(= (u R phi) (f phi)) '(r R inf)))
        (g (pdsolve pcv-polar pcv-uv '(= (u R phi) (exp (cos phi))) '(r 0 R)))
        (no (pdsolve pcv-polar pcv-uv '(= (u R phi) (cos phi)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-equal (car (pcv-rhs r)) 'integrate)
    (assert-equal (pde-status e) 'ok)
    (assert-equal (pde-field e :check) 'partial)
    (assert-equal (pde-status g) 'ok)
    (assert-equal (pde-field g :check) 'partial)
    (assert-equal (pde-status no) 'unknown)
    (assert-true (string-contains? (pde-field no :comment) "область"))))

(deftest "PDE.6: круг — подделки: неверная степень r, неверный знак/множитель, ответ не от этой задачи, неверное ядро Пуассона → #f"
  (let ((chk (lambda (ans) (pdsolve-check pcv-polar ans pcv-uv '(= (u R phi) (cos (* 2 phi))) '(bounded (u r phi) (= r 0)) '(r 0 R)))))
    (assert-equal (chk '(* (^ (/ r R) 2) (cos (* 2 phi)))) #t)
    (assert-equal (chk '(* (^ (/ r R) 3) (cos (* 2 phi)))) #f)
    (assert-equal (chk '(* (^ (/ r R) 2) (cos (* 3 phi)))) #f)
    (assert-equal (chk '(* -1 (^ (/ r R) 2) (cos (* 2 phi)))) #f)
    (assert-equal (chk '(* (^ (/ R r) 2) (cos (* 2 phi)))) #f)
    (assert-equal (chk '(* 2 (^ (/ r R) 2) (cos (* 2 phi)))) #f))
  (let ((p (pcv-rhs (pdsolve pcv-polar pcv-uv '(= (u R phi) (f phi)) '(r 0 R)))))
    (assert-true (pcv-ok? (pdsolve-check pcv-polar (list '= pcv-uv p) pcv-uv '(= (u R phi) (f phi)) '(r 0 R))))
    (assert-equal (pdsolve-check pcv-polar (list '= pcv-uv (pcv-rep p '(- (^ R 2) (^ r 2)) '(+ (^ R 2) (^ r 2)))) pcv-uv
                                 '(= (u R phi) (f phi)) '(r 0 R))
                  #f)))

; ---------- шар ----------

(define pcv-ball '(= (+ u_rr (/ (* 2 u_r) r) (/ u_thetatheta (^ r 2)) (/ (* (cos theta) u_theta) (* (^ r 2) (sin theta)))) 0))
(define pcv-buv '(u r theta))
(define pcv-bpts '(((R 1.3) (r 0.7) (theta 0.9) (E 1.7)) ((R 2.1) (r 3.5) (theta 2.2) (E 0.6))))
(define pcv-far '(= (at (+ (u r theta) (* E r (cos theta))) (= r inf)) 0))

(deftest "PDE.6: шар в однородном поле — u(R) = 0, u → −E r cos θ: u = −E r cos θ (1 − R³/r³); подделки"
  (let ((r (pdsolve pcv-ball pcv-buv '(= (u R theta) 0) pcv-far '(r R inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :method) 'separation-curvilinear)
    (assert-equal (pde-field r :check) #t)
    (assert-true (pcv-same? (pcv-rhs r) '(* -1 E r (cos theta) (- 1 (/ (^ R 3) (^ r 3)))) pcv-bpts))
    ; подстановкой (знак поля, степень, множитель) — проверяются независимо
    (let ((chk (lambda (ans) (pdsolve-check pcv-ball ans pcv-buv '(= (u R theta) 0) pcv-far '(r R inf)))))
      (assert-equal (chk '(* -1 E r (cos theta) (- 1 (/ (^ R 3) (^ r 3))))) #t)
      (assert-equal (chk '(* E r (cos theta) (- 1 (/ (^ R 3) (^ r 3))))) #f)
      (assert-equal (chk '(* -1 E r (cos theta) (- 1 (/ (^ R 2) (^ r 2))))) #f)
      (assert-equal (chk '(* -1 E r (cos theta))) #f))))

(deftest "PDE.6: шар — данные многочлен от cos θ (Лежандр), внутри и вне; Y_l^m; Лаплас через laplace-beltrami"
  (let ((in (pdsolve pcv-ball pcv-buv '(= (u R theta) (+ 1 (^ (cos theta) 2))) '(r 0 R)))
        (out (pdsolve (list '= (laplace-beltrami pcv-buv 'spherical '(r theta phi)) 0) pcv-buv '(= (u R theta) (cos theta)) '(r R inf)))
        (y3 (pdsolve (list '= (laplace-beltrami '(u r theta phi) 'spherical '(r theta phi)) 0) '(u r theta phi)
                     '(= (u R theta phi) (spherical-y 2 1 theta phi)) '(r 0 R)))
        (yo (pdsolve (list '= (laplace-beltrami '(u r theta phi) 'spherical '(r theta phi)) 0) '(u r theta phi)
                     '(= (u R theta phi) (+ (* 2 (spherical-y 1 0 theta phi)) (spherical-y 2 2 theta phi))) '(r R inf))))
    ; 1 + cos²θ = 4/3 P₀ + 2/3 P₂
    (assert-equal (pde-status in) 'ok)
    (assert-equal (pde-field in :check) #t)
    (assert-true (pcv-same? (pcv-rhs in) '(+ 4/3 (* 2/3 (^ (/ r R) 2) (- (* 3/2 (^ (cos theta) 2)) 1/2))) pcv-bpts))
    (assert-equal (pde-field out :check) #t)
    (assert-true (pcv-same? (pcv-rhs out) '(* (^ (/ R r) 2) (cos theta)) pcv-bpts))
    ; u(R) = Y_2^1 → (r/R)² Y_2^1, сертификат с разложением комплексной экспоненты на вещественную и мнимую части
    (assert-equal (pde-status y3) 'ok)
    (assert-true (pcv-ok? (pde-field y3 :check)))
    (assert-equal (pcv-rhs y3) '(* (^ R -2) (^ r 2) (spherical-y 2 1 theta phi)))
    (assert-true (pcv-ok? (pde-field yo :check)))
    (assert-true (pcv-has? (pcv-rhs yo) 'spherical-y))))

(deftest "PDE.6: шар — подделки Y_l^m → #f; данные вне класса — «не знаю» с причиной, не ответ"
  (let ((chk (lambda (ans) (pdsolve-check (list '= (laplace-beltrami '(u r theta phi) 'spherical '(r theta phi)) 0) ans '(u r theta phi)
                                          '(= (u R theta phi) (spherical-y 2 1 theta phi)) '(bounded (u r theta phi) (= r 0)) '(r 0 R)))))
    (assert-true (pcv-ok? (chk '(* (^ (/ r R) 2) (spherical-y 2 1 theta phi)))))
    (assert-equal (chk '(* (^ (/ r R) 3) (spherical-y 2 1 theta phi))) #f)
    (assert-equal (chk '(* (^ (/ R r) 3) (spherical-y 2 1 theta phi))) #f)
    (assert-equal (chk '(* (^ (/ r R) 2) (spherical-y 2 2 theta phi))) #f))
  (let ((r (pdsolve pcv-ball pcv-buv '(= (u R theta) (sin theta)) '(r 0 R))))
    (assert-equal (pde-status r) 'unknown)
    (assert-true (string-contains? (pde-field r :comment) "cos θ"))))

; ---------- тепло в круге и цилиндр ----------

(define pcv-heat '(= u_t (* k (+ u_rr (/ u_r r)))))
(define pcv-huv '(u r t))

; частичная сумма ряда (sum член n 1 inf) при значениях rules: Σ_{n=1}^{N}
(define (pcv-partial s rules N)
  (foldl (lambda (acc n) (+ acc (eval-num (subst rules (subst (list (list 'n n)) (nth s 1)))))) 0.0 (map (lambda (i) (+ i 1)) (range N))))

(deftest "PDE.6: тепло в круге, u(r,0) = 1 → Σ 2/(jₙ J₁(jₙ)) J₀(jₙ r/R) e^{−k jₙ² t/R²}; первый коэффициент и значение в центре"
  (let* ((r (pdsolve pcv-heat pcv-huv '(= (u R t) 0) '(= (u r 0) 1) '(r 0 R)))
         (s (pcv-rhs r))
         (term (nth s 1)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :method) 'separation-curvilinear)
    (assert-equal (pde-field r :check) 'partial)
    (assert-equal (car s) 'sum)
    (assert-true (member? '(pde-positive k) (pde-field r :conditions)))
    ; c₁ = 2/(j₁ J₁(j₁)) ≈ 1.6020 (R = 1, t = 0, r = 0 → J₀ = 1)
    (assert-true (< (abs (- (eval-num (subst '((n 1) (R 1) (r 0) (t 0) (k 1)) term)) 1.6019778)) 1e-5))
    ; температура в центре при t = 0.05, k = R = 1: ≈ 0.987 (сумма первых членов)
    (assert-true (< (abs (- (pcv-partial s '((R 1) (r 0) (t 0.05) (k 1)) 6) 0.987)) 0.01))))

(deftest "PDE.6: тепло в круге, u(r,0) = 1 − r²/R² → cₙ = 8/(jₙ³ J₁(jₙ)); u(r,0) = r — коэффициенты интегралом, partial"
  (let ((r (pdsolve pcv-heat pcv-huv '(= (u R t) 0) '(= (u r 0) (- 1 (/ (^ r 2) (^ R 2)))) '(r 0 R)))
        (r1 (pdsolve pcv-heat pcv-huv '(= (u R t) 0) '(= (u r 0) r) '(r 0 R))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (let ((c (nth (nth (pcv-rhs r) 1) 1)))
      (assert-true (pcv-near? (eval-num (subst '((R 1) (n 1)) c))
                              (eval-num '(/ 8 (* (^ (bessel-zero 0 1) 3) (bessel-j 1 (bessel-zero 0 1))))))))
    (assert-equal (pde-status r1) 'ok)
    (assert-equal (pde-field r1 :check) 'partial)
    (assert-true (pcv-has? (pcv-rhs r1) 'integrate))))

(deftest "PDE.6: тепло в круге — подделки (J₁ вместо J₀, коэффициент, экспонента, нуль J₁) → #f"
  (let* ((r (pdsolve pcv-heat pcv-huv '(= (u R t) 0) '(= (u r 0) 1) '(r 0 R)))
         (term (nth (pcv-rhs r) 1))
         (chk (lambda (f) (pdsolve-check pcv-heat (list '= pcv-huv (list 'sum (f term) 'n 1 'inf)) pcv-huv
                                         '(= (u R t) 0) '(= (u r 0) 1) '(r 0 R)))))
    (assert-equal (chk (lambda (x) x)) 'partial)
    (assert-equal (chk (lambda (x) (pcv-rep x '(bessel-j 0 (* (bessel-zero 0 n) r (^ R -1))) '(bessel-j 1 (* (bessel-zero 0 n) r (^ R -1)))))) #f)
    (assert-equal (chk (lambda (x) (list '* 2 x))) #f)
    (assert-equal (chk (lambda (x) (pcv-rep x 'k '(* 2 k)))) #f)
    (assert-equal (chk (lambda (x) (pcv-rep x '(bessel-zero 0 n) '(bessel-zero 1 n)))) #f)))

(deftest "PDE.6: цилиндр — u(R,z) = 0, u(r,0) = 0, u(r,H) = 1: Σ 2/(jₙ J₁(jₙ)) J₀(jₙ r/R) sh(jₙ z/R)/sh(jₙ H/R); подделки"
  (let* ((eq '(= (+ u_rr (/ u_r r) u_zz) 0))
         (uv '(u r z))
         (r (pdsolve eq uv '(= (u R z) 0) '(= (u r 0) 0) '(= (u r H) 1) '(r 0 R) '(z 0 H))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (let* ((term (nth (pcv-rhs r) 1))
           (chk (lambda (f) (pdsolve-check eq (list '= uv (list 'sum (f term) 'n 1 'inf)) uv
                                           '(= (u R z) 0) '(= (u r 0) 0) '(= (u r H) 1) '(r 0 R) '(z 0 H)))))
      (assert-equal (chk (lambda (x) x)) 'partial)
      (assert-equal (chk (lambda (x) (pcv-rep x '(sinh (* (^ R -1) z (bessel-zero 0 n))) '(sin (* (^ R -1) z (bessel-zero 0 n)))))) #f)
      (assert-equal (chk (lambda (x) (pcv-rep x '(bessel-j 0 (* (bessel-zero 0 n) r (^ R -1))) '(bessel-j 1 (* (bessel-zero 0 n) r (^ R -1)))))) #f)
      (assert-equal (chk (lambda (x) (list '* 3 x))) #f))))

(deftest "PDE.6: входной язык — pdsolve в круге, тепло в круге, проводящий шар (pde_check)"
  (let ((r (math-eval "pdsolve(u_rr + u_r/r + u_phiphi/r^2 = 0, u(r,phi), u(R,phi) = cos(2*phi), [r,0,R])"))
        (r2 (math-eval "pdsolve(laplace_beltrami(u(r,phi), polar, [r,phi]) = 0, u(r,phi), u(R,phi) = cos(2*phi), [r,0,R])"))
        (h (math-eval "pdsolve(u_t = k*(u_rr + u_r/r), u(r,t), u(R,t) = 0, u(r,0) = 1, [r,0,R])"))
        (c (math-eval "pde_check(laplace_beltrami(u(r,theta), spherical, [r,theta,phi]) = 0, -E*r*cos(theta)*(1 - R^3/r^3), u(r,theta), u(R,theta) = 0, [r,R,inf])")))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-equal (pde-status r2) 'ok)
    (assert-equal (pde-field h :check) 'partial)
    (assert-true (pcv-ok? c))))
