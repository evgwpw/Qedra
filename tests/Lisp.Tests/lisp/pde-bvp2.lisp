; pde-bvp2.lisp — краевые задачи, часть 2 (PDE.6b.2): сфера с общими данными (многочлен от cos θ, sin θ cos φ, sin θ sin φ),
; тепло в круге и Лаплас в цилиндре с зависимостью от φ (J_m), тепло в шаре (sin(nπr/R)/r = j₀), полупрямая с общими g(t), f(x).

(define (b2-rhs r) (caddr (car (pde-solutions r))))
(define (b2-has? e s) (or (equal? e s) (and (pair? e) (any? (lambda (z) (b2-has? z s)) e))))
(define (b2-rep e from to) (cond ((equal? e from) to) ((pair? e) (map (lambda (z) (b2-rep z from to)) e)) (else e)))
(define (b2-num e rules) (eval-num (subst rules e)))

; ---------- сфера ----------

(define b2-ball '(= (+ u_rr (/ (* 2 u_r) r) (/ u_phiphi (* (^ r 2) (^ (sin theta) 2))) (/ u_thetatheta (^ r 2)) (/ (* (cos theta) u_theta) (* (^ r 2) (sin theta)))) 0))
(define b2-buv '(u r theta phi))
(define b2-pts '((R 1.3) (r 0.7) (theta 0.8) (phi 0.9)))
(define (b2-sphere f &rest more) (apply pdsolve (append (list b2-ball b2-buv (list '= '(u R theta phi) f)) more (list '(r 0 R)))))
(define (b2-schk f ans &rest more)
  (apply pdsolve-check (append (list b2-ball (list '= b2-buv ans) b2-buv (list '= '(u R theta phi) f)) more
                               (list '(bounded (u r theta phi) (= r 0)) '(r 0 R)))))

(deftest "PDE.6b.2: сфера u(R) = sin θ cos φ — замкнуто (r/R) sin θ cos φ, сертификат #t; sin θ sin φ"
  (let ((r (b2-sphere '(* (sin theta) (cos phi))))
        (s (b2-sphere '(* (sin theta) (sin phi)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-true (< (abs (- (b2-num (b2-rhs r) b2-pts) (b2-num '(* (/ r R) (sin theta) (cos phi)) b2-pts))) 1e-12))
    (assert-equal (pde-status s) 'ok)
    (assert-true (< (abs (- (b2-num (b2-rhs s) b2-pts) (b2-num '(* (/ r R) (sin theta) (sin phi)) b2-pts))) 1e-12))))

(deftest "PDE.6b.2: сфера — подделки (степень r, множитель R, cos вместо sin, лишний знак) → #f"
  (let ((f '(* (sin theta) (cos phi))))
    (assert-equal (b2-schk f '(* (/ r R) (sin theta) (cos phi))) #t)
    (assert-equal (b2-schk f '(* (^ (/ r R) 2) (sin theta) (cos phi))) #f)
    (assert-equal (b2-schk f '(* r (sin theta) (cos phi))) #f)
    (assert-equal (b2-schk f '(* (/ r R) (sin theta) (sin phi))) #f)
    (assert-equal (b2-schk f '(* -1 (/ r R) (sin theta) (cos phi))) #f)
    ; гармоническая, но не та: r cos θ
    (assert-equal (b2-schk f '(* (/ r R) (cos theta))) #f)))

(deftest "PDE.6b.2: сфера — смесь Y_0, Y_1^0, Y_2^0, Y_1^{±1}, Y_2^{±2}: 1 + 3cos θ + 2 sin θ cos φ + sin²θ cos²φ"
  (let* ((f '(+ 1 (* 3 (cos theta)) (* 2 (sin theta) (cos phi)) (* (^ (sin theta) 2) (^ (cos phi) 2))))
         (r (b2-sphere f)))
    (assert-equal (pde-status r) 'ok)
    (assert-true (member? (pde-field r :check) '(#t numeric)))
    ; на самой сфере r = R ответ совпадает с данными
    (assert-true (< (abs (- (b2-num (b2-rhs r) '((R 1.3) (r 1.3) (theta 0.8) (phi 0.9))) (b2-num f '((theta 0.8) (phi 0.9))))) 1e-12))
    ; l = 2, m = 1 и 2: sin θ cos θ cos φ, sin²θ sin 2φ
    (let ((g (b2-sphere '(+ (* (sin theta) (cos theta) (cos phi)) (* (^ (sin theta) 2) (sin (* 2 phi)))))))
      (assert-equal (pde-status g) 'ok)
      (assert-true (< (abs (- (b2-num (b2-rhs g) b2-pts)
                              (b2-num '(+ (* (^ (/ r R) 2) (sin theta) (cos theta) (cos phi)) (* (^ (/ r R) 2) (^ (sin theta) 2) (sin (* 2 phi)))) b2-pts)))
                      1e-12)))))

(deftest "PDE.6b.2: сфера вне шара: u(R) = sin θ cos φ, u → 0 — (R/r)² sin θ cos φ; данные с параметром"
  (let ((e (apply pdsolve (list b2-ball b2-buv '(= (u R theta phi) (* a (sin theta) (cos phi))) '(r R inf)))))
    (assert-equal (pde-status e) 'ok)
    (assert-true (< (abs (- (b2-num (b2-rhs e) '((R 1.3) (r 2.1) (theta 0.8) (phi 0.9) (a 3)))
                            (b2-num '(* 3 (^ (/ R r) 2) (sin theta) (cos phi)) '((R 1.3) (r 2.1) (theta 0.8) (phi 0.9))))) 1e-12))))

(deftest "PDE.6b.2: сфера — данные не многочлен (sin θ cos² φ: бесконечный ряд) честно отвергаются с причиной"
  (let ((r (b2-sphere '(* (sin theta) (^ (cos phi) 2)))))
    (assert-equal (pde-status r) 'unknown)
    (assert-true (string-contains? (pde-field r :comment) "sin θ cos φ"))))

; ---------- тепло в круге и Лаплас в цилиндре с зависимостью от φ ----------

(define b2-heat3 '(= u_t (* k (+ u_rr (/ u_r r) (/ u_phiphi (^ r 2))))))
(define b2-duv '(u r phi t))
(define (b2-hchk ans cs)
  (apply pdsolve-check (append (list b2-heat3 (list '= b2-duv ans) b2-duv) cs (list '(bounded (u r phi t) (= r 0)) '(r 0 1) '(t 0 inf)))))

(deftest "PDE.6b.2: тепло в круге, u(1) = 0, f = r cos φ — ряд по J₁(j₁ₙ r) cos φ, коэффициент 2/(j J₂(j)); partial"
  (let* ((cs (list '(= (u 1 phi t) 0) '(= (u r phi 0) (* r (cos phi)))))
         (r (apply pdsolve (append (list b2-heat3 b2-duv) cs '((r 0 1)))))
         (rhs (b2-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (b2-has? rhs '(bessel-zero 1 n)))
    (assert-true (b2-has? rhs '(cos phi)))
    ; член n = 2 при r = 0.5, φ = 0.3, t = 0.1, k = 1.2
    (let* ((j (eval-num '(bessel-zero 1 2)))
           (pts (list '(r 0.5) '(phi 0.3) '(t 0.1) '(k 1.2)))
           (term (b2-num (cadr rhs) (cons '(n 2) pts)))
           (want (* (/ 2 (* j (eval-num (list 'bessel-j 2 j)))) (eval-num (list 'bessel-j 1 (* j 0.5))) (cos 0.3) (exp (* -1.2 j j 0.1)))))
      (assert-true (< (abs (- term want)) 1e-9)))))

(deftest "PDE.6b.2: тепло в круге с φ — подделки (J₀ вместо J₁, нули J₀, sin вместо cos, коэффициент, знак затухания) → #f"
  (let* ((cs (list '(= (u 1 phi t) 0) '(= (u r phi 0) (* r (cos phi)))))
         (r (apply pdsolve (append (list b2-heat3 b2-duv) cs '((r 0 1)))))
         (rhs (b2-rhs r)))
    (assert-equal (b2-hchk rhs cs) 'partial)
    (assert-equal (b2-hchk (b2-rep rhs '(bessel-j 1 (* (bessel-zero 1 n) r (^ 1 -1))) '(bessel-j 0 (* (bessel-zero 1 n) r (^ 1 -1)))) cs) #f)
    (assert-equal (b2-hchk (b2-rep rhs '(bessel-zero 1 n) '(bessel-zero 0 n)) cs) #f)
    (assert-equal (b2-hchk (b2-rep rhs '(cos phi) '(sin phi)) cs) #f)
    (assert-equal (b2-hchk (b2-rep rhs '(cos phi) 1) cs) #f)
    (assert-equal (b2-hchk (list '* 2 rhs) cs) #f)
    (assert-equal (b2-hchk (b2-rep rhs '(* -1 k (^ (bessel-zero 1 n) 2) t (^ 1 -2)) '(* k (^ (bessel-zero 1 n) 2) t (^ 1 -2))) cs) #f)))

(deftest "PDE.6b.2: тепло в круге — две гармоники r cos φ + r² sin 2φ (две суммы); пропущенная гармоника → #f; единичный множитель R"
  (let* ((cs (list '(= (u R phi t) 0) '(= (u r phi 0) (+ (* r (cos phi)) (* (^ r 2) (sin (* 2 phi)))))))
         (eq '(= u_t (+ u_rr (/ u_r r) (/ u_phiphi (^ r 2)))))
         (r (apply pdsolve (append (list eq b2-duv) cs '((r 0 R)))))
         (rhs (b2-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-equal (car rhs) '+)
    (assert-equal (length (cdr rhs)) 2)
    (let ((chk (lambda (e) (apply pdsolve-check (append (list eq (list '= b2-duv e) b2-duv) cs '((bounded (u r phi t) (= r 0)) (r 0 R) (t 0 inf)))))))
      (assert-equal (chk rhs) 'partial)
      (assert-equal (chk (cadr rhs)) #f)
      (assert-equal (chk (caddr rhs)) #f))))

(define b2-cyl '(= (+ u_rr (/ u_r r) (/ u_phiphi (^ r 2)) u_zz) 0))
(define b2-cuv '(u r phi z))

(deftest "PDE.6b.2: цилиндр с φ — u(1) = 0, u(r,φ,2) = r cos φ, u(r,φ,0) = r sin φ: J₁ с sh по z; partial; подделки"
  (let* ((cs (list '(= (u 1 phi z) 0) '(= (u r phi 0) (* r (sin phi))) '(= (u r phi 2) (* r (cos phi)))))
         (r (apply pdsolve (append (list b2-cyl b2-cuv) cs '((r 0 1) (z 0 2)))))
         (rhs (b2-rhs r))
         (chk (lambda (e) (apply pdsolve-check (append (list b2-cyl (list '= b2-cuv e) b2-cuv) cs '((bounded (u r phi z) (= r 0)) (r 0 1) (z 0 2)))))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (b2-has? rhs 'sinh))
    (assert-equal (length (cdr rhs)) 2)
    (assert-equal (chk rhs) 'partial)
    (assert-equal (chk (b2-rep rhs '(cos phi) '(sin phi))) #f)
    (assert-equal (chk (b2-rep rhs '(bessel-zero 1 n) '(bessel-zero 0 n))) #f)
    (assert-equal (chk (cadr rhs)) #f)))

; ---------- тепло в шаре ----------

(define b2-bheat '(= u_t (* k (+ u_rr (/ (* 2 u_r) r)))))
(define b2-huv '(u r t))
(define (b2-bchk ans cs)
  (apply pdsolve-check (append (list b2-bheat (list '= b2-huv ans) b2-huv) cs (list '(bounded (u r t) (= r 0)) '(r 0 1) '(t 0 inf)))))

(deftest "PDE.6b.2: тепло в шаре u(R,t) = 0, u(r,0) = 1 — (2R/(πr)) Σ (−1)^{n+1}/n sin(nπr/R) e^{−k n²π² t/R²}"
  (let* ((cs (list '(= (u 1 t) 0) '(= (u r 0) 1)))
         (r (apply pdsolve (append (list b2-bheat b2-huv) cs '((r 0 1)))))
         (rhs (b2-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (let* ((pts '((r 0.4) (t 0.05) (k 1.1)))
           (pv 3.141592653589793)
           (term3 (b2-num (cadr rhs) (cons '(n 3) pts)))
           (want (* (/ 2 (* 3 pv)) (/ (sin (* 3 pv 0.4)) 0.4) (exp (* -1.1 9 pv pv 0.05)))))
      ; (−1)^{n+1} = +1 при n = 3
      (assert-true (< (abs (- term3 want)) 1e-12)))))

(deftest "PDE.6b.2: тепло в шаре — подделки (нормировка, нет 1/r, знак (−1)ⁿ, sin(nπr) вместо sin(nπr/R), знак затухания) → #f"
  (let* ((cs (list '(= (u 1 t) 0) '(= (u r 0) 1)))
         (r (apply pdsolve (append (list b2-bheat b2-huv) cs '((r 0 1)))))
         (rhs (b2-rhs r)))
    (assert-equal (b2-bchk rhs cs) 'partial)
    (assert-equal (b2-bchk (list '* 2 rhs) cs) #f)
    (assert-equal (b2-bchk (list '* 1/2 rhs) cs) #f)
    (assert-equal (b2-bchk (b2-rep rhs '(^ r -1) 1) cs) #f)
    (assert-equal (b2-bchk (b2-rep rhs '(^ -1 n) '(^ -1 (+ n 1))) cs) #f)
    (assert-equal (b2-bchk (list '* -1 rhs) cs) #f)
    (assert-equal (b2-bchk (b2-rep rhs '(* -1 k (^ n 2) (^ pi 2) t (^ 1 -2)) '(* k (^ n 2) (^ pi 2) t (^ 1 -2))) cs) #f)
    (assert-equal (b2-bchk (b2-rep rhs '(^ r -1) '(^ r -2)) cs) #f)))

(deftest "PDE.6b.2: тепло в шаре с символьными R, k и f = R − r (многочлен: коэффициент замкнут по (−1)ⁿ, сверка с Симпсоном)"
  (let* ((r (pdsolve '(= u_t (* k (+ u_rr (/ (* 2 u_r) r)))) '(u r t) '(= (u R t) 0) '(= (u r 0) (- R r)) '(r 0 R)))
         (rhs (b2-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (b2-has? rhs 'sum))
    ; коэффициент b₃ = 2R∫₀¹ x (R − Rx) sin 3πx dx при R = 1.3: сверка с квадратурой Симпсона
    (let* ((pv 3.141592653589793) (b3 (b2-num (cadr (cadr rhs)) '((n 3) (R 1.3))))
           (h (/ 1.0 400))
           (f (lambda (x) (* x 1.3 (- 1 x) (sin (* 3 pv x)))))
           (simp (* 2 1.3 (/ h 3) (foldl (lambda (acc i) (+ acc (* (cond ((or (= i 0) (= i 400)) 1) ((= (modulo i 2) 1) 4) (else 2)) (f (* i h))))) 0.0 (range 401)))))
      (assert-true (< (abs (- b3 simp)) 1e-8)))))

; ---------- полупрямая с общими g(t), f(x) ----------

(define b2-hl '(= u_t (* k u_xx)))
(define b2-luv '(u x t))
(define (b2-hlchk ans cs)
  (apply pdsolve-check (append (list b2-hl (list '= b2-luv ans) b2-luv) cs (list '(x 0 inf) '(t 0 inf)))))

(deftest "PDE.6b.2: полупрямая, u(0,t) = t, u(x,0) = 0 — интеграл Дюамеля с ядром x/(2√(πk)(t−τ)^{3/2})e^{−x²/(4k(t−τ))}, partial"
  (let* ((cs (list '(= (u 0 t) t) '(= (u x 0) 0)))
         (r (apply pdsolve (append (list b2-hl b2-luv) cs '((x 0 inf) (t 0 inf)))))
         (rhs (b2-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-equal (car rhs) 'integrate)
    (assert-equal (nth rhs 4) 't)
    (assert-equal (b2-hlchk rhs cs) 'partial)))

(deftest "PDE.6b.2: полупрямая — общие g(t) = sin t и f(x) = e^{−x}: сумма свёртки с отражённым ядром и Дюамеля; подделки → #f"
  (let* ((cs (list '(= (u 0 t) (sin t)) '(= (u x 0) (exp (* -1 x)))))
         (r (apply pdsolve (append (list b2-hl b2-luv) cs '((x 0 inf) (t 0 inf)))))
         (rhs (b2-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-equal (car rhs) '+)
    (assert-equal (b2-hlchk rhs cs) 'partial)
    ; ядро без множителя x
    (assert-equal (b2-hlchk (b2-rep rhs '(* (sin pdg_tau) x (/ 1 (* 2 (sqrt (* pi k)))) (^ (- t pdg_tau) -3/2) (exp (* -1 (/ (^ x 2) (* 4 k (- t pdg_tau))))))
                                    '(* (sin pdg_tau) (/ 1 (* 2 (sqrt (* pi k)))) (^ (- t pdg_tau) -3/2) (exp (* -1 (/ (^ x 2) (* 4 k (- t pdg_tau)))))))
                            cs) #f)
    ; g = cos t вместо sin t
    (assert-equal (b2-hlchk (b2-rep rhs '(sin pdg_tau) '(cos pdg_tau)) cs) #f)
    ; пропущено отражение (нет слагаемого с x + ξ)
    (assert-equal (b2-hlchk (b2-rep rhs '(* -1/2 (^ pi -1/2) (^ (* k t) -1/2) (exp (* -1/4 (^ k -1) (^ t -1) (^ (+ x xi) 2)))) 0) cs) #f)
    ; без интеграла Дюамеля — краевое данное нарушено
    (assert-equal (b2-hlchk (cadr rhs) cs) #f)))

(deftest "PDE.6b.2: полупрямая — постоянное g и общее f: g·erfc(x/(2√(kt))) + отражённая свёртка; нулевое g — как PDE.5"
  (let* ((cs (list '(= (u 0 t) 2) '(= (u x 0) (exp (* -1 x)))))
         (r (apply pdsolve (append (list b2-hl b2-luv) cs '((x 0 inf) (t 0 inf)))))
         (rhs (b2-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-true (b2-has? rhs 'erfc))
    (assert-equal (b2-hlchk rhs cs) 'partial)
    ; множитель 2 → 3 нарушает краевое условие
    (assert-equal (b2-hlchk (b2-rep rhs 2 3) cs) #f)
    (let ((z (apply pdsolve (append (list b2-hl b2-luv '(= (u 0 t) 0) '(= (u x 0) (exp (* -1 x)))) '((x 0 inf) (t 0 inf))))))
      (assert-equal (pde-status z) 'ok)
      (assert-equal (car (b2-rhs z)) 'integrate))))
