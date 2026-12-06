; pde-selfsim.lisp — автомодельные решения и бигармоническое уравнение (PDE.7).

(define psm-uv '(u x t))
(define psm-heat '(= (diff (u x t) t) (* k (diff (diff (u x t) x) x))))
(define psm-pm '(= (diff (u x t) t) (diff (diff (^ (u x t) 2) x) x)))
(define psm-bih '(= (+ (diff (diff (diff (diff (u x y) x) x) x) x) (* 2 (diff (diff (diff (diff (u x y) x) x) y) y)) (diff (diff (diff (diff (u x y) y) y) y) y)) 0))
(define psm-bl '(= (+ (* (diff (psi x y) y) (diff (diff (psi x y) x) y)) (* -1 (diff (psi x y) x) (diff (diff (psi x y) y) y)))
                   (* nu (diff (diff (diff (psi x y) y) y) y))))
(define psm-stokes '(= (diff (u y t) t) (* nu (diff (diff (u y t) y) y))))

(define (psm-ok? v) (member? v '(#t numeric partial)))
(define (psm-rhs r) (caddr (car (pde-solutions r))))
(define (psm-ic v) (list '= (list 'at psm-uv '(= t 0)) v))
(define (psm-bc v) (list '= (list 'at psm-uv '(= x 0)) v))
(define (psm-num e rules) (eval-num (subst rules e)))
(define (psm-near? a b) (< (abs (- a b)) (* 1e-9 (+ 1 (abs b)))))
(define psm-params '((k 0.9) (u0 2.0) (u1 0.5) (m 1.7) (nu 0.8) (w 1.9) (uu 1.1) (a 0.6) (b 1.2)))
; значения двух выражений совпадают в трёх точках (x, t) (y — то же, что x)
(define (psm-same? a b)
  (every? (lambda (pt)
            (let ((rules (append (list (list 'x (car pt)) (list 'y (car pt)) (list 't (cadr pt))) psm-params)))
              (psm-near? (psm-num a rules) (psm-num b rules))))
          '((0.7 1.3) (1.9 0.4) (0.2 2.5))))
(define (psm-has? e s) (or (equal? e s) (and (pair? e) (any? (lambda (z) (psm-has? z s)) e))))

; ---------- показатели масштабной группы ----------

(deftest "PDE.7: показатели — тепло с постоянными данными: (a b c) = (1/2, 1, 0), ξ = x/√t, u = f(ξ)"
  (let ((s (pde-scaling psm-heat psm-uv (psm-ic 'u0) (psm-bc 'u1))))
    (assert-equal (pde-field s :status) 'ok)
    (assert-equal (pde-field s :exponents) '(1/2 1 0))
    (assert-equal (pde-field s :beta) 1/2)
    (assert-equal (pde-field s :gamma) 0)
    (assert-equal (pde-field s :time) 't)
    (assert-equal (cadr (pde-field s :ansatz)) psm-uv)))

(deftest "PDE.7: показатели — δ-данные: степень −1 даёт γ = −1/2 (сохранение массы), данные x^s — γ = s/2"
  (let ((s1 (pde-scaling psm-heat psm-uv (psm-ic '(* m (dirac x)))))
        (s2 (pde-scaling psm-heat psm-uv (psm-ic '(^ x 2)) (psm-bc 0))))
    (assert-equal (pde-field s1 :gamma) -1/2)
    (assert-equal (pde-field s2 :gamma) 1)
    (assert-equal (pde-field s2 :beta) 1/2)))

(deftest "PDE.7: показатели — пористая среда u_t = (u²)_xx: β = −γ = 1/3 при сохранении массы; роль времени — переменная с меньшим порядком"
  (let ((s (pde-scaling psm-pm psm-uv (psm-ic '(* m (dirac x))))))
    (assert-equal (pde-field s :status) 'ok)
    (assert-equal (pde-field s :beta) 1/3)
    (assert-equal (pde-field s :gamma) -1/3)
    (assert-equal (pde-field s :time) 't)))

(deftest "PDE.7: показатели — Блазиус: x — «время», ξ = y/√x, ψ = √x·f(ξ)"
  (let ((s (pde-scaling psm-bl '(psi x y) '(= (psi x 0) 0) '(= (at (diff (psi x y) y) (= y 0)) 0)
                        '(= (at (diff (psi x y) y) (= y inf)) uinf))))
    (assert-equal (pde-field s :status) 'ok)
    (assert-equal (pde-field s :time) 'x)
    (assert-equal (pde-field s :space) 'y)
    (assert-equal (pde-field s :beta) 1/2)
    (assert-equal (pde-field s :gamma) 1/2)))

(deftest "PDE.7: показатели — отказ с причиной: данные не однородны, нулевые данные дают семейство групп"
  (let ((a (pde-scaling psm-heat psm-uv (psm-ic '(cos x)) (psm-bc 0)))
        (b (pde-scaling psm-heat psm-uv (psm-ic 0) (psm-bc 0)))
        (c (pde-scaling psm-heat psm-uv (psm-ic 'u0) (psm-bc '(cos t)))))
    (assert-equal (pde-field a :status) 'unknown)
    (assert-equal (pde-field b :status) 'unknown)
    (assert-equal (pde-field c :status) 'unknown)
    (assert-true (string-contains? (pde-field b :comment) "семейство групп"))
    (assert-true (string-contains? (pde-field a :comment) "однородн"))))

; ---------- сведение к ОДУ и решение ----------

(deftest "PDE.7: тепло на полупрямой u(0,t) = 0, u(x,0) = u₀ — u₀·erf(x/(2√(kt))), совпадение с PDE.4 (преобразования)"
  (let ((r (pde-similarity psm-heat psm-uv (psm-ic 'u0) (psm-bc 0)))
        (p4 (pde-transform psm-heat psm-uv (psm-ic 'u0) (psm-bc 0))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (psm-ok? (pde-field r :check)))
    (assert-equal (pde-field r :type) 'similarity)
    (assert-equal (pde-status p4) 'ok)
    (assert-true (psm-same? (psm-rhs r) (psm-rhs p4)))
    (assert-true (psm-same? (psm-rhs r) '(* u0 (erf (/ x (* 2 (sqrt (* k t))))))))
    (assert-true (psm-ok? (pdsolve-check psm-heat (car (pde-solutions r)) psm-uv (psm-ic 'u0) (psm-bc 0)
                                         :domain '((x 0 inf) (t 0 inf)))))))

(deftest "PDE.7: тепло на полупрямой, постоянная граница u(0,t) = u₁ — u₀ + (u₁ − u₀)·erfc(x/(2√(kt))), совпадение с PDE.4"
  (let ((r (pde-similarity psm-heat psm-uv (psm-ic 'u0) (psm-bc 'u1)))
        (p4 (pde-transform psm-heat psm-uv (psm-ic 'u0) (psm-bc 'u1))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (psm-ok? (pde-field r :check)))
    (assert-true (psm-same? (psm-rhs r) (psm-rhs p4)))
    (assert-true (psm-same? (psm-rhs r) '(+ u0 (* (- u1 u0) (erfc (/ x (* 2 (sqrt (* k t)))))))))
    ; шаг ОДУ записан в ответ
    (assert-true (psm-has? (pde-field r :ode) 'diff))))

(deftest "PDE.7: ОДУ после подстановки: k·f″ + (ξ/2)·f′ = 0 и ξ = x/√t"
  (let ((r (pde-similarity psm-heat psm-uv (psm-ic 'u0) (psm-bc 0))))
    (assert-equal (cadr (pde-field r :variable)) 'xi)
    (assert-true (psm-same? (caddr (pde-field r :variable)) '(/ x (sqrt t))))
    (assert-equal (simplify (- (cadr (pde-field r :ode))
                               (- 0 (+ (* 'k (diff 'xi (diff 'xi '(f xi)))) (* 1/2 'xi (diff 'xi '(f xi)))))))
                  0)))

(deftest "PDE.7: мгновенный точечный источник u(x,0) = M·δ(x) — гауссово ядро M/√(4πkt)·e^{−x²/(4kt)} (поток первого интеграла K = 0)"
  (let ((r (pde-similarity psm-heat psm-uv (psm-ic '(* m (dirac x)))))
        (k1 (green-fundamental 'heat 1 'k)))
    (assert-equal (pde-status r) 'ok)
    (assert-true (psm-ok? (pde-field r :check)))
    (assert-true (psm-same? (psm-rhs r) '(* m (/ (exp (/ (* -1 (^ x 2)) (* 4 k t))) (sqrt (* 4 pi k t))))))
    ; ядро каталога PDE.5: G(r, t)
    (assert-true (psm-same? (psm-rhs r) (list '* 'm (subst '((r x)) (green-kernel k1)))))
    (assert-equal (pdsolve-check psm-heat (car (pde-solutions r)) psm-uv (psm-ic '(* m (dirac x)))
                                 '(bounded (u x t) (= x inf)) '(bounded (u x t) (= x -inf)) :domain '((x -inf inf) (t 0 inf)))
                  'numeric)))

(deftest "PDE.7: диспетчер — :method similarity берёт автомодельный путь, без метода тепло на полупрямой решает PDE.4"
  (let ((s (pdsolve psm-heat psm-uv (psm-ic 'u0) (psm-bc 'u1) :method 'similarity))
        (d (pdsolve psm-heat psm-uv (psm-ic 'u0) (psm-bc 'u1))))
    (assert-equal (pde-status s) 'ok)
    (assert-equal (pde-field s :type) 'similarity)
    (assert-equal (pde-status d) 'ok)
    (assert-equal (pde-field d :method) 'transform)
    (assert-true (psm-same? (psm-rhs s) (psm-rhs d)))))

(deftest "PDE.7: степенные данные u(x,0) = x², u(0,t) = 0 — анзац t·f(x/√t), ОДУ без замкнутого решения: partial, условие f/ξ² → 1 при ξ → ∞"
  (let ((r (pde-similarity psm-heat psm-uv (psm-ic '(^ x 2)) (psm-bc 0))))
    (assert-equal (pde-status r) 'partial)
    (assert-equal (pde-field r :exponents) '(1/2 1 1))
    (assert-equal (length (pde-field r :ode-conditions)) 2)
    (assert-equal (pde-solutions r) (list (list '= psm-uv (list '* '(^ t 1) (list 'f '(* (^ t -1/2) x))))))))

(deftest "PDE.7: ступенька u(x,0) = a + b·θ(x) на прямой — a + b·(1 + erf(x/(2√(kt))))/2, предел ξ → ±∞ по обе стороны, как PDE.4"
  (let ((r (pde-similarity psm-heat psm-uv (psm-ic '(+ a (* b (heaviside x))))))
        (p4 (pde-transform psm-heat psm-uv (psm-ic '(+ a (* b (heaviside x)))))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (psm-ok? (pde-field r :check)))
    (assert-true (psm-same? (psm-rhs r) '(+ a (* b 1/2 (+ 1 (erf (/ x (* 2 (sqrt (* k t))))))))))
    (assert-true (psm-same? (psm-rhs r) (psm-rhs p4)))))

; ---------- подделки ----------

(deftest "PDE.7: подделки автомодельного ответа → #f (erf вместо erfc, не тот показатель, пропущенный множитель, знак)"
  (let ((eq psm-heat) (cs (list (psm-ic 'u0) (psm-bc 'u1))) (dm '((x 0 inf) (t 0 inf))))
    (assert-true (psm-ok? (pdsolve-check eq '(= (u x t) (+ u0 (* (- u1 u0) (erfc (/ x (* 2 (sqrt (* k t)))))))) psm-uv
                                         (psm-ic 'u0) (psm-bc 'u1) :domain dm)))
    ; erf вместо erfc
    (assert-equal (pdsolve-check eq '(= (u x t) (+ u0 (* (- u1 u0) (erf (/ x (* 2 (sqrt (* k t)))))))) psm-uv
                                 (psm-ic 'u0) (psm-bc 'u1) :domain dm) #f)
    ; показатель: x/(2kt) вместо x/(2√(kt))
    (assert-equal (pdsolve-check eq '(= (u x t) (+ u0 (* (- u1 u0) (erfc (/ x (* 2 k t)))))) psm-uv
                                 (psm-ic 'u0) (psm-bc 'u1) :domain dm) #f)
    ; множитель 2 пропущен: x/√(kt)
    (assert-equal (pdsolve-check eq '(= (u x t) (+ u0 (* (- u1 u0) (erfc (/ x (sqrt (* k t))))))) psm-uv
                                 (psm-ic 'u0) (psm-bc 'u1) :domain dm) #f)
    ; ядро без нормировки: нет 1/√t
    (assert-equal (pdsolve-check eq '(= (u x t) (* m (exp (/ (* -1 (^ x 2)) (* 4 k t))))) psm-uv) #f)
    ; знак в показателе
    (assert-equal (pdsolve-check eq '(= (u x t) (* m (/ (exp (/ (^ x 2) (* 4 k t))) (sqrt t)))) psm-uv) #f)))

(deftest "PDE.7: отказ без ложного ответа — данные cos x, колебание на границе в heat без вида a cos ωt, зависимость от x в коэффициенте"
  (let ((a (pde-similarity psm-heat psm-uv (psm-ic '(cos x)) (psm-bc 0)))
        (b (pde-similarity psm-heat psm-uv (psm-ic 0) (psm-bc 0)))
        (c (pde-similarity '(= (diff (u x t) t) (* (sin x) (diff (diff (u x t) x) x))) psm-uv (psm-ic 'u0) (psm-bc 0))))
    (assert-equal (pde-status a) 'unknown)
    (assert-equal (pde-status b) 'unknown)
    (assert-equal (pde-status c) 'unknown)
    (assert-equal (pde-solutions a) '())))

; ---------- Стокс: колеблющаяся пластина ----------

(deftest "PDE.7: Стокс — u(0,t) = U cos ωt: вывод через комплексную амплитуду, u = U e^{−κy} cos(ωt − κy), κ = √(ω/(2ν)), проверка точно"
  (let ((r (pde-similarity psm-stokes '(u y t) '(= (at (u y t) (= y 0)) (* uu (cos (* w t)))))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (psm-ok? (pde-field r :check)))
    (assert-true (psm-same? (list '* 1 (caddr (car (pde-solutions r))))
                            '(* uu (exp (* -1 y (sqrt (/ w (* 2 nu))))) (cos (- (* w t) (* y (sqrt (/ w (* 2 nu)))))))))))

(deftest "PDE.7: Стокс — общее данное a cos ωt + b sin ωt и диспетчер pdsolve (область y > 0)"
  (let ((r (pdsolve psm-stokes '(u y t) '(= (at (u y t) (= y 0)) (+ (* a (cos (* w t))) (* b (sin (* w t))))) :domain '((y 0 inf) (t 0 inf)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :method) 'similarity)
    (assert-true (psm-ok? (pde-field r :check)))))


(define (psm-st-check kap expo)
  ; u = U·e^{−κy}·cos(ωt ∓ κy); expo — множитель затухания
  (pdsolve-check psm-stokes expo '(u y t) '(= (at (u y t) (= y 0)) (* uu (cos (* w t)))) '(bounded (u y t) (= y inf))))

(deftest "PDE.7: Стокс — проверка готового ответа и подделки (κ² = ω/ν, знак фазы, нет затухания) → #f"
  (let ((kap '(sqrt (/ w (* 2 nu)))) (kbad '(sqrt (/ w nu))))
    (assert-true (psm-ok? (psm-st-check kap `(= (u y t) (* uu (exp (* -1 ,kap y)) (cos (- (* w t) (* ,kap y))))))))
    ; κ² = ω/ν вместо ω/(2ν)
    (assert-equal (psm-st-check kap `(= (u y t) (* uu (exp (* -1 ,kbad y)) (cos (- (* w t) (* ,kbad y)))))) #f)
    ; фаза ωt + κy: волна бежит к пластине
    (assert-equal (psm-st-check kap `(= (u y t) (* uu (exp (* -1 ,kap y)) (cos (+ (* w t) (* ,kap y)))))) #f)
    ; без затухания
    (assert-equal (psm-st-check kap `(= (u y t) (* uu (cos (- (* w t) (* ,kap y)))))) #f)))

; ---------- Баренблатт и Блазиус ----------

(deftest "PDE.7: Баренблатт u_t = (u²)_xx — внутри носителя u = t^{−1/3}(A − ξ²/12), ξ = x/t^{1/3}: проверка точно; подделки → #f"
  (let ((good '(= (u x t) (* (^ t -1/3) (- aa (/ (^ x 2) (* 12 (^ t 2/3)))))))
        (bad-exp '(= (u x t) (* (^ t -1/2) (- aa (/ (^ x 2) (* 12 (^ t 1)))))))
        (bad-k '(= (u x t) (* (^ t -1/3) (- aa (/ (^ x 2) (* 6 (^ t 2/3)))))))
        (bad-c (quote (= (u x t) (+ 1 (* (^ t -1/3) (- aa (/ (^ x 2) (* 12 (^ t 2/3))))))))))
    (assert-equal (pdsolve-check psm-pm good psm-uv) #t)
    (assert-equal (pdsolve-check psm-pm bad-exp psm-uv) #f)
    (assert-equal (pdsolve-check psm-pm bad-k psm-uv) #f)
    ; постоянное слагаемое нарушает уравнение (u + c)² = u² + 2cu + c²
    (assert-equal (pdsolve-check psm-pm bad-c psm-uv) #f)))

(deftest "PDE.7: Баренблатт — ОДУ автомодельной редукции (f²)″ + (ξf)′/3 = 0 решается профилем A − ξ²/12; ответ partial (ОДУ + условия)"
  (let ((r (pde-similarity psm-pm psm-uv (psm-ic '(* m (dirac x))))))
    (assert-equal (pde-status r) 'partial)
    (assert-equal (pde-field r :check) 'partial)
    (assert-equal (length (pde-field r :ode-conditions)) 3)
    ; профиль Баренблатта удовлетворяет полученному ОДУ
    (let* ((f '(- aa (/ (^ xi 2) 12)))
           (ode (cadr (pde-field r :ode)))
           (res (simplify (expand (psm-eval-ode ode f)))))
      (assert-equal res 0))))

; ОДУ с вызовами (f xi): подстановка профиля и вычисление производных
(define (psm-eval-ode ode f) (pde::pde-eval-diffs (psm-subst-f ode f)))
(define (psm-subst-f e f)
  (cond ((and (pair? e) (equal? e '(f xi))) f)
        ((pair? e) (map (lambda (z) (psm-subst-f z f)) e))
        (else e)))

(deftest "PDE.7: Блазиус — ответ-ОДУ: ψ = √x·f(ξ), ξ = y/√x, ν f‴ + (1/2) f f″ = 0, f(0) = f′(0) = 0, f′(∞) = U; статус partial"
  (let ((r (pdsolve psm-bl '(psi x y) '(= (psi x 0) 0) '(= (at (diff (psi x y) y) (= y 0)) 0)
                    '(= (at (diff (psi x y) y) (= y inf)) uinf))))
    (assert-equal (pde-status r) 'partial)
    (assert-equal (pde-field r :method) 'similarity)
    (assert-equal (pde-field r :check) 'partial)
    (assert-equal (length (pde-field r :ode-conditions)) 3)
    (assert-equal (simplify (expand (- (cadr (pde-field r :ode))
                                       (- 0 (+ (* 'nu (diff 'xi (diff 'xi (diff 'xi '(f xi))))) (* 1/2 '(f xi) (diff 'xi (diff 'xi '(f xi)))))))))
                  0)
    (assert-equal (pde-solutions r) (list (list '= '(psi x y) (list '* '(^ x 1/2) (list 'f '(* (^ x -1/2) y))))))))

; ---------- бигармоническое ----------

(deftest "PDE.7: бигармоническое — многочлены: размерности 10 (≤3), 14 (≤4), 34 в ℝ³ (≤4), каждый член Δ²p = 0, x²y среди решений"
  (let ((b3 (pde-biharmonic-polynomials '(x y) 3)) (b4 (pde-biharmonic-polynomials '(x y) 4))
        (b34 (pde-biharmonic-polynomials '(x y z) 4)))
    (assert-equal (length b3) 10)
    (assert-equal (length b4) 14)
    (assert-equal (length b34) 34)
    (assert-true (member? '(* (^ x 2) y) b3))
    (assert-true (every? (lambda (p) (pde::pde-zero? (simplify (expand (pde::pss-bilap p '(x y)))))) b4))
    (assert-true (every? (lambda (p) (pde::pde-zero? (simplify (expand (pde::pss-bilap p '(x y z)))))) b34))))

(deftest "PDE.7: бигармоническое — pdsolve: общее многочленное решение с константами, проверка точно; Δ²(x²y) = 0, подделки → #f"
  (let ((r (pdsolve psm-bih '(u x y) :degree 3)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :method) 'polynomial)
    (assert-equal (pde-field r :check) #t)
    (assert-equal (length (pde-field r :constants)) 10)
    (assert-equal (pdsolve-check psm-bih '(= (u x y) (* x x y)) '(u x y)) #t)
    (assert-equal (pdsolve-check psm-bih '(= (u x y) (^ x 4)) '(u x y)) #f)
    (assert-equal (pdsolve-check psm-bih '(= (u x y) (* x x y y)) '(u x y)) #f)
    (assert-equal (pdsolve-check psm-bih '(= (u x y) (- (^ x 4) (* 6 (^ x 2) (^ y 2)))) '(u x y)) #f)
    (assert-equal (pdsolve-check psm-bih '(= (u x y) (- (^ x 4) (* 3 (^ x 2) (^ y 2)))) '(u x y)) #t)))

(deftest "PDE.7: бигармоническое — радиальные: ℝ²: 1, log r, r², r² log r; ℝ³: 1, 1/r, r², r; ℝ⁴: 1, log r, r⁻², r²"
  (assert-equal (pde-biharmonic-radial 2) '(1 (log r) (^ r 2) (* (^ r 2) (log r))))
  (assert-equal (pde-biharmonic-radial 3) '(1 (^ r -1) (^ r 2) r))
  (assert-equal (pde-biharmonic-radial 4) '(1 (log r) (^ r -2) (^ r 2)))
  ; в декартовых координатах: r² log r = (x² + y²)·log(x² + y²)/2 — решение; r³ — нет
  (assert-true (psm-ok? (pdsolve-check psm-bih '(= (u x y) (* 1/2 (+ (^ x 2) (^ y 2)) (log (+ (^ x 2) (^ y 2))))) '(u x y))))
  (assert-true (psm-ok? (pdsolve-check psm-bih '(= (u x y) (* 1/2 (log (+ (^ x 2) (^ y 2))))) '(u x y))))
  (assert-equal (pdsolve-check psm-bih '(= (u x y) (^ (+ (^ x 2) (^ y 2)) 3/2)) '(u x y)) #f)
  (assert-equal (pdsolve-check psm-bih '(= (u x y) (/ 1 (sqrt (+ (^ x 2) (^ y 2))))) '(u x y)) #f))

(deftest "PDE.7: бигармоническое — функция Эри: σ_xx = φ_yy, σ_yy = φ_xx, σ_xy = −φ_xy; φ = x²y и x³y допустимы, x⁴ — нет"
  (let ((st (pde-airy-stress '(* x x y) '(x y))))
    (assert-equal (pde-field st :sigma-xx) 0)
    (assert-equal (pde-field st :sigma-yy) '(* 2 y))
    (assert-equal (pde-field st :sigma-xy) '(* -2 x))
    (assert-equal (pde-airy-check '(* x x y) '(x y)) #t)
    (assert-equal (pde-airy-check '(* x x x y) '(x y)) #t)
    (assert-equal (pde-airy-check '(* x y y y) '(x y)) #t)
    (assert-equal (pde-airy-check '(^ x 4) '(x y)) #f)
    (assert-equal (pde-airy-check '(* (^ x 2) (^ y 2)) '(x y)) #f)))
