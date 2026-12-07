; pde-sep.lisp — разделение переменных (декарт): тепло, волна, Лаплас на прямоугольнике, сертификат ряда (PDE.2).

(define spt-uv '(u x t))
(define spt-heat '(= u_t (* (^ a 2) u_xx)))
(define spt-wave '(= u_tt (* (^ c 2) u_xx)))
(define spt-d0 '(= (u 0 t) 0))
(define spt-dL '(= (u L t) 0))
(define spt-dom '((x 0 L) (t 0 inf)))
(define spt-ic '(= (u x 0) (* x (- L x))))

(define (spt-solve eq &rest args) (apply pdsolve (append (list eq spt-uv) args)))
(define (spt-rhs r) (caddr (car (pde-solutions r))))
(define (spt-check eq rhs &rest args)
  (apply pdsolve-check (append (list eq (list '= spt-uv rhs) spt-uv) args)))
(define (spt-coef r name) (cadr (assoc name (pde-field r :coefficients))))
(define (spt-at c k) (simplify (subst (list (list 'n k)) c)))
(define (spt-same? a b) (equal? (simplify (list '- a b)) 0))
(define (spt-num x) (eval-num (subst '((L 1.7) (h 0.9) (T0 2.0) (T1 5.0) (a 1.3) (c 1.1) (pi 3.141592653589793)) x)))
(define (spt-close? a b) (< (abs (- (spt-num a) (spt-num b))) 1e-9))

(define spt-c-good '(/ (* 4 (^ L 2) (- 1 (^ -1 n))) (* (^ n 3) (^ pi 3))))
(define spt-t-good '(exp (* -1 (^ a 2) (^ n 2) (^ pi 2) (/ t (^ L 2)))))
(define spt-p-good '(sin (/ (* n pi x) L)))
(define (spt-has? e s) (or (equal? e s) (and (pair? e) (any? (lambda (z) (spt-has? z s)) e))))
(define (spt-series c tt p) (list 'sum (list '* c tt p) 'n 1 'inf))

(deftest "PDE.2: стержень u(x,0) = x(L−x), Дирихле — ряд с коэффициентами 4L²(1−(−1)^n)/(n³π³), сертификат partial"
  (let ((r (spt-solve spt-heat spt-d0 spt-dL spt-ic '(x 0 L) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'series)
    (assert-equal (pde-field r :method) 'separation)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (spt-has? (spt-rhs r) 'sum))
    (assert-true (spt-close? (spt-at (spt-coef r 'c_n) 1) (spt-at spt-c-good 1)))
    (assert-true (spt-close? (spt-at (spt-coef r 'c_n) 2) 0))
    (assert-true (spt-close? (spt-at (spt-coef r 'c_n) 3) (spt-at spt-c-good 3)))
    (assert-equal (length (pde-field r :eigen)) 2)
    (assert-equal (spt-check spt-heat (spt-rhs r) spt-d0 spt-dL spt-ic '(x 0 L) '(t 0 inf)) 'partial)))

(deftest "PDE.2: подделки ряда стержня → #f"
  (let ((chk (lambda (rhs) (spt-check spt-heat rhs spt-d0 spt-dL spt-ic '(x 0 L) '(t 0 inf)))))
    (assert-equal (chk (spt-series spt-c-good spt-t-good spt-p-good)) 'partial)
    ; не те собственные значения (нет n²)
    (assert-equal (chk (spt-series spt-c-good '(exp (* -1 (^ a 2) n (^ pi 2) (/ t (^ L 2)))) spt-p-good)) #f)
    ; знак затухания
    (assert-equal (chk (spt-series spt-c-good '(exp (* (^ a 2) (^ n 2) (^ pi 2) (/ t (^ L 2)))) spt-p-good)) #f)
    ; коэффициент без 2/L
    (assert-equal (chk (spt-series '(/ (* 2 (^ L 2) (- 1 (^ -1 n))) (* (^ n 3) (^ pi 3))) spt-t-good spt-p-good)) #f)
    ; нарушено краевое условие (cos вместо sin)
    (assert-equal (chk (spt-series spt-c-good spt-t-good '(cos (/ (* n pi x) L)))) #f)
    ; лишний член (константа и лишняя мода)
    (assert-equal (chk (list '+ 1 (spt-series spt-c-good spt-t-good spt-p-good))) #f)
    (assert-equal (chk (list '+ '(* 1/10 (exp (* -4 (^ a 2) (^ pi 2) (/ t (^ L 2)))) (sin (/ (* 2 pi x) L)))
                             (spt-series spt-c-good spt-t-good spt-p-good))) #f)
    ; не тот отрезок в собственной функции
    (assert-equal (chk (spt-series spt-c-good spt-t-good '(sin (/ (* n pi x) (* 2 L))))) #f)))

(deftest "PDE.2: струна с «щипком» — ряд по sin с cos по времени, 8h sin(nπ/2)/(n²π²)"
  (let* ((ic '(= (u x 0) (piecewise (((<= x (/ L 2)) (* 2 h (/ x L))) (#t (* 2 h (/ (- L x) L)))))))
         (v0 '(= (u_t x 0) 0))
         (r (spt-solve spt-wave spt-d0 spt-dL ic v0 '(x 0 L) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (spt-has? (spt-rhs r) 'cos))
    (assert-true (spt-close? (spt-at (spt-coef r 'c_n) 1) '(/ (* 8 h) (^ pi 2))))
    (assert-true (spt-close? (spt-at (spt-coef r 'c_n) 2) 0))
    (assert-true (spt-close? (spt-at (spt-coef r 'c_n) 3) '(/ (* -8 h) (* 9 (^ pi 2)))))
    ; подделка: частота без c
    (let ((good (spt-rhs r)))
      (assert-equal (spt-check spt-wave good spt-d0 spt-dL ic v0 '(x 0 L) '(t 0 inf)) 'partial)
      (assert-equal (spt-check spt-wave (subst '((c 1)) good) spt-d0 spt-dL ic v0 '(x 0 L) '(t 0 inf)) #f))))

(deftest "PDE.2: струна с начальной скоростью — sin по времени, 1/ω"
  (let ((r (spt-solve spt-wave spt-d0 spt-dL '(= (u x 0) 0) '(= (u_t x 0) (sin (/ (* 2 pi x) L))) '(x 0 L) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    ; единственная ненулевая мода (n = 2) — ряд сворачивается в замкнутую форму, проверка точная (PDE.6b.1)
    (assert-equal (pde-field r :check) #t)
    (assert-true (not (spt-has? (spt-rhs r) 'sum)))
    (assert-true (spt-has? (spt-rhs r) 'sin))))

(deftest "PDE.2: Лаплас в прямоугольнике, одна ненулевая сторона u(x,b) = f(x) — sinh(nπy/a)/sinh(nπb/a)"
  (let* ((eq '(= (+ u_xx u_yy) 0))
         (cs (list '(= (u 0 y) 0) '(= (u a y) 0) '(= (u x 0) 0) '(= (u x b) (* x (- a x)))))
         (r (apply pdsolve (append (list eq '(u x y)) cs (list '(x 0 a) '(y 0 b))))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (spt-has? (spt-rhs r) 'sinh))
    (assert-true (spt-close? (spt-at (spt-coef r 'c1_n) 1) '(/ (* 8 (^ a 2)) (^ pi 3))))
    (let ((chk (lambda (rhs) (apply pdsolve-check (append (list eq (list '= '(u x y) rhs) '(u x y)) cs (list '(x 0 a) '(y 0 b)))))))
      (assert-equal (chk (spt-rhs r)) 'partial)
      ; подделка: sinh без нормировки по b
      (assert-equal (chk '(sum (* (/ (* 8 (^ a 2)) (* (^ n 3) (^ pi 3))) (sin (/ (* n pi x) a)) (sinh (/ (* n pi y) a))) n 1 inf)) #f)
      ; подделка: ch вместо sh (не гармоническая)
      (assert-equal (chk '(sum (* (/ (* 8 (^ a 2)) (* (^ n 3) (^ pi 3))) (sin (/ (* n pi x) a)) (/ (cosh (/ (* n pi y) a)) (cosh (/ (* n pi b) a)))) n 1 inf)) #f))))

(deftest "PDE.2: Лаплас — две стороны с данными (суперпозиция)"
  (let* ((eq '(= (+ u_xx u_yy) 0))
         (cs (list '(= (u 0 y) y) '(= (u a y) 0) '(= (u x 0) 0) '(= (u x b) 1)))
         (r (apply pdsolve (append (list eq '(u x y)) cs (list '(x 0 a) '(y 0 b))))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-equal (car (spt-rhs r)) '+)
    (assert-equal (length (filter (lambda (z) (equal? (car z) 'sum)) (cdr (spt-rhs r)))) 2)))

(deftest "PDE.2: тепло с Нейманом (теплоизолированный стержень) — член n = 0 это среднее, partial"
  (let* ((cs (list '(= (u_x 0 t) 0) '(= (u_x L t) 0) '(= (u x 0) x)))
         (r (apply spt-solve (append (list spt-heat) cs (list '(x 0 L) '(t 0 inf))))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (spt-same? (cadr (spt-rhs r)) '(* 1/2 L)))
    ; подделка: среднее не то
    (assert-equal (apply spt-check (append (list spt-heat (list '+ '(* 1/3 L) (cadr (cdr (spt-rhs r)))))
                                           cs (list '(x 0 L) '(t 0 inf))))
                  #f)))

(deftest "PDE.2: неоднородные краевые u(0,t) = T0, u(L,t) = T1 — стационарная часть T0 + (T1−T0)x/L и ряд"
  (let* ((cs (list '(= (u 0 t) T0) '(= (u L t) T1) '(= (u x 0) 0)))
         (r (apply spt-solve (append (list spt-heat) cs (list '(x 0 L) '(t 0 inf)))))
         (rhs (spt-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (spt-close? (subst '((x 0.4) (t 0)) (list '+ 'T0 '(* (- T1 T0) (/ x L)))) (subst '((x 0.4) (t 0)) (cons '+ (filter (lambda (z) (not (spt-has? z 'sum))) (cdr rhs))))))
    ; подделка: стационарная часть без T0
    (assert-equal (apply spt-check (append (list spt-heat (cons '+ (cons '(* x (/ T1 L)) (filter (lambda (z) (spt-has? z 'sum)) (cdr rhs)))))
                                           cs (list '(x 0 L) '(t 0 inf))))
                  #f)))

(deftest "PDE.2: смешанные условия, особый n (piecewise) и частичная сумма :terms"
  (let ((r (spt-solve spt-heat spt-d0 '(= (u_x L t) 0) '(= (u x 0) x) '(x 0 L) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial))
  (let ((r (spt-solve spt-heat spt-d0 spt-dL '(= (u x 0) (sin (/ (* pi x) L))) '(x 0 L) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    ; sin(πx/L) — одна мода: замкнутый ответ sin(πx/L) e^{−π²t/L²} (особый n свёрнут, PDE.6b.1)
    (assert-equal (pde-field r :check) #t)
    (assert-true (not (spt-has? (spt-rhs r) 'sum))))
  (let ((r (spt-solve spt-heat spt-d0 spt-dL spt-ic '(x 0 L) '(t 0 inf) :terms 3)))
    (assert-equal (pde-status r) 'ok)
    (assert-true (not (spt-has? (spt-rhs r) 'sum)))
    ; три члена при t = 0 приближают x(L − x) (x = 0.5, L = 1.7: 0.6)
    (assert-true (< (abs (- (spt-num (subst '((x 0.5) (t 0)) (spt-rhs r))) 0.6)) 0.02))))

(deftest "PDE.2: источник — стационарная часть при f(x), Дюамель при f(x,t)"
  (let ((r (spt-solve '(= u_t (+ (* (^ a 2) u_xx) 1)) spt-d0 spt-dL '(= (u x 0) 0) '(x 0 L) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial))
  (let ((r (spt-solve '(= u_t (+ u_xx (* (exp (* -1 t)) (sin (* 3 x))))) spt-d0 '(= (u pi t) 0) '(= (u x 0) 0) '(x 0 pi) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    ; источник e^{−t} sin 3x — одна мода: замкнуто (PDE.6b.1)
    (assert-equal (pde-field r :check) #t)))

(deftest "PDE.2: периодические условия на [−π, π]: x² → π²/3 + Σ 4(−1)^n/n² cos(nx) e^{−n²t}"
  (let ((r (spt-solve '(= u_t u_xx) '(= (u (* -1 pi) t) (u pi t)) '(= (u_x (* -1 pi) t) (u_x pi t)) '(= (u x 0) (^ x 2))
                      '(x (* -1 pi) pi) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (spt-close? (subst '((x 0.7) (t 0)) (cons '+ (filter (lambda (z) (not (spt-has? z 'sum))) (cdr (spt-rhs r))))) (/ (^ 3.141592653589793 2) 3)))))

(deftest "PDE.2: Робен — ряд по корням трансцендентного уравнения, сертификат numeric"
  (let ((r (spt-solve '(= u_t u_xx) spt-d0 '(= (+ (u_x 1 t) (* 2 (u 1 t))) 0) '(= (u x 0) x) '(x 0 1) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (member? (pde-field r :check) '(numeric partial)))
    (assert-true (spt-has? (spt-rhs r) 'eigen-root))))

(deftest "PDE.2: отказы — нет начального условия, нелинейное, краевые данные от t, нет области"
  (let ((r (spt-solve '(= u_t u_xx) spt-d0 '(= (u 1 t) 0) '(x 0 1))))
    (assert-equal (pde-status r) 'unknown)
    (assert-true (string-contains? (pde-field r :comment) "начальное условие")))
  (assert-equal (pde-status (spt-solve '(= u_t (* u u_xx)) spt-d0 '(= (u 1 t) 0) '(= (u x 0) 1) '(x 0 1))) 'unknown)
  (let ((r (spt-solve '(= u_t u_xx) '(= (u 0 t) (f t)) '(= (u 1 t) 0) '(= (u x 0) x) '(x 0 1))))
    (assert-equal (pde-status r) 'unknown)
    (assert-true (string-contains? (pde-field r :comment) "Дюамеля")))
  (let ((r (spt-solve '(= u_t u_xx) '(= (u 0 t) x) '(= (u 1 t) 0) '(= (u x 0) x) '(x 0 1))))
    (assert-equal (pde-status r) 'unknown)
    (assert-true (string-contains? (pde-field r :comment) "зависят от x")))
  ; без :domain концы отрезка берутся из условий
  (let ((r (spt-solve '(= u_t u_xx) spt-d0 '(= (u 1 t) 0) '(= (u x 0) x))))
    (assert-equal (pde-status r) 'ok)))

(deftest "PDE.2: входной язык — pdsolve со стержнем и pde_check ряда"
  (let ((r (math-eval "pdsolve(u_t = a^2*u_xx, u(x,t), u(0,t) = 0, u(L,t) = 0, u(x,0) = x*(L-x), [x, 0, L], [t, 0, inf])")))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)))

(deftest "PDE.2: шаги pde-separate, pde-fourier-coeffs — ru и en"
  (let* ((th (lambda () (spt-solve spt-heat spt-d0 spt-dL spt-ic '(x 0 L) '(t 0 inf))))
         (cr (capture-step-log th 'brief 'ru))
         (ce (capture-step-log th 'brief 'en))
         (sr (steps-text (cadr cr) (caddr cr) 'ru))
         (se (steps-text (cadr ce) (caddr ce) 'en)))
    (assert-true (member? 'pde-separate (step-rules (cadr (capture-step-log th)))))
    (assert-true (member? 'pde-fourier-coeffs (step-rules (cadr (capture-step-log th)))))
    (assert-true (string-contains? sr "Разделение переменных"))
    (assert-true (string-contains? sr "Коэффициенты Фурье"))
    (assert-true (string-contains? se "Separation of variables"))
    (assert-true (string-contains? se "Fourier coefficients"))
    (assert-true (string-contains? se "boundary conditions"))))

; PDE.8: данные u и u_t с разными особыми n не сворачиваются в замкнутую форму (раньше терялась мода n = 3)
(deftest "PDE.8: волна u(x,0) = sin 3x, u_t(x,0) = sin x — обе моды в ответе (ряд с piecewise-коэффициентами), частичная сумма и проверка"
  (let* ((eq '(= u_tt (* 4 u_xx)))
         (args (list '(= (u 0 t) 0) '(= (u pi t) 0) '(= (u x 0) (sin (* 3 x))) '(= (u_t x 0) (sin x)) '(x 0 pi) '(t 0 inf)))
         (r (apply pdsolve (append (list eq spt-uv) args)))
         (r4 (apply pdsolve (append (list eq spt-uv) args (list :terms 4))))
         (good '(+ (* (cos (* 6 t)) (sin (* 3 x))) (* 1/2 (sin (* 2 t)) (sin x)))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (spt-has? (spt-rhs r) 'sum))
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (spt-close? (subst '((x 0.7) (t 0.4)) (spt-rhs r4)) (subst '((x 0.7) (t 0.4)) good)))
    ; потерянная мода n = 3 — прежний ответ — теперь отвергается
    (assert-equal (apply pdsolve-check (append (list eq (list '= spt-uv '(* 1/2 (sin (* 2 t)) (sin x))) spt-uv) args)) #f)))
