; pde-char.lisp — характеристики (1-й порядок, Бюргерс), канонический вид 2-го порядка, Даламбер (PDE.3).

(define pct-uv '(u x t))
(define pct-uy '(u x y))
(define pct-wave '(= u_tt (* (^ c 2) u_xx)))
(define pct-burgers '(= (+ u_t (* u u_x)) 0))
(define pct-transport '(= (+ u_t (* c u_x)) 0))
(define pct-homog '(= (+ (* x u_x) (* y u_y)) u))
(define pct-line '((x -inf inf) (t 0 inf)))
(define pct-half '((x 0 inf) (t 0 inf)))
(define pct-ic '(= (u x 0) (phi x)))
(define pct-iv '(= (u_t x 0) (psi x)))

(define (pct-check eq rhs uv &rest args)
  (apply pdsolve-check (append (list eq (list '= uv rhs) uv) args)))
(define (pct-solve eq uv &rest args) (apply pdsolve (append (list eq uv) args)))
(define (pct-has? e s) (or (equal? e s) (and (pair? e) (any? (lambda (z) (pct-has? z s)) e))))
(define (pct-has-cond? r head)
  (any? (lambda (c) (and (pair? c) (equal? (car c) head))) (pde-field r :conditions)))

; ---------- 1-й порядок ----------

(deftest "PDE.3: перенос u_t + c u_x = 0, u(x,0) = f(x) → f(x − ct), сертификат"
  (let ((r (pct-solve pct-transport pct-uv '(= (u x 0) (f x)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :method) 'characteristics)
    (assert-equal (pde-solutions r) '((= (u x t) (f (+ x (* -1 c t))))))
    (assert-equal (pde-field r :check) #t))
  (assert-equal (pct-check pct-transport '(f (- x (* c t))) pct-uv '(= (u x 0) (f x))) #t)
  ; общее решение без данных — произвольная функция
  (let ((r (pct-solve pct-transport pct-uv)))
    (assert-equal (pde-field r :arbitrary-functions) '(F))
    (assert-equal (pde-field r :type) 'characteristic)
    (assert-equal (pde-field r :check) #t)))

(deftest "PDE.3: подделки переноса — знак c, чужое условие"
  (assert-equal (pct-check pct-transport '(f (+ x (* c t))) pct-uv '(= (u x 0) (f x))) #f)
  (assert-equal (pct-check pct-transport '(f (+ x (* c t))) pct-uv) #f)
  (assert-equal (pct-check pct-transport (quote (* 3 (- x (* c t)))) pct-uv (quote (= (u x 0) (* 2 x)))) #f)
  (assert-equal (pct-check pct-transport '(f (- x (* 2 c t))) pct-uv) #f))

(deftest "PDE.3: x u_x + y u_y = u → u = x F(y/x)"
  (let ((r (pct-solve pct-homog pct-uy)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-solutions r) '((= (u x y) (* x (F (* (^ x -1) y))))))
    (assert-equal (pde-field r :arbitrary-functions) '(F))
    (assert-equal (pde-field r :check) #t))
  ; y G(x/y) — то же семейство (однородные степени 1): верно
  (assert-equal (pct-check pct-homog '(* y (G (/ x y))) pct-uy) #t))

(deftest "PDE.3: подделки x u_x + y u_y = u"
  (assert-equal (pct-check pct-homog '(* x (F (* x y))) pct-uy) #f)
  (assert-equal (pct-check pct-homog '(* (^ x 2) (F (/ y x))) pct-uy) #f)
  (assert-equal (pct-check pct-homog '(+ x (F (/ y x))) pct-uy) #f))

(deftest "PDE.3: данные Коши на прямой y = 1 для x u_x + y u_y = u → y f(x/y)"
  (let ((r (pct-solve pct-homog pct-uy '(= (u x 1) (f x)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-solutions r) '((= (u x y) (* y (f (* x (^ y -1)))))))
    (assert-equal (pde-field r :check) #t))
  (assert-equal (pct-check pct-homog (quote (* y (^ (/ y x) 2))) pct-uy (quote (= (u x 1) (^ x 2)))) #f)
  (let ((r (pct-solve pct-homog pct-uy (quote (= (u x 1) (^ x 2))))))
    (assert-equal (pde-status r) (quote ok))
    (assert-equal (pde-field r :check) #t)))

(deftest "PDE.3: линейное с коэффициентом: u_x + 2 u_y = u, u(0,y) = g(y)"
  (let ((r (pct-solve '(= (+ u_x (* 2 u_y)) u) pct-uy '(= (u 0 y) (g y)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-equal (pct-check '(= (+ u_x (* 2 u_y)) u) '(* (exp x) (g (- y (* 2 x)))) pct-uy '(= (u 0 y) (g y))) #t)
    (assert-equal (pct-check '(= (+ u_x (* 2 u_y)) u) '(* (exp x) (g (+ y (* 2 x)))) pct-uy '(= (u 0 y) (g y))) #f)))

; ---------- Бюргерс ----------

(deftest "PDE.3: Бюргерс u(x,0) = −x → u = x/(t − 1), условие t < 1 записано"
  (let ((r (pct-solve pct-burgers pct-uv '(= (u x 0) (* -1 x)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-true (member? '(< t 1) (pde-field r :conditions)))
    (assert-true (member? '(< t 1) (map car (conditions))))
    (assert-equal (pct-check pct-burgers '(/ x (- t 1)) pct-uv '(= (u x 0) (* -1 x))) #t))
  ; подделки: знак при t, множитель
  (assert-equal (pct-check pct-burgers '(/ x (+ t 1)) pct-uv '(= (u x 0) (* -1 x))) #f)
  (assert-equal (pct-check pct-burgers '(/ (* -1 x) (+ t 1)) pct-uv '(= (u x 0) (* -1 x))) #f)
  (assert-equal (pct-check pct-burgers '(/ (* 2 x) (- t 1)) pct-uv '(= (u x 0) (* -1 x))) #f))

(deftest "PDE.3: Бюргерс с произвольной f — неявное u = f(x − u t), условие t < t*"
  (let ((r (pct-solve pct-burgers pct-uv '(= (u x 0) (f x)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'implicit)
    (assert-equal (pde-solutions r) '((= (u x t) (f (+ x (* -1 (u x t) t))))))
    (assert-equal (pde-field r :check) #t)
    ; t* = −1/min f′ записано условием «t < …» (min f′ для произвольной f не вычисляется)
    (assert-true (pct-has-cond? r '<)))
  ; подделки: u = f(x + u t) — характеристики идут в другую сторону
  (assert-equal (pct-check pct-burgers '(f (+ x (* (u x t) t))) pct-uv '(= (u x 0) (f x))) #f)
  (assert-equal (pct-check pct-burgers '(f (- x (* (u x t) t))) pct-uv '(= (u x 0) (f x))) #t)
  (assert-equal (pct-check pct-burgers '(f (- x (* 2 (u x t) t))) pct-uv '(= (u x 0) (f x))) #f)
  (assert-equal (pct-check pct-burgers (quote (f (- x (* (u x t) t)))) pct-uv (quote (= (u x 0) (* 2 x)))) #f))

(deftest "PDE.3: Бюргерс — гладко при всех t ≥ 0 для возрастающих данных; сразу опрокидывание для −x²"
  (let ((r (pct-solve pct-burgers pct-uv '(= (u x 0) x))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-true (not (pct-has-cond? r '<)))
    (assert-equal (pct-check pct-burgers '(/ x (+ 1 t)) pct-uv '(= (u x 0) x)) #t))
  (let ((r (pct-solve pct-burgers pct-uv '(= (u x 0) (* -1 (^ x 2))))))
    (assert-equal (pde-status r) 'unknown)
    (assert-true (string-contains? (pde-field r :comment) "опрокидывание")))
  ; sin x: неявное решение с условием
  (let ((r (pct-solve pct-burgers pct-uv '(= (u x 0) (sin x)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'implicit)
    (assert-true (pct-has-cond? r '<))
    (assert-equal (pct-check pct-burgers '(sin (+ x (* (u x t) t))) pct-uv '(= (u x 0) (sin x))) #f)))

; ---------- канонический вид ----------

(deftest "PDE.3: канонический вид — гиперболический u_xx − u_yy → ξ = x + y, η = x − y, u_ξη = 0"
  (let ((r (pde-canonical '(= u_xx u_yy) pct-uy)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'hyperbolic)
    (assert-equal (pde-field r :xi) '(+ x y))
    (assert-equal (pde-field r :eta) '(+ x (* -1 y)))
    (assert-equal (pde-field r :equation) '(= (diff (diff (w xi eta) xi) eta) 0))
    (assert-equal (pde-field r :check) #t))
  ; волновое с параметром: ξ = x − ct, η = x + ct (условие c > 0)
  (let ((r (pde-canonical pct-wave pct-uv)))
    (assert-equal (pde-field r :xi) '(+ x (* -1 c t)))
    (assert-equal (pde-field r :eta) '(+ x (* c t)))
    (assert-equal (pde-field r :equation) '(= (diff (diff (w xi eta) xi) eta) 0))
    (assert-true (pct-has-cond? r 'pde-positive)))
  ; общий вид: смешанная производная, младшие члены, правая часть
  (let ((r (pde-canonical '(= (+ u_xx (* 4 u_xy) (* 3 u_yy) (* 2 u_x) u) (* x y)) pct-uy)))
    (assert-equal (pde-field r :type) 'hyperbolic)
    (assert-equal (pde-field r :check) #t))
  ; u_xy = 0 уже канонично
  (let ((r (pde-canonical '(= u_xy 0) pct-uy)))
    (assert-equal (list (pde-field r :xi) (pde-field r :eta)) '(x y))))

(deftest "PDE.3: канонический вид — параболический и эллиптический"
  (let ((r (pde-canonical '(= u_t u_xx) pct-uv)))
    (assert-equal (pde-field r :type) 'parabolic)
    (assert-equal (pde-field r :equation) '(= (+ (diff (diff (w xi eta) eta) eta) (* -1 (diff (w xi eta) xi))) 0))
    (assert-equal (pde-field r :check) #t))
  (let ((r (pde-canonical '(= (+ u_xx (* 2 u_xy) u_yy) 0) pct-uy)))
    (assert-equal (pde-field r :type) 'parabolic)
    (assert-equal (pde-field r :equation) '(= (diff (diff (w xi eta) eta) eta) 0)))
  (let ((r (pde-canonical '(= (+ u_xx u_yy) 0) pct-uy)))
    (assert-equal (pde-field r :type) 'elliptic)
    (assert-equal (pde-field r :equation) '(= (+ (diff (diff (w xi eta) eta) eta) (diff (diff (w xi eta) xi) xi)) 0))
    (assert-equal (pde-field r :check) #t))
  (let ((r (pde-canonical '(= (+ u_xx (* 2 u_xy) (* 5 u_yy)) 0) pct-uy)))
    (assert-equal (pde-field r :type) 'elliptic)
    (assert-equal (pde-field r :check) #t)))

(deftest "PDE.3: канонический вид — отказы честные: переменные коэффициенты, нелинейное, тип по параметру"
  (let ((r (pde-canonical '(= (+ (* x u_xx) u_yy) 0) pct-uy)))
    (assert-equal (pde-status r) 'unknown)
    (assert-equal (pde-field r :equation) #f))
  (assert-equal (pde-status (pde-canonical '(= (* u_xx u_yy) 1) pct-uy)) 'unknown)
  (assert-equal (pde-status (pde-canonical '(= (+ (* a u_xx) u_yy) 0) pct-uy)) 'unknown)
  ; тип определён знаком по смыслу: x² u_xx − u_yy — гиперболическое при x ≠ 0, замена не строится
  (let ((r (pde-canonical '(= (- (* (^ x 2) u_xx) u_yy) 0) pct-uy)))
    (assert-equal (pde-status r) 'unknown)))

; ---------- Даламбер ----------

(deftest "PDE.3: Даламбер на прямой с символьными φ, ψ — (φ(x−ct)+φ(x+ct))/2 + (1/2c)∫ψ"
  (let ((r (pct-solve pct-wave pct-uv pct-ic pct-iv '(x -inf inf) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :method) 'dalembert)
    (assert-equal (pde-field r :check) #t)
    (assert-equal (pde-solutions r)
                  '((= (u x t) (+ (* 1/2 (^ c -1) (integrate (psi s) s (+ x (* -1 c t)) (+ x (* c t))))
                                  (* 1/2 (phi (+ x (* -1 c t)))) (* 1/2 (phi (+ x (* c t))))))))
    (assert-true (pct-has-cond? r 'pde-positive))))

(deftest "PDE.3: Даламбер — конкретные φ, ψ: интеграл вычислен; без домена тоже"
  (let ((r (pct-solve pct-wave pct-uv '(= (u x 0) (exp (* -1 (^ x 2)))) '(= (u_t x 0) (* 2 x)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-true (not (pct-has? (pde-solutions r) 'integrate))))
  (let ((r (pct-solve '(= u_tt (* 4 u_xx)) pct-uv '(= (u x 0) (sin x)) '(= (u_t x 0) 0))))
    (assert-equal (pde-field r :check) #t)
    (assert-equal (pct-check '(= u_tt (* 4 u_xx)) '(* (sin x) (cos (* 2 t))) pct-uv '(= (u x 0) (sin x)) '(= (u_t x 0) 0)) #t)))

(deftest "PDE.3: подделки Даламбера — нет 1/(2c), знак в аргументе, чужое начальное условие"
  (let ((ok '(+ (* 1/2 (+ (phi (- x (* c t))) (phi (+ x (* c t)))))
                (* (/ 1 (* 2 c)) (integrate (psi s) s (- x (* c t)) (+ x (* c t)))))))
    (assert-equal (pct-check pct-wave ok pct-uv pct-ic pct-iv) #t)
    ; без 1/(2c)
    (assert-equal (pct-check pct-wave '(+ (* 1/2 (+ (phi (- x (* c t))) (phi (+ x (* c t)))))
                                          (integrate (psi s) s (- x (* c t)) (+ x (* c t))))
                             pct-uv pct-ic pct-iv) #f)
    ; не тот знак: φ(x − ct) дважды
    (assert-equal (pct-check pct-wave '(+ (phi (- x (* c t)))
                                          (* (/ 1 (* 2 c)) (integrate (psi s) s (- x (* c t)) (+ x (* c t)))))
                             pct-uv pct-ic pct-iv) #f)
    ; пределы интеграла в обратном порядке
    (assert-equal (pct-check pct-wave '(+ (* 1/2 (+ (phi (- x (* c t))) (phi (+ x (* c t)))))
                                          (* (/ 1 (* 2 c)) (integrate (psi s) s (+ x (* c t)) (- x (* c t)))))
                             pct-uv pct-ic pct-iv) #f)
    ; ψ не из условия
    (assert-true (not (equal? (pct-check pct-wave ok pct-uv pct-ic (quote (= (u_t x 0) 1))) #t)))))

(deftest "PDE.3: Даламбер на полупрямой — Дирихле u(0,t) = 0 (нечётное продолжение), piecewise по x − ct"
  (let ((r (pct-solve pct-wave pct-uv pct-ic pct-iv '(= (u 0 t) 0) '(x 0 inf) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'piecewise)
    (assert-equal (pde-field r :check) #t)
    (assert-true (member? '(= (phi 0) 0) (pde-field r :conditions)))
    (assert-equal (car (caddr (car (pde-solutions r)))) 'piecewise))
  ; конкретно: φ = x e^{−x}, ψ = 0
  (let ((r (pct-solve pct-wave pct-uv '(= (u x 0) (* x (exp (* -1 x)))) '(= (u_t x 0) 0) '(= (u 0 t) 0) '(x 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)))

(deftest "PDE.3: Даламбер на полупрямой — Нейман u_x(0,t) = 0 (чётное продолжение)"
  (let ((r (pct-solve pct-wave pct-uv pct-ic pct-iv '(= (u_x 0 t) 0) '(x 0 inf) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'piecewise)
    (assert-true (any? (lambda (c) (and (pair? c) (equal? (car c) '=) (pct-has? c 'diff))) (pde-field r :conditions))))
  (let ((r (pct-solve pct-wave pct-uv '(= (u x 0) (* (^ x 2) (exp (* -1 x)))) '(= (u_t x 0) 0) '(= (u_x 0 t) 0) '(x 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t))
  ; данные несогласованны с условием Неймана (φ′(0) ≠ 0) — не выдаём ответ
  (assert-equal (pde-status (pct-solve pct-wave pct-uv '(= (u x 0) x) '(= (u_t x 0) 0) '(= (u_x 0 t) 0) '(x 0 inf))) 'unknown))

(deftest "PDE.3: подделки полупрямой — чётное продолжение при условии Дирихле и наоборот"
  (let* ((main '(+ (* 1/2 (phi (+ x (* c t)))) (* 1/2 (phi (- x (* c t))))))
         (odd '(- (* 1/2 (phi (+ x (* c t)))) (* 1/2 (phi (- (* c t) x)))))
         (even '(+ (* 1/2 (phi (+ x (* c t)))) (* 1/2 (phi (- (* c t) x)))))
         (mk (lambda (br2) (list 'piecewise (list (list '(>= x (* c t)) main) (list '(< x (* c t)) br2))))))
    (assert-equal (pct-check pct-wave (mk odd) pct-uv pct-ic '(= (u_t x 0) 0) '(= (u 0 t) 0)) #t)
    (assert-equal (pct-check pct-wave (mk even) pct-uv pct-ic '(= (u_t x 0) 0) '(= (u 0 t) 0)) #f)
    (assert-equal (pct-check pct-wave (mk even) pct-uv pct-ic '(= (u_t x 0) 0) '(= (u_x 0 t) 0)) #t)
    (assert-equal (pct-check pct-wave (mk odd) pct-uv pct-ic '(= (u_t x 0) 0) '(= (u_x 0 t) 0)) #f)))

(deftest "PDE.3: неоднородная волна u_tt = c² u_xx + f — Дюамель (f = 1, f = sin x)"
  (let ((r (pct-solve '(= u_tt (+ (* (^ c 2) u_xx) 1)) pct-uv '(= (u x 0) 0) '(= (u_t x 0) 0) '(x -inf inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-solutions r) '((= (u x t) (* 1/2 (^ t 2)))))
    (assert-equal (pde-field r :check) #t))
  (let ((r (pct-solve '(= u_tt (+ (* (^ c 2) u_xx) (sin x))) pct-uv '(= (u x 0) 0) '(= (u_t x 0) 0))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (let ((eq '(= u_tt (+ (* (^ c 2) u_xx) (sin x)))) (ics (list '(= (u x 0) 0) '(= (u_t x 0) 0))))
      (assert-equal (apply pdsolve-check (append (list eq '(= (u x t) (/ (* (sin x) (- 1 (cos (* c t)))) (^ c 2))) pct-uv) ics)) #t)
      ; подделки: знак, потерян 1/c²
      (assert-equal (apply pdsolve-check (append (list eq '(= (u x t) (/ (* (sin x) (+ 1 (cos (* c t)))) (^ c 2))) pct-uv) ics)) #f)
      (assert-equal (apply pdsolve-check (append (list eq '(= (u x t) (* (sin x) (- 1 (cos (* c t))))) pct-uv) ics)) #f))))

; ---------- отказы ----------

(deftest "PDE.3: отказы — нелинейное 2-го порядка, не квазилинейное 1-го, данные Коши не полны"
  (let ((r (pct-solve '(= (* u_xx u_yy) 1) pct-uy)))
    (assert-equal (pde-status r) 'unknown)
    ; PDE.7: нелинейное порядка ≥ 2 идёт в автомодельный метод; без данных группа не определена (семейство) — unknown
    (assert-equal (pde-field r :hint) '(similarity)))
  (let ((r (pct-solve '(= (+ (^ u_x 2) u_t) 0) pct-uv)))
    (assert-equal (pde-status r) 'unknown)
    (assert-equal (pde-field r :hint) '(characteristics))
    (assert-true (string-contains? (pde-field r :comment) "квазилинейн")))
  ; волна на прямой без ψ — не берёмся угадывать
  (let ((r (pct-solve pct-wave pct-uv pct-ic '(x -inf inf))))
    (assert-equal (pde-status r) 'unknown))
  ; неоднородное условие на границе полупрямой — преобразования (PDE.4)
  (let ((r (pct-solve pct-wave pct-uv pct-ic pct-iv '(= (u 0 t) (g t)) '(x 0 inf))))
    (assert-equal (pde-status r) 'unknown)))

; ---------- входной язык, шаги ----------

(deftest "PDE.3: входной язык — pdsolve для переноса и pde_canonical"
  (let ((r (math-eval "pdsolve(u_t + c*u_x = 0, u(x,t), u(x,0) = f(x))")))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t))
  (let ((r (math-eval "pde_canonical(u_xx - u_yy, u(x,y))")))
    (assert-equal (pde-field r :type) 'hyperbolic)
    (assert-equal (pde-field r :equation) '(= (diff (diff (w xi eta) xi) eta) 0))))

(deftest "PDE.3: шаги pde-characteristics, pde-canonical, pde-dalembert — ru и en"
  (let* ((t1 (lambda () (pct-solve pct-transport pct-uv '(= (u x 0) (f x)))))
         (t2 (lambda () (pde-canonical '(= u_xx u_yy) pct-uy)))
         (t3 (lambda () (pct-solve pct-wave pct-uv pct-ic pct-iv '(= (u 0 t) 0) '(x 0 inf))))
         (txt (lambda (th lang)
                (let ((c (capture-step-log th 'brief lang))) (steps-text (cadr c) (caddr c) lang)))))
    (assert-true (member? 'pde-characteristics (step-rules (cadr (capture-step-log t1)))))
    (assert-true (member? 'pde-canonical (step-rules (cadr (capture-step-log t2)))))
    (assert-true (member? 'pde-dalembert (step-rules (cadr (capture-step-log t3)))))
    (assert-true (string-contains? (txt t1 'ru) "Метод характеристик"))
    (assert-true (string-contains? (txt t1 'en) "Method of characteristics"))
    (assert-true (string-contains? (txt t1 'en) "first integrals"))
    (assert-true (string-contains? (txt t2 'en) "Canonical form"))
    (assert-true (string-contains? (txt t3 'ru) "Формула Даламбера"))
    (assert-true (string-contains? (txt t3 'en) "odd extension"))))
