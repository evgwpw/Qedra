; pde-transform.lisp — преобразования Лапласа и Фурье для УрЧП на бесконечных областях (PDE.4).

(define ptr-uv '(u x t))
(define ptr-heat '(= u_t (* k u_xx)))
(define ptr-wave '(= u_tt (* (^ c 2) u_xx)))
(define ptr-lap '(= (+ u_xx u_yy) 0))
(define ptr-half '((x 0 inf) (t 0 inf)))
(define ptr-line '((x -inf inf) (t 0 inf)))
(define ptr-plane '((x -inf inf) (y 0 inf)))

(define (ptr-solve eq uv &rest args) (apply pdsolve (append (list eq uv) args)))
(define (ptr-ok? v) (member? v '(#t numeric partial)))
(define (ptr-rhs r) (caddr (car (pde-solutions r))))
(define (ptr-val e rules) (eval-num (subst rules e)))
(define (ptr-near? a b) (< (abs (- a b)) 1e-9))
(define ptr-pts '(((x 0.31) (t 0.7) (k 1.3) (U0 2.0) (u0 1.5) (q 0.8)) ((x 1.9) (t 0.2) (k 0.6) (U0 -1.0) (u0 0.4) (q 2.2))))
(define (ptr-same? e1 e2) (every? (lambda (p) (ptr-near? (ptr-val e1 p) (ptr-val e2 p))) ptr-pts))
(define (ptr-has? e s) (or (equal? e s) (and (pair? e) (any? (lambda (z) (ptr-has? z s)) e))))

; ---------- таблица Лапласа ----------

(deftest "PDE.4: таблица Лапласа — e^{−a√s}·s^p ↔ iⁿerfc, обратная и прямая, самопроверка"
  (let ((inv (lambda (p) (inverse-laplace (list '* '(exp (* -1 a (sqrt s))) (list '^ 's p)) 's 't)))
        (pt '((a 0.9) (t 0.6))))
    ; e^{−a√s}/s ↔ erfc(a/(2√t))
    (assert-true (ptr-near? (ptr-val (inv -1) pt) (ptr-val '(erfc (/ a (* 2 (sqrt t)))) pt)))
    ; e^{−a√s}/√s ↔ e^{−a²/4t}/√(πt)
    (assert-true (ptr-near? (ptr-val (inv -1/2) pt) (ptr-val '(/ (exp (* -1 (^ a 2) (^ (* 4 t) -1))) (sqrt (* pi t))) pt)))
    ; e^{−a√s} ↔ a e^{−a²/4t}/(2√π t^{3/2})
    (assert-true (ptr-near? (ptr-val (inv 0) pt) (ptr-val '(/ (* a (exp (* -1 (^ a 2) (^ (* 4 t) -1)))) (* 2 (sqrt pi) (^ t 3/2))) pt)))
    ; e^{−a√s}/s^{3/2} ↔ 2√(t/π) e^{−a²/4t} − a erfc(a/(2√t))
    (assert-true (ptr-near? (ptr-val (inv -3/2) pt)
                            (ptr-val '(- (* 2 (sqrt (/ t pi)) (exp (* -1 (^ a 2) (^ (* 4 t) -1)))) (* a (erfc (/ a (* 2 (sqrt t)))))) pt))))
  ; прямая: L[erfc(a/(2√t))] = e^{−a√s}/s; сертификат laplace-check
  (assert-equal (laplace '(erfc (/ a (* 2 (sqrt t)))) 't 's) '(* (^ s -1) (exp (* -1 a (sqrt s)))))
  (assert-equal (laplace-check '(erfc (/ a (* 2 (sqrt t)))) '(/ (exp (* -1 a (sqrt s))) s) 't 's) #t)
  ; вне таблицы — не выдумывается
  (assert-equal (inverse-laplace '(* (exp (* -1 a (sqrt s))) (^ s 7/2)) 's 't) '(inverse-laplace (* (exp (* -1 a (sqrt s))) (^ s 7/2)) s t)))

; ---------- тепло на полупрямой ----------

(deftest "PDE.4: тепло на полупрямой — u(0,t) = U0, u(x,0) = 0 → U0·erfc(x/(2√(kt))); совпадение с автомодельным видом"
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u 0 t) U0) '(= (u x 0) 0) :domain ptr-half))
        (self '(* U0 (erfc (/ x (* 2 (sqrt (* k t))))))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :method) 'transform)
    (assert-true (ptr-ok? (pde-field r :check)))
    (assert-true (ptr-has? (ptr-rhs r) 'erfc))
    (assert-true (ptr-same? (ptr-rhs r) self))
    ; автомодельный вид проверяется подстановкой независимо
    (assert-true (ptr-ok? (pdsolve-check ptr-heat self ptr-uv '(= (u 0 t) U0) '(= (u x 0) 0) :domain ptr-half)))
    ; условия ответа: положительность k и ограниченность записаны
    (assert-true (member? '(pde-positive k) (pde-field r :conditions)))
    (assert-true (member? '(pde-bounded (u x t)) (pde-field r :conditions)))))

(deftest "PDE.4: тепло на полупрямой — поток u_x(0,t) = −q → 2q√(kt/π)e^{−x²/4kt} − q·x·erfc(x/(2√(kt)))"
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u_x 0 t) (- q)) '(= (u x 0) 0) :domain ptr-half))
        (ref '(- (* 2 q (sqrt (/ (* k t) pi)) (exp (* -1 (/ (^ x 2) (* 4 k t))))) (* q x (erfc (/ x (* 2 (sqrt (* k t)))))))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-ok? (pde-field r :check)))
    (assert-true (ptr-same? (ptr-rhs r) ref))))

(deftest "PDE.4: тепло на полупрямой — u(0,t) = 0, u(x,0) = u0 → u0·erf(x/(2√(kt))); без области и с bounded"
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u 0 t) 0) '(= (u x 0) u0) :domain ptr-half))
        (self '(* u0 (erf (/ x (* 2 (sqrt (* k t))))))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-ok? (pde-field r :check)))
    (assert-true (ptr-has? (ptr-rhs r) 'erf))
    (assert-true (ptr-same? (ptr-rhs r) self)))
  ; область не задана: полупрямая определяется краевым условием; ограниченность дана явно
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u 0 t) 0) '(= (u x 0) u0) '(bounded (u x t) (= x inf)))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-ok? (pde-field r :check)))))

(deftest "PDE.4: тепло на полупрямой — непосильное честно отклоняется: поток h(t), ступенька в начальном, область — отрезок (g(t) и общее f — PDE.6b.2)"
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u_x 0 t) (sin t)) '(= (u x 0) 0) :domain ptr-half)))
    (assert-equal (pde-status r) 'unknown))
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u 0 t) 1) '(= (u x 0) (heaviside (+ x -1))) :domain ptr-half)))
    (assert-equal (pde-status r) 'unknown))
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u 0 t) 1) '(= (u x 0) 0) :domain '((x 0 1) (t 0 inf)))))
    (assert-true (not (equal? (pde-field r :method) 'transform)))))

; ---------- тепло на прямой ----------

(deftest "PDE.4: тепло на прямой — гауссово начало замкнуто: e^{−x²} → e^{−x²/(1+4kt)}/√(1+4kt)"
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u x 0) (exp (* -1 (^ x 2)))) :domain ptr-line))
        (ref '(/ (exp (/ (* -1 (^ x 2)) (+ 1 (* 4 k t)))) (sqrt (+ 1 (* 4 k t))))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'closed)
    (assert-true (ptr-ok? (pde-field r :check)))
    (assert-true (ptr-same? (ptr-rhs r) ref)))
  ; сдвиг и амплитуда
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u x 0) (* 3 (exp (* -2 (^ (- x 1) 2)))))))
        (ref '(/ (* 3 (exp (/ (* -2 (^ (- x 1) 2)) (+ 1 (* 8 k t))))) (sqrt (+ 1 (* 8 k t))))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-same? (ptr-rhs r) ref))))

(deftest "PDE.4: тепло на прямой — ступенька → ½(1 + erf(x/(2√(kt)))), прямоугольник, δ — фундаментальное решение"
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u x 0) (heaviside x)))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-ok? (pde-field r :check)))
    (assert-true (ptr-same? (ptr-rhs r) '(* 1/2 (+ 1 (erf (/ x (* 2 (sqrt (* k t))))))))))
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u x 0) (- (heaviside (+ x 1)) (heaviside (- x 1)))))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-ok? (pde-field r :check)))
    (assert-true (ptr-same? (ptr-rhs r) '(* 1/2 (- (erf (/ (+ x 1) (* 2 (sqrt (* k t))))) (erf (/ (- x 1) (* 2 (sqrt (* k t))))))))))
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u x 0) (dirac x)))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-ok? (pde-field r :check)))
    (assert-true (ptr-same? (ptr-rhs r) '(/ (exp (/ (* -1 (^ x 2)) (* 4 k t))) (sqrt (* 4 pi k t)))))))

(deftest "PDE.4: тепло на прямой — cos(3x) затухает как e^{−9kt}; общее начало — ответ-интеграл, сертификат partial"
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u x 0) (cos (* 3 x))))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-ok? (pde-field r :check)))
    (assert-true (ptr-same? (ptr-rhs r) '(* (cos (* 3 x)) (exp (* -9 k t))))))
  (let ((r (ptr-solve ptr-heat ptr-uv '(= (u x 0) (/ 1 (+ 1 (^ x 2)))))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'integral)
    (assert-equal (pde-field r :check) 'partial)
    (assert-equal (car (ptr-rhs r)) 'integrate)))

; ---------- волна и Пуассон ----------

(deftest "PDE.4: волна на полупрямой — u(0,t) = g(t), нулевые данные → g(t − x/c) при x < ct"
  (let ((r (ptr-solve ptr-wave ptr-uv '(= (u 0 t) (sin t)) '(= (u x 0) 0) '(= (u_t x 0) 0) :domain ptr-half)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :method) 'transform)
    (assert-equal (pde-field r :check) #t)
    (assert-equal (pde-solutions r)
                  '((= (u x t) (piecewise (((>= x (* c t)) 0) ((< x (* c t)) (sin (+ t (* -1 (^ c -1) x))))))))))
  (let ((r (ptr-solve ptr-wave ptr-uv '(= (u 0 t) (^ t 2)) '(= (u x 0) 0) '(= (u_t x 0) 0) :domain ptr-half)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t))
  ; согласование: g(0) ≠ 0 — не выдумываем разрывное решение
  (let ((r (ptr-solve ptr-wave ptr-uv '(= (u 0 t) (+ 1 t)) '(= (u x 0) 0) '(= (u_t x 0) 0) :domain ptr-half)))
    (assert-equal (pde-status r) 'unknown)))

(deftest "PDE.4: Пуассон в полуплоскости — θ(x) → 1/2 + atan(x/y)/π, 1/(1+x²) → (1+y)/(x²+(1+y)²)"
  (let ((r (ptr-solve ptr-lap '(u x y) '(= (u x 0) (heaviside x)) :domain ptr-plane)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :method) 'transform)
    (assert-true (ptr-ok? (pde-field r :check)))
    (assert-true (ptr-near? (ptr-val (ptr-rhs r) '((x 0.8) (y 0.5))) (ptr-val '(+ 1/2 (/ (atan (/ x y)) pi)) '((x 0.8) (y 0.5))))))
  (let ((r (ptr-solve ptr-lap '(u x y) '(= (u x 0) (/ 1 (+ 1 (^ x 2)))) :domain ptr-plane)))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-ok? (pde-field r :check)))
    (assert-true (ptr-near? (ptr-val (ptr-rhs r) '((x 0.8) (y 0.5))) (ptr-val '(/ (+ 1 y) (+ (^ x 2) (^ (+ 1 y) 2))) '((x 0.8) (y 0.5)))))))

(deftest "PDE.4: Пуассон — cos(2x) → cos(2x)e^{−2y}, δ — ядро Пуассона, гауссово данное — ответ-интеграл partial"
  (let ((r (ptr-solve ptr-lap '(u x y) '(= (u x 0) (cos (* 2 x))))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-ok? (pde-field r :check)))
    (assert-equal (ptr-rhs r) '(* (cos (* 2 x)) (exp (* -2 y)))))
  (let ((r (ptr-solve ptr-lap '(u x y) '(= (u x 0) (dirac x)))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-ok? (pde-field r :check))))
  (let ((r (ptr-solve ptr-lap '(u x y) '(= (u x 0) (exp (* -1 (^ x 2)))))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :type) 'integral)
    (assert-equal (pde-field r :check) 'partial)))

; ---------- подделки ----------

(deftest "PDE.4: подделки → #f (нет множителя 2 в erfc, чужой знак, сдвиг волны, чужая ступенька, чужое ядро интеграла)"
  ; 1) erfc(x/√(kt)) вместо erfc(x/(2√(kt))) — не решение уравнения
  (assert-equal (pdsolve-check ptr-heat '(* U0 (erfc (/ x (sqrt (* k t))))) ptr-uv '(= (u 0 t) U0) '(= (u x 0) 0) :domain ptr-half) #f)
  ; 2) верное уравнению, но другое краевое: U0·erf(…) при u(0,t) = U0
  (assert-equal (pdsolve-check ptr-heat '(* U0 (erf (/ x (* 2 (sqrt (* k t)))))) ptr-uv '(= (u 0 t) U0) '(= (u x 0) 0) :domain ptr-half) #f)
  ; 3) гауссиан без деления на √(1+4kt): уравнение нарушено
  (assert-equal (pdsolve-check ptr-heat '(exp (/ (* -1 (^ x 2)) (+ 1 (* 4 k t)))) ptr-uv '(= (u x 0) (exp (* -1 (^ x 2)))) :domain ptr-line) #f)
  ; 4) волна влево: g(t + x/c)
  (assert-equal (pdsolve-check ptr-wave '(piecewise (((>= x (* c t)) 0) ((< x (* c t)) (sin (+ t (^ c -1) x))))) ptr-uv
                               '(= (u 0 t) (sin t)) '(= (u x 0) 0) '(= (u_t x 0) 0) :domain ptr-half) #f)
  ; 5) Пуассон: ступенька с обратным знаком — краевое условие нарушено
  (assert-equal (pdsolve-check ptr-lap '(- 1/2 (/ (atan (/ x y)) pi)) '(u x y) '(= (u x 0) (heaviside x)) :domain ptr-plane) #f)
  ; 6) ответ-интеграл с чужим ядром (экспонента без множителя 4): уравнение нарушено
  (assert-equal (pdsolve-check ptr-heat
                               '(integrate (* (/ 1 (+ 1 (^ s 2))) (/ (exp (* -1 (/ (^ (- x s) 2) (* 2 k t)))) (sqrt (* 2 pi k t)))) s -inf inf)
                               ptr-uv '(= (u x 0) (/ 1 (+ 1 (^ x 2)))) :domain ptr-line) #f)
  ; верный интеграл тем же путём — partial
  (assert-equal (pdsolve-check ptr-heat
                               '(integrate (* (/ 1 (+ 1 (^ s 2))) (/ (exp (* -1 (/ (^ (- x s) 2) (* 4 k t)))) (sqrt (* 4 pi k t)))) s -inf inf)
                               ptr-uv '(= (u x 0) (/ 1 (+ 1 (^ x 2)))) :domain ptr-line) 'partial))

; ---------- шаги, входной язык, MCP-сертификат ----------

(deftest "PDE.4: шаги pde-transform — ru и en"
  (let* ((th (lambda () (ptr-solve ptr-heat ptr-uv '(= (u 0 t) U0) '(= (u x 0) 0) :domain ptr-half)))
         (cr (capture-step-log th 'brief 'ru))
         (ce (capture-step-log th 'brief 'en))
         (sr (steps-text (cadr cr) (caddr cr) 'ru))
         (se (steps-text (cadr ce) (caddr ce) 'en)))
    (assert-true (member? 'pde-transform (step-rules (cadr (capture-step-log th)))))
    (assert-true (string-contains? sr "Интегральное преобразование"))
    (assert-true (string-contains? se "Integral transform"))
    (assert-true (string-contains? se "Laplace in t"))))

(deftest "PDE.4: входной язык — pdsolve на полупрямой и pde_check ответа"
  (let ((r (math-eval "pdsolve(u_t = k*u_xx, u(x,t), u(0,t) = U0, u(x,0) = 0, [x, 0, inf], [t, 0, inf])")))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :method) 'transform)
    (assert-true (ptr-ok? (pde-field r :check))))
  (let ((r (math-eval "pdsolve(u_xx + u_yy = 0, u(x,y), u(x,0) = heaviside(x), [x, -inf, inf], [y, 0, inf])")))
    (assert-equal (pde-status r) 'ok)
    (assert-true (ptr-ok? (pde-field r :check))))
  (assert-true (ptr-ok? (math-eval "pde_check(u_t = k*u_xx, U0*erfc(x/(2*sqrt(k*t))), u(x,t), u(0,t) = U0, u(x,0) = 0, [x, 0, inf], [t, 0, inf])"))))
