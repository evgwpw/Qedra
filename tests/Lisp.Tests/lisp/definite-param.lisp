; DEF.PARAM: дифференцирование по параметру под знаком интеграла (lib/definite-param.lisp).
; Вход — как у стенда: (math-eval "integrate(…, x, a, b)"). Эталон — независимая формула из учебника,
; сравнение численно при нескольких значениях параметров; ответ не должен содержать integrate.

(define (dpt-run s) (conditions-clear) (math-eval s))
(define (dpt-num e env) (eval-num (subst env e)))
; r совпадает с эталоном ref при наборах значений envs (относительно 1e-10)
(define (dpt-same? r ref envs)
  (and (not (contains-sym? r 'integrate))
       (every? (lambda (env)
                 (let ((u (dpt-num r env)) (v (dpt-num ref env)))
                   (and (number? u) (number? v) (<= (abs (- u v)) (* 1e-10 (max 1.0 (abs v)))))))
               envs)))
(define dpt-envs-a '(((a 1/2)) ((a 1)) ((a 3))))
(define dpt-envs-ab '(((a 1/2) (b 2)) ((a 1) (b 1/3)) ((a 3) (b 5/2))))
(define dpt-envs-none '(()))
(define (dpt-cond? name) (any? (lambda (c) (and (pair? (car c)) (equal? (car (car c)) name))) (conditions)))
; прямой вызов ступени: значение или #f; значение обязано совпасть с эталоном
(define (dpt-stage s) (let ((e (math-read s))) (definite-param (simplify (cadr e)) 'x (nth e 3) (nth e 4))))

; ---------- шесть входов задания ----------
(deftest "DEF.PARAM: ∫₀^∞ sin x/x = π/2 (прежний путь, ступень не нужна)"
  (assert-true (dpt-same? (dpt-run "integrate(sin(x)/x, x, 0, inf)") '(* 1/2 pi) dpt-envs-none)))

(deftest "DEF.PARAM: ∫₀¹ (x^a − 1)/ln x = ln(a+1): J = ∫ x^a = 1/(a+1), a = 0 → f ≡ 0; условия"
  (let ((r (dpt-run "integrate((x^a - 1)/log(x), x, 0, 1)")))
    (assert-true (dpt-same? r '(log (+ a 1)) dpt-envs-a))
    (assert-true (dpt-cond? 'differentiation-under-integral))
    (assert-true (any? (lambda (c) (equal? (car c) '(> a 0))) (conditions)))))

(deftest "DEF.PARAM: ∫₀¹ (x² − 1)/ln x = ln 3 — параметр вставлен в показатель"
  (let ((r (dpt-run "integrate((x^2 - 1)/log(x), x, 0, 1)")))
    (assert-true (dpt-same? r '(log 3) dpt-envs-none))
    (assert-true (dpt-cond? 'differentiation-under-integral))))

(deftest "DEF.PARAM: ∫₀^∞ e^{−x²} cos bx = (√π/2) e^{−b²/4} — телескопирование: I′ = −(b/2) I"
  (let ((r (dpt-run "integrate(exp(-x^2)*cos(b*x), x, 0, inf)")))
    (assert-true (dpt-same? r '(* 1/2 (^ pi 1/2) (exp (* -1/4 (^ b 2)))) '(((b 1/2)) ((b 1)) ((b 3)))))
    (assert-true (any? (lambda (e) (and (pair? e) (equal? (car e) 'ok) (equal? (caddr e) 'telescoping)))
                       (definite-param-info)))))

(deftest "DEF.PARAM: ∫₀^∞ e^{−x²} cos 3x = (√π/2) e^{−9/4} — коэффициент 3 → параметр"
  (assert-true (dpt-same? (dpt-run "integrate(exp(-x^2)*cos(3*x), x, 0, inf)")
                          '(* 1/2 (^ pi 1/2) (exp -9/4)) dpt-envs-none)))

(deftest "DEF.PARAM: ∫₀^∞ e^{−ax} sin x/x = π/2 − arctg a (постоянная из a = 0: Дирихле)"
  (assert-true (dpt-same? (dpt-run "integrate(exp(-a*x)*sin(x)/x, x, 0, inf)")
                          '(+ (* 1/2 pi) (* -1 (atan a))) dpt-envs-a)))

; ---------- классические примеры ----------
(deftest "DEF.PARAM: ∫₀^∞ e^{−ax} sin bx/x = arctg(b/a)"
  (assert-true (dpt-same? (dpt-run "integrate(exp(-a*x)*sin(b*x)/x, x, 0, inf)")
                          '(atan (/ b a)) dpt-envs-ab)))

(deftest "DEF.PARAM: Фруллани ∫₀^∞ (e^{−ax} − e^{−bx})/x = ln(b/a) (постоянная из a = b)"
  (assert-true (dpt-same? (dpt-run "integrate((exp(-a*x)-exp(-b*x))/x, x, 0, inf)")
                          '(log (/ b a)) dpt-envs-ab)))

(deftest "DEF.PARAM: Фруллани числовой ∫₀^∞ (e^{−x} − e^{−2x})/x = ln 2"
  (assert-true (dpt-same? (dpt-run "integrate((exp(-x)-exp(-2*x))/x, x, 0, inf)") '(log 2) dpt-envs-none)))

(deftest "DEF.PARAM: ∫₀¹ x^a ln x = −1/(a+1)²"
  (assert-true (dpt-same? (dpt-run "integrate(x^a*log(x), x, 0, 1)")
                          '(* -1 (^ (+ a 1) -2)) dpt-envs-a)))

(deftest "DEF.PARAM: ∫₀¹ (x^b − x^a)/ln x = ln((b+1)/(a+1))"
  (assert-true (dpt-same? (dpt-run "integrate((x^b - x^a)/log(x), x, 0, 1)")
                          '(log (/ (+ b 1) (+ a 1))) dpt-envs-ab)))

(deftest "DEF.PARAM: ∫₀¹ (x³ − 1)/ln x = ln 4"
  (assert-true (dpt-same? (dpt-run "integrate((x^3-1)/log(x), x, 0, 1)") '(log 4) dpt-envs-none)))

(deftest "DEF.PARAM: ∫₀^∞ arctg(ax)/(x(1+x²)) = (π/2) ln(1+a)"
  (assert-true (dpt-same? (dpt-run "integrate(atan(a*x)/(x*(1+x^2)), x, 0, inf)")
                          '(* 1/2 pi (log (+ 1 a))) dpt-envs-a)))

(deftest "DEF.PARAM: ∫₀^∞ ln(1+a²x²)/(1+x²) = π ln(1+a)"
  (assert-true (dpt-same? (dpt-run "integrate(log(1+a^2*x^2)/(1+x^2), x, 0, inf)")
                          '(* pi (log (+ 1 a))) dpt-envs-a)))

(deftest "DEF.PARAM: ∫₀^∞ (1 − e^{−ax}) e^{−x}/x = ln(1+a)"
  (assert-true (dpt-same? (dpt-run "integrate((1-exp(-a*x))*exp(-x)/x, x, 0, inf)")
                          '(log (+ 1 a)) dpt-envs-a)))

(deftest "DEF.PARAM: ∫_{−∞}^{∞} e^{−ax²} cos bx = √(π/a) e^{−b²/(4a)}"
  (assert-true (dpt-same? (dpt-run "integrate(exp(-a*x^2)*cos(b*x), x, -inf, inf)")
                          '(* (^ (/ pi a) 1/2) (exp (/ (* -1 (^ b 2)) (* 4 a)))) dpt-envs-ab)))

(deftest "DEF.PARAM: ∫_{−∞}^{∞} e^{−x²} cos 2x = √π/e"
  (assert-true (dpt-same? (dpt-run "integrate(exp(-x^2)*cos(2*x), x, -inf, inf)")
                          '(* (^ pi 1/2) (exp -1)) dpt-envs-none)))

(deftest "DEF.PARAM: ∫₀^∞ (1 − cos ax)/x² = πa/2 (проверка — колебательный хвост, Ричардсон)"
  (assert-true (dpt-same? (dpt-run "integrate((1-cos(a*x))/x^2, x, 0, inf)")
                          '(* 1/2 pi a) dpt-envs-a)))

(deftest "DEF.PARAM: ∫₀^∞ e^{−ax}(1 − cos x)/x = ½ ln(1 + 1/a²) (постоянная из a → ∞)"
  (assert-true (dpt-same? (dpt-run "integrate(exp(-a*x)*(1-cos(x))/x, x, 0, inf)")
                          '(* 1/2 (log (+ 1 (^ a -2)))) dpt-envs-a)))

; ---------- квадратура ----------
(deftest "DEF.PARAM: definite-param-quad — эталоны √π/2, ln 3, π/3 (колебательный хвост), отказ на расходящемся"
  (let ((q1 (definite-param-quad '(exp (* -1 (^ x 2))) 'x 0 'inf))
        (q2 (definite-param-quad '(* (+ -1 (^ x 2)) (^ (log x) -1)) 'x 0 1))
        (q3 (definite-param-quad '(* (+ 1 (* -1 (cos (* 2/3 x)))) (^ x -2)) 'x 0 'inf))
        (q4 (definite-param-quad '(^ x -1/2) 'x 1 'inf)))
    (assert-true (< (abs (- (car q1) (eval-num '(* 1/2 (^ pi 1/2))))) 1e-12))
    (assert-true (< (abs (- (car q2) (eval-num '(log 3)))) 1e-12))
    (assert-true (< (abs (- (car q3) (eval-num '(* 1/3 pi)))) 1e-10))
    (assert-equal q4 #f)))

; ---------- подделки: ступень отказывает или даёт верное значение, не ложное число ----------
(deftest "DEF.PARAM подделка: проверка отвергает формулу с ошибкой 1e−6 и принимает верную"
  (let ((f '(* (+ -1 (^ x a)) (^ (log x) -1))))
    (assert-equal (definite-param::dp-verify f 'x 0 1 '(+ (log (+ 1 a)) 1/1000000) '(a)) #f)
    (assert-equal (definite-param::dp-verify f 'x 0 1 '(log (+ 2 a)) '(a)) #f)
    (assert-true (definite-param::dp-verify f 'x 0 1 '(log (+ 1 a)) '(a)))))

; неравномерная сходимость: J ≡ 0 при a > 0, f(x, 0) ≡ 0 — вывод даёт ложный 0, а I(a) = π/2, 1, 1/2;
; отвергает именно численная проверка (в журнале (verify #f))
(deftest "DEF.PARAM подделка: a/(1+a²x²), a·e^{−ax}, a·x·e^{−ax²} — вывод «0» отвергнут проверкой"
  (for-each (lambda (s)
              (assert-equal (dpt-stage s) #f)
              (assert-true (member? '(verify #f) (definite-param-info))))
            (list "integrate(a/(1+a^2*x^2), x, 0, inf)" "integrate(a*exp(-a*x), x, 0, inf)"
                  "integrate(a*x*exp(-a*x^2), x, 0, inf)")))

(deftest "DEF.PARAM подделка: ∫₀¹ x^(a−2) расходится при a ≤ 1 — не «1/(a−1) при a > 0»"
  (assert-equal (dpt-stage "integrate(x^(a-2), x, 0, 1)") #f))

(deftest "DEF.PARAM подделка: ∫₀¹ (x² − 1)/(x ln x) расходится — ln s из ∂/∂s не выдаётся"
  (assert-equal (dpt-stage "integrate((x^2-1)/(x*log(x)), x, 0, 1)") #f))

(deftest "DEF.PARAM подделка: ∫₀^∞ e^{−ax}/x расходится при всех a"
  (assert-equal (dpt-stage "integrate(exp(-a*x)/x, x, 0, inf)") #f))

(deftest "DEF.PARAM подделка: ∫₀^∞ sin(ax)/x — разрыв по a в 0: отказ или π/2 (при a > 0)"
  (let ((r (dpt-stage "integrate(sin(a*x)/x, x, 0, inf)")))
    (assert-true (or (not r) (dpt-same? r '(* 1/2 pi) dpt-envs-a)))))

(deftest "DEF.PARAM подделка: ∫₀^π ln(1 − 2a cos x + a²) — 0 при a < 1, 2π ln a при a > 1: не одна формула"
  (assert-equal (dpt-stage "integrate(log(1-2*a*cos(x)+a^2), x, 0, pi)") #f))

(deftest "DEF.PARAM подделка: ∫₀^∞ (cos ax − cos bx)/x (условная сходимость) — отказ или ln(b/a)"
  (let ((r (dpt-stage "integrate((cos(a*x)-cos(b*x))/x, x, 0, inf)")))
    (assert-true (or (not r) (dpt-same? r '(log (/ b a)) dpt-envs-ab)))))
