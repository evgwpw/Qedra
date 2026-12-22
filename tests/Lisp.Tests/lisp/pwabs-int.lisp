; MIT.BEE.OFF: определённые интегралы с abs — разбиение по нулям аргумента (lib/integrate/pwabs.lisp) и
; вещественная первообразная log|u| при отрицательном u на отрезке (lib/integrate/api.lisp, int-real-logs).
; Эталоны — арифметика по кускам или корпус mit_bee_official; ответ сверяется ещё и численной квадратурой.

(define (pwa-int s) (math-eval s))
(define (pwa-open? r) (contains-sym? r 'integrate))
(define (pwa-num s) (eval-num (pwa-int s)))
(define (pwa-near? a b) (< (abs (- a b)) 1e-9))

(deftest "pwabs-int/1: abs от многочлена — точные значения"
  (assert-equal (pwa-int "integrate(abs(x), x, -1, 2)") 5/2)
  (assert-equal (pwa-int "integrate(abs(x^3 - x), x, -4, 4)") 113)
  (assert-equal (pwa-int "integrate(abs((x - 2)*(x - 1)*x*(x + 1)*(x + 2)), x, -2, 2)") 19/3)
  (assert-equal (pwa-int "integrate(abs(x - 1), x, 3, 0)") -5/2))

(deftest "pwabs-int/2: abs от тригонометрии — семейство корней перечисляется внутри отрезка"
  (assert-true (pwa-near? (pwa-num "integrate(abs(sin(x) + 1/2), x, 0, 2*pi)") (+ (* 2 (sqrt 3.0)) (/ 3.141592653589793 3))))
  (assert-true (pwa-near? (pwa-num "integrate(abs(1 + 2*sin(x)), x, 0, 2*pi)") (+ (* 4 (sqrt 3.0)) (/ (* 2 3.141592653589793) 3)))))

(deftest "pwabs-int/3: abs в знаменателе, вложенные abs, бесконечные пределы"
  (assert-true (pwa-near? (pwa-num "integrate(abs(x - 1)/(abs(x - 2) + abs(x - 3)), x, 0, 4)")
                          (+ 2 (* 9/4 (log 3.0)) (* -3/4 (log 5.0)))))
  (assert-equal (pwa-int "integrate(exp(-abs(x)), x, -inf, inf)") 2)
  (assert-true (pwa-near? (pwa-num "integrate(exp(abs(x)), x, -1, 3)") (+ -2 (exp 1.0) (exp 3.0)))))

(deftest "pwabs-int/4: max/min через abs"
  (assert-equal (pwa-int "integrate((x + 1 + abs(x - 1))/2, x, -2, 2)") 9/2)
  (assert-equal (pwa-int "integrate(((x + x^2 + abs(x - x^2))/2 + x^3 + abs((x + x^2 + abs(x - x^2))/2 - x^3))/2, x, -2, 2)") 83/12))

(deftest "pwabs-int/5: log от отрицательного на отрезке — первообразная log|u|"
  (assert-true (pwa-near? (pwa-num "integrate(1/(1 - x^2), x, -1/2, 1/2)") (log 3.0)))
  (assert-true (pwa-near? (pwa-num "integrate(x/((x - 3)*(x + 5)^2), x, 0, 2)") (+ 1/28 (* -3/64 (log 21/5)))))
  (assert-true (pwa-near? (pwa-num "integrate(1/(x^4 - 13*x^2 + 36), x, 0, 1)") (- (/ (log 3.0) 20) (/ (log 2.0) 30)))))

(deftest "pwabs-int/6: особая точка внутри — не число; параметр в пределах — форма"
  (assert-true (pwa-open? (pwa-int "integrate(1/(1 - x^2), x, 0, 2)")))
  (assert-true (pwa-open? (pwa-int "integrate(abs(x - c), x, 0, 1)"))))

(deftest "pwabs-int/7: подделка — неверные значения кусков отвергаются квадратурой (ifl-verify)"
  (let* ((e '(abs x))
         (pieces (integrate::pw-pieces e 'x -1 2)))
    (assert-true (= (length pieces) 2))
    (assert-true (integrate::ifl-verify e 'x pieces (list 1/2 2)))
    (assert-true (not (integrate::ifl-verify e 'x pieces (list -1/2 2))))
    (assert-true (not (integrate::ifl-verify e 'x pieces (list 1/2 5/2))))))

(deftest "pwabs-int/9: симметрия x ↔ a+b−x (king.lisp): f(x) + f(a+b−x) = const"
  (assert-equal (pwa-int "integrate(sqrt(x)/(sqrt(2012 - x) + sqrt(x)), x, 1, 2011)") 1005)
  (assert-equal (pwa-int "integrate(sin(sin(x) - x), x, 0, 2*pi)") 0)
  (assert-equal (pwa-int "integrate(cos(x + cos(x)), x, 0, pi)") 0)
  (assert-equal (pwa-int "integrate(x^3*exp(-x^2), x, -1, 1)") 0)
  (assert-equal (pwa-int "integrate(x*exp(-x^2), x, -inf, inf)") 0)
  (assert-true (pwa-near? (pwa-num "integrate(1/(tan(x)^sqrt(2020) + 1), x, 0, pi/2)") (/ 3.141592653589793 4))))

(deftest "pwabs-int/10: подделка — king отвергает расходящееся и несимметричное"
  ; 1/x нечётна на [−1, 1], но интеграл расходится: значение 0 не выдаётся
  (assert-true (pwa-open? (pwa-int "integrate(1/x, x, -1, 1)")))
  ; x/(1+x²) на (−∞, ∞): условная сходимость (главное значение) — не доказанная сходимость, 0 не выдаётся
  (assert-true (pwa-open? (pwa-int "integrate(x/(1 + x^2), x, -inf, inf)")))
  ; сумма x² + (1−x)² не постоянна — предпроверка отказывает
  (assert-true (not (integrate::kg-try '(^ x 2) 'x 0 1)))
  ; число-кандидат не совпадающий с квадратурой: подменённая подынтегральная (c = 1, но интеграл другой) не проходит
  (assert-true (not (integrate::int-quad-agrees? '(^ x 2) 'x 0 1 1/2 '()))))

(deftest "pwabs-int/11: интегралы Валлиса sin^p·cos^q между кратными π/2 (trigpow.lisp)"
  (assert-equal (pwa-int "integrate(sin(x)^2, x, 0, pi)") '(* 1/2 pi))
  (assert-equal (pwa-int "integrate(sin(x)^3*cos(x)^2, x, 0, pi/2)") 2/15)
  (assert-equal (pwa-int "integrate(3*cos(x)^5, x, 0, pi)") 0)
  (assert-equal (pwa-int "integrate(sin(x)^4, x, pi, 0)") '(* -3/8 pi))
  ; cos^2020 по [0, 2π] = 2π·C(2020, 1010)/2^2020: точно, без 1010 шагов рекуррентности
  (assert-equal (pwa-int "integrate(cos(x)^2020, x, 0, 2*pi)")
                (simplify (list '* 'pi (/ (factorial 2020) (* (factorial 1010) (factorial 1010) (^ 2 2019)))))))

(deftest "pwabs-int/12: подделка — trigpow не берёт чужое (sin 2x, не кратные π/2 границы, отрицательная степень)"
  (assert-true (not (integrate::tp-parse '(^ (sin (* 2 x)) 2) 'x)))
  (assert-true (not (integrate::tp-parse '(^ (cos x) -2) 'x)))
  (assert-true (not (integrate::tp-quarters 1)))
  (assert-equal (integrate::tp-quarters (math-read "3*pi/2")) 3))

(deftest "pwabs-int/13: сдвиг на полуотрезок (king.lisp): tan(cos x) на [0, 2π], f(x + π) = −f(x)"
  (assert-equal (pwa-int "integrate(tan(cos(x)), x, 0, 2*pi)") 0))

(deftest "pwabs-int/14: подделка — king не применяется к floor (сумма 2 на 13 точках, но не тождество)"
  ; ceiling(2025/floor x) − floor(2025/ceiling x) на [1, 2025]: на (1, 2) сумма f(x) + f(2026 − x) = 1014, не 2; верный ответ 4034
  (assert-true (not (integrate::kg-try (math-read "ceiling(2025/floor(x)) - floor(2025/ceiling(x))") 'x 1 2025)))
  (assert-equal (pwa-int "integrate(ceiling(2025/floor(x)) - floor(2025/ceiling(x)), x, 1, 2025)") 4034))

(deftest "pwabs-int/8: подделка — пропущенный корень не принимается (полнота по сетке)"
  ; корень x = 1/2 не назван: смена знака на сетке не накрыта — отказ
  (assert-true (not (integrate::pw-scan-ok? '(+ -1/2 x) 'x 0.0 1.0 '())))
  (assert-true (integrate::pw-scan-ok? '(+ -1/2 x) 'x 0.0 1.0 (list (cons 0.5 1/2)))))
