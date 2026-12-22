; MBO.SUM.MAXMIN: символьные max/min (lib/mathlang/runtime.lisp, m-max/m-min) и бесконечные суммы в замкнутой форме
; (lib/summation/infinite.lisp). Эталоны — арифметика, частичные суммы (независимо от кода) и корпус mit_bee_official.

(define (si-ev s) (math-eval s))
(define (si-near? a b) (< (abs (- a b)) (* 1e-9 (+ 1 (abs a)))))
(define (si-num s) (eval-num (si-ev s)))
(define (si-open? r) (contains-sym? r 'sum))
; значение выражения-формулы при x = v
(define (si-at e v) (eval-num (subst (list (list 'x v)) e)))
; частичная сумма Σ_{k=lo}^{hi} f(k) при x = v — независимый численный эталон
(define (si-partial f lo hi)
  (let loop ((k lo) (acc 0))
    (if (> k hi) acc (loop (+ k 1) (+ acc (f k))))))
; средняя точка: независимая численная квадратура
(define (si-quad f a b)
  (let ((n 4000))
    (let loop ((i 0) (acc 0.0))
      (if (>= i n)
          (* acc (/ (- b a) n))
          (loop (+ i 1) (+ acc (f (+ a (* (/ (- b a) n) (+ i 0.5))))))))))

(deftest "sum-infinite/1: max/min — числа и постоянные как у builtin, параметры через abs"
  (assert-equal (si-ev "max(2, 3)") 3)
  (assert-equal (si-ev "min(2, 3, 1)") 1)
  (assert-equal (si-ev "max(7)") 7)
  (assert-true (si-near? (si-num "max(sqrt(2), 3/2)") 1.5))
  (assert-true (si-near? (si-num "min(sqrt(2), 3/2)") 1.4142135623730951))
  (let ((m (si-ev "max(x, 1 - x)")))
    (assert-true (contains-sym? m 'abs))
    (assert-true (si-near? (si-at m 1/4) 0.75))
    (assert-true (si-near? (si-at m 3/4) 0.75)))
  (let ((m (si-ev "min(x, 1 - x, 1/3)")))
    (assert-true (si-near? (si-at m 1/10) 0.1))
    (assert-true (si-near? (si-at m 1/2) (/ 1.0 3)))
    (assert-true (si-near? (si-at m 9/10) 0.1))))

(deftest "sum-infinite/2: интеграл от max/min — точные значения и квадратура"
  (assert-equal (si-ev "integrate(max(x, 1 - x), x, 0, 1)") 3/4)
  (assert-equal (si-ev "integrate(min(x, 1 - x), x, 0, 1)") 1/4)
  (assert-equal (si-ev "integrate(max(x, x^2, x^3), x, -2, 2)") 83/12)
  (assert-equal (si-ev "integrate(min(2*x, (5 - x)/2) - max(-x/2, 2*x - 5), x, 0, 3)") 5)
  (assert-true (si-near? (si-num "integrate(max(0, sqrt(1 - x^2) - 1/2), x, -1, 1)") (- (/ 3.141592653589793 3) (/ (sqrt 3.0) 4)))))

(deftest "sum-infinite/3: подделка — max с неверным знаком |…| не совпадает с квадратурой max"
  (let* ((q (si-quad (lambda (x) (max x (- 1 x))) 0 1))
         (good (si-num "integrate((x + (1 - x) + abs(x - (1 - x)))/2, x, 0, 1)"))
         (fake (si-num "integrate((x + (1 - x) - abs(x - (1 - x)))/2, x, 0, 1)")))
    (assert-true (< (abs (- q good)) 1e-5))
    (assert-true (> (abs (- q fake)) 0.1))))

(deftest "sum-infinite/4: геометрические ряды — замкнутая форма сверяется с частичной суммой"
  (assert-equal (si-ev "sum((1/2)^k, k, 0, inf)") 2)
  (assert-equal (si-ev "sum(k*(1/3)^k, k, 1, inf)") 3/4)
  (let ((r (si-ev "sum(x^n, n, 2, inf)")))
    (assert-true (not (si-open? r)))
    (assert-true (si-near? (si-at r 1/3) (si-partial (lambda (n) (^ 1/3 n)) 2 200)))
    (assert-true (si-near? (si-at r -1/2) (si-partial (lambda (n) (^ -1/2 n)) 2 200))))
  (let ((r (si-ev "sum((-1)^k*x^(2*k), k, 1, inf)")))
    (assert-true (si-near? (si-at r 1/2) (si-partial (lambda (k) (* (^ -1 k) (^ 1/4 k))) 1 200))))
  (let ((r (si-ev "sum(binomial(n + 3, n)*x^n, n, 0, inf)")))
    (assert-true (si-near? (si-at r 1/3) (si-partial (lambda (n) (* (/ (* (+ n 1) (+ n 2) (+ n 3)) 6) (^ 1/3 n))) 0 300)))))

(deftest "sum-infinite/5: условие сходимости |q| < 1 пишется в канал условий"
  (conditions-clear)
  (si-ev "sum(x^n, n, 0, inf)")
  (assert-true (not (null? (conditions)))))

(deftest "sum-infinite/6: ряды с sin/cos"
  (let ((r (si-ev "sum(sin(k*pi/2)*x^k, k, 0, inf)")))
    (assert-true (si-near? (si-at r 1/2) (si-partial (lambda (k) (* (sin (* k 1.5707963267948966)) (^ 0.5 k))) 0 200))))
  (let ((r (si-ev "sum(x^k*cos(k), k, 0, inf)")))
    (assert-true (si-near? (si-at r 1/3) (si-partial (lambda (k) (* (cos k) (^ (/ 1.0 3) k))) 0 300)))))

(deftest "sum-infinite/7: экспоненциальные ряды (любое x) и постоянные"
  (assert-true (si-near? (si-num "sum(1/factorial(k), k, 2, inf)") (- (exp 1.0) 2)))
  (assert-true (si-near? (si-at (si-ev "sum(x^k/factorial(k), k, 0, inf)") 2) (exp 2.0)))
  (assert-true (si-near? (si-at (si-ev "sum(k^2*x^k/factorial(k), k, 0, inf)") 1) (* 2 (exp 1.0))))
  (assert-equal (si-ev "sum(x^(2026*k + 2025)/factorial(k), k, 0, inf)") (si-ev "x^2025*exp(x^2026)")))

(deftest "sum-infinite/8: расходящийся ряд — отказ (невычисленная форма), не число"
  (assert-true (si-open? (si-ev "sum(2^k, k, 0, inf)")))
  (assert-true (si-open? (si-ev "sum(k, k, 1, inf)")))
  (assert-true (si-open? (si-ev "sum(1/k, k, 1, inf)")))
  (assert-true (si-open? (si-ev "sum((-1)^k, k, 0, inf)")))
  (assert-true (si-open? (si-ev "sum(factorial(k)*x^k, k, 0, inf)"))))

(deftest "sum-infinite/9: телескопический ряд — предел конечной суммы"
  (assert-equal (si-ev "sum(1/(k*(k+1)), k, 1, inf)") 1))

(deftest "sum-infinite/10: интегралы с рядами — корпус mit_bee_official"
  (assert-true (si-near? (si-num "integrate(sum((-1)^k*x^(2*k), k, 1, inf), x, 0, 1)") (- (/ 3.141592653589793 4) 1)))
  (assert-true (si-near? (si-num "integrate(sum(x^n, n, 2, inf), x, 0, 1/2)") (- (log 2.0) 5/8)))
  (assert-equal (si-ev "integrate(sum(binomial(n + 3, n)*x^n, n, 0, inf), x, 0, 1/2)") 7/3)
  (assert-true (si-near? (si-num "integrate(sum((2025*x)^k*exp(-2025*x)/factorial(k), k, 1, inf), x, 0, 1/2025)") (/ (exp -1.0) 2025)))
  ; ответ — точная форма (значение exp(2026^2026) не считается численно): сверяем разностью
  (assert-true (equal? (simplify (expand (list '- (si-ev "integrate(sum(x^(2026*k + 2025)/factorial(k), k, 0, inf), x, 0, 2026)")
                                               (si-ev "(exp(2026^2026) - 1)/2026"))))
                       0))
  (assert-true (equal? (simplify (list '- (si-ev "integrate(sum(sin(k*pi/2)*x^k, k, 0, inf), x)") (si-ev "log(1 + x^2)/2"))) 0)))

(deftest "sum-infinite/11: конечные суммы c·P(k)·r^k — замкнутая форма (длинные суммы не раскрываются)"
  (let ((r (si-ev "sum((k + 1)*x^k, k, 0, 2018)")))
    (assert-true (not (si-open? r)))
    ; точная рациональная арифметика: формула при x = 1/2 против прямой суммы 2019 членов
    (assert-equal (simplify (subst '((x 1/2)) r)) (si-partial (lambda (k) (* (+ k 1) (^ 1/2 k))) 0 2018)))
  (let ((r (si-ev "sum(k*x^k, k, 0, 100)")))
    (assert-equal (simplify (subst '((x 1/3)) r)) (si-partial (lambda (k) (* k (^ 1/3 k))) 0 100))
    (assert-equal (simplify (subst '((x 2)) r)) (si-partial (lambda (k) (* k (^ 2 k))) 0 100))))
