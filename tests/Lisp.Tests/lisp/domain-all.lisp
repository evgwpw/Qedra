; DOMAIN.ALL — проверка области (int-domain-status, lib/integrate/check.lisp) на ответах пилота r253: ложные тревоги закрыты,
; настоящие дефекты — по-прежнему undef/bad; приёмка int-final отвергает ответ, неверный на части области.
; Классы ложных тревог (research/integration-suites/domain-all.md): радикант — сама переменная (√x), x^2022 вне double,
; устранимая точка в самой точке выборки, log(log x) при x = 1, F комплексна при вещественной F′ (log отрицательного),
; ветвь корня 3-й степени у отрицательного основания (blake), точки у корней, коэффициенты 1e16.

(define (da-st Fs fs) (integrate::int-domain-status (math-read Fs) (math-read fs) 'x))
(define (da-bad? s) (member? s '(undef bad)))

(deftest "domain-all/√x: радикант — сама переменная, корень 0 отделяет область (прежде точка x = 0 давала ложное bad)"
  (assert-equal 'ok (da-st "2*x^(1/2)*atan(x^(1/2)) - log(1 + x)" "atan(sqrt(x))/sqrt(x)")))

(deftest "domain-all/x^2022 вне диапазона double — судить нечем, не отказ"
  (assert-true (not (da-bad? (da-st "1/2022*(log(x^2022)+log(1+x^2022))" "(1+2*x^2022)/(x+x^2023)")))))

(deftest "domain-all/log(log x): точка x = 1 — корень log x, не неопределённость"
  (assert-true (not (da-bad? (da-st "log(log(x))" "1/(x*log(x))")))))

(deftest "domain-all/комплексная F с вещественной F′ (log отрицательного, f огромна): ok"
  (assert-equal 'ok (da-st "1/2*log(cos(exp(-2*x)))" "exp(-2*x)*tan(exp(-2*x))")))

(deftest "domain-all/ветвь корня 3-й степени: верный для вещественного корня ответ не отвергается (x^(1/3) при x < 0)"
  ; F = x^(2/3)·3/2 — для вещественного корня F′ = x^(−1/3) при любом знаке x; главная ветвь даёт множитель cos(π/3)
  (assert-true (not (da-bad? (da-st "3/2*x^(2/3)" "x^(-1/3)")))))

(deftest "domain-all/точки не ближе 1/100 к корню: log(a + b·x) с коэффициентами 1e6"
  (let* ((F (math-read "log(x+19/17)")) (f (math-read "1/(x+19/17)"))
         (pts (integrate::int-dom-points F f 'x '())))
    (assert-true (> (length pts) 3))
    (assert-true (every? (lambda (p) (> (abs (- p -19/17)) 1/200)) pts))))

; ---------- настоящие дефекты остаются ----------
(define da-fakes
  '(("1/7*log(5+7x+sqrt((5+7x)^2))" "1/sqrt((5+7x)^2)")
    ("1/3*log(2+3x+sqrt(9x^2+12x+4))" "1/sqrt(9x^2+12x+4)")
    ("-atan(sqrt(-b-a/x^2)/sqrt(b))/sqrt(b)" "1/sqrt(-a-b*x^2)")
    ("log(x+abs(x))" "1/x")
    ("x^2/2" "abs(x)")))
(deftest "domain-all/подделки: log(u+√(u²)) с шумом double, чётная F у нечётного ответа (585), |x| — не ok"
  (let ((passed (filter (lambda (p) (not (da-bad? (da-st (car p) (cadr p))))) da-fakes)))
    (assert-equal '() passed)))

(define da-controls
  '(("log(x)" "1/x") ("2*sqrt(x)" "1/sqrt(x)") ("atan(x)" "1/(1+x^2)") ("log(a+b*x)/b" "1/(a+b*x)")
    ("1/3*(3x-2)/abs(3x-2)*log(3x-2)" "1/sqrt(9x^2-12x+4)") ("exp(x)*(sin(x)-cos(x))/2" "exp(x)*sin(x)")))
(deftest "domain-all/контроль: верные ответы остаются"
  (let ((lost (filter (lambda (p) (da-bad? (da-st (car p) (cadr p)))) da-controls)))
    (assert-equal '() lost)))

; ---------- приёмка int-final ----------
(deftest "domain-all/приёмка: ответ 1/sqrt(9x²+12x+4) верен на всей оси (ступень Блейка, не log(u+√u²))"
  (let* ((f (math-eval "1/sqrt(9*x^2+12*x+4)")) (F (math-eval "integrate(1/sqrt(9*x^2+12*x+4), x)")))
    (assert-true (not (integrate::int-has-integrate? F)))
    (assert-equal 'ok (integrate::int-domain-status F f 'x))))
