; INT.DFIN: первообразная D-конечной функции в ℚ(x)-модуле её производных (lib/integrate/dfin.lisp)

(define (idf-found? s)                    ; int-dfin нашёл F, и F′ = f проверено независимо
  (let* ((f (math-eval s)) (F (int-dfin f 'x)))
    (and F (int-check F f 'x))))

(deftest "int-dfin/1: x·eˣ, x³·eˣ, x⁵·eˣ — в модуле (F = Q·eˣ)"
  (assert-true (idf-found? "x*exp(x)"))
  (assert-true (idf-found? "x^3*exp(x)"))
  (assert-true (idf-found? "x^5*exp(x)")))

(deftest "int-dfin/2: x·erf(x) и erf(x) — модуль {erf, e^(−x²)}, константа 1/√π остаётся в базисе"
  (assert-equal (int-dfin-order (math-eval "x*erf(x)") 'x) 2)
  (assert-true (idf-found? "x*erf(x)"))
  (assert-true (idf-found? "erf(x)")))

(deftest "int-dfin/3: (1+x²)^(1/3)·e^(atan x)·(3+2x)/(3(1+x²)) — радикал и exp(atan) в одном модуле"
  (assert-true (idf-found? "(3+2*x)/(3*(1+x^2))*(1+x^2)^(1/3)*exp(atan(x))")))

(deftest "int-dfin/4: x·eˣ·sin x — порядок 2, F = рациональные коэффициенты при eˣ sin x и eˣ cos x"
  (assert-equal (int-dfin-order (math-eval "x*exp(x)*sin(x)") 'x) 2)
  (assert-true (idf-found? "x*exp(x)*sin(x)")))

(deftest "int-dfin/5: e^(x²), x²·e^(−x²), 1/(1+x²) — отказ «нет ответа в модуле» (не неэлементарность)"
  (for-each (lambda (s)
              (assert-equal (int-dfin (math-eval s) 'x) #f)
              (assert-equal (int-dfin-stats) 'no-module))
            '("exp(x^2)" "x^2*exp(-x^2)" "1/(1+x^2)")))

(deftest "int-dfin/6: параметры — коэффициенты из ℚ(параметры): sin(ax), x·e^(ax), (a+bx)^m"
  (assert-true (idf-found? "sin(a*x)"))
  (assert-true (idf-found? "x*exp(a*x)"))
  (assert-true (idf-found? "(a+b*x)^m")))

(deftest "int-dfin/7: x^m·eˣ при общем m — не в модуле (нужна неполная гамма), при целом m — в модуле"
  (assert-equal (int-dfin (math-eval "x^m*exp(x)") 'x) #f)
  (assert-true (idf-found? "x^4*exp(x)")))

(deftest "int-dfin/8: принадлежность ответа модулю f: верный и подделка внутри модуля, ответ с чужой функцией — вне"
  (let ((f (math-eval "x*exp(x)")))
    (assert-equal (int-dfin-in-module? f (math-eval "(x-1)*exp(x)") 'x) #t)
    (assert-equal (int-dfin-in-module? f (math-eval "exp(x^2)") 'x) #f)
    (assert-equal (int-dfin-in-module? f (math-eval "Ei(x)") 'x) #f)))

(deftest "int-dfin/9: подделка ответа отвергается проверкой F′ = f (в модуле, но не первообразная)"
  (let* ((f (math-eval "x*exp(x)")) (forged (math-eval "x*exp(x)")))
    (assert-equal (int-dfin-in-module? f forged 'x) #t)
    (assert-equal (int-check forged f 'x) #f)))

(deftest "int-dfin/10: шаг 2б (множители поля) находит то же и не ломает находимое"
  (let* ((f (math-eval "x*exp(x)")) (F (int-dfin f 'x 'k)))
    (assert-true (and F (int-check F f 'x)))))
