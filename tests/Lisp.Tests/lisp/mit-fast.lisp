; MIT.FAST: общие механизмы для невзятых учебных задач mit_bee / mit_bee_official (core.lisp: int-pow-log-merge, int-pre-algebraic).

; бюджет работы — общий счётчик процесса осколка xUnit: тест не должен зависеть от того, что в этот момент считают соседние файлы
; (TEST.DET: with-int-limit прогревает Rubi вне бюджета и поднимает лимиты каскада не меньше 60 с; задача 189 без этого
; отдавалась невычисленной уже через 2 с)
(define (mf-eval s) (with-int-limit 60 (lambda () (math-eval s))))

(define (mf-ok? s)   ; путь стенда; ответ проверен дифференцированием и не содержит integrate
  (let* ((f (math-eval s)) (r (mf-eval (string-append "integrate(" s ", x)"))))
    (and (not (contains-sym? r 'integrate)) (int-check r f 'x))))

(deftest "mit-fast/1: x^(1/log x) = e и (x−1)^log(x+1)/(x+1)^log(x−1) = 1 — логарифмы в показателях сокращаются"
  (assert-equal (mf-eval "integrate(x^(1/log(x)), x)") (math-eval "exp(1)*x"))
  (assert-equal (mf-eval "integrate((x - 1)^log(x + 1)/(x + 1)^log(x - 1), x)") 'x)
  (assert-equal (mf-eval "integrate(x^(2/log(x)), x)") (math-eval "exp(2)*x")))

(deftest "mit-fast/2: подделки — степени, где логарифм не сокращается, не переписываются (x^x, x^log x, 2^x, x^(2/3))"
  (assert-true (contains-sym? (mf-eval "integrate(x^x, x)") 'integrate))
  (assert-true (contains-sym? (mf-eval "integrate(x^log(x), x)") 'integrate))
  (assert-equal (integrate::int-norm (math-eval "x^log(x)")) (integrate::int-norm1 (math-eval "x^log(x)")))
  (assert-equal (integrate::int-norm1 (math-eval "x^(-log(x))")) (math-eval "x^(-log(x))"))
  (assert-true (mf-ok? "2^x"))
  (assert-true (mf-ok? "x^(2/3)")))

(deftest "mit-fast/3: mit_bee_official/317 — 1/binomial(x,5): биномиальный коэффициент с целым k — многочлен"
  ; численно binomial(x, k) при нецелом x даёт Γ-форму: сверка по многочлену, ответ — Лиувилль-вид из 5 логарифмов
  (let* ((r (mf-eval "integrate(1/binomial(x, 5), x)"))
         (g (math-eval "120/(x*(x - 1)*(x - 2)*(x - 3)*(x - 4))")))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (int-check r g 'x)))
  (assert-true (mf-ok? "binomial(x, 3)*x"))
  ; k не целое/слишком велико/n число — не трогается
  (assert-equal (integrate::int-pre-algebraic (math-eval "binomial(x, 1/2)")) (math-eval "binomial(x, 1/2)"))
  (assert-equal (integrate::int-pre-algebraic (math-eval "binomial(x, 41)")) (math-eval "binomial(x, 41)"))
  (assert-equal (integrate::int-pre-algebraic (math-eval "binomial(7, 2)")) (math-eval "binomial(7, 2)")))

(deftest "mit-fast/4: mit_bee_official/439 — x²·cos(acsc x): sin/cos от обратной тригонометрической — алгебраическая форма"
  (assert-true (mf-ok? "x^2*cos(acsc(x))"))
  (assert-true (mf-ok? "x*sin(atan(x))"))
  (assert-true (mf-ok? "cos(asin(x))"))
  (assert-true (mf-ok? "x*cos(asec(x))")))

(deftest "mit-fast/6: mit_bee/247, 242 — sin(x+sin x) − sin(x−sin x) = 2 cos x sin(sin x): сумма в аргументе раскрывается, если короче"
  (assert-equal (mf-eval "integrate(sin(x + sin(x)) - sin(x - sin(x)), x)") (math-eval "-2*cos(sin(x))"))
  (assert-equal (mf-eval "integrate(cos(x + sin(x)) + cos(x - sin(x)), x)") (math-eval "2*sin(sin(x))"))
  ; не короче — не трогается
  (assert-equal (integrate::int-trig-sumexp (math-eval "sin(x + exp(x))")) (math-eval "sin(x + exp(x))"))
  (assert-equal (integrate::int-trig-sumexp (math-eval "sin(x + y)")) (math-eval "sin(x + y)")))

(deftest "mit-fast/7: кратные углы — sin(23x)/sin x (mit_bee/304): частное делится нацело, первообразная — сумма sin(2kx)/k"
  (let* ((f (math-eval "sin(23*x)/sin(x)")) (r (mf-eval "integrate(sin(23*x)/sin(x), x)")))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (int-check r f 'x))
    (assert-equal r (math-eval "x + sin(2*x) + sin(4*x)/2 + sin(6*x)/3 + sin(8*x)/4 + sin(10*x)/5 + sin(12*x)/6 + sin(14*x)/7 + sin(16*x)/8 + sin(18*x)/9 + sin(20*x)/10 + sin(22*x)/11"))))

(deftest "mit-fast/8: кратные углы — суммы и тангенсы (mit_bee/206, mit_bee_official/417): общий множитель сокращается, показатели делятся на НОД"
  (assert-equal (mf-eval "integrate((sin(20*x) + sin(19*x))/(cos(20*x) + cos(19*x)), x)") (math-eval "-2/39*log(cos(39/2*x))"))
  (assert-equal (mf-eval "integrate((tan(1012*x) + tan(1013*x))*cos(1012*x)*cos(1013*x)/cos(2025*x), x)")
                (math-eval "-log(cos(2025*x))/2025")))

(deftest "mit-fast/9: кратные углы — степени и произведения (mit_bee/45, mit_bee/318): тригонометрический многочлен интегрируется почленно"
  (let* ((s "sin(101*x)*sin(x)^99") (f (math-eval s)) (r (mf-eval (string-append "integrate(" s ", x)"))))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (int-check r f 'x))
    ; эталон: sin(100x)·sin^100 x/100 — разность с нашим ответом постоянна (проверка дифференцированием обоих)
    (assert-true (int-check (math-eval "sin(100*x)*sin(x)^100/100") f 'x)))
  (assert-equal (mf-eval "integrate(sin(2*x)^2*sin(3*x)^2*sin(5*x)^2*sin(30*x)^2/sin(x)^2/sin(6*x)^2/sin(10*x)^2/sin(15*x)^2, x)")
                (math-eval "7*x + 4*sin(2*x) - sin(4*x)/2 - 4/3*sin(6*x) - sin(8*x) - 2/5*sin(10*x) + sin(12*x)/6 + 2/7*sin(14*x) + sin(16*x)/8")))

(deftest "mit-fast/10: подделки к стратегии кратных углов — неверные ответы отвергает int-check, неприменимое она не берёт"
  (let ((f (math-eval "sin(23*x)/sin(x)")))
    (assert-true (not (int-check (math-eval "x + sin(2*x) + sin(4*x)/2") f 'x)))
    (assert-true (not (int-check (math-eval "x + sin(2*x) + sin(4*x)/2 + sin(6*x)/3 + sin(8*x)/4 + sin(10*x)/5 + sin(12*x)/6 + sin(14*x)/7 + sin(16*x)/8 + sin(18*x)/9 + sin(20*x)/10 + sin(22*x)/10") f 'x)))
    (assert-true (not (int-check (math-eval "sin(23*x)/(23*sin(x))") f 'x))))
  (assert-true (not (int-check (math-eval "-log(cos(39*x))/39") (math-eval "(sin(20*x) + sin(19*x))/(cos(20*x) + cos(19*x))") 'x)))
  (assert-true (not (int-check (math-eval "log(cos(2025*x))/2025") (math-eval "sin(2025*x)/cos(2025*x)") 'x)))
  (assert-true (not (int-check (math-eval "sin(100*x)*sin(x)^100/99") (math-eval "sin(101*x)*sin(x)^99") 'x)))
  (assert-true (not (int-check (math-eval "sin(100*x)*sin(x)^100/100 + x") (math-eval "sin(101*x)*sin(x)^99") 'x)))
  (assert-true (not (int-check (math-eval "7*x + 4*sin(2*x)") (math-eval "sin(2*x)^2*sin(3*x)^2*sin(5*x)^2*sin(30*x)^2/sin(x)^2/sin(6*x)^2/sin(10*x)^2/sin(15*x)^2") 'x)))
  ; степени в тысячи не раскрываются (mit_bee_official/359: sin^2022/cos^2024 — Лоран из 2000 членов; пилот: 2 мс, не 2 с)
  (assert-true (not (integrate::int-trig-multi (math-eval "sin(x)^2022/cos(x)^2024") 'x 0)))
  (assert-true (not (integrate::int-poly-usub-early (math-eval "(1 + 2*x^2022)/(x + x^2023)") 'x 0)))
  ; вход вне класса: x вне аргументов, нецелая степень, один угол — стратегия отказывается (#f)
  (assert-true (not (integrate::int-trig-multi (math-eval "x*sin(2*x)") 'x 0)))
  (assert-true (not (integrate::int-trig-multi (math-eval "sqrt(sin(2*x))") 'x 0)))
  (assert-true (not (integrate::int-trig-multi (math-eval "sin(x)^3") 'x 0)))
  (assert-true (not (integrate::int-trig-multi (math-eval "sin(23*x)/sin(x)") 'x 1)))
  ; внутренности: НОД лорановых многочленов, несимметричный (невещественный) многочлен не интегрируется
  (let* ((a (integrate::ml-from-terms (list (cons 0 (integrate::cx 1 0)) (cons 2 (integrate::cx -1 0)))))
         (b (integrate::ml-from-terms (list (cons 0 (integrate::cx 1 0)) (cons 1 (integrate::cx -1 0))))))
    (assert-equal (integrate::ml-terms (integrate::ml-gcd a b)) (list (cons 0 (integrate::cx -1 0)) (cons 1 (integrate::cx 1 0)))))
  (assert-true (not (integrate::tm-antiderivative (integrate::ml-from-terms (list (cons 2 (integrate::cx 1 0)))) 1 'x))))

(deftest "mit-fast/12: mit_bee_official/189 — N dx = dg, знаменатель — многочлен от g = ∫N: ответ atan(x^2017 + x^2018) за секунды"
  ; степень 4036: int-check в двойной точности переполняется — сверка точная (together от F′ − f)
  (let* ((f (math-eval "(2017*x^2016 + 2018*x^2017)/(1 + x^4034 + 2*x^4035 + x^4036)"))
         (r (mf-eval "integrate((2017*x^2016 + 2018*x^2017)/(1 + x^4034 + 2*x^4035 + x^4036), x)")))
    (assert-equal r (math-eval "atan(x^2017 + x^2018)"))
    (assert-equal (together (list '+ (diff 'x r) (list '* -1 f))) 0))
  ; малые степени (прямой путь) — прежнее поведение; стратегия берёт и их
  (assert-equal (mf-eval "integrate((3*x^2 + 1)/(1 + (x^3 + x)^2), x)") (math-eval "atan(x^3 + x)"))
  (assert-equal (integrate::int-poly-usub (math-eval "(2*x + 3*x^2)/(1 + (x^2 + x^3)^2)") 'x 0) (math-eval "atan(x^2 + x^3)")))

(deftest "mit-fast/13: подделки к int-poly-usub — знаменатель не многочлен от ∫N, линейная связь, нет многочлена: стратегия отказывается"
  (assert-true (not (integrate::int-poly-usub (math-eval "(3*x^2 + 1)/(1 + x^6 + x)") 'x 0)))
  (assert-true (not (integrate::int-poly-usub (math-eval "x^2/(x^3 + 1)") 'x 0)))     ; G линейный: простая подстановка
  (assert-true (not (integrate::int-poly-usub (math-eval "1/(x^4 + 1)") 'x 0)))        ; числитель постоянный
  (assert-true (not (integrate::int-poly-usub (math-eval "sin(x)/(1 + x^2)") 'x 0)))
  (assert-true (not (integrate::int-poly-usub (math-eval "(2*x + 3*x^2)/(1 + (x^2 + x^3)^2)") 'x 2)))
  (assert-true (not (integrate::int-poly-usub (math-eval "(2*x + 3*x^2)/(1 + (x^2 + x^3 + x)^2)") 'x 0)))
  (let ((f (math-eval "(2*x + 3*x^2)/(1 + (x^2 + x^3)^2)")))
    (assert-true (not (int-check (math-eval "atan(x^2)") f 'x)))
    (assert-true (not (int-check (math-eval "atan(x^3 + x)") f 'x)))
    (assert-true (not (int-check (math-eval "2*atan(x^2 + x^3)") f 'x)))
    (assert-true (not (int-check (math-eval "log(1 + (x^2 + x^3)^2)") f 'x)))))

(deftest "mit-fast/14: mit_bee_official/286, mit_bee/275 — √((Σ sin)² + (Σ cos)²) = 3 + 2cos x: подкоренное — точный квадрат положительного тригонометрического многочлена"
  (let* ((s "sqrt((sin(20*x) + 3*sin(21*x) + sin(22*x))^2 + (cos(20*x) + 3*cos(21*x) + cos(22*x))^2)")
         (r (mf-eval (string-append "integrate(" s ", x)"))))
    (assert-equal r (math-eval "3*x + 2*sin(x)"))
    ; производная ответа = 3 + 2cos x = подынтегральное (|…| снимается: 3 + 2cos x ≥ 1)
    (assert-equal (simplify (diff 'x r)) (math-eval "3 + 2*cos(x)")))
  (assert-equal (mf-eval "integrate(((sin(20*x)+3*sin(21*x)+sin(22*x))^2+(cos(20*x)+3*cos(21*x)+cos(22*x))^2)^(1/2), x)")
                (math-eval "3*x + 2*sin(x)")))

(deftest "mit-fast/15: подделки к корню — подкоренное не квадрат или знак меняется: стратегия отказывается, неверные ответы отвергаются"
  (assert-true (not (integrate::int-trig-multi (math-eval "sqrt(1 + sin(2*x))") 'x 0)))      ; = |sin x + cos x|, знак меняется
  (assert-true (not (integrate::int-trig-multi (math-eval "sqrt(2 + 2*cos(x))") 'x 0)))      ; = 2|cos(x/2)|
  (assert-true (not (integrate::int-trig-multi (math-eval "sqrt(3 + cos(x))") 'x 0)))        ; не квадрат
  (assert-true (not (integrate::int-trig-multi (math-eval "sqrt(sin(x)*sin(2*x))") 'x 0)))
  (assert-true (not (integrate::int-trig-multi (math-eval "sqrt(3 + 2*cos(x) + 1/1000*cos(2*x))") 'x 0)))
  (let ((f (math-eval "sqrt((sin(20*x) + 3*sin(21*x) + sin(22*x))^2 + (cos(20*x) + 3*cos(21*x) + cos(22*x))^2)")))
    (assert-true (not (int-check (math-eval "3*x - 2*sin(x)") f 'x)))
    (assert-true (not (int-check (math-eval "3*x + 2*cos(x)") f 'x)))
    (assert-true (not (int-check (math-eval "x + 2*sin(x)") f 'x)))
    (assert-true (int-check (math-eval "3*x + 2*sin(x)") f 'x)))
  ; точный корень многочлена: (1 + 3z + z²)² и не-квадрат
  (let ((p (integrate::ml-from-terms (list (cons 0 (integrate::cx 1 0)) (cons 1 (integrate::cx 6 0)) (cons 2 (integrate::cx 11 0))
                                           (cons 3 (integrate::cx 6 0)) (cons 4 (integrate::cx 1 0)))))
        (bad (integrate::ml-from-terms (list (cons 0 (integrate::cx 1 0)) (cons 1 (integrate::cx 5 0)) (cons 2 (integrate::cx 11 0))
                                             (cons 3 (integrate::cx 6 0)) (cons 4 (integrate::cx 1 0))))))
    (assert-equal (integrate::ml-terms (integrate::tm-poly-sqrt p 2))
                  (list (cons 0 (integrate::cx 1 0)) (cons 1 (integrate::cx 3 0)) (cons 2 (integrate::cx 1 0))))
    (assert-true (not (integrate::tm-poly-sqrt bad 2)))))

(deftest "mit-fast/16: mit_bee_official/228 — одной дробью 2020·x^2019/(x^2020 − 1): линейное G при степени ≥ 30 берётся до разложения на простые дроби"
  (assert-equal (mf-eval "integrate(1/(x - 1) + sum((k + 1)*x^k, k, 0, 2018)/sum(x^k, k, 0, 2019), x)") (math-eval "log(x^2020 - 1)"))
  (assert-equal (mf-eval "integrate(x^39/(x^40 + 3), x)") (math-eval "log(x^40 + 3)/40"))
  ; степень < 30: линейное G — простая подстановка, ранний вызов отказывается
  (assert-true (not (integrate::int-poly-usub-early (math-eval "x^9/(x^10 + 3)") 'x 0)))
  (assert-true (not (int-check (math-eval "log(x^40 + 3)/39") (math-eval "x^39/(x^40 + 3)") 'x))))

(deftest "mit-fast/17: mit_bee_official/451 — сумма произведений как полная производная V·B: (sin(sin x)·cos(cos x))′"
  (let* ((s "sin(x)*sin(sin(x))*sin(cos(x)) + cos(x)*cos(sin(x))*cos(cos(x))") (f (math-eval s))
         (r (mf-eval (string-append "integrate(" s ", x)"))))
    (assert-equal r (math-eval "sin(sin(x))*cos(cos(x))"))
    (assert-true (int-check r f 'x)))
  (assert-equal (mf-eval "integrate(exp(x)*sin(x) + exp(x)*cos(x), x)") (math-eval "exp(x)*sin(x)"))
  (assert-equal (mf-eval "integrate(log(x)*exp(sin(x))*cos(x) + exp(sin(x))/x, x)") (math-eval "exp(sin(x))*log(x)")))

(deftest "mit-fast/18: подделки к int-prod-guess — сумма не полная производная, слагаемое без пары множителей: #f; неверные F отвергаются"
  (assert-true (not (integrate::int-prod-guess (math-eval "sin(x)*sin(sin(x))*sin(cos(x)) + cos(x)*cos(sin(x))*cos(cos(x))*2") 'x)))
  (assert-true (not (integrate::int-prod-guess (math-eval "sin(x)*sin(sin(x))*sin(cos(x)) - cos(x)*cos(sin(x))*cos(cos(x))") 'x)))
  (assert-true (not (integrate::int-prod-guess (math-eval "sin(x*x)*cos(x) + exp(x)*log(x)") 'x)))
  (assert-true (not (integrate::int-prod-guess (math-eval "sin(sin(x))") 'x)))                      ; не сумма
  (assert-true (not (integrate::int-prod-guess (math-eval "sin(sin(x))*cos(cos(x))") 'x)))         ; не сумма
  (assert-true (not (integrate::int-prod-guess (math-eval "x + sin(x)") 'x)))                      ; слагаемые без пар множителей
  (let ((f (math-eval "sin(x)*sin(sin(x))*sin(cos(x)) + cos(x)*cos(sin(x))*cos(cos(x))")))
    (assert-true (not (int-check (math-eval "sin(sin(x))*sin(cos(x))") f 'x)))
    (assert-true (not (int-check (math-eval "cos(sin(x))*cos(cos(x))") f 'x)))
    (assert-true (not (int-check (math-eval "sin(sin(x))*cos(cos(x)) + x") f 'x)))
    (assert-true (not (int-check (math-eval "2*sin(sin(x))*cos(cos(x))") f 'x)))))

(deftest "mit-fast/11: подделки к int-invtrig-algebraic — неверные ответы проверка отвергает"
  (let ((f (math-eval "x^2*cos(acsc(x))")))
    (assert-true (not (int-check (math-eval "x^3/3*(1-x^(-2))^(3/2) + x") f 'x)))
    (assert-true (not (int-check (math-eval "x^3/3*(1-x^(-2))^(1/2)") f 'x)))
    (assert-true (not (int-check (math-eval "x^3/3*(1+x^(-2))^(3/2)") f 'x)))
    (assert-true (not (int-check (math-eval "x^3/3") f 'x))))
  (assert-true (not (int-check (math-eval "x^2/2") (math-eval "x*sin(atan(x))") 'x)))
  (assert-equal (integrate::int-invtrig-algebraic 'sin (math-eval "acos(x)")) (math-eval "(1 - x^2)^(1/2)"))
  (assert-equal (integrate::int-invtrig-algebraic 'cos (math-eval "acos(x)")) 'x)
  (assert-true (not (integrate::int-invtrig-algebraic 'sin (math-eval "asinh(x)")))))
