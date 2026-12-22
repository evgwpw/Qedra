; INT.CHECK.SIGN: int-check отвергает ответ без знака при корне из квадрата (верный лишь по одну сторону корня множителя)
; и принимает верные ответы со знаком; король-свойство не принимает «сумму = 0» по вырожденным точкам (mit_bee_official/426).

(define (isc-no v) (assert-true (not v)))

; --- подделки: ответы без |s| / sign ---
(deftest "int-check-sign/∫√(c x²)/(x²(a+bx)) без |x|/x — отказ (log x не вещественна при x < 0, но F′ вещественна)"
  (let ((f (math-eval "sqrt(c*x^2)/(x^2*(a + b*x))")))
    (isc-no (int-check '(* (^ c 1/2) (+ (* (^ a -1) (log x)) (* -1 (^ a -1) (log (+ a (* b x)))))) f 'x))))

(deftest "int-check-sign/(9x²+12x+4)^(−3/2) = −1/(6(3x+2)²) без abs — отказ; со знаком — принят"
  (let ((f (math-eval "(9*x^2 + 12*x + 4)^(-3/2)")))
    (isc-no (int-check '(* -1/6 (^ (+ 4 (* 12 x) (* 9 (^ x 2))) -1)) f 'x))
    (assert-true (int-check (math-eval "-1/(6*(3*x+2)*abs(3*x+2))") f 'x))))

(deftest "int-check-sign/(3x+2)^(−3) вместо |3x+2|^(−3) — отказ"
  (let ((f (math-eval "(9*x^2 + 12*x + 4)^(-3/2)")))
    (isc-no (int-check (math-eval "-1/(6*(3*x+2)^2)") f 'x))))

(deftest "int-check-sign/√(x²) → x без abs — отказ; |x| — принят"
  (let ((f (math-eval "sqrt(x^2)")))
    (isc-no (int-check (math-eval "x^2/2") f 'x))
    (assert-true (int-check (math-eval "x*abs(x)/2") f 'x))))

(deftest "int-check-sign/малое |f| при x < 0 (x/(2x+3)^7 слева от корня) — относительная сверка, подделка отвергается"
  (let ((f (math-eval "x/(4*x^2 + 12*x + 9)^(7/2)")))
    (isc-no (int-check (math-eval "1/(8*(9 + 12*x + 4*x^2)^3) - 1/(20*(9 + 12*x + 4*x^2)^(5/2))") f 'x))
    (assert-true (int-check '(* (+ 3 (* 2 x)) (+ (* 1/8 (^ (+ 3 (* 2 x)) -6)) (* -1/20 (^ (+ 3 (* 2 x)) -5))) (^ (abs (+ 3 (* 2 x))) -1)) f 'x))))

(deftest "int-check-sign/параметр a < 0: √(a x³)/(x − x³) — ответ верный лишь при a, x > 0 отвергается"
  (let ((f (math-eval "sqrt(a*x^3)/(-x^3 + x)")))
    (isc-no (int-check '(* 2 (^ a -1) (+ (* -1/2 (^ a 3/2) (atan (* (^ a -1/2) (^ (* a x) 1/2))))
                                         (* 1/2 (^ a 3/2) (atanh (* (^ a -1/2) (^ (* a x) 1/2))))))
                       f 'x))))

; --- верные ответы не теряются ---
(deftest "int-check-sign/верные ответы: ∫1/x = log x, ∫1/√x, ∫|x|"
  (assert-true (int-check '(log x) (math-eval "1/x") 'x))
  (assert-true (int-check (math-eval "2*sqrt(x)") (math-eval "1/sqrt(x)") 'x))
  (assert-true (int-check (math-eval "x*abs(x)/2") (math-eval "abs(x)") 'x)))

(deftest "int-check-sign/ступени: ∫(9x²+12x+4)^(−3/2) — ответ каскада со знаком"
  (let ((f (math-eval "(9*x^2 + 12*x + 4)^(-3/2)")) (F (integrate (math-eval "(9*x^2 + 12*x + 4)^(-3/2)") 'x)))
    (assert-true F)
    (assert-true (int-check F f 'x))))

; --- король-свойство ---
(deftest "int-check-sign/426: ∫₀¹ x^2024 (1 − x^2025)^2025 dx = 1/(2025·2026), не 0"
  (assert-equal (math-eval "integrate(x^2024*(1 - x^2025)^2025, x, 0, 1)") (math-eval "1/4102650")))

(deftest "int-check-sign/король-свойство на обычных: ∫₀¹ x⁴(1−x)⁴ = 1/630"
  (assert-equal (math-eval "integrate(x^4*(1 - x)^4, x, 0, 1)") (math-eval "1/630")))

; --- знак параметра: расхождение при a < 0 на всех точках набора — область допустимых знаков параметра (asin(x/a), ½(a²·asin(x/a) + x√(a²−x²))),
; не отказ: иначе отвергаются учебные ответы, которых требует integrate.lisp. Смешанные точки (часть сходится, часть нет) — отказ.
(deftest "int-check-sign/asin(x/a) для 1/√(a²−x²) — чистая зеркальность по знаку a, принимается"
  (assert-true (int-check (math-eval "asin(x/a)") (math-eval "1/sqrt(a^2 - x^2)") 'x)))
