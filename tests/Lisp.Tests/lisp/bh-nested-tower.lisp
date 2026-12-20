; BH.CLASSES: башня радикалов над кривой рода 0 (lib/integrate/nested.lisp, nb-tower) — внутренний радикал (линейный или √ квадратичного
; с рациональной точкой: подстановки Эйлера) параметризуется, внешний становится радикалом от рациональной функции параметра.
; Эталоны — задачи набора blake (ответы набора сверяются int-check), подделки ответа — отвергаются проверкой.

; бюджет ступени поднят на время вызова: на медленной машине CI 8 с не хватало (bh-nested-tower/4, r180) — тест проверяет метод, не скорость
(define (bt-direct s)
  (let ((old integrate::int-nested-time-limit))
    (set! integrate::int-nested-time-limit 120)
    (unwind-protect (int-nested-subst (math-eval s) 'x)
                    (set! integrate::int-nested-time-limit old))))
(define (bt-ok? s)
  (let ((F (bt-direct s)) (f (math-eval s)))
    (and F (not (contains-sym? F 'integrate)) (int-check F f 'x))))

(deftest "bh-nested-tower/1: blake/1499 — √(1+√(x²+1))/(x+√(x²+1)), старший коэффициент — квадрат (w = x + √(x²+1)); эталон набора"
  (let ((f (math-eval "(1+(x^2+1)^(1/2))^(1/2)/(x+(x^2+1)^(1/2))"))
        (ref (math-eval "2/15*x*(3*x^2+11)/(1+(x^2+1)^(1/2))^(1/2)-2/15*(3*x^2+1)*(1+(x^2+1)^(1/2))^(1/2)+(x^2+1)^(1/2)*(8/15*x/(1+(x^2+1)^(1/2))^(1/2)-2/15*(1+(x^2+1)^(1/2))^(1/2))")))
    (assert-true (int-check ref f 'x))
    (assert-true (bt-ok? "(1+(x^2+1)^(1/2))^(1/2)/(x+(x^2+1)^(1/2))"))))

(deftest "bh-nested-tower/2: blake/1603 — 1/√(b+√(a·x²+b²)), свободный член — квадрат (параметры a, b)"
  (assert-true (bt-ok? "1/(b+(a*x^2+b^2)^(1/2))^(1/2)")))

(deftest "bh-nested-tower/3: рациональный корень квадратичного 2x²−2 (ни старший, ни свободный не квадраты): w = √Q/(x − 1)"
  (assert-true (bt-ok? "((x-1)*(2*x^2-2)^(1/2))^(1/2)"))
  (assert-true (bt-ok? "1/((x+1)*(2*x^2-2)^(1/2))^(1/2)")))

(deftest "bh-nested-tower/3b: дробно-линейное основание и башня глубины 3 — blake/3072 x/√(1−√(1−√(1−1/x)))"
  (assert-true (bt-ok? "x/(1-(1-(1-1/x)^(1/2))^(1/2))^(1/2)")))

(deftest "bh-nested-tower/4: blake/2135 — линейный внутренний, внешнее основание x + √(1+x) (не вида a + b·w)"
  (assert-true (bt-ok? "x/(x+(x+(1+x)^(1/2))^(1/2))")))

(deftest "bh-nested-tower/5: 2x²+3 — ни старший, ни свободный коэффициент не квадраты, корней в ℚ нет: подстановки нет, отказ"
  (assert-true (not (bt-direct "(1+(2*x^2+3)^(1/2))^(1/2)"))))

(deftest "bh-nested-tower/6: подделки ответа нового вида отвергаются int-check"
  (let* ((s "1/(b+(a*x^2+b^2)^(1/2))^(1/2)") (f (math-eval s)) (F (bt-direct s)))
    (assert-true (pair? F))
    (assert-true (not (int-check (list '* 2 F) f 'x)))
    (assert-true (not (int-check (list '+ F 'x) f 'x)))
    (assert-true (not (int-check (replace-expr F 'x (list '+ 'x 1)) f 'x)))))
