; TOGETHER.PRE: сумма дробей, у которой форма с общим знаменателем проще (integrate/core.lisp — int-together-pre),
; интегрируется как одна дробь (mit_bee_official/228: знаменатель степени 2020, раньше apart 8,5 с и отказ).

; ответ сверяется ТОЧНО (together от F′ − f = 0): int-check в двойной точности переполняется на x^2020
(deftest "together-pre/1: mit_bee_official/228 — сумма дробей = 2020·x^2019/(x^2020 − 1): шаг берёт её одной дробью, ответ log"
  (let* ((f (math-eval "1/(x - 1) + sum((k + 1)*x^k, k, 0, 2018)/sum(x^k, k, 0, 2019)"))
         (r (integrate::int-together-pre f 'x 0)))
    (assert-true (pair? r))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-equal (together (list '+ (diff 'x r) (list '* -1 f))) 0)))

(deftest "together-pre/2: int-together-pre берёт только сократимую сумму (меньше узлов), иначе #f"
  (assert-true (not (integrate::int-together-pre (math-eval "1/x + 1/(x + 1) + 1/(x^2 + 1)") 'x 0)))
  (assert-true (not (integrate::int-together-pre (math-eval "x^2 + 1/x") 'x 0)))
  (assert-true (integrate::int-together-pre (math-eval "1/(x^2 - 1) + x/(x^2 - 1) - 1/(x - 1)*x/(x + 1)") 'x 0)))

(deftest "together-pre/3: обычные суммы дробей — прежние ответы (log·log·atan, без сокращения и с ним)"
  (let* ((f (math-eval "1/x + 1/(x + 1) + 1/(x^2 + 1)")) (r (integrate f 'x)))
    (assert-true (int-check r f 'x)))
  (let* ((f (math-eval "1/(x^2 - 1) + 1/(x - 1) - x/(x^2 - 1)")) (r (integrate f 'x)))
    (assert-true (int-check r f 'x))))
