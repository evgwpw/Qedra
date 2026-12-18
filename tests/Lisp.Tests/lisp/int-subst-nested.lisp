; INT.SUBST.1: ступень «вложенный радикал от линейного» (lib/integrate/nested.lisp): t = (a + b·(c+dx)^(1/m))^(1/n)
; делает подынтегральное рациональным по t. Эталоны: independent/bondarenko/11, blake/2177 и свои; подделки — не ответ.

(define sn-bond "x/(x+sqrt(1-sqrt(x+1)))")
(define sn-blake "sqrt(1+x)*(x^4-1)*sqrt(1+sqrt(1+x))/(x^4+1)")

(define (sn-solved? s)                    ; «должен решить»: большой бюджет, исход не зависит от скорости машины
  (let* ((f (math-eval s))
         (F (with-int-limit 120 (lambda () (math-eval (string-append "integrate(" s ", x)"))))))
    (and (not (contains-sym? F 'integrate)) (int-check F f 'x))))

(define (sn-direct s)                     ; сама ступень: F или #f
  (int-nested-subst (math-eval s) 'x))

(deftest "int-subst-nested/1: independent/bondarenko/11 — ступень берёт, ответ проходит int-check; эталон из разбора тоже"
  (let* ((f (math-eval sn-bond))
         (F (sn-direct sn-bond))
         (ref (math-read "x - 4*sqrt(1-sqrt(x+1)) + 8/sqrt(5)*atanh((1+2*sqrt(1-sqrt(x+1)))/sqrt(5))")))
    (assert-true (pair? F))
    (assert-true (not (contains-sym? F 'integrate)))
    (assert-true (int-check F f 'x))
    (assert-true (int-check ref f 'x))))

(deftest "int-subst-nested/2: bondarenko/11 через integrate — без невычисленного интеграла"
  (assert-true (sn-solved? sn-bond)))

(deftest "int-subst-nested/3: blake/2177 — полиномиальная часть и сумма по корням x⁴ = −1, int-check"
  (let* ((f (math-eval sn-blake)) (F (sn-direct sn-blake)))
    (assert-true (pair? F))
    (assert-true (int-check F f 'x))))

(deftest "int-subst-nested/4: √(1+√x)/x и 1/(x√(1+√x))"
  (assert-true (sn-solved? "sqrt(1+sqrt(x))/x"))
  (assert-true (sn-solved? "1/(x*sqrt(1+sqrt(x)))")))

(deftest "int-subst-nested/5: кубический радикал внутри квадратного — (1+(2x+1)^(1/3))^(1/2)"
  (assert-true (sn-solved? "sqrt(1+(2*x+1)^(1/3))"))
  (assert-true (sn-solved? "1/sqrt(1+(2*x+1)^(1/3))")))

(deftest "int-subst-nested/6: внутренний радикал x^(1/3) и внутренний радикал снаружи"
  (assert-true (sn-solved? "x/sqrt(1+x^(1/3))"))
  (assert-true (sn-solved? "sqrt(x)*sqrt(1+sqrt(x))")))

(deftest "int-subst-nested/7: параметры a, b — √(a+b√x)/x"
  (assert-true (sn-solved? "sqrt(a+b*sqrt(x))/x")))

(deftest "int-subst-nested/8: отрицательный d и дробный показатель снаружи — (2 − √(5−x))^(3/2)"
  (assert-true (sn-solved? "(2-sqrt(5-x))^(3/2)")))

(deftest "int-subst-nested/9: подделки формы — ступень отказывает, не отвечает"
  ; два разных основания радикалов (x и x+1) — единой подстановки нет
  (assert-true (not (sn-direct "sqrt(1+sqrt(x))*sqrt(1+x)")))
  ; x вне радикала внутри основания: t = N не рационализирует; с BH.CLASSES такую башню берёт параметризация внутреннего
  ; радикала (w = √(x+1), nb-tower) — ответ обязан пройти int-check
  (assert-true (let ((F (sn-direct "sqrt(x+sqrt(x+1))"))) (and F (int-check F (math-eval "sqrt(x+sqrt(x+1))") 'x))))
  ; не радикальная голова (exp): форма отвергается без перебора
  (assert-true (not (sn-direct "sqrt(1+sqrt(x))*exp(x)")))
  ; радикал без вложенного — ступень не применима
  (assert-true (not (integrate::nb-applicable? (math-eval "sqrt(1+x)/x") 'x))))

(deftest "int-subst-nested/10: подделка ответа — неверная первообразная bondarenko/11 не проходит int-check"
  (let ((f (math-eval sn-bond))
        (bad (math-read "x - 4*sqrt(1-sqrt(x+1)) + 4/sqrt(5)*atanh((1+2*sqrt(1-sqrt(x+1)))/sqrt(5))")))
    (assert-true (not (int-check bad f 'x)))))
