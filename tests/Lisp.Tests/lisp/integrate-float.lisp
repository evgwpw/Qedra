; Инвариант точности ответа: ответ интегратора не должен содержать машинных double.
; Float попадает в ответ, когда константа правой части правила посчитана численно
; (2.8853900817779268 вместо 2/ln 2, 0.5 вместо 1/2, 2.718281828459045 вместо e):
; ответ теряет точность, ломает int-check на длинных выражениях и не переводится в Lean (float — не ℝ-число).
; Проверка идёт по дереву (тип числа), а не по строке печати: так ловятся и скрытые 1.0*%i.

(define (if-float? e)
  (cond ((number? e) (equal? (type-of e) 'float))
        ((pair? e) (any? if-float? e))
        (else #f)))

; ответы обоих путей: каскад integrate и вход математического языка integrate_rubi
(define (if-exact src)
  (let ((e (math-read src)))
    (assert-true (not (if-float? (integrate e 'x))))
    (assert-true (not (if-float? (rubi-integrate-form e 'x))))))

(deftest "float: ответы integrate и integrate_rubi без машинных double"
  (if-exact "2^x/(-4^x*b + a)")            ; 2F1-ответ, бывший 1.4426950408889634*2^x*...
  (if-exact "1/(1+exp(x))")
  (if-exact "x*exp(x)")
  (if-exact "cos(a + b*x)^4/x")
  (if-exact "exp(-atan(a*x))/(a^2*c*x^2 + c)^(3/2)")
  (if-exact "sin(a + b*x)^3/(c + d*x)^2"))
