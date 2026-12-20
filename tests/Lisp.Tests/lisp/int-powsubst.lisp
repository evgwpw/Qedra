; int-powsubst.lisp — INT.UNINT.2a (A1): подстановка x = t^q для дробных степеней x.
; Ответы проверяются int-check; неэлементарность переносится с t на x (доказательство Риша по t).

(deftest "int-powsubst: sqrt(x) и x^(1/3) — элементарные ответы"
  (conditions-clear)
  (let* ((f1 (math-read "sqrt(x)")) (F1 (integrate f1 'x))
         (f2 (math-read "x^(1/3)")) (F2 (integrate f2 'x)))
    (assert-true (not (contains-sym? F1 'integrate)))
    (assert-true (int-check F1 f1 'x))
    (assert-true (not (contains-sym? F2 'integrate)))
    (assert-true (int-check F2 f2 'x))))

(deftest "int-powsubst: элементарные с sqrt(x) — ответ, а не сертификат"
  (conditions-clear)
  (let* ((f1 (math-read "sqrt(x)*log(x)")) (F1 (integrate f1 'x))
         (f2 (math-read "1/(sqrt(x)*(1+x))")) (F2 (integrate f2 'x)))
    (assert-true (not (contains-sym? F1 'integrate)))
    (assert-true (int-check F1 f1 'x))
    (assert-true (not (risch::rs-ne-known? (integrate::int-norm f1) 'x)))
    (assert-true (not (contains-sym? F2 'integrate)))
    (assert-true (int-check F2 f2 'x))
    (assert-true (not (risch::rs-ne-known? (integrate::int-norm f2) 'x)))))

(deftest "int-powsubst: 1/(sqrt(x)*(a+b*log(x)^3)) — сертификат неэлементарности"
  (conditions-clear)
  (let* ((f (integrate::int-norm (math-read "1/(sqrt(x)*(a + b*log(x)^3))")))
         (r (integrate f 'x)))
    (assert-true (contains-sym? r 'integrate))
    (assert-true (risch::rs-ne-known? f 'x))
    (assert-true (any? (lambda (c) (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary)))
                       (conditions)))))

(deftest "int-powsubst: дробно-линейный радикал sqrt((1+x)/(1-x)) — ответ"
  (conditions-clear)
  (let* ((f1 (math-read "sqrt((1+x)/(1-x))")) (F1 (integrate f1 'x)))
    (assert-true (not (contains-sym? F1 'integrate)))
    (assert-true (int-check F1 f1 'x)))
  (conditions-clear)
  (let* ((f2 (math-read "1/((1+x)*sqrt((1+x)/(1-x)))")) (F2 (integrate f2 'x)))
    (assert-true (not (contains-sym? F2 'integrate)))
    (assert-true (int-check F2 f2 'x))))

(deftest "int-powsubst: линейный радикал sqrt(1+x) — ответ, условие b≠0 и сертификат"
  (conditions-clear)
  (let* ((f1 (math-read "sqrt(1+x)")) (F1 (integrate f1 'x)))
    (assert-true (not (contains-sym? F1 'integrate)))
    (assert-true (int-check F1 f1 'x)))
  (conditions-clear)
  (let* ((f2 (math-read "1/(sqrt(c+d*x)*(a+b*x))")) (F2 (integrate f2 'x)))
    (assert-true (not (contains-sym? F2 'integrate)))
    (assert-true (int-check F2 f2 'x))
    (assert-true (any? (lambda (c) (equal? (car (car c)) '/=)) (conditions))))
  (conditions-clear)
  (let* ((f3 (integrate::int-norm (math-read "1/(sqrt(1+x)*(a+b*log(1+x)^3))")))
         (r (integrate f3 'x)))
    (assert-true (contains-sym? r 'integrate))
    (assert-true (risch::rs-ne-known? f3 'x))
    (assert-true (any? (lambda (c) (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary)))
                       (conditions)))))
