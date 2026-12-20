; int-precheck-cache.lisp — ответ предпроверки Риша передаётся в int-risch без повторного счёта.

(deftest "int-precheck-cache: полный ответ precheck используется int-risch и очищает кэш"
  (risch::rs-precheck-clear!)
  (let* ((e (integrate::int-norm '(* x (exp x))))
         (p (integrate::int-precheck e 'x)))
    (assert-true (not p))
    (assert-true (pair? risch::rs-precheck-cache))
    (let ((r (risch::int-risch e 'x 0)))
      (assert-true r)
      (assert-true (int-check r e 'x))
      (assert-true (not risch::rs-precheck-cache)))))
