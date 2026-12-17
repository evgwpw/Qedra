; risch_only(f, x) — только Риш для прогона по корпусу стенда (RISCH.NE.AUDIT, driver.lisp).
; Исход Риша формой integrate: ответ; сертификат — только с невычисленной формой ровно этого интеграла; иначе — без условий.

(define (nft-ro s)
  (let ((cc (capture-conditions (lambda () (math-eval (string-append "risch_only(" s ", x)"))))))
    (list (car cc) (map car (filter pair? (cadr cc))))))
(deftest "risch-only: ответ, неэлементарный (условие для той же формы), частичный, «не знаю» без условий"
  (let ((r (nft-ro "exp(x^2)")))
    (assert-equal (car r) '(integrate (exp (^ x 2)) x))
    (assert-true (member? '(risch-nonelementary (integrate (exp (^ x 2)) x)) (cadr r))))
  (let ((r (nft-ro "log(x)/x")))
    (assert-true (not (contains-sym? (car r) 'integrate)))
    (assert-true (not (any? (lambda (c) (equal? (car c) 'risch-nonelementary)) (cadr r)))))
  (let ((r (nft-ro "exp(x)/x^2")))
    (assert-true (contains-sym? (car r) 'integrate))
    (assert-true (any? (lambda (c) (equal? (car c) 'risch-nonelementary)) (cadr r))))
  (let ((r (nft-ro "sqrt(x^3+1)")))
    (assert-equal (car (car r)) 'integrate)
    (assert-equal (cadr r) '())))
