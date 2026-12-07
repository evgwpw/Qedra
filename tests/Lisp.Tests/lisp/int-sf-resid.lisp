; SF.1: невзятый остаток частичного ответа идёт полным каскадом integrate (lib/integrate/api.lisp,
; int-resid-full/int-subst-integrals); сумма принимается только после int-check по исходной f.
; Глубина 1: остаток остатка не раскрывается; g = f не решается (защита от цикла).

(define (sfr-full f)
  (with-int-limit 120 (lambda () (integrate f 'x))))

(define (sfr-solved? F f)
  (and F (not (contains-sym? F 'integrate)) (int-check F f 'x)))

(deftest "SF.1: ∫eˣ/x² — остаток ∫eˣ/x взят полным каскадом, ответ −eˣ/x + Ei(x)"
  (let* ((f '(/ (exp x) (^ x 2)))
         (F (sfr-full f)))
    (assert-true (sfr-solved? F f))
    (assert-true (contains-sym? F 'Ei))
    (assert-equal (math-print F) "-exp(x)/x + Ei(x)")))

(deftest "SF.1: ∫cosh x/x² — остаток даёт Shi(x), форма каноническая"
  (let* ((f '(/ (cosh x) (^ x 2)))
         (F (sfr-full f)))
    (assert-true (sfr-solved? F f))
    (assert-true (contains-sym? F 'Shi))
    (assert-equal (math-print F) "-cosh(x)/x + Shi(x)")))

(deftest "SF.1: li-пример — ∫1/log x = li(x)"
  (let* ((f '(/ 1 (log x)))
         (F (sfr-full f)))
    (assert-true (sfr-solved? F f))
    (assert-equal (math-print F) "li(x)")))

(deftest "SF.1: подделка суммы отвергается int-check по исходной f"
  (let ((f '(/ (exp x) (^ x 2))))
    (assert-true (int-check '(+ (* -1 (/ (exp x) x)) (Ei x)) f 'x))
    (assert-equal (int-check '(+ (/ (exp x) x) (Ei x)) f 'x) #f)
    (assert-equal (int-check '(Ei x) f 'x) #f)))

(deftest "SF.1: остаток g = f не раскрывается полным каскадом (цикл); берёт его ступень SF.2 в анзаце (не рекурсия)"
  (let* ((f '(/ (exp x) x))
         (F (list '+ 1 (list 'integrate f 'x)))
         (G (integrate::int-ansatz-complete F f 'x)))
    (assert-equal (integrate::int-resid-full f f 'x) #f)
    (assert-true (not (contains-sym? G 'integrate)))
    (assert-true (int-check G f 'x))))
