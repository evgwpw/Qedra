; TEST.DET: помощники lib/test.lisp — исход теста не зависит от скорости машины.
; Бюджет поднимается (не опускается) на время вызова и восстанавливается, в том числе после ошибки.

(deftest "test-det: with-rubi-limit поднимает бюджет Rubi и восстанавливает прежний"
  (rubi-warm-up)
  (let ((r0 rubi::rubi-time-limit) (i0 integrate::int-rubi-time-limit))
    (assert-true (= 120 (with-rubi-limit 120 (lambda () rubi::rubi-time-limit))))
    (assert-true (= 120 (with-rubi-limit 120 (lambda () integrate::int-rubi-time-limit))))
    ; меньшее значение бюджет не снижает
    (assert-true (= r0 (with-rubi-limit 0.5 (lambda () rubi::rubi-time-limit))))
    (assert-true (= r0 rubi::rubi-time-limit))
    (assert-true (= i0 integrate::int-rubi-time-limit))))

(deftest "test-det: with-int-limit — каскад и ступени, восстановление после ошибки"
  (rubi-warm-up)
  (math-eval "integrate(x, x)")
  (let ((c0 integrate::int-time-limit) (b0 integrate::int-blake-time-limit) (r0 rubi::rubi-time-limit))
    (assert-true (every? (lambda (v) (= v 120))
                         (with-int-limit 120 (lambda () (list integrate::int-time-limit integrate::int-blake-time-limit rubi::rubi-time-limit)))))
    (assert-equal 'caught (try (with-int-limit 120 (lambda () (error "сбой"))) (lambda (e) 'caught)))
    (assert-true (= c0 integrate::int-time-limit))
    (assert-true (= b0 integrate::int-blake-time-limit))
    (assert-true (= r0 rubi::rubi-time-limit))))
