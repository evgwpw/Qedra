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

; STEPS.LIMIT.2: бюджет Rubi в шагах — builtin call-with-limits внутри движка
(deftest "test-det: with-rubi-step-limit ставит шаги и часы-потолок и восстанавливает прежние"
  (rubi-warm-up)
  (let ((s0 rubi::rubi-step-limit) (i0 integrate::int-rubi-step-limit) (c0 integrate::int-rubi-time-ceiling))
    (assert-true (= 100000000 s0))   ; умолчание с 2026-12-10 — 100 млн шагов (решение пользователя)
    (assert-true (= 100000000 i0))   ; умолчание с 2026-12-03 — 100 млн шагов (решение пользователя)
    (assert-true (= 7000000 (with-rubi-step-limit 7000000 (lambda () rubi::rubi-step-limit))))
    (assert-true (= 7000000 (with-rubi-step-limit 7000000 (lambda () integrate::int-rubi-step-limit))))
    (assert-true (>= (with-rubi-step-limit 7000000 (lambda () rubi::rubi-time-limit)) 30))
    (assert-equal 'caught (try (with-rubi-step-limit 7000000 (lambda () (error "сбой"))) (lambda (e) 'caught)))
    (assert-equal s0 rubi::rubi-step-limit)
    (assert-equal i0 integrate::int-rubi-step-limit)
    (assert-equal c0 integrate::int-rubi-time-ceiling)))

(deftest "test-det: rubi-integrate-within-steps — малый бюджет шагов отказ, большой ответ, прежний бюджет восстановлен"
  (rubi-warm-up)
  (let ((e (math-read "sqrt((a+b*x)/(c+d*x))")) (t0 rubi::rubi-time-limit))
    (assert-true (not (rubi-integrate-within-steps e 'x 30 100000)))
    (assert-true (rubi-integrate-within-steps e 'x 30 100000000))
    (assert-true (= t0 rubi::rubi-time-limit))
    (assert-true (= 100000000 rubi::rubi-step-limit))))
