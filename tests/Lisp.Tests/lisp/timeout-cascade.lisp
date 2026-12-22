; TIMEOUT.CASCADE: ограниченные и необязательные ступени каскада integrate (lib/integrate/api.lisp, core.lisp)

(deftest "timeout-cascade/1: int-capped — результат ступени, исчерпание даёт #f"
  (assert-equal (integrate::int-capped 5 (lambda () 7)) 7)
  (assert-equal (integrate::int-capped 0.02 (lambda () (let loop ((i 0)) (loop (+ i 1))))) #f))

(deftest "timeout-cascade/2: int-optional — без остатка по стене возвращает готовый ответ, не запуская ступень"
  (let ((old integrate::int-task-wall-end) (ran #f))
    (set! integrate::int-task-wall-end (clock-us))
    (let ((r (unwind-protect
               (integrate::int-optional 3 (lambda () (set! ran #t) 'new) 'old)
               (set! integrate::int-task-wall-end old))))
      (assert-equal r 'old)
      (assert-equal ran #f))))

(deftest "timeout-cascade/3: int-optional — есть время: результат ступени; исчерпание бюджета — готовый ответ"
  (let ((old integrate::int-task-wall-end))
    (set! integrate::int-task-wall-end (+ (clock-us) 20000000))
    (let ((r1 (unwind-protect (integrate::int-optional 3 (lambda () 'new) 'old) (set! integrate::int-task-wall-end old)))
          (r2 (begin (set! integrate::int-task-wall-end (+ (clock-us) 20000000))
                     (unwind-protect
                       (integrate::int-optional 0.3 (lambda () (let loop ((i 0)) (loop (+ i 1)))) 'old)
                       (set! integrate::int-task-wall-end old)))))
      (assert-equal r1 'new)
      (assert-equal r2 'old))))

(deftest "timeout-cascade/4: int-wall-left — вне задачи #f; внутри integrate граница ставится и снимается"
  (assert-equal (integrate::int-wall-left) #f)
  (assert-equal (integrate (list '^ 'x 2) 'x) '(* 1/3 (^ x 3)))
  (assert-equal (integrate::int-wall-left) #f))

(deftest "timeout-cascade/5: int-final-capped — обычный ответ проходит доводку"
  (let ((r (integrate::int-final-capped '(* 1/3 (^ x 3)) '(^ x 2) 'x)))
    (assert-equal r '(* 1/3 (^ x 3)))))
