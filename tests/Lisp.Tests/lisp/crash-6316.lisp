; CRASH.6316 — zero-test подставлял целые числа вместо символа E (число Эйлера в записи Rubi): E^(2·E^25·x) при E = 37 — степень с
; показателем в сотни цифр, вычисление в F# не прерывается (hebisch/6316: --json завершал процесс кодом 3, без --json — часы).
; Причина — в lib/zerotest.lisp (zt-point): символы E, %e исключены из подстановки. F# не менялся.
(define c6-fE '(/ (^ E (* 2 (^ E 25) x)) (^ x 2)))
(define c6-FE '(+ (* -1 (^ E (* 2 (^ E 25) x)) (^ x -1)) (* 2 (^ E 25) (Ei (* 2 (^ E 25) x)))))

(deftest "crash-6316/1: zero-test не подставляет целое вместо E, %e: ненулевая невязка с E^(2·E^25·x) — быстрый 'unknown, а не зависание"
  (let ((dfe (list '- (integrate::int-diff 'x c6-FE) (simplify c6-fE))))
    (assert-equal (zero-test dfe #f (list 'time 0.15) 'zero-only) 'unknown)
    (assert-equal (zero-test dfe #f) 'unknown)))

(deftest "crash-6316/2: int-check ответа Rubi с E^(2·E^25·x) заканчивается (был: часы в zero-test); верный ответ при e^25 в double не подтверждается (переполнение), но и неверный не принимается"
  (let ((r (int-check c6-FE c6-fE 'x)))
    (assert-true (or (equal? r #t) (equal? r #f))))
  (assert-true (not (int-check '(* -1 (^ E (* 2 (^ E 25) x)) (^ x -1)) c6-fE 'x))))

(deftest "crash-6316/3: подделка — zero-test по-прежнему подставляет точки вместо обычных переменных: x·y − y·x раскрывается, x − y не нуль"
  (assert-equal (zero-test '(- (* x y) (* y x)) #f) 'zero)
  (assert-equal (zero-test '(- x y) #f) 'nonzero))

; Сквозной вход (hebisch/6316, ответ за ≈ 7,5 с через Rubi, правильность проверена подстановкой e^25 → c с символьным c: int-check #t) —
; в тест не входит: > 1 с (категория Slow задаётся списком в F#); смотреть пилотом и `Lisp.exe --json` из research/integration-suites/cert-drop.tsv.
