; test.lisp — мини-фреймворк Lisp-тестов (Шаг 15b); грузится из prelude.lisp.
;
; (deftest "имя" тело...) — РЕГИСТРИРУЕТ тест в *tests*, не выполняя тела;
; запуск — (run-test "имя") или (run-tests). Файлы tests\lisp\*.lisp выполняются xUnit (LispFileTests.fs).

; Шаг 21h': register-test и assert-error-fn экспортируются, потому что на них раскрываются макросы deftest / assert-error
; (раскрытие компилируется в области имён вызывающего кода)
(module test
  (export deftest register-test run-test run-tests assert-equal assert-true assert-error assert-error-fn
          rubi-warm-up with-rubi-limit with-rubi-step-limit with-int-limit))

; список тестов: ((имя функция) ...), новые — в начале
(define *tests* '())

(define (register-test name f)
  (set! *tests* (cons (list name f) *tests*))
  name)

(defmacro (deftest name &rest body)
  `(register-test ,name (lambda () ,@body)))

; (run-test "имя") — выполнить тело теста; ошибка (assert-*) пробрасывается
(define (run-test-in name tests)
  (cond ((null? tests) (error "run-test: тест не найден:" name))
        ((equal? (car (car tests)) name) ((cadr (car tests))))
        (else (run-test-in name (cdr tests)))))
(define (run-test name) (run-test-in name *tests*))

; (run-tests) — выполнить все; печатает «ok/FAIL имя», возвращает число провалов
(define (run-tests-in tests failed)
  (if (null? tests)
      failed
      (let ((r (try (begin ((cadr (car tests))) #t)
                    (lambda (e) (error-message e)))))
        (if (equal? r #t)
            (begin (display "ok   ") (display (car (car tests))) (newline)
                   (run-tests-in (cdr tests) failed))
            (begin (display "FAIL ") (display (car (car tests))) (display ": ") (display r) (newline)
                   (run-tests-in (cdr tests) (+ failed 1)))))))
(define (run-tests) (run-tests-in (reverse *tests*) 0))

; (assert-equal факт ожидание) — structEqual; при неудаче — error с обоими значениями
; в s-записи и в инфиксной записи.
; Шаг D3b: для списочных значений — путь к первому различающемуся подвыражению
; ((2 1) — 2-й аргумент, его 1-й подаргумент) и печать обоих подвыражений там; если
; simplify разности = 0 — подсказка «равны по значению, другая форма»
(define (assert-first-diff a b path)
  (cond ((equal? a b) #f)
        ((and (pair? a) (pair? b) (= (length a) (length b)) (equal? (car a) (car b)))
         ; списки одной длины с одинаковой головой: спускаемся по аргументам
         (assert-first-diff-args (cdr a) (cdr b) 1 path))
        (#t (cons path (list a b)))))
(define (assert-first-diff-args as bs i path)
  (cond ((null? as) (cons path (list as bs)))
        (#t (let ((r (assert-first-diff (car as) (car bs) (append path (list i)))))
              (if r
                  r
                  (assert-first-diff-args (cdr as) (cdr bs) (+ i 1) path))))))
(define (assert-equal actual expected)
  (if (equal? actual expected)
      #t
      (let ((diff (if (and (pair? actual) (pair? expected))
                      (assert-first-diff actual expected '())
                      #f)))
        (error
         (string-append
          "assert-equal: получено " (to-string actual) " [" (math-print actual)
          "], ожидалось " (to-string expected) " [" (math-print expected) "]"
          (if diff
              (string-append "; первое различие в " (to-string (car diff))
                             ": получено " (to-string (cadr diff))
                             ", ожидалось " (to-string (caddr diff)))
              "")
          (let ((d (try (simplify (list '- actual expected)) (lambda (e) 'diff-err))))
            (cond ((equal? d 'diff-err) "")
                  ((and (number? d) (= d 0)) "; разность simplify = 0 — равны по значению, другая форма")
                  (#t ""))))))))

(define (assert-true x)
  (if x #t (error (string-append "assert-true: получено " (to-string x)))))

; (assert-error выражение) — выражение (НЕ вычисляется заранее) должно завершиться ошибкой
(define (assert-error-fn thunk)
  (if (try (begin (thunk) #f) (lambda (e) #t))
      #t
      (error "assert-error: ожидалась ошибка, но её не было")))
(defmacro (assert-error e)
  `(assert-error-fn (lambda () ,e)))

; TEST.DET: исход теста не должен зависеть от скорости машины. Загрузка правил Rubi входит в бюджет первого вызова
; (engine.lisp, rubi-integrate-1), поэтому тест «должен решить» сначала прогревает движок (rubi-warm-up), затем ставит
; большой бюджет. Умолчания движка не меняются; прежние значения восстанавливаются в unwind-protect.
;   (rubi-warm-up) — загрузка правил вне бюджета теста;
;   (with-rubi-limit секунды thunk) — прогрев и бюджет Rubi (rubi::rubi-time-limit и запасная ступень
;     integrate::int-rubi-time-limit);
;   (with-int-limit секунды thunk) — то же и бюджеты всего каскада integrate и его ступеней (Блейк, эвристики,
;     подстановки, анзац, Риш в смеси) — не меньше заданного (меньшие значения поднимаются, большие остаются).
(define (rubi-warm-up)
  (rubi-integrate 1 'x)
  #t)

(define (with-rubi-limit seconds thunk)
  (rubi-warm-up)
  (let ((old-r rubi::rubi-time-limit)
        (old-i integrate::int-rubi-time-limit))
    (unwind-protect
      (begin (set! rubi::rubi-time-limit (max old-r seconds))
             (set! integrate::int-rubi-time-limit (max old-i seconds))
             (thunk))
      (begin (set! rubi::rubi-time-limit old-r)
             (set! integrate::int-rubi-time-limit old-i)))))

; STEPS.LIMIT.2: (with-rubi-step-limit шаги thunk) — как with-rubi-limit, но бюджет Rubi в шагах (детерминированный, не зависит
; от нагрузки машины): rubi::rubi-step-limit и integrate::int-rubi-step-limit = шаги, часы-потолок — не меньше 5 × прежнего
; лимита и не меньше 30 с. Для тестов, которым нужна воспроизводимость исхода; значения восстанавливаются.
(define (with-rubi-step-limit steps thunk)
  (rubi-warm-up)
  (let ((old-r rubi::rubi-time-limit)
        (old-rs rubi::rubi-step-limit)
        (old-i integrate::int-rubi-time-limit)
        (old-is integrate::int-rubi-step-limit)
        (old-c integrate::int-rubi-time-ceiling))
    (unwind-protect
      (begin (set! rubi::rubi-time-limit (max 30 (* 5 old-r)))
             (set! rubi::rubi-step-limit steps)
             (set! integrate::int-rubi-step-limit steps)
             (set! integrate::int-rubi-time-ceiling (max 30 (* 5 old-i)))
             (thunk))
      (begin (set! rubi::rubi-time-limit old-r)
             (set! rubi::rubi-step-limit old-rs)
             (set! integrate::int-rubi-step-limit old-is)
             (set! integrate::int-rubi-time-ceiling old-c)))))

(define (with-int-limit seconds thunk)
  (math-eval "integrate(x, x)")   ; модули integrate и rubi загружены до чтения их переменных
  (rubi-warm-up)
  (let ((o1 integrate::int-time-limit) (o2 integrate::int-rubi-ne-time-limit)
        (o3 integrate::int-rubi-doubt-time-limit) (o4 integrate::int-rubi-nested-time-limit)
        (o5 integrate::int-ansatz-time-limit) (o6 integrate::int-blake-time-limit)
        (o7 integrate::int-heur-time-limit) (o8 integrate::int-subst-time-limit)
        (o9 integrate::int-dimensional-time-limit) (o10 integrate::int-rs-radical-time-limit)
        (o11 integrate::mx-time-limit))
    (unwind-protect
      (begin (if o1 (set! integrate::int-time-limit (max o1 seconds)))
             (set! integrate::int-rubi-ne-time-limit (max o2 seconds))
             (set! integrate::int-rubi-doubt-time-limit (max o3 seconds))
             (set! integrate::int-rubi-nested-time-limit (max o4 seconds))
             (set! integrate::int-ansatz-time-limit (max o5 seconds))
             (set! integrate::int-blake-time-limit (max o6 seconds))
             (set! integrate::int-heur-time-limit (max o7 seconds))
             (set! integrate::int-subst-time-limit (max o8 seconds))
             (set! integrate::int-dimensional-time-limit (max o9 seconds))
             (set! integrate::int-rs-radical-time-limit (max o10 seconds))
             (set! integrate::mx-time-limit (max o11 seconds))
             (with-rubi-limit seconds thunk))
      (begin (set! integrate::int-time-limit o1)
             (set! integrate::int-rubi-ne-time-limit o2)
             (set! integrate::int-rubi-doubt-time-limit o3)
             (set! integrate::int-rubi-nested-time-limit o4)
             (set! integrate::int-ansatz-time-limit o5)
             (set! integrate::int-blake-time-limit o6)
             (set! integrate::int-heur-time-limit o7)
             (set! integrate::int-subst-time-limit o8)
             (set! integrate::int-dimensional-time-limit o9)
             (set! integrate::int-rs-radical-time-limit o10)
             (set! integrate::mx-time-limit o11)))))

