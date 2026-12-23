; SPEED.CASCADE: потолки ступеней в работе и лишняя работа каскада (lib/integrate/api.lisp)

(define sc-blake "(x^2-2*x-1)*(x^2+2*x-1)/(x^4+x^3+2*x^2-x+1)/(x^5-x)^(1/3)")   ; blake/1559, r251 (TIMEOUT)

(deftest "speed-cascade/1: уточнение Rubi — 1 с работы (было 3), число шагов Rubi следует за лимитом"
  (assert-equal integrate::int-rubi-doubt-time-limit 1)
  (assert-equal (integrate::int-rubi-steps-for integrate::int-rubi-doubt-time-limit)
                (/ integrate::int-rubi-step-limit integrate::int-rubi-time-limit)))

(deftest "speed-cascade/2: запасной Rubi — потолок в работе 4/3 лимита; нулевой лимит — #f детерминированно"
  (let ((f (math-read "x*sin(x)")))
    (rubi-integrate 1 'x)   ; прогрев: загрузка правил в потолок не входит (холодный вызов идёт без него)
    (assert-true (rubi::rubi-rules-loaded?))
    (assert-equal (* integrate::int-rubi-cap-factor integrate::int-rubi-time-limit) 8)
    ; ответ в потолке тот же, что без потолка
    (assert-equal (integrate::int-rubi-capped f 'x 6) (integrate::int-rubi-call f 'x 6))
    (assert-equal (integrate::int-rubi-capped f 'x 0) #f)))

(deftest "speed-cascade/3: heur — потолок всей ступени 5/4 лимита ветки; нулевой лимит — #f"
  (assert-equal (* integrate::int-heur-cap-factor integrate::int-heur-time-limit) 10)
  (let ((old integrate::int-heur-time-limit))
    (set! integrate::int-heur-time-limit 0)
    (let ((r (unwind-protect (integrate::int-heur-capped (math-read "exp(2*asinh(x))") 'x)
               (set! integrate::int-heur-time-limit old))))
      (assert-equal r #f))))

(deftest "speed-cascade/4: предпроверка Риша — завершённая без вердикта запоминается на задачу, вне задачи — нет"
  (let* ((f (math-read "x*exp(x)")) (n (integrate::int-norm f)))
    ; вне рамки задачи памяти нет
    (assert-equal (integrate::int-precheck n 'x) #f)
    (assert-equal integrate::int-precheck-memo #f)
    ; в рамке: первый вызов считает и запоминает, второй возвращает #f и тот же кэш ответа Риша без пересчёта
    (integrate::int-task-budget
     (lambda ()
       (assert-equal (integrate::int-precheck n 'x) #f)
       (assert-true (pair? integrate::int-precheck-memo))
       (let ((cache risch::rs-precheck-cache))
         (assert-true (pair? cache))
         (risch::rs-precheck-clear!)
         (assert-equal (integrate::int-precheck n 'x) #f)
         (assert-equal risch::rs-precheck-cache cache))
       ; другая форма память не использует
       (let ((m (math-read "x*exp(x)+1")))
         (integrate::int-precheck (integrate::int-norm m) 'x)
         (assert-equal (cadr integrate::int-precheck-memo) 'x)
         (assert-equal (car integrate::int-precheck-memo) (integrate::int-norm m)))))
    ; конец задачи память сбрасывает
    (assert-equal integrate::int-precheck-memo #f)))

(deftest "speed-cascade/5: ответ тот же с памятью предпроверки и без (путь integrate по одной задаче дважды)"
  (let* ((f (math-read "x*exp(x)"))
         (r1 (integrate f 'x))
         (r2 (integrate f 'x)))
    (assert-equal r1 r2)
    (assert-true (int-check r1 f 'x))))

; Потолок часов прохода (6 с) в тесте поднят: на Debug (≈ 5 раз медленнее) ответ за 2,7 с Release не помещается; работа (8) не меняется,
; она от сборки не зависит
(deftest "speed-cascade/6: проход Блейка — только для формы bk-applicable?, ответ проверен, нулевая работа — #f"
  (assert-equal (integrate::int-order-blake (math-read "1/(1+x^2)") 'x) #f)
  (let* ((f (math-eval sc-blake))
         (old-wall integrate::int-order-blake-wall)
         (r (begin (set! integrate::int-order-blake-wall 120)
                   (unwind-protect (integrate::int-order-blake f 'x)
                     (set! integrate::int-order-blake-wall old-wall)))))
    (assert-true (pair? r))
    (assert-true (int-check r f 'x))
    (let ((old integrate::int-order-blake-work))
      (set! integrate::int-order-blake-work 0)
      (let ((z (unwind-protect (integrate::int-order-blake f 'x)
                 (set! integrate::int-order-blake-work old))))
        (assert-equal z #f)))))

(deftest "speed-cascade/7: холодный старт — уточнение получает 3 с, пока правила Rubi не загружены (int-refine-secs)"
  (let ((old rubi::*rubi-loaded*))
    (set! rubi::*rubi-loaded* #f)
    (let ((cold (unwind-protect (integrate::int-refine-secs) (set! rubi::*rubi-loaded* old))))
      (assert-equal cold 3)))
  (if rubi::*rubi-loaded* (assert-equal (integrate::int-refine-secs) 1)))
