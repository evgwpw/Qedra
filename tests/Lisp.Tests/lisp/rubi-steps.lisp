; RUBI.STEPS — ответ Rubi в журнале шагов цепочкой срабатываний правил (int-rubi-call, integrate/api.lisp): на каждое правило
; шаг rubi-step с id «Rubi <раздел> #N», «до» — (int/dx подынтегральное), «после» — результат правила; без отказавших правил
; (rubi-no-rule/unknown), без отвергнутых проверкой ответов и без внутренних проверок движка (differentiation). Без журнала —
; прямой вызов (int-rubi-call-raw).

(define (rs-collect sts)
  (apply append (map (lambda (st) (append (if (equal? (nth st 0) 'rubi-step) (list st) '()) (rs-collect (nth st 6)))) sts)))
(define (rs-steps thunk lvl) (let ((r (capture-step-log thunk lvl))) (list (car r) (cadr r))))
(define (rs-same-value? A B pt)
  (let ((d (eval-num (subst pt (list '- A B)))))
    (and (number? (num-abs d)) (< (num-abs d) 1e-8))))
(define (rs-id? s) (and (string? s) (> (string-length s) 5) (equal? (substring s 0 5) "Rubi ") (string-contains? s " #")))
(define (rs-all-ids? l) (every? (lambda (st) (rs-id? (nth st 1))) l))
(define (rs-no-failed? l)
  (every? (lambda (st) (not (member? (nth st 4) '(rubi-no-rule unknown unintegrable rubi-eval-error)))) l))
(define (rs-no-diff? sts)
  (let loop ((l sts))
    (every? (lambda (st) (and (not (equal? (nth st 0) 'differentiation)) (loop (nth st 6)))) l)))

(deftest "rubi-steps/1/sqrt(x^3+a x+b): цепочка правил, id у каждого, последний «стало» = ответ"
  (let* ((r (rs-steps (lambda () (math-eval "integrate(1/sqrt(x^3+a*x+b), x)")) 'full))
         (rules (rs-collect (cadr r)))
         (ans (car r)))
    (assert-true (> (length rules) 1))
    (assert-true (rs-all-ids? rules))
    (assert-true (rs-no-failed? rules))
    ; первое правило цепочки доказанного ответа — корень: его «стало» и есть ответ integrate
    ; (запись разная — ответ ещё упрощается и приводится к вещественной форме, — значения при a = 1, b = 2 совпадают)
    (assert-true (rs-same-value? (nth (car rules) 4) ans '((a 1) (b 2) (x 3/2))))
    (assert-true (rs-same-value? (nth (car rules) 4) ans '((a 1) (b 2) (x 3))))
    ; листовое правило — эллиптический интеграл
    (assert-true (contains-sym? (nth (car (reverse rules)) 4) 'elliptic-f))))

(deftest "rubi-steps/1/sqrt(x^3+a x+b): подпись шага после доказательства — Трагер, не Риш"
  (conditions-clear)
  (let* ((r (rs-steps (lambda () (math-eval "integrate(1/sqrt(x^3+a*x+b), x)")) 'full))
         (txt (steps-text (cadr r) #f 'ru)))
    (assert-true (string-contains? txt "элементарной первообразной нет (Трагер) → ответ через спецфункции (Rubi)"))
    (assert-true (not (string-contains? txt "(Риш)")))))

; brief остаётся коротким (инвариант ≤ 15 строк, integrate-steps.lisp): цепочка правил — только в full/trace
(deftest "rubi-steps/в brief шаги правил не показываются"
  (let* ((r (rs-steps (lambda () (math-eval "integrate(1/sqrt(x^3+a*x+b), x)")) 'brief))
         (rules (rs-collect (cadr r))))
    (assert-equal 0 (length rules))))

(deftest "rubi-steps/x^2*sqrt(1-x^2): шагов > 1, без внутренних проверок, ответ = «стало» корня"
  (let* ((r (rs-steps (lambda () (math-eval "integrate(x^2*sqrt(1-x^2), x)")) 'full))
         (rules (rs-collect (cadr r))))
    (assert-true (> (length rules) 1))
    (assert-true (rs-all-ids? rules))
    (assert-true (rs-no-failed? rules))
    (assert-true (rs-no-diff? (filter (lambda (st) (equal? (nth st 0) 'rubi)) (cadr r))))))

; маршрут 3.2.1 (задача 240 корпуса): 3.2.1 #19 → 3.1.4 #29 → 3.1.5 #28 → … → 3.3 #3 (docs/rubi-deviations.md, RUBI-35)
(deftest "rubi-steps/(A+B log(e (a+b x)/(c+d x)))^2/(f+g x)^3: цепочка 3.2.1 #19 … 3.3 #3, ответ без журнала тот же"
  (let* ((f (math-read "(A+B*log(e*(a+b*x)/(c+d*x)))^2/(f+g*x)^3"))
         (r (capture-step-log (lambda () (integrate::int-rubi-call f 'x 20))))
         (ans (car r))
         (rules (rs-collect (cadr r)))
         (ids (map (lambda (st) (nth st 1)) rules)))
    (assert-true ans)
    (assert-true (> (length rules) 5))
    (assert-true (rs-all-ids? rules))
    (assert-true (rs-no-failed? rules))
    (assert-equal "Rubi 3.2.1 #19" (car ids))
    (assert-true (member? "Rubi 3.1.4 #29" ids))
    (assert-true (member? "Rubi 3.1.5 #28" ids))
    (assert-true (member? "Rubi 3.3 #3" ids))
    (assert-true (equal? (nth (car rules) 4) ans))
    ; журнал выключен: прямой вызов, тот же ответ
    (assert-true (not (step-log-enabled?)))
    (assert-true (equal? (integrate::int-rubi-call f 'x 20) ans))))

(deftest "rubi-steps/цепочка длиннее предела сжимается в одну запись rubi-omitted"
  (let ((old integrate::int-rubi-steps-cap))
    (set! integrate::int-rubi-steps-cap 3)
    (unwind-protect
        (let* ((f (math-read "(A+B*log(e*(a+b*x)/(c+d*x)))^2/(f+g*x)^3"))
               (r (capture-step-log (lambda () (integrate::int-rubi-call f 'x 20))))
               (rules (rs-collect (cadr r)))
               (om (filter (lambda (st) (equal? (nth st 0) 'rubi-omitted)) (cadr r))))
          (assert-equal 3 (length rules))
          (assert-equal 1 (length om))
          (assert-true (string-contains? (nth (car om) 2) "#")))
      (set! integrate::int-rubi-steps-cap old))))
