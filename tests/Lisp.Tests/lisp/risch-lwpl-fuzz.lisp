; risch-lwpl-fuzz.lisp — подзадача П4 шага RISCH.LW.PL: подделки для W(u) и Li_s(u).
; Генератор lib/risch/lwpl-fuzz.lisp: чистая G с lambert_w/polylog (f = G′, детерминированное зерно) и смешанная
; f = G′ + N (N — заведомо неэлементарная). Чистые подделки: П2/П3 дают ответ (проверенный int-check) или #f,
; сертификата «неэлементарно» быть не должно; смешанные: ответа у П2/П3 нет (часть G′ + N не исчезает).
(load "lib/risch/lwpl-fuzz.lisp")

(define (lwplf-ans p)
  (let* ((f (car p)) (G (cadr p)))
    (if (contains-sym? G 'lambert_w)
        (try (rs-lambertw-integrate f 'x) (lambda (e) #f))
        (try (rs-polylog-integrate f 'x) (lambda (e) #f)))))

(deftest "risch-lwpl-fuzz: генератор — 60 подделок (30 W + 30 Li), детерминирован, f = G′"
  (let* ((fs (lwpl-fakes))
         (ws (filter (lambda (p) (contains-sym? (cadr p) 'lambert_w)) fs))
         (ls (filter (lambda (p) (contains-sym? (cadr p) 'polylog)) fs)))
    (assert-equal (length fs) 60)
    (assert-equal (length ws) 30)
    (assert-equal (length ls) 30)
    (assert-true (equal? fs (lwpl-fakes)))
    (for-each (lambda (p)
                (let ((f (car p)) (G (cadr p)))
                  (assert-equal (simplify (list '- f (diff 'x G))) 0)))
              fs)))

(deftest "risch-lwpl-fuzz: чистые подделки — П2/П3 дают ответ или #f, сертификата нет"
  (let ((fs (lwpl-fakes)) (answered 0))
    (for-each
     (lambda (p)
       (let* ((f (car p)) (F (lwplf-ans p)))
         (assert-true (or (equal? F #f)
                          (and (not (contains-sym? F 'integrate)) (int-check F f 'x))))
         (assert-true (not (equal? (risch-nonelementary? f 'x) #t)))
         (if F (set! answered (+ answered 1)))))
     fs)
    ; генератор должен реально попадать в классы П2/П3 (на 2026-12-20 — 20 из 60)
    (assert-true (>= answered 15))))

(deftest "risch-lwpl-fuzz: смешанные G′ + N — часть N не исчезает, П2/П3 не дают ответа"
  (let ((ms (lwpl-mixed-fakes)))
    (assert-equal (length ms) 12)
    (for-each
     (lambda (p)
       (let ((f (car p)) (G (cadr p)))
         (assert-true (not (equal? (simplify (list '- f (diff 'x G))) 0)))
         (assert-true (equal? (lwplf-ans p) #f))))
     ms)))

(deftest "risch-lwpl-fuzz: символьные показатели m/q — 14 подделок f = G′, сертификата нет"
  (let ((fs (lwpl-sym-fakes)))
    (assert-equal (length fs) 14)
    (assert-true (equal? fs (lwpl-sym-fakes)))
    (for-each
     (lambda (p)
       (let ((f (car p)) (G (cadr p)))
         (assert-true (and (not (equal? f 0)) (not (contains-sym? f 'diff))))
         (assert-true (or (contains-sym? G 'lambert_w) (contains-sym? G 'polylog)))
         (let* ((cc (capture-conditions (lambda () (risch-only f 'x))))
                (cs (cadr cc)))
           (assert-true (not (any? (lambda (c) (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary))) cs))))
         (assert-true (not (equal? (risch-nonelementary? f 'x) #t)))))
     fs)))
