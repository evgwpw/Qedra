; RUBI.DET: результат Rubi не зависит от истории процесса — правила всех глав грузятся целиком перед первым
; применением (раньше алгебраический вход видел только главы 1.*, и ответ зависел от прогрева неалгебраическим входом).
(load (string-append lib-dir "rubi/utils.lisp"))
(load (string-append lib-dir "rubi/engine.lisp"))

(define (rdet-fresh)
  (set! rubi::*rubi-rules* '())
  (set! rubi::*rubi-ord* 0)
  (set! rubi::*rubi-loaded* #f)
  (set! rubi::*rubi-stage* 0)
  (set! rubi::*rubi-bodies* (make-hash))
  (set! rubi::*rubi-bodies-loaded* (make-hash)))

(define (rdet-solve src)
  (let* ((e (math-read src)) (r (rubi-integrate-within e 'x 20)))
    (assert-true (not (equal? r #f)))
    ; int-check: производная ответа совпадает с подынтегральным в контрольных точках
    (assert-true (rubi::rubi-int-check r e 'x))
    r))

(define rdet-big "(1+x^2)*sqrt(x^2+sqrt(1+x^4))/((x^2-1)*sqrt(1+x^4))")

(deftest "rubi-det: после сброса загружены все главы (stage 2), а не только 1.*"
  (rdet-fresh)
  (rubi::rubi-ensure)
  (assert-equal 2 rubi::*rubi-stage*)
  (assert-true (> (length rubi::*rubi-rules*) 5000)))

(deftest "rubi-det: Rubi 9.3 #24 берётся в свежем состоянии, ответ равен ответу после прогрева"
  (rdet-fresh)
  (let ((r1 (rdet-solve rdet-big)))
    (rdet-fresh)
    (rubi-integrate-within (math-read "sin(x)*exp(x)") 'x 20)
    (assert-equal r1 (rdet-solve rdet-big))))

(deftest "rubi-det: алгебраические входы, которые брались только после полной загрузки"
  (rdet-fresh)
  (for-each rdet-solve
            '("1/sqrt(x^(2 - n)*(a + b*x^n))"
              "1/sqrt(x^n*(a + b*x^(2 - n)))"
              "(x^((n - 1)/p)*(a + b*x^n))^p")))

; RUBI.ORDER: порядок применения — глобальный порядок Rubi.m (файл за файлом, внутри файла по номеру правила);
; индексы (головы, корень образца, форма) только отбирают кандидатов и порядка не меняют.
(define (rord-ascending? l)
  (let loop ((l l) (p -1))
    (or (null? l) (and (> (car (car l)) p) (loop (cdr l) (car (car l)))))))

(deftest "rubi-order: CATCHALL и подъём шлюза перед инертными (R175.K4.INERT)"
  (rdet-fresh)
  (rubi::rubi-ensure)
  (assert-true (rord-ascending? rubi::*rubi-rules*))
  (let* ((e (math-read "(A + B*x^2)/(b*x^2 + c*x^4)^(3/2)"))
         (c (rubi::rubi-candidates e (rubi::rubi-expr-heads e '())))
         (ids (map (lambda (r) (nth r 1)) c))
         (cls (lambda (r) (rubi::rubi-rule-class r)))
         (pos (lambda (p) (let loop ((l ids) (i 0)) (cond ((null? l) #f) ((string-contains? (car l) p) i) (else (loop (cdr l) (+ i 1)))))))
         (spec (filter (lambda (r) (not (rubi::rubi-catchall-rule? r))) c))
         (bare (filter rubi::rubi-catchall-rule? c)))
    ; RUBI.ORDER.CATCHALL: общие образцы Int[u_, x_] — последними; внутри каждой из двух групп номер растёт
    (assert-true (rord-ascending? spec))
    (assert-true (rord-ascending? bare))
    (assert-true (equal? (length c) (+ (length spec) (length bare))))
    (assert-true (>= (pos "Rubi 4.1.0.1 #1") (length spec)))
    (assert-true (< (pos "Rubi 1.1.1.1 #1") (pos "Rubi 1.1.2.5 #11")))
    (assert-true (< (pos "Rubi 1.1.2.5 #11") (pos "Rubi 9.3 #17")))
    ; R175.K4.INERT: класс образца из регистра голов источника есть в данных
    (assert-true (any? (lambda (r) (equal? (cls r) 'inert)) rubi::*rubi-rules*))
    (assert-true (any? (lambda (r) (equal? (cls r) 'active)) rubi::*rubi-rules*))
    ; шлюз поднимается перед инертными правилами, если DeactivateTrig меняет выражение (cos -> sin(…+pi/2))
    (let* ((ne (rubi::rubi-norm-input (math-read "1/sqrt(a + b*cos(d + e1*x))") 'x))
           (c2 (rubi::rubi-promote-gateway
                (rubi::rubi-candidates ne (rubi::rubi-expr-heads ne '())) ne 'x))
           (ids2 (map (lambda (r) (nth r 1)) c2))
           (pos2 (lambda (p) (let loop ((l ids2) (i 0)) (cond ((null? l) #f) ((string-contains? (car l) p) i) (else (loop (cdr l) (+ i 1)))))))
           (first-inert (let loop ((l c2) (i 0))
                          (cond ((null? l) #f)
                                ((and (not (rubi::rubi-catchall-rule? (car l))) (equal? (cls (car l)) 'inert)) i)
                                (else (loop (cdr l) (+ i 1)))))))
      (assert-true first-inert)
      (assert-true (< (pos2 "Rubi 4.1.0.1 #1") first-inert)))))
