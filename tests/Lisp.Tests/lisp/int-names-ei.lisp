; INT.NAMES.EI: параметры integrate с именами E, I, e, i — обычные символы, а не константы e и мнимая единица.
; Постоянные в Lisp-форме записываются (exp 1) и %i.

(define (ne-answer-ok? f ans x)
  (and (not (equal? ans 'unknown))
       (not (and (pair? ans) (equal? (car ans) 'integrate)))
       (not (contains-sym? ans 'unknown))
       (int-check ans f x)))

(define (ne-has-exp1? u)
  (cond ((not (pair? u)) #f)
        ((equal? u '(exp 1)) #t)
        ((equal? u '(exp -1)) #t)
        (else (any? ne-has-exp1? u))))

(deftest "int-names-ei: два интеграла подряд — параметр E не становится числом e"
  (let* ((f1 '(* (+ a (* b x) (* c (^ x 2))) (^ (+ d (* e (^ x 2))) -4)))
         (f2 '(* (+ A (* B x) (* C (^ x 2))) (^ (+ D (* E (^ x 2))) -4)))
         (r1 (integrate f1 'x))
         (r2 (integrate f2 'x)))
    (assert-true (ne-answer-ok? f1 r1 'x))
    (assert-true (ne-answer-ok? f2 r2 'x))
    (assert-true (not (ne-has-exp1? r2)))
    (assert-true (contains-sym? r2 'E))))

(deftest "int-names-ei: параметры E и I в одном интеграле"
  (let* ((f '(^ (* (+ e (* i x)) (^ (+ E (* I x)) -1)) 1/2))
         (r (integrate f 'x)))
    (assert-true (ne-answer-ok? f r 'x))
    (assert-true (contains-sym? r 'I))
    (assert-true (not (contains-sym? r '%i)))))

(deftest "int-names-ei: E, I, e, i по отдельности — как с обычными именами"
  (let ((cases (list
                (list '(^ (+ E (* x 3)) 5) 'E)
                (list '(* x (^ (+ 1 (* I (^ x 2))) -2)) 'I)
                (list '(* x (^ (+ x I) 3)) 'I)
                (list '(/ x (+ E (* x x))) 'E)
                (list '(* (^ x 2) (^ (+ 1 (* e x)) 4)) 'e)
                (list '(/ 1 (+ 1 (* i (^ x 2)))) 'i))))
    (for-each
     (lambda (c)
       (let ((r (integrate (car c) 'x)))
         (assert-true (ne-answer-ok? (car c) r 'x))
         (assert-true (contains-sym? r (cadr c)))
         (assert-true (not (ne-has-exp1? r)))))
     cases)))

(deftest "int-names-ei: интегрирование по переменной E"
  (let* ((f '(* a (^ E 2)))
         (r (integrate f 'E)))
    (assert-true (int-check r f 'E))
    (assert-true (not (ne-has-exp1? r)))))

(deftest "int-names-ei: настоящие константы не сломаны"
  (assert-equal (integrate '(exp x) 'x) '(exp x))
  (assert-equal (integrate '(* %i x) 'x) '(* 1/2 %i (^ x 2)))
  (let ((r (integrate '(* (exp 1) (exp x)) 'x)))
    (assert-true (int-check r '(* (exp 1) (exp x)) 'x))
    (assert-true (not (contains-sym? r 'E))))
  (let ((r (integrate '(^ (exp 1) x) 'x)))
    (assert-true (int-check r '(^ (exp 1) x) 'x))
    (assert-true (not (contains-sym? r 'E)))))
