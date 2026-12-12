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
    ; R206.LOSSES: блок «шлюз, 4.7.5 #58» стоит на месте #58 в порядке файла, остальные общие — последними
    (assert-true (rord-ascending? (filter (lambda (r) (not (rubi::rubi-after-gateway-rule? r))) bare)))
    (assert-true (equal? (length c) (+ (length spec) (length bare))))
    (assert-true (< (pos "Rubi 4.1.0.1 #1") (pos "Rubi 4.7.5 #58")))
    (assert-true (< (pos "Rubi 4.7.5 #58") (pos "Rubi 4.7.5 #21")))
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

; R175.K5: SimplifyIntegrand источника (IUF.m:2147) выносит x^min из степени суммы; наш simplify — нет.
; Без выноса 4.7.5 #32 в 6.3.2/6.3.7 оставлял x^k·(a+b·x^-2+c·x^-4)^p, и 9.3 #67 отвечал unintegrable.
(deftest "rubi-subst: вынос x^min из степени суммы после подстановки 4.7.5 #32 (R175.K5)"
  (rdet-fresh)
  (rubi::rubi-ensure)
  ; точное тождество: x^2·(a+b·x^-2+c·x^-4)^(-1/2) = x^4·(c+b·x^2+a·x^4)^(-1/2)
  (assert-equal '(* (^ x 4) (^ (+ c (* a (^ x 4)) (* b (^ x 2))) -1/2))
                (rubi::rubi-pull-x-power '(* (^ x 2) (^ (+ a (* b (^ x -2)) (* c (^ x -4))) -1/2)) 'x))
  ; p*emin нечётный — вынос неточен по знаку, форма остаётся
  (let ((u '(* (^ x -1) (^ (+ 1 (^ x -2)) 1/2))))
    (assert-equal u (rubi::rubi-pull-x-power u 'x)))
  ; задача класса берётся целиком (ответ без integrate)
  (let ((r (rubi-integrate-within
            (math-read "tanh(x)/sqrt(a + b*tanh(x)^2 + c*tanh(x)^4)") 'x 20)))
    (assert-true (and (pair? r) (not (contains-sym? r 'integrate))))))


; R175.K5.2: 4.7.5 #58 (подстановка tan v → x) в источнике идёт раньше #65; CATCHALL уводил его в конец,
; и для sec^m/(i a sin + a cos)^n первым срабатывал #65 с вырожденной правой частью 4.7.7 #20.
(deftest "rubi-order: 4.7.5 #58 раньше #65 (R175.K5.2)"
  (rdet-fresh)
  (rubi::rubi-ensure)
  (let ((r58 (let loop ((l rubi::*rubi-rules*))
               (cond ((null? l) #f)
                     ((equal? (nth (car l) 1) "Rubi 4.7.5 #58") (car l))
                     (else (loop (cdr l)))))))
    (assert-true r58)
    (assert-true (rubi::rubi-after-gateway-rule? r58)))
  (let* ((ne (rubi::rubi-norm-input
              (math-read "sec(c + d*x)/(%i*a*sin(c + d*x) + a*cos(c + d*x))") 'x))
         (ids (map (lambda (r) (nth r 1))
                   (rubi::rubi-candidates ne (rubi::rubi-expr-heads ne '()))))
         (pos (lambda (p) (let loop ((l ids) (i 0))
                            (cond ((null? l) #f)
                                  ((equal? (car l) p) i)
                                  (else (loop (cdr l) (+ i 1))))))))
    ; R206.LOSSES: шлюз (первое правило главы 4) -> #58 -> #65
    (assert-true (< (pos "Rubi 4.1.0.1 #1") (pos "Rubi 4.7.5 #58")))
    (assert-true (< (pos "Rubi 4.7.5 #58") (pos "Rubi 4.7.5 #65"))))
  (let ((r (rubi-integrate-within
            (math-read "sec(c + d*x)/(%i*a*sin(c + d*x) + a*cos(c + d*x))") 'x 20)))
    (assert-true (and (pair? r) (not (contains-sym? r 'integrate))))))

; R206.LOSSES: #58 не перехватывает то, что в источнике берут шлюз и 9.3 #59 — 1/(a + b cos^n), csc^3/(a cos + b sin),
; log x · cos²: их вложенный Int без ответа окончателен.
(deftest "rubi-order: шлюз до 4.7.5 #58 — 1/(a + b cos^6), csc^3/(a cos + b sin) берутся (R206.LOSSES)"
  (rdet-fresh)
  (for-each
    (lambda (s)
      (let ((r (rubi-integrate-within (math-read s) 'x 20)))
        (assert-true (and (pair? r) (not (contains-sym? r 'integrate))))))
    (list "1/(a + b*cos(x)^6)" "1/(cos(x)^8 + 1)" "csc(x)^3/(a*cos(x) + b*sin(x))" "log(x)*cos(a + b*x)^2")))

; R175.K5.4: SubstForTrig раскрывает кратный аргумент: частное углов (2a+2bx)/(a+bx) считается
; TogetherSimplify (Simplify источника, IUF.m:6030), а не simplify, который его не сокращает.
(deftest "rubi-subst: кратный аргумент в SubstForTrig — 4.7.7/605 берётся (R175.K5.4)"
  (rdet-fresh)
  (rubi::rubi-ensure)
  (let* ((q '(+ (* 2 a) (* 2 b x)))
         (sin (list '/ 'x (rubi::rubi-sqrt1p 'x)))
         (cos (list '/ 1 (rubi::rubi-sqrt1p 'x)))
         (r (rubi::rubi-subst-for-trig (list 'cos q) sin cos '(+ a (* b x)) 'x)))
    ; Cos[2v] раскрыт (не остался прежним узлом)
    (assert-true (not (equal? r (list 'cos q)))))
  (let ((r (rubi-integrate-within
            (math-read "sqrt(c*tan(a + b*x)*tan(2*a + 2*b*x))*cos(2*a + 2*b*x)^2") 'x 20)))
    (assert-true (and (pair? r) (not (contains-sym? r 'integrate))))))


; R175.K5.5: PolynomialQuotient/Remainder источника на лорановском входе (1.2.2.4 #92, m<0) —
; деление по словарю степень->коэффициент с сокращением нижнего конца; остаток ровно f + g*x^2.
(deftest "rubi-subst: лорановское деление — 6.1.7/261 берётся (R175.K5.5)"
  (rdet-fresh)
  (rubi::rubi-ensure)
  (let* ((Q '(+ a (* b (^ x 2)) (* c (^ x 4))))
         (W '(* (^ x -2) (^ (+ 1 (^ x 2)) 6)))
         (rem (rubi::rubi-polynomial-remainder W Q 'x))
         (quo (rubi::rubi-polynomial-quotient W Q 'x))
         (f (rubi::rubi-coeff rem 'x 0))
         (g (rubi::rubi-coeff rem 'x 2))
         (ident (simplify (list '- W (list '+ (list '* quo Q) f (list '* g (list '^ 'x 2))))))
         (num (eval-num (simplify (subst (list (list 'x 1/2) (list 'a 2) (list 'b 4) (list 'c -2)) ident)))))
    (assert-true (< (abs num) 1e-9)))
  (let ((r (rubi-integrate-within
            (math-read "csch(c + d*x)^2/(a - b*sinh(c + d*x)^4)^3") 'x 20)))
    (assert-true (and (pair? r) (not (contains-sym? r 'integrate))))))


; R175.K5.6: SubstForHyperbolic при кратном аргументе рекурсивно мапит гиперболически (IUF.m:6033),
; поэтому Cosh[5x] -> многочлен от Cosh x и Cosh x -> x; без этого 6.7.1/212 уходил в дробь степени 10.
(deftest "rubi-subst: SubstForHyperbolic для кратного аргумента — 6.7.1/212 берётся (R175.K5.6)"
  (rdet-fresh)
  (rubi::rubi-ensure)
  (let* ((r (rubi::rubi-subst-for 1 '(cosh x) '(^ (cosh (* 5 x)) -1) 'x))
         (имеет? (lambda (e)
                   (if (pair? e)
                       (or (member? (car e) '(cosh sinh))
                           (any? (lambda (q) (if (pair? q) (member? (car q) '(cosh sinh)) #f)) (cdr e)))
                       #f))))
    (assert-true (and (pair? r) (not (имеет? r)))))
  (let ((r (rubi-integrate-within (math-read "sinh(x)*sech(5*x)") 'x 20)))
    (assert-true (and (pair? r) (not (contains-sym? r 'integrate))))))
