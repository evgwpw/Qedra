; R175.LOSS: DeactivateTrig по источнику (IUF.m:6189-6195, 6376-6446, 6487-6489, 7294) — потери пилота r175 (1 104 подтверждённых).

(define (r175-solves? s)
  ; вход как у стенда: math-eval вычисляет подынтегральное (sec -> cos^-1 и т. п.), затем движок Rubi
  (let ((r (rubi-integrate (math-eval s) 'x)))
    (and (not (equal? r 'unknown)) (not (contains-sym? r 'integrate)))))

(deftest "rubi-r175: Unify не трогает произведение двух x-зависимых множителей (IUF.m:7294)"
  ; cos[v]^-4 рядом с (a+b sin[v])^m остаётся cos: источник не обходит аргументы произведения (правило 4.1.1.2)
  ; RUBI.INERT.HEADS: вход активный — Unify его не меняет (инертные клаузы работают с инертной записью),
  ; поэтому и ответ в активной записи; инертную даёт rubi-inert-normalize-trig (вторая проверка).
  (assert-equal '(* (^ (+ a (* b (sin x))) -2) (^ (cos x) -4))
                (rubi::rubi-unify-inert-trig-function '(* (^ (+ a (* b (sin x))) -2) (^ (cos x) -4)) 'x))
  (assert-equal '(* (^ (+ a (* b (i-sin x))) -2) (+ e (* f x)) (i-cos x))
                (rubi::rubi-inert-normalize-trig '(* (^ (+ a (* b (sin x))) -2) (+ e (* f x)) (cos x)) 'x)))

(deftest "rubi-r175: первая клауза DeactivateTrig — (c+dx)^m (a+b trig[e+fx])^n (IUF.m:6189-6191)"
  (assert-equal '(* (^ x -1) (i-sin (+ (* 1/2 pi) x)))
                (rubi::rubi-inert-normalize-trig '(* (^ x -1) (cos x)) 'x))
  (assert-equal '(* (^ (+ 1 x) 2) (^ (+ a (* b (i-sin (+ (* 1/2 pi) x)))) -1))
                (rubi::rubi-inert-normalize-trig '(* (^ (+ 1 x) 2) (^ (+ a (* b (cos x))) -1)) 'x))
  ; база не линейна — клауза не подходит
  (assert-equal #f (rubi::rubi-deactivate-trig-lin '(* (^ (^ x 2) -1) (cos x)) 'x)))

(deftest "rubi-r175: Fix сводит sec/csc рядом с суммой по sin/cos (IUF.m:6376-6446)"
  ; RUBI.INERT.HEADS: правило записано в инертных головах источника — ответ в инертной записи,
  ; порядок множителей — как у клаузы (сумма, затем cos).
  (assert-equal '(* (^ (+ a (* b (i-sin x))) -5/2) (^ (i-cos x) -4))
                (rubi::rubi-fix-inert-trig-function '(* (^ (sec x) 4) (^ (+ a (* b (sin x))) -5/2)) 'x))
  ; слагаемое b·sin² в (a+b sin²)^p — PowerOfInertTrigSumQ (6488): раньше не узнавалось
  (assert-equal #t (rubi::rubi-power-of-inert-trig-sumq '(^ (+ a (* b (^ (sin x) 2))) -1/2) 'sin 'x))
  (assert-equal '(* (^ (+ a (* b (^ (i-sin x) 2))) -1/2) (^ (i-sin x) -2))
                (rubi::rubi-fix-inert-trig-function '(* (^ (csc x) 2) (^ (+ a (* b (^ (sin x) 2))) -1/2)) 'x)))

(deftest "rubi-r175: правая часть клаузы не вычисляет tan/sec ядром (инертные головы, IUF.m:6393)"
  ; cos[v]^5 рядом с (a+b tan)^p: sec[v]^(-5) и tan[v] остаются головами, а не sin·cos^-1 / cos^5
  (rubi-warm-up)   ; единая форма (ac-norm не переписывает tan/sec) выставляется первым вызовом движка
  (assert-equal '(* (^ (+ a (* %i a (i-tan x))) 3/2) (^ (i-sec x) -5))
                (rubi::rubi-fix-inert-trig-function '(* (^ (+ a (* %i a (tan x))) 3/2) (^ (cos x) 5)) 'x)))

(deftest "rubi-r175: (a+a tan)^(3/2) cos^5 берётся (4.3.1.2)"
  (with-rubi-limit 20
    (lambda ()
      (assert-true (r175-solves? "(%i*a*tan(c + d*x) + a)^(3/2)*cos(c + d*x)^5")))))

(deftest "rubi-r175: sec^4/(a sin+a)^(5/2) и (a sin+a)^(3/2) cos² csc берутся (4.1.1.2, 4.1.2.2)"
  (with-rubi-limit 20
    (lambda ()
      (assert-true (r175-solves? "sec(c + d*x)^4/(a*sin(c + d*x) + a)^(5/2)"))
      (assert-true (r175-solves? "(a*sin(c + d*x) + a)^(3/2)*cos(c + d*x)^2*csc(c + d*x)")))))

(deftest "rubi-r175: csc²/√(a+b sin²) и csc²/√(a sin+a) берутся (4.1.7, 4.1.2.1)"
  (with-rubi-limit 20
    (lambda ()
      (assert-true (r175-solves? "csc(e1 + f*x)^2/sqrt(a + b*sin(e1 + f*x)^2)"))
      (assert-true (r175-solves? "csc(c + d*x)^2/sqrt(a*sin(c + d*x) + a)")))))

(deftest "rubi-r175: (e1+fx) coth/(a+b sinh) — 6.1.1/421 берётся (гиперболика через DeactivateTrig)"
  (with-rubi-limit 30
    (lambda ()
      (assert-true (r175-solves? "(e1 + f*x)*coth(c + d*x)/(a + b*sinh(c + d*x))")))))
