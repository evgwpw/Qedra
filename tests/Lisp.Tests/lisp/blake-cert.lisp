; BLAKE.CERT — сертификат int-ansatz-ne (integrate/ansatz-cert.lisp): подделки и настоящие неэлементарные.
; Подделки: f = (G·√q)′ при G с полюсом на ∞ (многочлен), в нулях q и в посторонних точках, deg q = 3, 4, 6 —
; первообразная √q·G элементарна, сертификата быть не должно. Независимое свидетельство — построение f дифференцированием.
(define (bc-fake g q)
  (simplify (diff 'x (list '* (math g) (list '^ (math q) 1/2)))))
(define (bc-cert? f) (int-ansatz-ne f 'x))

(deftest "blake-cert: подделки (G·√q)′ — deg q = 3, G на ∞, в 0, в нуле q, в постороннем полюсе"
  (for-each (lambda (g)
              (let ((f (bc-fake g "x^3+x+1")))
                (assert-true (not (bc-cert? f)))
                (assert-equal (car (integrate::ce-hermite f 'x)) 'elementary)))
            '("x^2+1" "x^5-3*x" "1/x" "1/(x^3+x+1)" "1/(x-2)^2" "(x+1)/(x^3+x+1)^2")))

(deftest "blake-cert: подделки (G·√q)′ — deg q = 4, в том числе кривая задачи 633"
  (for-each (lambda (pr)
              (let ((f (bc-fake (car pr) (cdr pr))))
                (assert-true (not (bc-cert? f)))
                (assert-equal (car (integrate::ce-hermite f 'x)) 'elementary)))
            (list (cons "x^3-x" "x^4+x+1")
                  (cons "1/(x-1)" "x^4+x+1")
                  (cons "x/(x^4+x+1)" "x^4+x+1")
                  (cons "x^2+1" "3*x^4+15*x^3-44*x^2-6*x+9")
                  (cons "1/(x-3)^2" "3*x^4+15*x^3-44*x^2-6*x+9")
                  (cons "x/(3*x^4+15*x^3-44*x^2-6*x+9)" "3*x^4+15*x^3-44*x^2-6*x+9")
                  (cons "(6*x-1)/x" "3*x^4+15*x^3-44*x^2-6*x+9"))))

(deftest "blake-cert: подделки (G·√q)′ — deg q = 6"
  (for-each (lambda (g)
              (let ((f (bc-fake g "x^6+x+2")))
                (assert-true (not (bc-cert? f)))
                (assert-equal (car (integrate::ce-hermite f 'x)) 'elementary)))
            '("x^4+3" "x/(x^2+1)" "1/(x^6+x+2)^2" "x^7-x")))

(deftest "blake-cert: подделка + настоящий неэлементарный остаток — сертификат остаётся (f = (G·y)′ + 1/y)"
  (for-each (lambda (pr)
              (let ((f (simplify (list '+ (bc-fake (car pr) (cdr pr)) (list '^ (math (cdr pr)) -1/2)))))
                (assert-true (bc-cert? f))))
            (list (cons "x^2+1" "x^3+x+1")
                  (cons "x^3-x" "x^4+x+1")
                  (cons "1/(x-1)" "x^4+x+1")
                  (cons "x^4+3" "x^6+x+2"))))

(deftest "blake-cert: настоящие неэлементарные — dx/√q и x²dx/√q рода 1, род 2, и 633 (q^(-3/2), эталон — эллиптические F и E)"
  (for-each (lambda (s) (assert-true (bc-cert? (simplify (math s)))))
            '("1/(x^3+x+1)^(1/2)" "1/(x^4+x+1)^(1/2)" "x^2/(x^4+x+1)^(1/2)" "1/(x^6+x+2)^(1/2)"
              "(3*x^4+15*x^3-44*x^2-6*x+9)^(-3/2)")))

(deftest "blake-cert: вычет (простой полюс, ∞) или вне класса — сертификата нет"
  (for-each (lambda (s) (assert-true (not (bc-cert? (simplify (math s))))))
            '("1/((x+2)*(x^5+x+1)^(1/2))" "(x^4+x+1)^(1/2)" "1/(x^2+1)^(1/2)" "exp(x)*(x^3+1)^(1/2)")))
