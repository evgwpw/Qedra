; risch_only(f, x) — только Риш для прогона по корпусу стенда (RISCH.NE.AUDIT, driver.lisp).
; Исход Риша формой integrate: ответ; сертификат — только с невычисленной формой ровно этого интеграла; иначе — без условий.

(define (nft-ro s)
  (let ((cc (capture-conditions (lambda () (math-eval (string-append "risch_only(" s ", x)"))))))
    (list (car cc) (map car (filter pair? (cadr cc))))))
(deftest "risch-only: ответ, неэлементарный (условие для той же формы), частичный, «не знаю» без условий"
  (let ((r (nft-ro "exp(x^2)")))
    (assert-equal (car r) '(integrate (exp (^ x 2)) x))
    (assert-true (member? '(risch-nonelementary (integrate (exp (^ x 2)) x)) (cadr r))))
  (let ((r (nft-ro "log(x)/x")))
    (assert-true (not (contains-sym? (car r) 'integrate)))
    (assert-true (not (any? (lambda (c) (equal? (car c) 'risch-nonelementary)) (cadr r)))))
  (let ((r (nft-ro "exp(x)/x^2")))
    (assert-true (contains-sym? (car r) 'integrate))
    (assert-true (any? (lambda (c) (equal? (car c) 'risch-nonelementary)) (cadr r))))
  (let ((r (nft-ro "(x^2+1)^(1/3)/x")))
    (assert-equal (car (car r)) 'integrate)
    (assert-equal (cadr r) '())))

; RISCH.ONLY.FIX: численная производная ответа в точке (в том числе x < 0) — проверка, независимая от Риша
(define (nft-ro-dok? s pt)
  (let* ((f (math-eval s)) (F (car (nft-ro s))) (dF (diff 'x F))
         (u (eval-num (subst pt f))) (v (eval-num (subst pt dF))))
    (and (not (contains-sym? F 'integrate))
         (< (eval-num (list 'abs (list '- u v))) (* 0.000001 (+ 1 (eval-num (list 'abs u))))))))
(deftest "risch-only: (b·x²)^p — θ = (b·x²)^p/b^p, ответ верен при x < 0 (не b^p·x^(2p+1))"
  (assert-true (nft-ro-dok? "(b*x^2)^p" '((x -3.7) (b 0.7) (p 1.5))))
  (assert-true (nft-ro-dok? "(b*x^2)^p" '((x 2.3) (b 0.7) (p 1.5))))
  (assert-true (nft-ro-dok? "x^3*(b*x^2)^p" '((x -1.3) (b 1.1) (p 0.35))))
  (assert-true (nft-ro-dok? "(c*x^2)^p*(a + b*x)^(-2*p - 2)" '((x -3.7) (a 2.3) (b 1.1) (c 0.7) (p 1.5))))
  (assert-true (nft-ro-dok? "(c*x)^p" '((x 1.3) (c -0.9) (p 0.45))))
  ; (c·x²)^p·x^p: константа ветви — теперь ответ, а не «не знаю»
  (assert-true (nft-ro-dok? "(c*x^2)^p*x^p" '((x -3.7) (c 0.7) (p 1.5))))
  (assert-true (nft-ro-dok? "(c*x^2)^p*x^p" '((x -0.6) (c -1.5) (p 0.45)))))
(deftest "risch-only: связанные показатели — ответ вместо ложного сертификата (t_1_1_4_2/440)"
  (assert-true (nft-ro-dok? "(a*x^m + b*x^(m*p + m + 1))^p" '((x 1.7) (a 1.3) (b 0.7) (m 0.45) (p 1.7))))
  (assert-true (not (any? (lambda (c) (equal? (car c) 'risch-nonelementary))
                          (cadr (nft-ro "x^n*(a*x^m + b*x^(m*p + m + n + 1))^p"))))))
; п. 4: после RISCH.TAN.EXP класс (a + b·tan x)^n·sec²x давал «не знаю» (резольвента над ℚ(i) — дробь, rs-from-expr падал)
(deftest "risch-only: (a + b·tan x)^n·sec²x — ответ (RDE на tan-поле: прямая схема, затем e^{2ib})"
  (assert-true (nft-ro-dok? "(a + b*tan(x))^n*sec(x)^2" '((x 0.4) (a 1.3) (b 0.7) (n 0.45)))))
(deftest "risch-only: рациональная база и алгебраическая часть (род 0, Трагер)"
  (assert-equal (car (nft-ro "1/(1+x^2)")) '(atan x))
  (assert-true (nft-ro-dok? "x^4/(1+2*x)^2" '((x 1.3))))
  (assert-true (nft-ro-dok? "x^4/(1+2*x)^2" '((x -2.1))))
  (assert-true (nft-ro-dok? "1/(x^3+x+1)" '((x 0.7))))
  (assert-true (nft-ro-dok? "sqrt(1+x^2)" '((x 0.7))))
  (assert-true (nft-ro-dok? "1/sqrt(1-x^2)" '((x 0.3))))
  (assert-true (nft-ro-dok? "x/sqrt(x^4+1)" '((x 1.9))))
  ; эллиптический: алгебраическая часть доказывает неэлементарность
  (let ((r (nft-ro "sqrt(x^3+1)")))
    (assert-equal (car (car r)) 'integrate)
    (assert-true (member? '(risch-nonelementary (integrate (sqrt (+ 1 (^ x 3))) x)) (cadr r)))))

; п. 3: род 0 вне коник с некратными корнями — P линейный при любом q ≥ 2 (кривая y^q = P(x) рациональна)
(deftest "risch-only: род 0 вне коник с некратными корнями (P линейный, q ≥ 3)"
  (assert-true (nft-ro-dok? "(1+x)^(1/3)/x" '((x 0.7))))
  (assert-true (nft-ro-dok? "(1+x)^(1/3)/x" '((x 2.3))))
  (assert-true (nft-ro-dok? "(2+3*x)^(1/3)/x" '((x 1.3))))
  (assert-true (nft-ro-dok? "(1+x)^(1/4)/x^2" '((x 1.3))))
  (assert-true (nft-ro-dok? "(1+x)^(1/5)*(1+2*x)^(-2)" '((x 1.3))))
  ; порождение рода 1 (y³ = x²+1) остаётся «не знаю» без условий
  (let ((r (nft-ro "(x^2+1)^(1/3)/x")))
    (assert-equal (car (car r)) 'integrate)
    (assert-equal (cadr r) '())))
