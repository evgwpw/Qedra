; checkfakes.lisp — CHECK.FAKES: подделки ответов, которые проверка первообразной принимала (lib/integrate/check.lisp),
; и верный ответ 7.3.7/354, который она отвергала. Ответы — ответы порта на задачи корпуса (id в имени теста).

(define (ck-ok? how) (member? how '(simplify together numeric)))

; 6.1.7/293: ∫(a + b sinh²)² cosh — |f| > 1e5 во всех пробных точках, допуск 1e-7·(1 + |f|) не видел F + x/1000
(define ck-big-f (math-read "(a + b*sinh(c + d*x)^2)^2*cosh(c + d*x)"))
(define ck-big-F '(* (^ d -1) (+ (* 2/3 a b (^ (sinh (+ c (* d x))) 3)) (* (^ a 2) (sinh (+ c (* d x))))
                                 (* 1/5 (^ b 2) (^ (sinh (+ c (* d x))) 5)))))

(deftest "checkfakes: огромный |f| — ответ 6.1.7/293 принимается, F + x/1000 и F + x отвергаются"
  (assert-true (ck-ok? (int-check-rubi-how ck-big-F ck-big-f 'x)))
  (assert-true (int-check ck-big-F ck-big-f 'x))
  (assert-true (not (ck-ok? (int-check-rubi-how (list '+ ck-big-F '(* 1/1000 x)) ck-big-f 'x))))
  (assert-true (not (int-check (list '+ ck-big-F '(* 1/1000 x)) ck-big-f 'x)))
  (assert-true (not (ck-ok? (int-check-rubi-how (list '+ ck-big-F 'x) ck-big-f 'x)))))

; малый |f| во всех пробных точках ('weak, как у 6.1.7/176 и 6.1.1/145: csch², |f| ~ 1e-7…1e-15) — ×(1 + 10⁻³)
; принималась без точной проверки; e^(−7(c + d x)) при пробных c, d — |f| < 1e-7
(define ck-weak-f '(exp (* -7 (+ c (* d x)))))
(define ck-weak-F '(* -1/7 (^ d -1) (exp (* -7 (+ c (* d x))))))

(deftest "checkfakes: малый |f| — ответ принимается, ×(1 + 10⁻³) и ×(1 − 10⁻³) отвергаются"
  (assert-true (ck-ok? (int-check-rubi-how ck-weak-F ck-weak-f 'x)))
  (assert-true (not (ck-ok? (int-check-rubi-how (list '* 1001/1000 ck-weak-F) ck-weak-f 'x))))
  (assert-true (not (ck-ok? (int-check-rubi-how (list '* 999/1000 ck-weak-F) ck-weak-f 'x)))))

; 4.2.2.2/2: эллиптический ответ, F′ = −f в 7 точках из 26 (ветвь) — −F раньше набирала те же «≥ 3 совпадения»
(define ck-ell-f (math-read "sqrt(g*sin(e1 + f*x))/(sqrt(d*cos(e1 + f*x))*(a + b*cos(e1 + f*x)))"))
(define ck-ell-F
  '(* 4 (^ 2 1/2) (^ f -1) g (+ (* 1/2 (^ g -1/2) (^ (+ a b) -1/2) (^ (+ a (* -1 b)) -1) (^ (+ (* -1 a) b) 1/2) (elliptic-pi (* -1 (^ (+ a b) -1/2) (^ (+ (* -1 a) b) 1/2)) (asin (* (^ g -1/2) (sqrt (* -1 g (cos (+ e1 (* 1/2 pi) (* f x))))) (^ (sqrt (+ 1 (sin (+ e1 (* 1/2 pi) (* f x))))) -1))) %i))
                                (* -1/2 (^ g -1/2) (^ (+ a b) -1/2) (^ (+ a (* -1 b)) -1) (^ (+ (* -1 a) b) 1/2) (elliptic-pi (* (^ (+ a b) -1/2) (^ (+ (* -1 a) b) 1/2)) (asin (* (^ g -1/2) (sqrt (* -1 g (cos (+ e1 (* 1/2 pi) (* f x))))) (^ (sqrt (+ 1 (sin (+ e1 (* 1/2 pi) (* f x))))) -1))) %i)))
    (^ (sqrt (* d (sin (+ e1 (* 1/2 pi) (* f x))))) -1) (sqrt (sin (+ e1 (* 1/2 pi) (* f x))))))

(deftest "checkfakes: эллиптический ответ 4.2.2.2/2 принимается, −F отвергается"
  (assert-true (ck-ok? (int-check-rubi-how ck-ell-F ck-ell-f 'x)))
  (assert-true (not (ck-ok? (int-check-rubi-how (list '* -1 ck-ell-F) ck-ell-f 'x)))))

; 7.3.7/354: в остатке sech²u/(1 − tanh²u)·eᵘ − eᵘ, в double 1 − tanh² = 0; точный нуль на гиперболе теперь видит и exp(u)
(define ck-th-f (math-read "exp(c*(a + b*x))*atanh(tanh(a*c + b*c*x))"))
(define ck-th-F '(* (^ b -1) (^ c -1) (+ (* (atanh (tanh (+ (* a c) (* b c x)))) (exp (+ (* a c) (* b c x))))
                                         (* -1 (exp (+ (* a c) (* b c x)))))))

(deftest "checkfakes: 7.3.7/354 — exp того же аргумента на гиперболе, ответ принимается, подделки — нет"
  (assert-true (ck-ok? (integrate::int-check-rubi-formal ck-th-F ck-th-f 'x)))
  (assert-true (not (ck-ok? (integrate::int-check-rubi-formal (list '* 1001/1000 ck-th-F) ck-th-f 'x))))
  (assert-true (not (ck-ok? (integrate::int-check-rubi-formal (list '+ ck-th-F '(* 1/1000 (exp (* 2 (+ (* a c) (* b c x)))))) ck-th-f 'x)))))
