; checkbranch.lisp — CHECK.BRANCH: эллиптические ответы судятся в точках с согласованными ветвями («хорошие точки»: все
; подкоренные и аргументы log > 0, |φ| < π/2, 1 − m·sin²φ > 0), а без них — большинством по широкой выборке параметров
; (lib/integrate/check.lisp, int-cb-status и int-ell-status-wide). Ответы — ответы порта на задачи корпуса (id в имени теста);
; подделка flip — смена знака первого слагаемого (как в research/rubi/checker-forge.lisp).

(define (cb-ok? how) (member? how '(simplify together numeric)))
(define (cb-flip F) (cons '+ (cons (list '* -1 (cadr F)) (cddr F))))
(define (cb-dfe F f) (list '- (integrate::int-diff 'x F) (simplify f)))

; 4.2.2.2/0: хорошие точки есть (≈ 500 на 209 наборах); подделка flip раньше набирала 7 совпадений из 26 и принималась
(define cb0-f (math-read "sqrt(d*cos(e1 + f*x))*sqrt(g*sin(e1 + f*x))/(a + b*cos(e1 + f*x))"))
(define cb0-F '(+ (* -4 (^ 2 1/2) a (^ b -1) d (^ f -1) g (+ (* 1/2 (^ g -1/2) (^ (+ a b) -1/2) (^ (+ a (* -1 b)) -1) (^ (+ (* -1 a) b) 1/2) (elliptic-pi (* -1 (^ (+ a b) -1/2) (^ (+ (* -1 a) b) 1/2)) (asin (* (^ g -1/2) (sqrt (* -1 g (cos (+ e1 (* 1/2 pi) (* f x))))) (^ (sqrt (+ 1 (sin (+ e1 (* 1/2 pi) (* f x))))) -1))) %i)) (* -1/2 (^ g -1/2) (^ (+ a b) -1/2) (^ (+ a (* -1 b)) -1) (^ (+ (* -1 a) b) 1/2) (elliptic-pi (* (^ (+ a b) -1/2) (^ (+ (* -1 a) b) 1/2)) (asin (* (^ g -1/2) (sqrt (* -1 g (cos (+ e1 (* 1/2 pi) (* f x))))) (^ (sqrt (+ 1 (sin (+ e1 (* 1/2 pi) (* f x))))) -1))) %i))) (^ (sqrt (* d (sin (+ e1 (* 1/2 pi) (* f x))))) -1) (sqrt (sin (+ e1 (* 1/2 pi) (* f x))))) (* 2 (^ b -1) (^ d 2) (^ f -1) g (+ (* 1/2 (^ d -1) (+ (* -1/2 (^ 2 1/2) (^ d -1/2) (^ g -1/2) (atan (+ 1 (* -1 (^ 2 1/2) (^ d 1/2) (^ g -1/2) (^ (* -1 g (cos (+ e1 (* 1/2 pi) (* f x)))) 1/2) (^ (* d (sin (+ e1 (* 1/2 pi) (* f x)))) -1/2))))) (* 1/2 (^ 2 1/2) (^ d -1/2) (^ g -1/2) (atan (+ 1 (* (^ 2 1/2) (^ d 1/2) (^ g -1/2) (^ (* -1 g (cos (+ e1 (* 1/2 pi) (* f x)))) 1/2) (^ (* d (sin (+ e1 (* 1/2 pi) (* f x)))) -1/2))))))) (* -1/2 (^ d -1) (+ (* -1/4 (^ 2 1/2) (^ d -1/2) (^ g -1/2) (log (+ (* -1 (^ 2 1/2) (^ d -1/2) (^ g 1/2) (^ (* -1 g (cos (+ e1 (* 1/2 pi) (* f x)))) 1/2) (^ (* d (sin (+ e1 (* 1/2 pi) (* f x)))) -1/2)) (* (^ d -1) g) (* -1 (^ d -1) g (cos (+ e1 (* 1/2 pi) (* f x))) (^ (sin (+ e1 (* 1/2 pi) (* f x))) -1))))) (* 1/4 (^ 2 1/2) (^ d -1/2) (^ g -1/2) (log (+ (* (^ 2 1/2) (^ d -1/2) (^ g 1/2) (^ (* -1 g (cos (+ e1 (* 1/2 pi) (* f x)))) 1/2) (^ (* d (sin (+ e1 (* 1/2 pi) (* f x)))) -1/2)) (* (^ d -1) g) (* -1 (^ d -1) g (cos (+ e1 (* 1/2 pi) (* f x))) (^ (sin (+ e1 (* 1/2 pi) (* f x))) -1)))))))))))

(deftest "checkbranch: 4.2.2.2/0 — хорошие точки: ответ 'ok, подделка flip 'bad и отвергается"
  (assert-equal (integrate::int-cb-status (cb-dfe cb0-F cb0-f) (simplify cb0-f) 'x) 'ok)
  (assert-equal (integrate::int-cb-status (cb-dfe (cb-flip cb0-F) cb0-f) (simplify cb0-f) 'x) 'bad)
  (assert-true (cb-ok? (int-check-rubi-how cb0-F cb0-f 'x)))
  (assert-true (not (cb-ok? (int-check-rubi-how (cb-flip cb0-F) cb0-f 'x)))))

; 4.2.2.2/3: хороших точек нет ни при каких параметрах (√(sin θ), √(d cos θ) с d > 0 и √(−sin 2θ) одновременно > 0 не бывают);
; решает большинство по широкой выборке: ответ ≈ 94 % совпадений, flip ≈ 6 % (раньше flip набирал 5 из 26 и принимался)
(define cb3-f (math-read "1/(sqrt(d*cos(e1 + f*x))*sqrt(g*sin(e1 + f*x))*(a + b*cos(e1 + f*x)))"))
(define cb3-F '(+ (* -1 (^ a -1) b (^ d -1) (+ (* 2 (^ 2 1/2) (^ d 1/2) (^ f -1) (^ (+ (* -1 (^ a 2)) (^ b 2)) -1/2) (elliptic-pi (* -1 a (^ (+ b (* -1 (^ (+ (* -1 (^ a 2)) (^ b 2)) 1/2))) -1)) (asin (* (^ d -1/2) (sqrt (* -1 d (sin (+ e1 (* -1/2 pi) (* f x))))) (^ (sqrt (+ 1 (cos (+ e1 (* -1/2 pi) (* f x))))) -1))) %i)) (* -2 (^ 2 1/2) (^ d 1/2) (^ f -1) (^ (+ (* -1 (^ a 2)) (^ b 2)) -1/2) (elliptic-pi (* -1 a (^ (+ b (^ (+ (* -1 (^ a 2)) (^ b 2)) 1/2)) -1)) (asin (* (^ d -1/2) (sqrt (* -1 d (sin (+ e1 (* -1/2 pi) (* f x))))) (^ (sqrt (+ 1 (cos (+ e1 (* -1/2 pi) (* f x))))) -1))) %i))) (^ (sqrt (* g (cos (+ e1 (* -1/2 pi) (* f x))))) -1) (sqrt (cos (+ e1 (* -1/2 pi) (* f x))))) (* (^ a -1) (^ f -1) (elliptic-f (+ e1 (* -3/4 pi) (* f x)) (^ 2 1/2)) (^ (sqrt (* -1 d (sin (+ e1 (* -1/2 pi) (* f x))))) -1) (^ (sqrt (* g (cos (+ e1 (* -1/2 pi) (* f x))))) -1) (sqrt (sin (+ (* 2 e1) (* -1 pi) (* 2 f x)))))))

(deftest "checkbranch: 4.2.2.2/3 — хороших точек нет, широкое большинство: ответ принимается, flip — нет"
  (assert-equal (integrate::int-cb-status (cb-dfe cb3-F cb3-f) (simplify cb3-f) 'x) #f)
  (assert-true (cb-ok? (int-check-rubi-how cb3-F cb3-f 'x)))
  (assert-true (not (cb-ok? (int-check-rubi-how (cb-flip cb3-F) cb3-f 'x)))))

; 1.1.1.7/8: верный ответ совпадал лишь в 4 точках из 26 двух фиксированных наборов (правило большинства по ним его отвергло бы);
; на широкой выборке — ≈ 78 % совпадений; flip не совпадает нигде
(define cb8-f (math-read "(A + B*x)/((a + b*x)^(3/2)*sqrt(c + d*x)*sqrt(e1 + f*x)*sqrt(g + h*x))"))
(define cb8-F '(+ (* -2 (^ (+ a (* b x)) -1/2) (^ (+ (* -1 a d) (* b c)) -1) (^ (+ (* -1 a f) (* b e1)) -1) (^ (+ (* -1 a h) (* b g)) -1) (+ (* A (^ b 2)) (* -1 B a b)) (sqrt (+ c (* d x))) (sqrt (+ e1 (* f x))) (sqrt (+ g (* h x)))) (* (^ (+ (* -1 a d) (* b c)) -1) (^ (+ (* -1 a f) (* b e1)) -1) (^ (+ (* -1 a h) (* b g)) -1) (+ (* -1 (^ b -1) (^ d -1) (^ f -1) (^ h -1) (+ (* -1 c h) (* d g)) (+ (* 2 A (^ b 2) d f h) (* -2 B a b d f h)) (^ (+ (* c h) (* -1 d g)) -1/2) (^ (+ (* e1 h) (* -1 f g)) 1/2) (elliptic-e (asin (* (^ (+ (* c h) (* -1 d g)) 1/2) (^ (+ (* e1 h) (* -1 f g)) -1/2) (^ (sqrt (+ c (* d x))) -1) (sqrt (+ e1 (* f x))))) (^ (* -1 (^ (+ (* -1 a f) (* b e1)) -1) (^ (+ (* -1 c h) (* d g)) -1) (+ (* -1 e1 h) (* f g)) (+ (* a d) (* -1 b c))) 1/2)) (^ (sqrt (* (+ a (* b x)) (^ (+ c (* d x)) -1) (^ (+ (* -1 a f) (* b e1)) -1) (+ (* -1 c f) (* d e1)))) -1) (sqrt (* (^ (+ c (* d x)) -1) (+ g (* h x)) (^ (+ (* -1 e1 h) (* f g)) -1) (+ (* c f) (* -1 d e1)))) (sqrt (+ a (* b x))) (^ (sqrt (+ g (* h x))) -1)) (* (^ b -1) (^ d -1) (^ f -1) (^ h -1) (+ (* 2 A a (^ b 2) (^ d 2) e1 f (^ h 2)) (* 2 A a (^ b 2) (^ d 2) (^ f 2) g h) (* -2 A (^ a 2) b (^ d 2) (^ f 2) (^ h 2)) (* -2 A (^ b 3) (^ d 2) e1 f g h) (* -2 B a (^ b 2) c d e1 f (^ h 2)) (* -2 B a (^ b 2) c d (^ f 2) g h) (* 2 B (^ a 2) b c d (^ f 2) (^ h 2)) (* 2 B (^ b 3) c d e1 f g h)) (^ (+ (* a d) (* -1 b c)) -1/2) (^ (+ (* a h) (* -1 b g)) -1/2) (elliptic-f (asin (* (^ (+ (* a d) (* -1 b c)) -1/2) (^ (+ (* a h) (* -1 b g)) 1/2) (sqrt (+ c (* d x))) (^ (sqrt (+ g (* h x))) -1))) (^ (* -1 (+ (* a d) (* -1 b c)) (^ (+ (* a h) (* -1 b g)) -1) (^ (+ (* c f) (* -1 d e1)) -1) (+ (* e1 h) (* -1 f g))) 1/2)) (^ (sqrt (* (+ a (* b x)) (^ (+ g (* h x)) -1) (+ (* -1 c h) (* d g)) (^ (+ (* a d) (* -1 b c)) -1))) -1) (sqrt (* (+ e1 (* f x)) (^ (+ g (* h x)) -1) (^ (+ (* c f) (* -1 d e1)) -1) (+ (* c h) (* -1 d g)))) (sqrt (+ a (* b x))) (^ (sqrt (+ e1 (* f x))) -1)) (* (^ b -1) (^ f -1) (^ h -1) (+ (* 2 A (^ b 2) d f h) (* -2 B a b d f h)) (sqrt (+ a (* b x))) (^ (sqrt (+ c (* d x))) -1) (sqrt (+ e1 (* f x))) (sqrt (+ g (* h x))))))))

(deftest "checkbranch: 1.1.1.7/8 — ответ принимается, flip отвергается"
  (assert-true (cb-ok? (int-check-rubi-how cb8-F cb8-f 'x)))
  (assert-true (not (cb-ok? (int-check-rubi-how (cb-flip cb8-F) cb8-f 'x)))))
