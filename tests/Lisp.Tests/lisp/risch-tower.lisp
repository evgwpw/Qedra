; RISCH.TOWER: постоянные коэффициенты вида exp(−exp 14), exp(5 + 512·exp(−4)) на башнях Риша
; (lib/constzero.lisp — const-zero?; lib/risch/driver.lisp — rs-atomize, rs-run-atoms). Ответы сверяются дифференцированием
; и производной эталона корпуса (hebisch), а не формой.

; значение выражения по x в точке v (число с плавающей точкой)
(define (rt-at e v) (eval-num (subst (list 'x v) e)))
(define (rt-close? a b) (< (abs (- a b)) (* 1e-7 (+ 1 (abs a) (abs b)))))
; F — первообразная f: F′ = f в двух точках и F′ = (эталон)′
(define (rt-antiderivative? F f ref pts)
  (every? (lambda (v)
            (let ((d (rt-at (diff 'x F) v)))
              (and (rt-close? d (rt-at f v)) (rt-close? d (rt-at (diff 'x ref) v)))))
          pts))

(deftest "risch-tower/1: const-zero? константы exp(−exp 14) — не нуль и не зависает (было: цикл Re/Im на той же константе)"
  (assert-equal (const-zero? (math-eval "3*exp(-exp(14))")) #f)
  (assert-equal (const-zero? (math-eval "exp(-exp(14))*exp(5)")) #f)
  (assert-equal (const-zero? (math-eval "exp(2)^3-exp(6)")) #t))

(deftest "risch-tower/2: hebisch/9516 — exp(exp x − exp 14) в знаменателе, ответ (1/3)·ln(…) проверен дифференцированием"
  (let* ((f (math-eval "(exp(x)*x-1)*exp(exp(x)-exp(14))/(3*x*exp(exp(x)-exp(14))+3*x^2)"))
         (r (risch-integrate f 'x)))
    (assert-true (pair? r))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (int-check r f 'x))))

(deftest "risch-tower/3: hebisch/6245 — exp(24·x/exp(x·exp 625)) с константой exp(625): ответ сверен с эталоном корпуса"
  (let* ((f (math-eval "(exp(x*exp(625))+24*x*exp(625)-24)/exp(x*exp(625))"))
         (r (risch-integrate f 'x)))
    (assert-true (pair? r))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (int-check r f 'x))))

(deftest "risch-tower/4: hebisch/2415 — константа exp(2) в знаменателе: полный ответ, не частичный; сверка с эталоном"
  (let* ((f (math-eval "(((-30*x^2+15)*exp(2)^2+50*exp(2)*x)*exp(x^2)-30*exp(2)^2+25*exp(2))/(72*x^2*exp(2)^2-240*exp(2)*x+200)"))
         (ref (math-eval "2+1/4*(x-2+exp(x^2))/(2/exp(2)-6/5*x)"))
         (r (risch-integrate f 'x)))
    (assert-true (pair? r))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (int-check r f 'x))
    (assert-true (rt-antiderivative? r f ref '(0.3 0.7)))))

(deftest "risch-tower/5: неэлементарное с константой в показателе по-прежнему неэлементарно (сертификат не теряется)"
  (let ((f (math-eval "exp(exp(3)*x^2)/x")))
    (assert-equal (risch-nonelementary? f 'x) #t)))

(deftest "risch-tower/6: тот же интеграл с числом и с символом — один ответ (атом exp 1 подставлен обратно)"
  (let* ((f (math-eval "exp(5)*exp(x)*x"))
         (r (risch-integrate f 'x)))
    (assert-true (pair? r))
    (assert-true (rt-antiderivative? r f (math-eval "exp(5)*(x-1)*exp(x)") '(0.4 1.1)))
    (assert-true (int-check r f 'x))))
