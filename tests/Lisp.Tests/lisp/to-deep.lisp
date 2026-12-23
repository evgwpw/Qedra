; TO.DEEP: константа log 2 / exp 5 в коэффициентах башни Риша (lib/constzero.lisp — cz-one-atom-verdict; lib/risch/field.lisp — rs-gcd
; по одному константному ядру; lib/risch/reduce.lisp — ПРС по требованию). Ответы сверяются дифференцированием (int-check).

; значение выражения по x в точке v; F — первообразная f: F′ = f и F′ = (эталон)′ в точках pts
(define (td-at e v) (eval-num (subst (list 'x v) e)))
(define (td-close? a b) (< (abs (- a b)) (* 1e-7 (+ 1 (abs a) (abs b)))))
(define (td-antiderivative? F f ref pts)
  (every? (lambda (v)
            (let ((d (td-at (diff 'x F) v)))
              (and (td-close? d (td-at f v)) (td-close? d (td-at (diff 'x ref) v)))))
          pts))

(deftest "to-deep/1: const-zero? — многочлен от log 2 с числами 10^38 и сокращением 38 цифр: не нуль (интервал 30 знаков не отделял)"
  (assert-equal (const-zero? '(+ (* 100000000000000000000000000000000000000 (log 2)) -69314718055994530941723212145817656807)) #f)
  (assert-equal (const-zero? '(+ (* (log 2) (log 2)) -1)) #f))

(deftest "to-deep/2: const-zero? — тождественный нуль по-прежнему нуль, два разных ядра (log 2, log 3) этим правилом не решаются"
  (assert-equal (const-zero? '(+ (* 2 (log 2)) (* -1 (log 4)))) #t)
  (assert-equal (const-zero? '(+ (* (log 2) (log 3)) (* -1 (log 3) (log 2)))) #t))

(deftest "to-deep/3: rs-gcd по одному константному ядру = Евклид (общий множитель x² + log 2)"
  (let* ((c '(log 2))
         (p (risch::rs-from-expr (list '* (list '+ (list '^ 'x 2) c) (list '+ (list '^ '%t1 3) (list '* 'x '%t1) 1)) '%t1))
         (a (risch::rs-from-expr (list '* (list '+ (list '^ 'x 2) c) (list '+ (list '^ '%t1 4) (list '* c '%t1) 'x)) '%t1))
         (b (risch::rs-from-expr (list '* (list '+ (list '^ 'x 2) c) (list '+ (list '^ '%t1 3) (list '* 2 '%t1) 5)) '%t1))
         (g1 (risch::rs-gcd a b)) (g2 (risch::rs-gcd-euclid a b)))
    (assert-equal (risch::rs-deg g1) (risch::rs-deg g2))
    (assert-true (risch::rs-zero? (risch::rs-to-expr (risch::rs-sub g1 g2) '%t1)))
    (assert-true (risch::rs-gcd-one-kernel? a b))
    (assert-equal (risch::rs-deg p) 3)))

(deftest "to-deep/4: hebisch/6400 — (x²(x⁵−2)² + 2 log 2)² в знаменателе, e^x: полный ответ (было: unknown констант, отказ за 20 с)"
  (let* ((f (math-eval "(2*log(2)+x^12-12*x^11-4*x^7+28*x^6+4*x^2-8*x)*exp(x)/(4*log(2)^2+2*(2*x^12-8*x^7+8*x^2)*log(2)+x^24-8*x^19+24*x^14-32*x^9+16*x^4)"))
         (r (risch-integrate f 'x)))
    (assert-true (pair? r))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (int-check r f 'x))))

(deftest "to-deep/6: hebisch/3273 — константа exp(3·exp(−exp 5)) = 1 + 10⁻⁶⁵: ответ по полевому сертификату (int-check двойной точности его не различал), сверка с эталоном корпуса"
  (let* ((f (math-eval "((-10*x*log(x)^2+(-10*x-10)*log(x)-10*x-10)*exp(3/exp(exp(5)))^2+(-20*x*log(x)^2+(-20*x-20)*log(x)-20*x-20)*exp(3/exp(exp(5)))-10*x*log(x)^2+(-10*x-10)*log(x)-10*x-10)/((x^4*log(x)^4+4*x^3*log(x)^3+(2*x^4+6*x^2)*log(x)^2+(4*x^3+4*x)*log(x)+x^4+2*x^2+1)*exp(3/exp(exp(5)))^2+(2*x^4*log(x)^4+8*x^3*log(x)^3+(4*x^4+22*x^2)*log(x)^2+(8*x^3+28*x)*log(x)+2*x^4+14*x^2+12)*exp(3/exp(exp(5)))+x^4*log(x)^4+4*x^3*log(x)^3+(2*x^4+16*x^2)*log(x)^2+(4*x^3+24*x)*log(x)+x^4+12*x^2+36)"))
         (ref (math-eval "5/((x*log(x)+1)^2+x^2+5/(exp(3/exp(exp(5)))+1))"))
         (r (risch-integrate f 'x)))
    (assert-true (pair? r))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (td-antiderivative? r f ref '(0.7 1.9)))))

(deftest "to-deep/5: hebisch/1353 — единственный лог-вычет: ПРС не считается (было: 26 с в rs-prs, отказ)"
  (let* ((f (math-eval "((8*x^2*log(2)+16*x^3)*exp(1/2*x/log(2))^4+(-64*x^3*log(2)-48*x^4)*exp(1/2*x/log(2))^3+(144*x^4*log(2)+48*x^5)*exp(1/2*x/log(2))^2+(-128*x^5*log(2)-16*x^6)*exp(1/2*x/log(2))+2*(exp(5)+20*x^6+x^2)*log(2))/(8*x^3*log(2)*exp(1/2*x/log(2))^4-32*x^4*log(2)*exp(1/2*x/log(2))^3+48*x^5*log(2)*exp(1/2*x/log(2))^2-32*x^6*log(2)*exp(1/2*x/log(2))+2*(-x*exp(5)+4*x^7+x^3)*log(2))"))
         (r (risch-integrate f 'x)))
    (assert-true (pair? r))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (int-check r f 'x))))
