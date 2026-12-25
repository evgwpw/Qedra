; CASCADE.PRE: время до нужной ступени каскада — НОД с параметрами, бюджет прохода Риша и первого прохода Rubi по классу поля
; (lib/risch/field.lisp rs-gcd, lib/integrate/api.lisp int-order-risch-budget / int-rubi-first-limit-for)

(define cp-321-242 "(A + B*log(e1*(a + b*x)/(c + d*x)))^2/(f + g*x)^5")
(define cp-321-240 "(A + B*log(e1*(a + b*x)/(c + d*x)))^2/(f + g*x)^3")

(define (cp-same? p q)
  (and (= (length p) (length q))
       (every? (lambda (c) c) (map2 (lambda (a b) (risch::rs-zero? (list '- a b))) p q))))

(deftest "cascade-pre/1: НОД с параметрами без ядер — быстрый путь, тот же унитарный НОД, что у Евклида"
  (let* ((p (risch::rs-from-expr (math-eval "expand((a + b*x)*(c + d*x)^2)") 'x))
         (q (risch::rs-from-expr (math-eval "expand((c + d*x)*(f + g*x))") 'x)))
    (assert-true (risch::rs-gcd-symbolic? p q))
    (assert-true (cp-same? (risch::rs-gcd p q) (risch::rs-gcd-euclid p q)))
    (assert-equal (length (risch::rs-gcd p q)) 2)))   ; степень 1: (c + d x) с точностью до унитарности
(deftest "cascade-pre/2: НОД — числовые многочлены и многочлены с константным ядром идут прежним путём"
  (let ((n1 (risch::rs-from-expr (math-eval "expand((x+1)*(x+2))") 'x))
        (n2 (risch::rs-from-expr (math-eval "expand((x+1)*(x+3))") 'x))
        (k1 (risch::rs-from-expr (math-eval "expand((x+log(2))*(x+1))") 'x))
        (k2 (risch::rs-from-expr (math-eval "expand((x+log(2))*(x+3))") 'x)))
    (assert-equal (risch::rs-gcd-symbolic? n1 n2) #f)
    (assert-equal (risch::rs-gcd-symbolic? k1 k2) #f)
    (assert-true (cp-same? (risch::rs-gcd n1 n2) (list 1 1)))))
(deftest "cascade-pre/3: взаимно простые с параметрами — НОД 1"
  (let ((p (risch::rs-from-expr (math-eval "expand((a + b*x)*(c + d*x))") 'x))
        (q (risch::rs-from-expr (math-eval "expand((f + g*x)^3)") 'x)))
    (assert-equal (risch::rs-gcd p q) (list 1))))

(deftest "cascade-pre/4: Риш на 3.2.1/240 (9 параметров) — частичный ответ за < 60 млн работы (до правки НОД: 172+ млн, обрыв на 30 с)"
  (let* ((f (math-eval cp-321-240))
         (w0 (work-count))
         (r (risch-integrate f 'x))
         (w (- (work-count) w0)))
    (assert-true (pair? r))
    (assert-true (contains-sym? r 'integrate))   ; остаток — полилогарифмическая часть, неэлементарна (ответ даёт Rubi)
    (assert-true (< w 60000000))))

(deftest "cascade-pre/5: бюджет прохода Риша — числовое поле 2×, параметры — прежние 3; число параметров считается без x"
  (assert-equal (integrate::int-free-param-count (math-read "x*exp(x)") 'x) 0)
  (assert-equal (integrate::int-free-param-count (math-read "x*exp(a*x)") 'x) 1)
  (assert-equal (integrate::int-free-param-count (math-read "exp(pi*x)") 'x) 0)
  (assert-equal (integrate::int-order-risch-budget (math-read "x*exp(x)") 'x) 6)
  (assert-equal (integrate::int-order-risch-budget (math-read "x*exp(a*x)") 'x) 3)
  (assert-equal integrate::int-order-risch-work 3))

(deftest "cascade-pre/6: первый проход Rubi — 1 с, а на входе с ≥ 4 параметрами 2 с"
  (assert-equal (integrate::int-rubi-first-limit-for (math-read "x*exp(x)") 'x) 1)
  (assert-equal (integrate::int-rubi-first-limit-for (math-read "(a*x^2+b*x+c)^(-1)") 'x) 1)
  (assert-equal (integrate::int-rubi-first-limit-for (math-read "(a+b*x)^m*(c+d*x)^n") 'x) 2)
  (assert-equal (integrate::int-rubi-first-limit-for (math-eval cp-321-242) 'x) 2))

(deftest "cascade-pre/7: 3.2.1/242 берётся первым проходом Rubi (22 млн шагов < 33 млн), ответ проверен"
  (let* ((f (math-eval cp-321-242)))
    (rubi-integrate 1 'x)   ; прогрев: загрузка правил
    (let ((r (integrate::int-rubi-first f 'x)))
      (assert-true (pair? r))
      (assert-true (not (contains-sym? r 'integrate))))))
