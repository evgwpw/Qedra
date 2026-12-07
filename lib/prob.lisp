; prob.lisp — Шаг PROB: теория вероятностей и математическая статистика (точные символьные ответы).
;
; Распределение — ДАННЫЕ: выражение-голова с параметрами, например (normal_dist 0 1), (binomial_dist 10 1/2).
; Конструкторы проверяют параметры (числовые — строго, символьные принимаются) и не меняют форму.
; Свои распределения: (table_dist (v₁ …) (p₁ …)) — дискретное по таблице; (density_dist f x a b) — непрерывное
; по плотности f(x) на [a, b]. Конструктор своего распределения ПРОВЕРЯЕТ нормировку: интеграл/сумма плотности
; считается через integrate/sum и должен быть равен 1 — иначе ошибка «интеграл = …, не 1» (тихих вероятностей нет;
; не вычислился интеграл — тоже ошибка, а не молчаливое согласие).
;
; Операции (pdf/pmf, cdf, prob, expectation, moment, mgf) считаются ОБЩИМ движком через sum (дискретные,
; конечная числовая граница — прямая сумма) и integrate (непрерывные) по плотности; не вычислилось — невычисленная
; форма (операция d …), не ошибка. Табличные значения среднего, дисперсии и mgf встроенных распределений (dist-mean,
; dist-variance, dist-mgf) сверяются в тестах с общим движком (dist-expectation). Нормальное cdf — через erf.
; Бесконечные дискретные суммы (Пуассон, геометрическое) summation не берёт — общий движок отвечает невычисленной
; формой; табличное среднее/дисперсия тестами сверяются численно (частичные суммы).
;
; Выборка: sample-variance — несмещённая (n − 1), covariance — тоже n − 1; quantile-sample — метод 7 (R, Excel):
; h = (n − 1)·q, линейная интерполяция между порядковыми статистиками h⌊⌋ и ⌊h⌋ + 1. Выборка из одного элемента
; для дисперсии/ковариации — ошибка (а не 0 и не деление на 0).

(module prob
  (export bernoulli-dist binomial-dist poisson-dist geometric-dist uniform-discrete hypergeometric-dist
          uniform-dist normal-dist exponential-dist gamma-dist beta-dist chi2-dist student-dist f-dist
          triangular-dist cauchy-dist
          table-dist density-dist dist? dist-support dist-pdf dist-cdf dist-prob dist-mean dist-variance dist-stddev
          dist-moment dist-expectation dist-mgf dist-quantile dist-mass dist-check
          dist-sum dist-sum-check dist-product dist-product-check dist-quotient dist-quotient-check
          dist-max dist-max-check dist-min dist-min-check dist-transform dist-transform-check
          sample-mean sample-variance sample-stddev sample-median quantile-sample sample-covariance sample-correlation
          linear-regression frequencies bayes-posterior total-probability))

; ---------- общее ----------

(define pb-discrete-names '(bernoulli_dist binomial_dist poisson_dist geometric_dist uniform_discrete hypergeometric_dist))
(define pb-continuous-names '(uniform_dist normal_dist exponential_dist gamma_dist beta_dist chi2_dist student_dist f_dist triangular_dist cauchy_dist))

(define (pb-err name msg) (error (string-append name ": " msg)))
(define (pb-req ok name msg) (if ok #t (pb-err name msg)))

(define (dist? d)
  (and (pair? d)
       (or (member? (car d) pb-discrete-names) (member? (car d) pb-continuous-names)
           (equal? (car d) 'table_dist) (equal? (car d) 'density_dist))
       #t))

(define (pb-need-dist d name) (pb-req (dist? d) name "ожидается распределение (normal_dist(0, 1), binomial_dist(10, 1/2), …)"))

(define (pb-simp e) (simplify e))

; граница диапазона: число, inf, -inf или выражение; (* -1 inf) читается как -inf
(define (pb-bound b)
  (cond ((equal? b '(* -1 inf)) '-inf) (else b)))
(define (pb-inf? b) (or (equal? b 'inf) (equal? b '-inf)))

(define (pb-has? e s) (contains-sym? e s))

; значение кусочной функции в числовой точке (условия — отношения с числами)
(define (pb-cond-true? c)
  (and (not (equal? c #f)) (try (if c #t #f) (lambda (e) #f))))
(define (pb-pw-eval e)
  (if (and (pair? e) (equal? (car e) 'piecewise))
      (let loop ((bs (cdr e)))
        (if (null? bs)
            0
            (let* ((b (car bs)) (c (car b)) (val (cadr b)))
              (if (pb-cond-true? c) (pb-pw-eval val) (loop (cdr bs))))))
      e))

; значение выражения при x := v
(define (pb-at f x v)
  (let ((r (pb-simp (subst (list x v) f))))
    (if (number? v) (pb-pw-eval r) r)))

; число ли и не float-мусор: проверки параметров только для чисел
(define (pb-num-ok? p pred) (or (not (number? p)) (pred p)))

; ---------- конструкторы ----------

(define (bernoulli-dist p)
  (pb-req (pb-num-ok? p (lambda (q) (and (>= q 0) (<= q 1)))) "bernoulli_dist" "p должно лежать в [0, 1]")
  (list 'bernoulli_dist p))

(define (binomial-dist n p)
  (pb-req (pb-num-ok? n (lambda (q) (and (integer? q) (>= q 0)))) "binomial_dist" "n — целое ≥ 0")
  (pb-req (pb-num-ok? p (lambda (q) (and (>= q 0) (<= q 1)))) "binomial_dist" "p должно лежать в [0, 1]")
  (list 'binomial_dist n p))

(define (poisson-dist l)
  (pb-req (pb-num-ok? l (lambda (q) (> q 0))) "poisson_dist" "λ > 0")
  (list 'poisson_dist l))

(define (geometric-dist p)
  (pb-req (pb-num-ok? p (lambda (q) (and (> q 0) (<= q 1)))) "geometric_dist" "p должно лежать в (0, 1]")
  (list 'geometric_dist p))

(define (uniform-discrete a b)
  (pb-req (pb-num-ok? a integer?) "uniform_discrete" "a — целое")
  (pb-req (pb-num-ok? b integer?) "uniform_discrete" "b — целое")
  (pb-req (or (not (number? a)) (not (number? b)) (<= a b)) "uniform_discrete" "a ≤ b")
  (list 'uniform_discrete a b))

(define (hypergeometric-dist nn kk n)
  (pb-req (and (integer? nn) (integer? kk) (integer? n)) "hypergeometric_dist" "N, K, n — целые числа")
  (pb-req (and (>= kk 0) (<= kk nn) (>= n 0) (<= n nn)) "hypergeometric_dist" "0 ≤ K ≤ N и 0 ≤ n ≤ N")
  (list 'hypergeometric_dist nn kk n))

(define (uniform-dist a b)
  (pb-req (or (not (number? a)) (not (number? b)) (< a b)) "uniform_dist" "a < b")
  (list 'uniform_dist a b))

(define (normal-dist m s)
  (pb-req (pb-num-ok? s (lambda (q) (> q 0))) "normal_dist" "σ > 0")
  (list 'normal_dist m s))

(define (exponential-dist l)
  (pb-req (pb-num-ok? l (lambda (q) (> q 0))) "exponential_dist" "λ > 0")
  (list 'exponential_dist l))

(define (gamma-dist k th)
  (pb-req (pb-num-ok? k (lambda (q) (> q 0))) "gamma_dist" "k > 0")
  (pb-req (pb-num-ok? th (lambda (q) (> q 0))) "gamma_dist" "θ > 0")
  (list 'gamma_dist k th))

(define (beta-dist a b)
  (pb-req (pb-num-ok? a (lambda (q) (> q 0))) "beta_dist" "a > 0")
  (pb-req (pb-num-ok? b (lambda (q) (> q 0))) "beta_dist" "b > 0")
  (list 'beta_dist a b))

(define (chi2-dist k)
  (pb-req (pb-num-ok? k (lambda (q) (and (integer? q) (>= q 1)))) "chi2_dist" "k — целое ≥ 1")
  (list 'chi2_dist k))

(define (student-dist nu)
  (pb-req (pb-num-ok? nu (lambda (q) (> q 0))) "student_dist" "ν > 0")
  (list 'student_dist nu))

; распределение Фишера F(d1, d2): отношение (χ²₍d1₎/d1)/(χ²₍d2₎/d2); степени свободы > 0
(define (f-dist d1 d2)
  (pb-req (pb-num-ok? d1 (lambda (q) (> q 0))) "f_dist" "d1 > 0")
  (pb-req (pb-num-ok? d2 (lambda (q) (> q 0))) "f_dist" "d2 > 0")
  (list 'f_dist d1 d2))

; треугольное распределение на [a, c] с модой b (a < b < c): плотность — два линейных участка
(define (triangular-dist a b c)
  (pb-req (or (not (number? a)) (not (number? b)) (not (number? c)) (and (< a b) (< b c)))
          "triangular_dist" "нужно a < b < c (числовые параметры проверяются)")
  (list 'triangular_dist a b c))

; распределение Коши: location m, scale s > 0 (тяжёлые хвосты; среднего и дисперсии нет)
(define (cauchy-dist m s)
  (pb-req (pb-num-ok? s (lambda (q) (> q 0))) "cauchy_dist" "s > 0")
  (list 'cauchy_dist m s))

(define (table-dist vs ps)
  (pb-req (and (list? vs) (list? ps) (= (length vs) (length ps)) (not (null? vs)))
          "table_dist" "ожидаются два непустых списка одной длины: значения и вероятности")
  (pb-req (every? number? ps) "table_dist" "вероятности должны быть числами")
  (pb-req (every? (lambda (p) (>= p 0)) ps) "table_dist" "вероятность отрицательна")
  (let ((s (apply + ps)))
    (pb-req (equal? s 1) "table_dist" (string-append "сумма вероятностей = " (to-string s) ", не 1")))
  (list 'table_dist vs ps))

; density_dist(f, x, a, b): плотность f(x) на [a, b]; нормировка и неотрицательность проверяются
(define (density-dist f x a0 b0)
  (let ((a (pb-bound a0)) (b (pb-bound b0)))
    (pb-req (symbol? x) "density_dist" "вторым аргументом ожидается переменная")
    (let ((d (list 'density_dist f x a b)))
      (let ((m (dist-mass d)))
        (cond ((and (number? m) (not (= m 1)))
               (pb-err "density_dist" (string-append "интеграл плотности = " (to-string m) ", не 1")))
              ((and (not (number? m)) (not (pb-one? m)))
               (pb-err "density_dist" (string-append "интеграл плотности = " (to-string m) ", не 1 (или не вычислен)")))
              (else
               (pb-req (pb-nonneg-sampled? f x a b) "density_dist" "плотность принимает отрицательное значение")
               d))))))

; m = 1: точно или (для иррационального вида) численно до 1e-12 — ответ уже не молчаливый, интеграл вычислен
(define (pb-one? m)
  (if (equal? m 1)
      #t
      (let ((v (try (eval-num m) (lambda (e) #f))))
        (and (number? v) (< (abs (- v 1)) 1/1000000000000)))))

; на конечном носителе: 41 точка не даёт отрицательного значения (на бесконечном — не проверяется)
(define (pb-nonneg-sampled? f x a b)
  (if (and (number? a) (number? b))
      (let loop ((i 0))
        (if (> i 40)
            #t
            (let ((v (try (eval-num (pb-at f x (+ a (* (- b a) (/ i 40))))) (lambda (e) 0))))
              (if (and (number? v) (< v -1/1000000000000)) #f (loop (+ i 1))))))
      #t))

; ---------- носитель и плотность ----------

(define (pb-kind d)
  (cond ((member? (car d) pb-discrete-names) 'discrete)
        ((equal? (car d) 'table_dist) 'table)
        (else 'continuous)))

(define (pb-lo d)
  (let ((h (car d)) (a (cdr d)))
    (cond ((equal? h 'bernoulli_dist) 0) ((equal? h 'binomial_dist) 0) ((equal? h 'poisson_dist) 0)
          ((equal? h 'geometric_dist) 1) ((equal? h 'uniform_discrete) (car a))
          ((equal? h 'hypergeometric_dist) (max 0 (- (caddr a) (- (car a) (cadr a)))))
          ((equal? h 'uniform_dist) (car a))
          ((member? h '(normal_dist student_dist)) '-inf)
          ((member? h '(exponential_dist gamma_dist chi2_dist beta_dist f_dist)) 0)
          ((equal? h 'triangular_dist) (car a))
          ((equal? h 'cauchy_dist) '-inf)
          ((equal? h 'density_dist) (nth a 2))
          (else (error "prob: неизвестное распределение" d)))))

(define (pb-hi d)
  (let ((h (car d)) (a (cdr d)))
    (cond ((equal? h 'bernoulli_dist) 1) ((equal? h 'binomial_dist) (car a))
          ((member? h '(poisson_dist geometric_dist)) 'inf)
          ((equal? h 'uniform_discrete) (cadr a))
          ((equal? h 'hypergeometric_dist) (min (caddr a) (cadr a)))
          ((equal? h 'uniform_dist) (cadr a))
          ((member? h '(normal_dist student_dist exponential_dist gamma_dist chi2_dist f_dist)) 'inf)
          ((equal? h 'beta_dist) 1)
          ((equal? h 'triangular_dist) (caddr a))
          ((equal? h 'cauchy_dist) 'inf)
          ((equal? h 'density_dist) (nth a 3))
          (else (error "prob: неизвестное распределение" d)))))

; Γ(s) в замкнутом виде: целое > 0, полуцелое; иначе (gamma s)
(define (pb-gamma s)
  (cond ((and (integer? s) (> s 0)) (pb-simp (list 'gamma s)))
        ((and (number? s) (= (denom s) 2) (> s 0))
         (let loop ((r 1/2) (acc (list '^ 'pi 1/2)))
           (if (= r s) (pb-simp acc) (loop (+ r 1) (list '* r acc)))))
        (else (list 'gamma s))))

; плотность/функция вероятности как выражение от v (для табличного — не определена)
(define (pb-dens d v)
  (let ((h (car d)) (a (cdr d)))
    (cond
      ((equal? h 'bernoulli_dist)
       (let ((p (car a))) `(* (^ ,p ,v) (^ (+ 1 (* -1 ,p)) (+ 1 (* -1 ,v))))))
      ((equal? h 'binomial_dist)
       (let ((n (car a)) (p (cadr a)))
         `(* (binomial ,n ,v) (^ ,p ,v) (^ (+ 1 (* -1 ,p)) (+ ,n (* -1 ,v))))))
      ((equal? h 'poisson_dist)
       (let ((l (car a))) `(* (exp (* -1 ,l)) (^ ,l ,v) (^ (gamma (+ ,v 1)) -1))))
      ((equal? h 'geometric_dist)
       (let ((p (car a))) `(* ,p (^ (+ 1 (* -1 ,p)) (+ ,v -1)))))
      ((equal? h 'uniform_discrete)
       `(^ (+ ,(cadr a) (* -1 ,(car a)) 1) -1))
      ((equal? h 'hypergeometric_dist)
       (let ((nn (car a)) (kk (cadr a)) (n (caddr a)))
         `(* (binomial ,kk ,v) (binomial ,(- nn kk) (+ ,n (* -1 ,v))) (^ ,(binomial nn n) -1))))
      ((equal? h 'uniform_dist) `(^ (+ ,(cadr a) (* -1 ,(car a))) -1))
      ((equal? h 'normal_dist)
       (let ((m (car a)) (s (cadr a)))
         `(* (^ (* 2 pi) -1/2) (^ ,s -1) (exp (* -1/2 (^ (+ ,v (* -1 ,m)) 2) (^ ,s -2))))))
      ((equal? h 'exponential_dist)
       (let ((l (car a))) `(* ,l (exp (* -1 ,l ,v)))))
      ((equal? h 'gamma_dist)
       (let ((k (car a)) (th (cadr a)))
         `(* (^ ,v (+ ,k -1)) (exp (* -1 ,v (^ ,th -1))) (^ ,(pb-gamma k) -1) (^ ,th (* -1 ,k)))))
      ((equal? h 'beta_dist)
       (let ((p (car a)) (q (cadr a)))
         `(* ,(pb-simp `(* ,(pb-gamma (pb-simp `(+ ,p ,q))) (^ ,(pb-gamma p) -1) (^ ,(pb-gamma q) -1)))
             (^ ,v (+ ,p -1)) (^ (+ 1 (* -1 ,v)) (+ ,q -1)))))
      ((equal? h 'triangular_dist)
       (let ((a (car a)) (b (cadr a)) (c (caddr a)))
         `(piecewise (((< ,v ,b) (* 2 (+ ,v (* -1 ,a)) (^ (* (+ ,b (* -1 ,a)) (+ ,c (* -1 ,a))) -1)))
                      ((<= ,v ,c) (* 2 (+ ,c (* -1 ,v)) (^ (* (+ ,c (* -1 ,b)) (+ ,c (* -1 ,a))) -1)))
                      (else 0)))))
      ((equal? h 'cauchy_dist)
       (let ((m (car a)) (s (cadr a)))
         `(^ (* pi ,s (+ 1 (^ (* (+ ,v (* -1 ,m)) (^ ,s -1)) 2))) -1)))
      ((equal? h 'chi2_dist)
       (let ((k (car a)))
         `(* (^ ,v (+ (* 1/2 ,k) -1)) (exp (* -1/2 ,v)) (^ ,(pb-gamma (pb-simp `(* 1/2 ,k))) -1) (^ 2 (* -1/2 ,k)))))
      ((equal? h 'student_dist)
       (let ((nu (car a)))
         `(* ,(pb-simp `(* ,(pb-gamma (pb-simp `(* 1/2 (+ ,nu 1)))) (^ ,(pb-gamma (pb-simp `(* 1/2 ,nu))) -1)
                           (^ (* ,nu pi) -1/2)))
             (^ (+ 1 (* ,v ,v (^ ,nu -1))) (* -1/2 (+ ,nu 1))))))
      ((equal? h 'f_dist)
       (let ((d1 (car a)) (d2 (cadr a)))
         `(* ,(pb-simp `(* ,(pb-gamma (pb-simp `(* 1/2 (+ ,d1 ,d2)))) (^ ,(pb-gamma (pb-simp `(* 1/2 ,d1))) -1)
                           (^ ,(pb-gamma (pb-simp `(* 1/2 ,d2))) -1) (^ (* ,d1 (^ ,d2 -1)) (* 1/2 ,d1))))
             (^ ,v (+ (* 1/2 ,d1) -1)) (^ (+ 1 (* ,d1 ,v (^ ,d2 -1))) (* -1/2 (+ ,d1 ,d2))))))
      ((equal? h 'density_dist)
       (if (equal? (cadr a) v) (car a) (pb-simp (subst (list (cadr a) v) (car a)))))
      (else (error "prob: плотность неизвестного распределения" d)))))

; описание носителя: (вид нижняя верхняя)
(define (dist-support d)
  (pb-need-dist d "dist_support")
  (if (equal? (car d) 'table_dist)
      (let ((s (sort (pb-vals d) <))) (list 'table (car s) (last s)))
      (list (pb-kind d) (pb-lo d) (pb-hi d))))

; ---------- суммы и интегралы ----------

(define (pb-unevaluated? r) (or (equal? r #f) (and (pair? r) (or (pb-has? r 'integrate) (pb-has? r 'sum)))))

; Σ_{k=lo}^{hi} term; #f — не вычислилась
(define (pb-sum term v lo hi)
  (cond ((and (number? lo) (number? hi))
         (cond ((< hi lo) 0)
               ((> (- hi lo) 3000) (pb-sum-symbolic term v lo hi))
               (else (pb-simp (cons '+ (let loop ((k hi) (acc '()))
                                          (if (< k lo) acc (loop (- k 1) (cons (pb-at term v k) acc)))))))))
        (else (pb-sum-symbolic term v lo hi))))

(define (pb-sum-symbolic term v lo hi)
  (let ((r (try (sum-symbolic term v lo hi) (lambda (e) #f))))
    (if (pb-unevaluated? r) #f (pb-simp r))))

(define (pb-int f v lo hi)
  (let ((r (try (integrate f v lo hi) (lambda (e) #f))))
    (if (pb-unevaluated? r) #f (pb-simp r))))

; ---------- общие операции ----------

; E[g] для треугольного распределения: два линейных участка плотности
(define (pb-tri-expectation g x d)
  (let* ((a (cadr d)) (b (caddr d)) (c (nth d 3))
         (d1 (pb-simp (list '* (list '- b a) (list '- c a))))
         (d2 (pb-simp (list '* (list '- c b) (list '- c a))))
         (f1 (list '* 2 (list '- x a) (list '^ d1 -1)))
         (f2 (list '* 2 (list '- c x) (list '^ d2 -1)))
         (r1 (pb-int (list '* g f1) x a b))
         (r2 (pb-int (list '* g f2) x b c)))
    (if (and r1 r2) (pb-simp (list '+ r1 r2)) (list 'expectation g x d))))

; E[g(v)]
(define (dist-expectation g v d)
  (pb-need-dist d "expectation")
  (let ((k (pb-kind d)))
    (let ((r (cond ((equal? k 'table)
                    (pb-simp (cons '+ (map2 (lambda (x p) (list '* p (pb-at g v x))) (pb-vals d) (pb-probs d)))))
                   ((equal? k 'discrete)
                    (or (pb-sum (list '* g (pb-dens d v)) v (pb-lo d) (pb-hi d))
                        (pb-poly-expectation g v d)))
                   ((equal? (car d) 'triangular_dist) (pb-tri-expectation g v d))
                   ((equal? (car d) 'normal_dist)
                    ; стандартизация x = μ + σ·v: интегралы от степеней v·e^{−v²/2} берутся
                    (let ((g2 (pb-at g v (list '+ (cadr d) (list '* (caddr d) v)))))
                      (pb-int (list '* g2 (pb-dens (list 'normal_dist 0 1) v)) v '-inf 'inf)))
                   (else (pb-int (list '* g (pb-dens d v)) v (pb-lo d) (pb-hi d))))))
      (if r r (list 'expectation g v d)))))

; E[g] для многочлена g по v на бесконечном дискретном носителе (суммы бесконечные — summation их не берёт):
; Σ cᵢ·E[Xⁱ], моменты — из mgf (dist-moment); не многочлен — #f
(define (pb-poly-expectation g v d)
  (if (and (pb-mgf-table d 't) (try (polynomial? g v) (lambda (e) #f)))
      (let ((n (degree g v)))
        (pb-simp (cons '+ (let loop ((i 0) (acc '()))
                            (if (> i n) (reverse acc)
                                (loop (+ i 1) (cons (list '* (coeff g v i) (dist-moment d i)) acc)))))))
      #f))

; суммарная масса плотности: 1 для корректного распределения
(define (dist-mass d)
  (pb-need-dist d "dist_mass")
  (let ((k (pb-kind d)))
    (cond ((member? (car d) '(triangular_dist cauchy_dist)) 1)
          ((equal? k 'table) (pb-simp (apply + (pb-probs d))))
          ((equal? k 'discrete) (or (pb-sum (pb-dens d 'x) 'x (pb-lo d) (pb-hi d)) (list 'dist-mass d)))
          (else (or (pb-int (pb-dens d 'x) 'x (pb-lo d) (pb-hi d)) (list 'dist-mass d))))))

; dist_check: #t — нормировка подтверждена (точно или численно 1e-12); unknown — сумма/интеграл не вычислены
; (бесконечные дискретные суммы); (not_normalized m) — масса m ≠ 1
(define (dist-check d)
  (let ((m (dist-mass d)))
    (cond ((pb-unevaluated-form? m) 'unknown)
          ((pb-one? m) #t)
          (else (list 'not_normalized m)))))
(define (pb-unevaluated-form? m) (and (pair? m) (equal? (car m) 'dist-mass)))

(define (pb-in-support-cond x d)
  (let ((lo (pb-lo d)) (hi (pb-hi d)))
    (if (not (pb-inf? lo)) (record-condition (list '>= x lo) "x внутри носителя распределения") #f)
    (if (not (pb-inf? hi)) (record-condition (list '<= x hi) "x внутри носителя распределения") #f)
    #t))

; pdf/pmf в точке; вне носителя 0; символьная точка — формула и условие носителя
(define (dist-pdf d x0)
  (pb-need-dist d "pdf")
  (let ((k (pb-kind d)))
    (cond ((equal? k 'table)
           (let loop ((vs (pb-vals d)) (ps (pb-probs d)) (acc 0))
             (cond ((null? vs) acc)
                   ((equal? (car vs) x0) (loop (cdr vs) (cdr ps) (+ acc (car ps))))
                   (else (loop (cdr vs) (cdr ps) acc)))))
          ((equal? (car d) 'triangular_dist)
           (let* ((a (cadr d)) (b (caddr d)) (c (nth d 3))
                  (d1 (pb-simp (list '* (list '- b a) (list '- c a))))
                  (d2 (pb-simp (list '* (list '- c b) (list '- c a)))))
             (if (number? x0)
                 (cond ((or (< x0 a) (> x0 c)) 0)
                       ((< x0 b) (pb-simp (list '/ (list '* 2 (list '- x0 a)) d1)))
                       (else (pb-simp (list '/ (list '* 2 (list '- c x0)) d2))))
                 (pb-at (pb-dens d 'x) 'x x0))))
          ((number? x0)
           (let ((lo (pb-lo d)) (hi (pb-hi d)))
             (if (or (and (number? lo) (< x0 lo)) (and (number? hi) (> x0 hi))
                     (and (equal? k 'discrete) (not (integer? x0))))
                 0
                 (pb-at (pb-dens d 'x) 'x x0))))
          (else
           (pb-in-support-cond x0 d)
           (pb-at (pb-dens d 'x) 'x x0)))))

(define (pb-normal-cdf m s x)
  (pb-simp `(* 1/2 (+ 1 (erf (* (+ ,x (* -1 ,m)) (^ ,s -1) (^ 2 -1/2)))))))

; F(x) = P(X ≤ x)
(define (dist-cdf d x0)
  (pb-need-dist d "cdf")
  (let ((k (pb-kind d)) (x (pb-bound x0)))
    (cond ((equal? x 'inf) 1)
          ((equal? x '-inf) 0)
          ((equal? k 'table)
           (if (number? x)
               (let loop ((vs (pb-vals d)) (ps (pb-probs d)) (acc 0))
                 (cond ((null? vs) acc)
                       ((<= (car vs) x) (loop (cdr vs) (cdr ps) (+ acc (car ps))))
                       (else (loop (cdr vs) (cdr ps) acc))))
               (list 'cdf d x)))
          ((equal? (car d) 'triangular_dist)
           (let* ((a (cadr d)) (b (caddr d)) (c (nth d 3))
                  (d1 (pb-simp (list '* (list '- b a) (list '- c a))))
                  (d2 (pb-simp (list '* (list '- c b) (list '- c a)))))
             (cond ((and (number? x) (number? a) (<= x a)) 0)
                   ((and (number? x) (number? b) (<= x b))
                    (pb-simp (list '/ (list '^ (list '- x a) 2) d1)))
                   ((and (number? x) (number? c) (< x c))
                    (pb-simp (list '- 1 (list '/ (list '^ (list '- c x) 2) d2))))
                   ((number? x) 1)
                   (else
                    (list 'piecewise
                          (list (list (list '<= x a) 0)
                                (list (list '<= x b) (list '/ (list '^ (list '- x a) 2) d1))
                                (list (list '<= x c) (list '- 1 (list '/ (list '^ (list '- c x) 2) d2)))
                                (list 'else 1)))))))
          ((equal? (car d) 'cauchy_dist)
           (let ((m (cadr d)) (s (caddr d)))
             (pb-simp (list '+ 1/2 (list '/ (list 'atan (list '/ (list '- x m) s)) 'pi)))))
          ((equal? (car d) 'normal_dist) (pb-normal-cdf (cadr d) (caddr d) x))
          ((equal? k 'discrete)
           (let ((lo (pb-lo d)) (hi (pb-hi d)))
             (cond ((not (number? x)) (list 'cdf d x))
                   ((< x lo) 0)
                   ((and (number? hi) (>= x hi)) 1)
                   (else (or (pb-sum (pb-dens d 'x) 'x lo (floor x)) (list 'cdf d x))))))
          (else
           (let ((lo (pb-lo d)) (hi (pb-hi d)))
             (cond ((and (number? x) (number? lo) (<= x lo)) 0)
                   ((and (number? x) (number? hi) (>= x hi)) 1)
                   (else
                    (let ((r (pb-int (pb-dens d 't) 't lo x)))
                      (if r
                          (begin (if (not (number? x)) (pb-in-support-cond x d) #f) r)
                          (list 'cdf d x))))))))))

; P(a ≤ X ≤ b)
(define (dist-prob d a0 b0)
  (pb-need-dist d "prob")
  (let ((a (pb-bound a0)) (b (pb-bound b0)) (k (pb-kind d)))
    (cond ((and (number? a) (number? b) (< b a)) 0)
          ((equal? k 'table)
           (if (and (or (number? a) (pb-inf? a)) (or (number? b) (pb-inf? b)))
               (let loop ((vs (pb-vals d)) (ps (pb-probs d)) (acc 0))
                 (cond ((null? vs) acc)
                       ((and (or (equal? a '-inf) (>= (car vs) a)) (or (equal? b 'inf) (<= (car vs) b)))
                        (loop (cdr vs) (cdr ps) (+ acc (car ps))))
                       (else (loop (cdr vs) (cdr ps) acc))))
               (list 'prob d a b)))
          ((not (and (or (number? a) (pb-inf? a)) (or (number? b) (pb-inf? b)))) (list 'prob d a b))
          ((member? (car d) '(normal_dist triangular_dist cauchy_dist))
           (pb-simp (expand (list '+ (dist-cdf d b) (list '* -1 (dist-cdf d a))))))
          ((equal? k 'discrete)
           (let* ((lo (pb-lo d)) (hi (pb-hi d))
                  (lo2 (if (equal? a '-inf) lo (max lo (ceiling a))))
                  (hi2 (cond ((equal? b 'inf) hi) ((equal? hi 'inf) (floor b)) (else (min hi (floor b))))))
             (cond ((and (number? hi2) (< hi2 lo2)) 0)
                   ((equal? hi2 'inf)
                    (if (<= lo2 lo) 1
                        (let ((s (pb-sum (pb-dens d 'x) 'x lo (- lo2 1))))
                          (if s (pb-simp (list '+ 1 (list '* -1 s))) (list 'prob d a b)))))
                   (else (or (pb-sum (pb-dens d 'x) 'x lo2 hi2) (list 'prob d a b))))))
          (else
           (let* ((lo (pb-lo d)) (hi (pb-hi d))
                  (lo2 (cond ((pb-inf? lo) a) ((equal? a '-inf) lo) (else (max lo a))))
                  (hi2 (cond ((pb-inf? hi) b) ((equal? b 'inf) hi) (else (min hi b)))))
             (cond ((and (number? lo2) (number? hi2) (<= hi2 lo2)) 0)
                   (else (or (pb-int (pb-dens d 't) 't lo2 hi2) (list 'prob d a b)))))))))

; ---------- моменты ----------

; M(t) = E[e^{tX}]; #f — нет замкнутой формы в таблице
(define (pb-mgf-table d t)
  (let ((h (car d)) (a (cdr d)))
    (cond
      ((equal? h 'bernoulli_dist) `(+ 1 (* -1 ,(car a)) (* ,(car a) (exp ,t))))
      ((equal? h 'binomial_dist) `(^ (+ 1 (* -1 ,(cadr a)) (* ,(cadr a) (exp ,t))) ,(car a)))
      ((equal? h 'poisson_dist) `(exp (* ,(car a) (+ -1 (exp ,t)))))
      ((equal? h 'geometric_dist)
       (let ((p (car a)))
         `(* ,p (exp ,t) (^ (+ 1 (* -1 (+ 1 (* -1 ,p)) (exp ,t))) -1))))
      ((equal? h 'uniform_discrete)
       (let ((lo (car a)) (hi (cadr a)))
         `(* (+ (exp (* ,lo ,t)) (* -1 (exp (* ,(pb-simp `(+ ,hi 1)) ,t))))
             (^ (* (+ ,hi (* -1 ,lo) 1) (+ 1 (* -1 (exp ,t)))) -1))))
      ((equal? h 'uniform_dist)
       (let ((lo (car a)) (hi (cadr a)))
         `(* (+ (exp (* ,hi ,t)) (* -1 (exp (* ,lo ,t)))) (^ (* ,t (+ ,hi (* -1 ,lo))) -1))))
      ((equal? h 'normal_dist) `(exp (+ (* ,(car a) ,t) (* 1/2 (^ ,(cadr a) 2) (^ ,t 2)))))
      ((equal? h 'exponential_dist) `(* ,(car a) (^ (+ ,(car a) (* -1 ,t)) -1)))
      ((equal? h 'gamma_dist) `(^ (+ 1 (* -1 ,(cadr a) ,t)) (* -1 ,(car a))))
      ((equal? h 'chi2_dist) `(^ (+ 1 (* -2 ,t)) (* -1/2 ,(car a))))
      (else #f))))

(define (pb-mgf-cond d t)
  (if (number? t)
      #t
      (let ((h (car d)) (a (cdr d)))
        (cond ((equal? h 'exponential_dist) (record-condition (list '< t (car a)) "mgf существует при t < λ"))
              ((equal? h 'gamma_dist) (record-condition (list '< (list '* (cadr a) t) 1) "mgf существует при θt < 1"))
              ((equal? h 'chi2_dist) (record-condition (list '< (list '* 2 t) 1) "mgf существует при 2t < 1"))
              ((equal? h 'geometric_dist)
               (record-condition (list '< (list 'exp t) (list '^ (list '+ 1 (list '* -1 (car a))) -1))
                                 "mgf существует при (1 − p)·eᵗ < 1"))
              (else #t)))))

; mgf(d, t) = E[e^{tX}]
(define (dist-mgf d t)
  (pb-need-dist d "mgf")
  (cond ((member? (car d) '(student_dist cauchy_dist)) (pb-err "mgf" "у этого распределения производящей функции моментов нет"))
        ((pb-mgf-table d t) (pb-mgf-cond d t) (pb-simp (pb-mgf-table d t)))
        (else (let ((r (dist-expectation (list 'exp (list '* t 'x)) 'x d)))
                (if (and (pair? r) (equal? (car r) 'expectation)) (list 'mgf d t) r)))))

; значения и вероятности табличного распределения (в языке хранятся векторами — для печати [...])
(define (pb-vals d) (if (tensor? (cadr d)) (tensor->list (cadr d)) (cadr d)))
(define (pb-probs d) (if (tensor? (caddr d)) (tensor->list (caddr d)) (caddr d)))

; E[X]
(define (dist-mean d)
  (pb-need-dist d "mean")
  (let ((h (car d)) (a (cdr d)))
    (cond
      ((equal? h 'bernoulli_dist) (car a))
      ((equal? h 'binomial_dist) (pb-simp (list '* (car a) (cadr a))))
      ((equal? h 'poisson_dist) (car a))
      ((equal? h 'geometric_dist) (pb-simp (list '^ (car a) -1)))
      ((equal? h 'uniform_discrete) (pb-simp (list '* 1/2 (list '+ (car a) (cadr a)))))
      ((equal? h 'hypergeometric_dist) (pb-simp (list '* (caddr a) (cadr a) (list '^ (car a) -1))))
      ((equal? h 'uniform_dist) (pb-simp (list '* 1/2 (list '+ (car a) (cadr a)))))
      ((equal? h 'normal_dist) (car a))
      ((equal? h 'exponential_dist) (pb-simp (list '^ (car a) -1)))
      ((equal? h 'gamma_dist) (pb-simp (list '* (car a) (cadr a))))
      ((equal? h 'beta_dist) (pb-simp (list '* (car a) (list '^ (list '+ (car a) (cadr a)) -1))))
      ((equal? h 'triangular_dist)
       (pb-simp (list '* 1/3 (list '+ (car a) (cadr a) (caddr a)))))
      ((equal? h 'cauchy_dist) (pb-err "mean" "у распределения Коши среднего нет"))
      ((equal? h 'chi2_dist) (car a))
      ((equal? h 'f_dist)
       (let ((d2 (cadr a)))
         (cond ((not (number? d2)) (record-condition (list '> d2 2) "среднее F существует при d2 > 2")
                                   (pb-simp `(* ,d2 (^ (+ ,d2 -2) -1))))
               ((> d2 2) (pb-simp `(* ,d2 (^ (+ ,d2 -2) -1))))
               (else (pb-err "mean" "у распределения Фишера при d2 ≤ 2 среднего нет")))))
      ((equal? h 'student_dist)
       (let ((nu (car a)))
         (cond ((not (number? nu)) (record-condition (list '> nu 1) "среднее Стьюдента существует при ν > 1") 0)
               ((> nu 1) 0)
               (else (pb-err "mean" "у распределения Стьюдента при ν ≤ 1 среднего нет")))))
      (else (let ((r (dist-expectation 'x 'x d)))
              (if (and (pair? r) (equal? (car r) 'expectation)) (list 'mean d) r))))))

; Var X
(define (dist-variance d)
  (pb-need-dist d "variance")
  (let ((h (car d)) (a (cdr d)))
    (cond
      ((equal? h 'bernoulli_dist) (pb-simp `(* ,(car a) (+ 1 (* -1 ,(car a))))))
      ((equal? h 'binomial_dist) (pb-simp `(* ,(car a) ,(cadr a) (+ 1 (* -1 ,(cadr a))))))
      ((equal? h 'poisson_dist) (car a))
      ((equal? h 'geometric_dist) (pb-simp `(* (+ 1 (* -1 ,(car a))) (^ ,(car a) -2))))
      ((equal? h 'uniform_discrete)
       (pb-simp `(* 1/12 (+ (^ (+ ,(cadr a) (* -1 ,(car a)) 1) 2) -1))))
      ((equal? h 'hypergeometric_dist)
       (let ((nn (car a)) (kk (cadr a)) (n (caddr a)))
         (if (= nn 1) 0
             (pb-simp `(* ,n ,(/ kk nn) ,(- 1 (/ kk nn)) ,(/ (- nn n) (- nn 1)))))))
      ((equal? h 'uniform_dist) (pb-simp `(* 1/12 (^ (+ ,(cadr a) (* -1 ,(car a))) 2))))
      ((equal? h 'normal_dist) (pb-simp `(^ ,(cadr a) 2)))
      ((equal? h 'exponential_dist) (pb-simp `(^ ,(car a) -2)))
      ((equal? h 'gamma_dist) (pb-simp `(* ,(car a) (^ ,(cadr a) 2))))
      ((equal? h 'beta_dist)
       (pb-simp `(* ,(car a) ,(cadr a) (^ (+ ,(car a) ,(cadr a)) -2) (^ (+ ,(car a) ,(cadr a) 1) -1))))
      ((equal? h 'triangular_dist)
       (let ((a (car a)) (b (cadr a)) (c (caddr a)))
         (pb-simp `(* 1/18 (+ (^ ,a 2) (^ ,b 2) (^ ,c 2) (* -1 ,a ,b) (* -1 ,a ,c) (* -1 ,b ,c))))))
      ((equal? h 'cauchy_dist) (pb-err "variance" "у распределения Коши дисперсии нет"))
      ((equal? h 'chi2_dist) (pb-simp `(* 2 ,(car a))))

      ((equal? h 'f_dist)
       (let ((d1 (car a)) (d2 (cadr a)))
         (cond ((not (number? d2)) (record-condition (list '> d2 4) "дисперсия F существует при d2 > 4")
                                   (pb-simp `(* 2 (^ ,d2 2) (+ ,d1 ,d2 -2) (^ (* ,d1 (^ (+ ,d2 -2) 2) (+ ,d2 -4)) -1))))
               ((> d2 4) (pb-simp `(* 2 (^ ,d2 2) (+ ,d1 ,d2 -2) (^ (* ,d1 (^ (+ ,d2 -2) 2) (+ ,d2 -4)) -1))))
               ((> d2 2) 'inf)
               (else (pb-err "variance" "у распределения Фишера при d2 ≤ 2 дисперсии нет")))))
      ((equal? h 'student_dist)
       (let ((nu (car a)))
         (cond ((not (number? nu)) (record-condition (list '> nu 2) "дисперсия Стьюдента существует при ν > 2")
                                   (pb-simp `(* ,nu (^ (+ ,nu -2) -1))))
               ((> nu 2) (pb-simp `(* ,nu (^ (+ ,nu -2) -1))))
               ((> nu 1) 'inf)
               (else (pb-err "variance" "у распределения Стьюдента при ν ≤ 1 дисперсии нет")))))
      (else
       (let ((m (dist-mean d)) (m2 (dist-expectation '(^ x 2) 'x d)))
         (if (or (and (pair? m) (equal? (car m) 'mean)) (and (pair? m2) (equal? (car m2) 'expectation)))
             (list 'variance d)
             (pb-simp (list '+ m2 (list '* -1 (list '* m m))))))))))

(define (dist-stddev d)
  (let ((v (dist-variance d)))
    (if (or (equal? v 'inf) (and (pair? v) (equal? (car v) 'variance))) (list 'stddev d) (pb-simp (list '^ v 1/2)))))

; k-й начальный момент E[X^k]: производная mgf в нуле, иначе общий движок
(define (dist-moment d k)
  (pb-need-dist d "moment")
  (pb-req (and (integer? k) (>= k 0)) "moment" "порядок момента — целое ≥ 0")
  (cond ((equal? k 0) 1)
        ((equal? (car d) 'cauchy_dist) (pb-err "moment" "у распределения Коши моментов порядка ≥ 1 нет"))
        ((and (equal? (car d) 'student_dist) (number? (cadr d)) (<= (cadr d) k))
         (pb-err "moment" "момент порядка k у Стьюдента существует только при k < ν"))
        ; у равномерных mgf в t = 0 — устранимая особенность 0/0: производные в нуле подстановкой не берутся
        ((and (pb-mgf-table d 't) (not (member? (car d) '(student_dist uniform_dist uniform_discrete))))
         (let loop ((i 0) (e (pb-simp (pb-mgf-table d 't))))
           (if (= i k)
               (pb-simp (subst '(t 0) e))
               (loop (+ i 1) (pb-simp (diff 't e))))))
        (else
         (let ((r (dist-expectation (list '^ 'x k) 'x d)))
           (if (and (pair? r) (equal? (car r) 'expectation)) (list 'moment d k) r)))))

; квантиль F⁻¹(q): равномерные, показательное, табличное; иначе невычисленная форма
(define (dist-quantile d q)
  (pb-need-dist d "quantile")
  (pb-req (or (not (number? q)) (and (> q 0) (< q 1))) "quantile" "q должно лежать в (0, 1)")
  (let ((h (car d)) (a (cdr d)))
    (cond
      ((equal? h 'uniform_dist) (pb-simp `(+ ,(car a) (* ,q (+ ,(cadr a) (* -1 ,(car a)))))))
      ((equal? h 'exponential_dist) (pb-simp `(* (log (^ (+ 1 (* -1 ,q)) -1)) (^ ,(car a) -1))))
      ((and (equal? h 'triangular_dist) (number? q) (number? (car a)) (number? (cadr a)) (number? (caddr a)))
       (let* ((lo (car a)) (mode (cadr a)) (hi (caddr a))
              (pm (* (- mode lo) (/ 1 (- hi lo)))))
         (pb-simp (if (<= q pm)
                      (list '+ lo (list '^ (list '* q (- mode lo) (- hi lo)) 1/2))
                      (list '- hi (list '^ (list '* (- 1 q) (- hi mode) (- hi lo)) 1/2))))))
      ((equal? h 'cauchy_dist)
       (pb-simp (list '+ (car a) (list '* (cadr a) (list 'tan (list '* 'pi (list '- q 1/2)))))))
      ((and (equal? h 'normal_dist) (equal? q 1/2)) (car a))
      ((and (equal? h 'table_dist) (number? q))
       (let ((pairs (sort-pairs (map2 cons (pb-vals d) (pb-probs d)))))
         (let loop ((ps pairs) (acc 0))
           (let ((acc2 (+ acc (cdr (car ps)))))
             (if (or (>= acc2 q) (null? (cdr ps))) (car (car ps)) (loop (cdr ps) acc2))))))
      ((and (equal? h 'uniform_discrete) (number? q) (number? (car a)) (number? (cadr a)))
       (let ((n (+ (- (cadr a) (car a)) 1)))
         (+ (car a) (- (ceiling (* q n)) 1))))
      (else (list 'quantile d q)))))

(define (sort-pairs ps) (sort ps (lambda (x y) (< (car x) (car y)))))

; ---------- выборка ----------

(define (pb-data xs name)
  (pb-req (and (list? xs) (not (null? xs))) name "ожидается непустой список (вектор) чисел"))

(define (sample-mean xs)
  (pb-data xs "sample_mean")
  (pb-simp (list '* (apply + xs) (/ 1 (length xs)))))

(define (pb-sq x) (list '* x x))

(define (sample-variance xs)
  (pb-data xs "sample_variance")
  (pb-req (>= (length xs) 2) "sample_variance" "несмещённая дисперсия (n − 1) определена при n ≥ 2, в выборке один элемент")
  (let ((m (sample-mean xs)))
    (pb-simp (list '* (/ 1 (- (length xs) 1))
                   (cons '+ (map (lambda (x) (pb-sq (pb-simp (list '+ x (list '* -1 m))))) xs))))))

(define (sample-stddev xs) (pb-simp (list '^ (sample-variance xs) 1/2)))

(define (sample-median xs)
  (pb-data xs "median")
  (let* ((s (sort xs <)) (n (length s)))
    (if (= (mod n 2) 1)
        (nth s (quotient n 2))
        (pb-simp (list '* 1/2 (list '+ (nth s (- (quotient n 2) 1)) (nth s (quotient n 2))))))))

; квантиль выборки, метод 7: h = (n − 1)q, интерполяция между x₍⌊h⌋₊₁₎ и x₍⌊h⌋₊₂₎ (порядковые статистики с нуля)
(define (quantile-sample xs q)
  (pb-data xs "quantile_sample")
  (pb-req (and (number? q) (>= q 0) (<= q 1)) "quantile_sample" "q — число из [0, 1]")
  (let* ((s (sort xs <)) (n (length s)) (h (* (- n 1) q)) (i (floor h)) (f (- h i)))
    (if (>= i (- n 1))
        (last s)
        (pb-simp (list '+ (nth s i) (list '* f (list '+ (nth s (+ i 1)) (list '* -1 (nth s i)))))))))

(define (pb-pairs xs ys name)
  (pb-req (and (list? xs) (list? ys) (= (length xs) (length ys))) name "ожидаются два списка (вектора) одной длины")
  (pb-req (>= (length xs) 2) name "нужно хотя бы два наблюдения"))

(define (pb-centered xs)
  (let ((m (sample-mean xs))) (map (lambda (x) (pb-simp (list '+ x (list '* -1 m)))) xs)))

(define (pb-dot us vs) (pb-simp (cons '+ (map2 (lambda (u v) (list '* u v)) us vs))))

(define (sample-covariance xs ys)
  (pb-pairs xs ys "covariance")
  (pb-simp (list '* (/ 1 (- (length xs) 1)) (pb-dot (pb-centered xs) (pb-centered ys)))))

(define (sample-correlation xs ys)
  (pb-pairs xs ys "correlation")
  (let* ((cx (pb-centered xs)) (cy (pb-centered ys))
         (sxx (pb-dot cx cx)) (syy (pb-dot cy cy)) (sxy (pb-dot cx cy)))
    (pb-req (and (not (equal? sxx 0)) (not (equal? syy 0))) "correlation" "у одной из выборок нулевая дисперсия — корреляция не определена")
    (pb-simp (list '* sxy (list '^ (pb-simp (list '* sxx syy)) -1/2)))))

; МНК-прямая y = a + b·x: (a b), b = Sxy/Sxx, a = ȳ − b·x̄
(define (linear-regression xs ys)
  (pb-pairs xs ys "linear_regression")
  (let* ((cx (pb-centered xs)) (cy (pb-centered ys)) (sxx (pb-dot cx cx)) (sxy (pb-dot cx cy)))
    (pb-req (not (equal? sxx 0)) "linear_regression" "все x одинаковы — прямая не определена")
    (let ((b (pb-simp (list '* sxy (list '^ sxx -1)))))
      (list (pb-simp (list '+ (sample-mean ys) (list '* -1 b (sample-mean xs)))) b))))

; частоты: ((значение число) …) по возрастанию значения
(define (frequencies xs)
  (pb-data xs "frequencies")
  (let loop ((vs (sort xs <)) (acc '()))
    (cond ((null? vs) (reverse acc))
          ((and (pair? acc) (equal? (car (car acc)) (car vs)))
           (loop (cdr vs) (cons (list (car (car acc)) (+ 1 (cadr (car acc)))) (cdr acc))))
          (else (loop (cdr vs) (cons (list (car vs) 1) acc))))))

; ---------- полная вероятность и Байес ----------

(define (pb-prob? p) (and (number? p) (>= p 0) (<= p 1)))

(define (pb-check-hyp priors liks name)
  (pb-req (and (list? priors) (list? liks) (= (length priors) (length liks)) (not (null? priors)))
          name "ожидаются два списка одной длины: P(Hᵢ) и P(E | Hᵢ)")
  (pb-req (and (every? pb-prob? priors) (every? pb-prob? liks)) name "вероятности — числа из [0, 1]")
  (let ((s (apply + priors)))
    (pb-req (equal? s 1) name (string-append "априорные вероятности дают сумму " (to-string s) ", не 1"))))

; P(E) = Σ P(Hᵢ)·P(E | Hᵢ)
(define (total-probability priors liks)
  (pb-check-hyp priors liks "total_probability")
  (pb-simp (cons '+ (map2 (lambda (p l) (list '* p l)) priors liks))))

; P(Hᵢ | E) = P(Hᵢ)·P(E | Hᵢ) / P(E)
(define (bayes-posterior priors liks)
  (pb-check-hyp priors liks "bayes")
  (let ((pe (total-probability priors liks)))
    (pb-req (not (equal? pe 0)) "bayes" "P(E) = 0: свидетельство невозможно, апостериорные не определены")
    (map2 (lambda (p l) (pb-simp (list '* p l (list '^ pe -1)))) priors liks)))

; ---------- функции от независимых случайных величин (PROB.2.3) ----------
; Распределение результата — тоже данные: встроенное распределение, density_dist / table_dist
; или (unknown причина). Каждый производитель проверяет ответ своей …-check.

(define (df-zero? e)
  (or (equal? (simplify e) 0)
      (equal? (together (simplify e)) 0)
      (let ((v (try (eval-num e) (lambda (err) #f))))
        (and (number? v) (< (abs v) 0.000000001)))))

(define (df-int f v lo hi)
  (or (pb-int f v lo hi)
      (let ((F (try (integrate f v) (lambda (e) #f))))
        (if (and F (not (pb-unevaluated? F)))
            (pb-simp (list '- (pb-at F v hi) (pb-at F v lo)))
            #f))))

(define (df-eq? a b) (df-zero? (list '- a b)))
(define (df-float? x) (and (number? x) (equal? (type-of x) 'float)))

(define (df-ok? d)
  (and (dist? d)
       (let ((p (try (dist-prob d '-inf 'inf) (lambda (e) #f))))
         (and (number? p) (df-eq? p 1)))))

(define (df-dist-eq? a b)
  (and (pair? a) (pair? b) (equal? (car a) (car b))
       (= (length a) (length b))
       (every? (lambda (x) x) (map2 (lambda (u v) (df-eq? u v)) (cdr a) (cdr b)))))

(define (df-mom-ok? d m v)
  (and (df-eq? (dist-mean d) m) (df-eq? (dist-variance d) v)))

; известные итоги для суммы: X + Y из одного семейства
(define (df-sum-known d1 d2)
  (let ((h1 (car d1)) (h2 (car d2)))
    (cond
      ((and (equal? h1 'normal_dist) (equal? h2 'normal_dist))
       (let* ((m (pb-simp (list '+ (cadr d1) (cadr d2))))
              (v (pb-simp (list '+ (list '^ (caddr d1) 2) (list '^ (caddr d2) 2)))))
         (normal-dist m (pb-simp (list '^ v 1/2)))))
      ((and (equal? h1 'exponential_dist) (equal? h2 'exponential_dist) (df-eq? (cadr d1) (cadr d2)))
       (gamma-dist 2 (cadr d1)))
      ((and (equal? h1 'poisson_dist) (equal? h2 'poisson_dist))
       (poisson-dist (pb-simp (list '+ (cadr d1) (cadr d2)))))
      ((and (equal? h1 'binomial_dist) (equal? h2 'binomial_dist) (df-eq? (caddr d1) (caddr d2)))
       (binomial-dist (pb-simp (list '+ (cadr d1) (cadr d2))) (caddr d1)))
      ((and (equal? h1 'bernoulli_dist) (equal? h2 'bernoulli_dist) (df-eq? (cadr d1) (cadr d2)))
       (binomial-dist 2 (cadr d1)))
      ((and (equal? h1 'gamma_dist) (equal? h2 'gamma_dist) (df-eq? (caddr d1) (caddr d2)))
       (gamma-dist (pb-simp (list '+ (cadr d1) (cadr d2))) (caddr d1)))
      ((and (equal? h1 'chi2_dist) (equal? h2 'chi2_dist))
       (chi2-dist (pb-simp (list '+ (cadr d1) (cadr d2)))))
      ((and (equal? h1 'uniform_dist) (equal? h2 'uniform_dist)
            (df-eq? (cadr d1) (cadr d2)) (df-eq? (caddr d1) (caddr d2)))
       (triangular-dist (pb-simp (list '* 2 (cadr d1)))
                        (pb-simp (list '+ (cadr d1) (caddr d1)))
                        (pb-simp (list '* 2 (caddr d1)))))
      (else #f))))

; свёртка дискретных: конечные носители, все вероятности — числа
(define (df-discrete-sum d1 d2)
  (if (and (equal? (pb-kind d1) 'discrete) (equal? (pb-kind d2) 'discrete)
           (number? (pb-lo d1)) (number? (pb-hi d1))
           (number? (pb-lo d2)) (number? (pb-hi d2)))
      (let* ((lo1 (pb-lo d1)) (hi1 (pb-hi d1)) (lo2 (pb-lo d2)) (hi2 (pb-hi d2))
             (lo (+ lo1 lo2)) (hi (+ hi1 hi2)))
        (if (> (- hi lo) 200)
            #f
            (let ((ps (let loop ((z lo) (acc '()))
                        (if (> z hi) (reverse acc)
                            (loop (+ z 1) (cons (pb-sum-conv d1 d2 z lo1 hi1 lo2 hi2) acc))))))
              (if (every? number? ps)
                  (table-dist (let loop ((z lo) (acc '()))
                                (if (> z hi) (reverse acc) (loop (+ z 1) (cons z acc))))
                              ps)
                  #f))))
      #f))

(define (pb-sum-conv d1 d2 z lo1 hi1 lo2 hi2)
  (pb-simp (cons '+ (let loop ((k lo1) (acc '()))
                      (cond ((> k hi1) acc)
                            ((or (< (- z k) lo2) (> (- z k) hi2)) (loop (+ k 1) acc))
                            (else (loop (+ k 1)
                                        (cons (list '* (pb-at (pb-dens d1 'x) 'x k)
                                                    (pb-at (pb-dens d2 'x) 'x (- z k)))
                                              acc))))))))

; плотность свёртки для положительных носителей [0, +∞)
(define (df-cont-sum d1 d2)
  (if (and (df-eq? (pb-lo d1) 0) (df-eq? (pb-lo d2) 0)
           (equal? (pb-hi d1) 'inf) (equal? (pb-hi d2) 'inf))
      (let ((f (pb-int (list '* (pb-dens d1 't)
                             (pb-at (pb-dens d2 't) 't (list '- 'z 't)))
                       't 0 'z)))
        (if f (density-dist f 'z 0 'inf) #f))
      #f))

(define (df-exp-sum d1 d2)
  (if (and (equal? (car d1) 'exponential_dist) (equal? (car d2) 'exponential_dist)
           (not (df-eq? (cadr d1) (cadr d2))))
      (let* ((a (cadr d1)) (b (cadr d2))
             (f (list '* (list '* a b) (list '^ (list '- a b) -1)
                      (list '- (list 'exp (list '* -1 b 'z)) (list 'exp (list '* -1 a 'z))))))
        (density-dist (pb-simp f) 'z 0 'inf))
      #f))

(define (dist-sum d1 d2)
  (pb-need-dist d1 "dist-sum") (pb-need-dist d2 "dist-sum")
  (with-step ('dist-sum "Распределение суммы независимых величин" (list d1 d2))
    (let ((r (or (df-sum-known d1 d2) (df-discrete-sum d1 d2) (df-exp-sum d1 d2) (df-cont-sum d1 d2))))
      (if r
          (begin (pb-req (dist-sum-check d1 d2 r) "dist-sum" "сертификат суммы не прошёл") r)
          (list 'unknown "свёртка не выражается через известные распределения выбранным способом")))))

(define (dist-sum-check d1 d2 res)
  (try
   (begin
     (pb-need-dist d1 "dist-sum-check") (pb-need-dist d2 "dist-sum-check")
     (let ((known (df-sum-known d1 d2)))
       (and (df-ok? res)
            (if known
                (df-dist-eq? res known)
                (df-mom-ok? res (pb-simp (list '+ (dist-mean d1) (dist-mean d2)))
                            (pb-simp (list '+ (dist-variance d1) (dist-variance d2))))))))
   (lambda (e) #f)))

; произведение положительных величин: f_Z(z) = ∫ f_X(t)·f_Y(z/t)/t dt (t от z/hi_Y до hi_X)
(define (dist-product d1 d2)
  (pb-need-dist d1 "dist-product") (pb-need-dist d2 "dist-product")
  (with-step ('dist-product "Распределение произведения независимых величин" (list d1 d2))
    (let ((r (df-product-result d1 d2)))
      (if r
          (begin (pb-req (dist-product-check d1 d2 r) "dist-product" "сертификат произведения не прошёл") r)
          (list 'unknown "произведение: носители не положительные конечные или интеграл не взят")))))

(define (df-product-result d1 d2)
  (if (and (df-eq? (pb-lo d1) 0) (df-eq? (pb-lo d2) 0)
           (number? (pb-hi d1)) (number? (pb-hi d2)))
      (let* ((h1 (pb-hi d1)) (h2 (pb-hi d2))
             (f (df-int (list '* (pb-dens d1 't)
                              (pb-at (pb-dens d2 't) 't (list '/ 'z 't))
                              (list '^ 't -1))
                        't (pb-simp (list '/ 'z h2)) h1)))
        (if f (try (density-dist (pb-simp f) 'z 0 (* h1 h2)) (lambda (e) #f)) #f))
      #f))

(define (df-product-check d1 d2 res)
  (try
   (and (df-ok? res)
        (df-mom-ok? res
                    (pb-simp (list '* (dist-mean d1) (dist-mean d2)))
                    (pb-simp (list '- (list '* (dist-moment d1 2) (dist-moment d2 2))
                                   (list '* (dist-mean d1) (dist-mean d2)
                                         (dist-mean d1) (dist-mean d2))))))
   (lambda (e) #f)))

(define (dist-product-check d1 d2 res) (df-product-check d1 d2 res))

; частное: f_Z(z) = ∫ |t|·f_X(z t)·f_Y(t) dt; для нормальных с нулевым средним — Коши
(define (df-quotient-known d1 d2)
  (if (and (equal? (car d1) 'normal_dist) (equal? (car d2) 'normal_dist)
           (df-eq? (cadr d1) 0) (df-eq? (cadr d2) 0))
      (cauchy-dist 0 (pb-simp (list '/ (caddr d1) (caddr d2))))
      #f))

(define (df-quotient-result d1 d2)
  (or (df-quotient-known d1 d2)
      (if (and (df-eq? (pb-lo d1) 0) (equal? (pb-hi d1) 'inf)
               (df-eq? (pb-lo d2) 0) (equal? (pb-hi d2) 'inf))
          (let ((f (pb-int (list '* 't
                                 (pb-at (pb-dens d1 't) 't (list '* 'z 't))
                                 (pb-dens d2 't))
                           't 0 'inf)))
            (if f (try (density-dist (pb-simp f) 'z 0 'inf) (lambda (e) #f)) #f))
          #f)))

(define (dist-quotient d1 d2)
  (pb-need-dist d1 "dist-quotient") (pb-need-dist d2 "dist-quotient")
  (with-step ('dist-quotient "Распределение частного независимых величин" (list d1 d2))
    (let ((r (df-quotient-result d1 d2)))
      (if r
          (begin (pb-req (dist-quotient-check d1 d2 r) "dist-quotient" "сертификат частного не прошёл") r)
          (list 'unknown "частное: носители не положительные или интеграл не взят")))))

(define (df-quotient-check d1 d2 res)
  (try
   (let ((known (df-quotient-known d1 d2)))
     (and (df-ok? res)
          (if known
              (df-dist-eq? res known)
              (let ((m (try (dist-expectation (list '^ 'y -1) 'y d2) (lambda (e) #f)))
                    (m2 (try (dist-expectation (list '^ 'y -2) 'y d2) (lambda (e) #f))))
                (if (and (number? m) (number? m2))
                    (df-mom-ok? res
                                (pb-simp (list '* (dist-mean d1) m))
                                (pb-simp (list '- (list '* (dist-moment d1 2) m2)
                                               (list '* (dist-mean d1) m (dist-mean d1) m))))
                    #t)))))
   (lambda (e) #f)))

(define (dist-quotient-check d1 d2 res) (df-quotient-check d1 d2 res))



; ---------- максимум и минимум n независимых ----------
(define (df-extreme-known ds n want-max)
  (if (not n)
      (if (= (length ds) 1) (car ds) #f)
      (if (= n 1)
          (car ds)
          (let ((d (car ds)))
            (cond
              ((and want-max (equal? (car d) 'uniform_dist)
                    (df-eq? (cadr d) 0) (df-eq? (caddr d) 1))
               (beta-dist n 1))
              ((and (not want-max) (equal? (car d) 'uniform_dist)
                    (df-eq? (cadr d) 0) (df-eq? (caddr d) 1))
               (beta-dist 1 n))
              ((and (not want-max) (equal? (car d) 'exponential_dist))
               (exponential-dist (pb-simp (list '* n (cadr d)))))
              (else #f))))))

(define (df-extreme-cdf ds n want-max)
  (let ((fs (map (lambda (d) (dist-cdf d 'x)) ds)))
    (if want-max
        (if n (list '^ (car fs) n) (cons '* fs))
        (if n
            (pb-simp (list '- 1 (list '^ (list '- 1 (car fs)) n)))
            (pb-simp (list '- 1 (cons '* (map (lambda (g) (list '- 1 g)) fs))))))))

(define (df-extreme-lo ds want-max)
  (let loop ((xs ds) (v (if want-max '-inf 'inf)))
    (if (null? xs) v
        (let ((a (pb-lo (car xs))))
          (loop (cdr xs) (cond ((not (number? a)) v)
                               ((not (number? v)) a)
                               (want-max (max v a)) (else (min v a))))))))

(define (df-extreme-hi ds want-max)
  (let loop ((xs ds) (v (if want-max '-inf 'inf)))
    (if (null? xs) v
        (let ((a (pb-hi (car xs))))
          (loop (cdr xs) (cond ((equal? a 'inf) 'inf)
                               ((not (number? a)) v)
                               ((not (number? v)) a)
                               (want-max (max v a)) (else (min v a))))))))

(define (df-discrete-extreme ds n want-max)
  (if (and (every? (lambda (d) (and (equal? (pb-kind d) 'discrete)
                                     (number? (pb-lo d)) (number? (pb-hi d)))) ds))
      (let* ((lo (apply min (map pb-lo ds))) (hi (apply max (map pb-hi ds))))
        (if (> (- hi lo) 200)
            #f
            (let loop ((z lo) (vals '()) (ps '()))
              (if (> z hi)
                  (if (every? number? ps) (table-dist (reverse vals) (reverse ps)) #f)
                  (let ((f (df-extreme-cdf ds n want-max))
                        (fm (df-extreme-cdf ds n want-max)))
                    (let ((pz (pb-at f 'x z)) (pm (pb-at fm 'x (- z 1))))
                      (loop (+ z 1) (cons z vals)
                            (cons (pb-simp (list '- pz pm)) ps))))))))
      #f))

(define (df-extreme-result ds n want-max)
  (or (df-extreme-known ds n want-max)
      (df-discrete-extreme ds n want-max)
      (let ((F (df-extreme-cdf ds n want-max))
            (lo (df-extreme-lo ds want-max)) (hi (df-extreme-hi ds want-max)))
        (if (and (or (number? lo) (equal? lo '-inf))
                 (or (number? hi) (equal? hi 'inf)))
            (let ((f (pb-simp (diff 'x F))))
              (if (and (not (equal? f 0)) (not (equal? f '(diff x 0))))
                  (try (density-dist f 'x lo hi) (lambda (e) #f)) #f))
            #f))))

(define (df-extreme-ds d rest)
  (cond ((and (null? rest) (not (dist? d))) d)
        ((and (= (length rest) 1) (integer? (car rest))) (list d))
        (else (cons d rest))))

(define (dist-max d &rest rest)
  (let* ((n (if (and (= (length rest) 1) (integer? (car rest))) (car rest) #f))
         (ds (df-extreme-ds d rest)))
    (for-each (lambda (x) (pb-need-dist x "dist-max")) ds)
    (with-step ('dist-max "Распределение максимума независимых величин" (list ds n))
      (let ((r (df-extreme-result ds n #t)))
        (if r
            (begin (pb-req (df-extreme-check ds n #t r) "dist-max" "сертификат максимума не прошёл") r)
            (list 'unknown "максимум: CDF не выражается или плотность не проинтегрировалась"))))))

(define (dist-max-check d &rest rest)
  (df-extreme-check-call d rest #t))

(define (dist-min d &rest rest)
  (let* ((n (if (and (= (length rest) 1) (integer? (car rest))) (car rest) #f))
         (ds (df-extreme-ds d rest)))
    (for-each (lambda (x) (pb-need-dist x "dist-min")) ds)
    (with-step ('dist-min "Распределение минимума независимых величин" (list ds n))
      (let ((r (df-extreme-result ds n #f)))
        (if r
            (begin (pb-req (df-extreme-check ds n #f r) "dist-min" "сертификат минимума не прошёл") r)
            (list 'unknown "минимум: CDF не выражается или плотность не проинтегрировалась"))))))

(define (dist-min-check d &rest rest)
  (df-extreme-check-call d rest #f))


(define (df-extreme-check-call d rest want-max)
  (let* ((l (length rest))
         (n (if (and (= l 2) (integer? (car rest))) (car rest) #f))
         (ds (cond (n (list d))
                   ((= l 1) (if (dist? d) (list d) d))
                   (else (cons d (take rest (- l 1))))))
         (res (if n (cadr rest) (last rest))))
    (df-extreme-check ds n want-max res)))

(define (df-sample-points ds)
  (let* ((bounds (append (map pb-lo ds) (map pb-hi ds)))
         (nums (filter number? bounds))
         (base (list 0 1 2 3 5 10 -1 -2)))
    (sort (remove-dups (append (list 1/2 3/2)
                               base
                               (append-map (lambda (v) (list v (/ v 2) (+ v 1) (- v 1))) nums)))
          <)))

(define (remove-dups xs)
  (let loop ((ys xs) (acc '()))
    (cond ((null? ys) (reverse acc))
          ((member? (car ys) acc) (loop (cdr ys) acc))
          (else (loop (cdr ys) (cons (car ys) acc))))))

(define (df-extreme-cdf-ok? ds n want-max res)
  (let* ((F (df-extreme-cdf ds n want-max))
         (lo (df-extreme-lo ds want-max))
         (hi (df-extreme-hi ds want-max))
         (xs (filter (lambda (x)
                       (and (or (not (number? lo)) (>= x lo))
                            (or (not (number? hi)) (<= x hi))))
                     (df-sample-points ds))))
    (let loop ((rest xs) (k 0))
      (cond ((null? rest) (> k 0))
            (else
             (let ((e (try (pb-at F 'x (car rest)) (lambda (er) #f)))
                   (g (try (dist-cdf res (car rest)) (lambda (er) #f))))
               (if (and (number? e) (number? g))
                   (if (df-eq? e g) (loop (cdr rest) (+ k 1)) #f)
                   (loop (cdr rest) k))))))))

(define (df-extreme-moments ds n want-max)
  (if (every? (lambda (d) (and (equal? (pb-kind d) 'discrete)
                               (number? (pb-lo d)) (number? (pb-hi d)))) ds)
      (let* ((lo (apply min (map pb-lo ds))) (hi (apply max (map pb-hi ds)))
             (F (df-extreme-cdf ds n want-max)))
        (let loop ((z lo) (m 0) (m2 0))
          (if (> z hi)
              (list (pb-simp m) (pb-simp m2))
              (let ((p (pb-simp (list '- (pb-at F 'x z) (pb-at F 'x (- z 1))))))
                (loop (+ z 1) (+ m (* z p)) (+ m2 (* z z p)))))))
      (let* ((F (df-extreme-cdf ds n want-max))
             (f (pb-simp (diff 'x F)))
             (lo (df-extreme-lo ds want-max)) (hi (df-extreme-hi ds want-max))
             (m (pb-int (list '* 'x f) 'x lo hi))
             (m2 (pb-int (list '* (list '^ 'x 2) f) 'x lo hi)))
        (if (and m m2) (list m m2) #f))))

(define (df-extreme-check ds n want-max res)
  (try
   (and (df-ok? res)
        (let ((known (df-extreme-known ds n want-max)))
          (and (if known (df-dist-eq? res known) #t)
               (df-extreme-cdf-ok? ds n want-max res)
               (let ((mm (df-extreme-moments ds n want-max)))
                 (and mm (df-mom-ok? res (car mm)
                                     (pb-simp (list '- (cadr mm)
                                                    (list '* (car mm) (car mm))))))))))
   (lambda (e) #f)))

; ---------- монотонное (и кусочное) преобразование g(X) ----------
(define (df-transform-known d g x)
  (if (and (equal? (car d) 'normal_dist) (df-eq? (cadr d) 0) (df-eq? (caddr d) 1)
           (df-eq? g (list '^ x 2)))
      (chi2-dist 1)
      #f))

(define (df-root-in-support? d root)
  (let ((v (try (eval-num (pb-at root 'y 1/8)) (lambda (e) #f))))
    (if (not (number? v)) #t
        (let ((lo (pb-lo d)) (hi (pb-hi d)))
          (and (or (not (number? lo)) (>= v (- lo 1/1000000)))
               (or (not (number? hi)) (<= v (+ hi 1/1000000))))))))

(define (df-transform-bounds d g x)
  (let* ((gp (pb-simp (diff x g)))
         (crit (try (set->list (solve (list '= gp 0) x)) (lambda (e) '())))
         (pts (append (list (pb-lo d) (pb-hi d)) crit))
         (vals (filter number?
                       (map (lambda (p)
                              (if (or (equal? p 'inf) (equal? p '-inf)) #f
                                  (let ((v (try (pb-at g x p) (lambda (e) #f))))
                                    (if (number? v) v
                                        (try (eval-num v) (lambda (e) #f))))))
                            pts))))
    (if (and (pair? vals) (number? (apply min vals)) (number? (apply max vals)))
        (list (apply min vals) (apply max vals))
        #f)))

(define (df-transform-result d g x)
  (or (df-transform-known d g x)
      (let ((roots (try (set->list (solve (list '= g 'y) x)) (lambda (e) '()))))
        (if (null? roots)
            #f
            (let* ((gp (pb-simp (diff x g)))
                   (good0 (filter (lambda (r) (df-root-in-support? d r)) roots))
                   (good (if (null? good0) roots good0))
                   (parts (map (lambda (r)
                                 (list '* (pb-at (pb-dens d x) x r)
                                       (list '^ (list '^ (pb-at gp x r) 2) -1/2)))
                               good))
                   (f (pb-simp (cons '+ parts))))
              (if (or (null? good) (equal? f 0))
                  #f
                  (let* ((bounds (df-transform-bounds d g x)))
                    (if bounds
                        (try (density-dist f 'y (car bounds) (cadr bounds)) (lambda (e) #f))
                        #f))))))))

(define (dist-transform d g &rest rest)
  (pb-need-dist d "dist-transform")
  (let ((x (if (null? rest) 'x (car rest))))
    (pb-req (symbol? x) "dist-transform" "переменная преобразования — символ")
    (with-step ('dist-transform "Распределение монотонного преобразования" (list d g x))
      (let ((r (df-transform-result d g x)))
        (if r
            (begin (pb-req (dist-transform-check d g x r) "dist-transform" "сертификат преобразования не прошёл") r)
            (list 'unknown "обратная функция не найдена или плотность не проинтегрировалась"))))))

(define (dist-transform-check d g x res)
  (try
   (let ((known (df-transform-known d g x)))
     (and (df-ok? res)
          (if known
              (df-dist-eq? res known)
              (let ((m (dist-expectation g x d)))
                (and (not (and (pair? m) (equal? (car m) 'expectation)))
                     (df-mom-ok? res m
                                 (pb-simp (list '- (dist-expectation (list '^ g 2) x d)
                                                (list '* m m)))))))))
   (lambda (e) #f)))
