; prob-func.lisp — тесты шага PROB.2.3: функции независимых случайных величин.
; Эталоны: U(0,1)+U(0,1) — треугольное; эксп + эксп — гамма(2, λ); норм + норм;
; max n равномерных — бета(n,1); min n экспоненциальных — эксп(nλ); X² стандартной
; нормальной — хи-квадрат(1); отношение стандартных нормальных — Коши.
; Подделки (неверный параметр, не та плотность, F_max = F_1 + …) дают #f.

(define (pf-zero? a b)
  (let ((d (simplify (list '- a b))))
    (or (equal? d 0) (< (abs (eval-num d)) 1e-10))))

(deftest "prob-func: сумма — известные пары и дискретная свёртка"
  (assert-equal (dist-sum (uniform-dist 0 1) (uniform-dist 0 1)) '(triangular_dist 0 1 2))
  (assert-true (dist-sum-check (uniform-dist 0 1) (uniform-dist 0 1) '(triangular_dist 0 1 2)))
  (assert-equal (dist-sum (exponential-dist 2) (exponential-dist 2)) '(gamma_dist 2 2))
  (assert-equal (dist-sum (poisson-dist 2) (poisson-dist 3)) '(poisson_dist 5))
  (assert-equal (dist-sum (binomial-dist 3 1/2) (binomial-dist 4 1/2)) '(binomial_dist 7 1/2))
  (assert-equal (dist-sum (bernoulli-dist 1/2) (bernoulli-dist 1/3))
                '(table_dist (0 1 2) (1/3 1/2 1/6)))
  (let ((r (dist-sum (normal-dist 0 1) (normal-dist 1 2))))
    (assert-true (pf-zero? (cadr r) 1))
    (assert-true (pf-zero? (caddr r) '(^ 5 1/2)))
    (assert-true (dist-sum-check (normal-dist 0 1) (normal-dist 1 2) r))
    (assert-equal (dist-sum-check (normal-dist 0 1) (normal-dist 1 2)
                                  (normal-dist 1 1)) #f))
  ; разные показательные — плотность, сертификат по первым двум моментам
  (let ((r (dist-sum (exponential-dist 1) (exponential-dist 2))))
    (assert-equal (car r) 'density_dist)
    (assert-true (dist-sum-check (exponential-dist 1) (exponential-dist 2) r))
    (assert-equal (dist-sum-check (exponential-dist 1) (exponential-dist 2)
                                  (gamma-dist 2 1)) #f)))

(deftest "prob-func: сумма — подделка не проходит"
  (assert-equal (dist-sum-check (uniform-dist 0 1) (uniform-dist 0 1)
                                (triangular-dist 0 1 3)) #f)
  (assert-equal (dist-sum-check (poisson-dist 2) (poisson-dist 3)
                                (normal-dist 5 5)) #f)
  (assert-equal (dist-sum-check (exponential-dist 2) (exponential-dist 2)
                                (gamma-dist 3 2)) #f))

(deftest "prob-func: произведение и частное — Меллин, Коши"
  (let ((r (dist-product (uniform-dist 0 1) (uniform-dist 0 1))))
    (assert-equal (car r) 'density_dist)
    (assert-true (dist-product-check (uniform-dist 0 1) (uniform-dist 0 1) r))
    (assert-true (pf-zero? (dist-mean r) 1/4))
    (assert-true (pf-zero? (dist-variance r) 7/144))
    (assert-true (pf-zero? (dist-pdf r 1/2) '(log 2)))
    (assert-equal (dist-product-check (uniform-dist 0 1) (uniform-dist 0 1)
                                      (density-dist 1 'z 0 1)) #f))
  (let ((r (dist-quotient (normal-dist 0 1) (normal-dist 0 1))))
    (assert-equal r '(cauchy_dist 0 1))
    (assert-true (dist-quotient-check (normal-dist 0 1) (normal-dist 0 1) r))
    (assert-equal (dist-quotient-check (normal-dist 0 1) (normal-dist 0 1)
                                       (cauchy-dist 0 2)) #f)
    (assert-equal (dist-cdf r 0) 1/2))
  (let ((r (dist-quotient (exponential-dist 1) (exponential-dist 2))))
    (assert-equal (car r) 'density_dist)
    (assert-true (dist-quotient-check (exponential-dist 1) (exponential-dist 2) r))))

(deftest "prob-func: максимум и минимум n независимых"
  (assert-equal (dist-max (uniform-dist 0 1) 3) '(beta_dist 3 1))
  (assert-true (dist-max-check (uniform-dist 0 1) 3 '(beta_dist 3 1)))
  (assert-equal (dist-max-check (uniform-dist 0 1) 3 '(beta_dist 2 1)) #f)
  (assert-equal (dist-min (exponential-dist 2) 3) '(exponential_dist 6))
  (assert-true (dist-min-check (exponential-dist 2) 3 '(exponential_dist 6)))
  (assert-equal (dist-min-check (exponential-dist 2) 3 '(exponential_dist 2)) #f)
  (let ((r (dist-max (exponential-dist 1) 2)))
    (assert-equal (car r) 'density_dist)
    (assert-true (dist-max-check (exponential-dist 1) 2 r))
    (assert-true (pf-zero? (dist-mean r) 3/2)))
  (let ((r (dist-max (list (uniform-dist 0 1) (uniform-dist 0 1)))))
    (assert-true (dist-max-check (list (uniform-dist 0 1) (uniform-dist 0 1)) r))))

(deftest "prob-func: преобразование g(X) — X², линейное, кусочное"
  (assert-equal (dist-transform (normal-dist 0 1) '(^ x 2) 'x) '(chi2_dist 1))
  (assert-true (dist-transform-check (normal-dist 0 1) '(^ x 2) 'x '(chi2_dist 1)))
  (assert-equal (dist-transform-check (normal-dist 0 1) '(^ x 2) 'x '(chi2_dist 2)) #f)
  (let ((r (dist-transform (uniform-dist 0 1) '(^ x 2) 'x)))
    (assert-equal (car r) 'density_dist)
    (assert-true (dist-transform-check (uniform-dist 0 1) '(^ x 2) 'x r))
    (assert-equal (dist-pdf r 1/4) 1))
  (let ((r (dist-transform (uniform-dist 0 1) '(+ (* 2 x) 1) 'x)))
    (assert-equal (car r) 'density_dist)
    (assert-true (dist-transform-check (uniform-dist 0 1) '(+ (* 2 x) 1) 'x r))
    (assert-equal (dist-cdf r 2) 1/2))
  (assert-equal (dist-transform-check (uniform-dist 0 1) '(^ x 2) 'x
                                      (density-dist 1 'y 0 1)) #f))

(deftest "prob-func: новые распределения — треугольное и Коши"
  (assert-equal (dist-mass (triangular-dist 0 1 2)) 1)
  (assert-equal (dist-mean (triangular-dist 0 1 2)) 1)
  (assert-equal (dist-variance (triangular-dist 0 1 2)) 1/6)
  (assert-equal (dist-pdf (triangular-dist 0 1 2) 1/2) 1/2)
  (assert-equal (dist-cdf (triangular-dist 0 1 2) 1/2) 1/8)
  (assert-equal (dist-mass (cauchy-dist 0 1)) 1)
  (assert-equal (dist-cdf (cauchy-dist 0 1) 0) 1/2)
  (assert-error (dist-mean (cauchy-dist 0 1)))
  (assert-error (dist-variance (cauchy-dist 0 1)))
  (assert-error (triangular-dist 0 2 1)))
