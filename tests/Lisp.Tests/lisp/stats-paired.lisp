; stats-paired.lisp — BENCH.STATS: парные вердикты (Мак-Немар), интервал разности долей, объём выборки, поправка p.
; Эталоны: (1) точный двусторонний хвост Мак-Немара по определению: 2·P(Bin(10, 1/2) ≤ 1) = 11/512
; (McNemar, 1947; точный биномиальный тест); b = 0, c = 5 → 1/16; односторонние хвосты 1/1024 и 1023/1024.
; (2) χ² с поправкой Эдвардса: (|b − c| − 1)²/(b + c), df = 1 (Edwards, 1948).
; (3) Клоппер — Пирсон: 40 из 50, 95 % ≈ (0.6626, 0.8994); после (2π − 1)·50/100 — (0.1626, 0.3994)
; (Clopper, Pearson, 1934); проверка — хвосты биномиального распределения в концах.
; (4) объём выборки — формула Коннора: n = (z_α√ψ + z_β√(ψ − δ²))²/δ² (Connor, 1987).
; (5) Холм (1979) и Бенджамини — Хохберг (1995): adjusted p по рангам.

(define (sp-close? a b tol) (< (abs (- a b)) tol))

(deftest "stats-paired: точный p Мак-Немара — биномиальный хвост"
  (assert-equal (mcnemar-exact-p 1 9) 11/512)
  (assert-equal (mcnemar-exact-p 9 1) 11/512)
  (assert-equal (mcnemar-exact-p 0 5) 1/16)
  (assert-equal (mcnemar-exact-p 1 9 'less) 11/1024)
  (assert-equal (mcnemar-exact-p 1 9 'greater) 1023/1024)
  (let ((r (mcnemar-test 1 9)))
    (assert-equal (stat-get r 'method) 'exact)
    (assert-true (sp-close? (stat-get r 'p_value) 11/512 1e-15))
    (assert-equal (stat-get r 'reject) #t)
    (assert-equal (mcnemar-check 1 9 r) #t))
  (assert-equal (stat-get (mcnemar-test 1 9 0.01) 'reject) #f)
  ; перепутанная альтернатива — подделка
  (assert-equal (mcnemar-check 1 9 (mcnemar-test 9 1 'greater)) #f)
  (assert-equal (mcnemar-check 0 0 (mcnemar-test 0 0)) #t)
  (assert-error (mcnemar-test -1 5))
  (assert-error (mcnemar-exact-p 1/2 3)))

(deftest "stats-paired: χ² с поправкой при b + c > 100"
  (let* ((r (mcnemar-test 71 30)) (stat 1600/101))
    (assert-equal (stat-get r 'method) 'chi2_yates)
    (assert-equal (stat-get r 'statistic) stat)
    (assert-true (sp-close? (stat-get r 'p_value) (dist-sf-num (chi2-dist 1) stat) 1e-15))
    (assert-equal (mcnemar-check 71 30 r) #t))
  ; поправка уменьшает статистику: 40²/101 < 41²/101
  (assert-true (< (stat-get (mcnemar-test 71 30) 'statistic) (/ (^ 41 2) 101))))

(deftest "stats-paired: интервал разности долей (Клоппер — Пирсон) и сертификат"
  (let* ((r (confint-paired-diff 40 10 100)) (iv (stat-get r 'interval)))
    (assert-true (sp-close? (stat-get r 'estimate) 3/10 1e-15))
    (assert-true (sp-close? (car iv) 0.162817 1e-4))
    (assert-true (sp-close? (cadr iv) 0.399698 1e-4))
    (assert-equal (confint-paired-diff-check 40 10 100 r) #t))
  ; b = 0: нижняя граница ровно −m/n; верхняя — по верхней границе Клоппера — Пирсона
  (let* ((r (confint-paired-diff 0 10 100)) (iv (stat-get r 'interval)))
    (assert-true (sp-close? (car iv) -0.1 1e-12))
    (assert-true (sp-close? (cadr iv) -0.0383 1e-4))
    (assert-equal (confint-paired-diff-check 0 10 100 r) #t))
  (let ((r (confint-paired-diff 0 0 50)))
    (assert-equal (stat-get r 'interval) '(0.0 0.0))
    (assert-equal (confint-paired-diff-check 0 0 50 r) #t))
  ; подделка: неверный интервал не проходит хвостовую проверку
  (let ((bad (list (list 'kind 'paired_diff) (list 'interval (list -0.5 0.5)) (list 'level 0.95)
                   (list 'alpha 0.05) (list 'estimate 0) (list 'b 5) (list 'c 5)
                   (list 'n 20) (list 'n_discordant 10))))
    (assert-equal (confint-paired-diff-check 5 5 20 bad) #f))
  (assert-error (confint-paired-diff 5 5 3)))

(deftest "stats-paired: Уилсон и объём выборки по формуле Коннора"
  (let ((iv (stat-get (confint-wilson 40 100) 'interval)))
    (assert-true (sp-close? (car iv) 0.30940 1e-4))
    (assert-true (sp-close? (cadr iv) 0.49800 1e-4)))
  (let ((r (sample-size-paired 0.2 0.1)))
    (assert-equal (stat-get r 'n) 155)
    (assert-equal (stat-get r 'n_discordant) 31)
    (assert-true (>= (stat-get r 'power_approx) 0.8))
    (assert-true (< (stat-get r 'power_prev) 0.8))
    (assert-equal (sample-size-paired-check 0.2 0.1 r) #t))
  (assert-error (sample-size-paired 0.02 0.03))
  (assert-error (sample-size-paired 0.2 0))
  (assert-error (sample-size-paired 0.2 0.1 1.5)))

(deftest "stats-paired: поправка Холма и Бенджамини — Хохберг"
  (let ((h (p-adjust '(0.01 0.04 0.03) 'holm 0.05)))
    (assert-equal (stat-get h 'adjusted) '(0.03 0.06 0.06))
    (assert-equal (stat-get h 'reject) '(#t #f #f))
    (assert-equal (p-adjust-check '(0.01 0.04 0.03) h) #t))
  (let ((b (p-adjust '(0.01 0.04 0.03) 'bh 0.05)))
    (assert-equal (stat-get b 'adjusted) '(0.03 0.04 0.04))
    (assert-equal (stat-get b 'reject) '(#t #t #t))
    (assert-equal (p-adjust-check '(0.01 0.04 0.03) b) #t))
  (assert-equal (p-adjust-check '(0.01 0.02 0.03) (p-adjust '(0.04 0.03 0.01) 'holm 0.05)) #t)
  (assert-error (p-adjust '(0.1 -0.2)))
  (assert-error (p-adjust '(0.1 1.2)))
  (assert-error (p-adjust '(0.1 0.2) 'bonferroni)))
