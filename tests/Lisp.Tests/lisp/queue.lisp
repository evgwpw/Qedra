; queue.lisp — тесты шага PROB.2.2: непрерывное время, рождение — гибель, очереди M/M.
; Эталоны: CTMC 2×2 с параметрами; M/M/1 (L = ρ/(1−ρ), W = 1/(μ−λ)); M/M/2 (λ=3, μ=2);
; M/M/1/K; M/M/∞; подбор c для λ=10, μ=3, P(ждать) ≤ 1/5; пуассоновский бесконечный процесс.
; Подделки: π без баланса, W_q не той очереди, pK, неверный c — проверки дают #f.

(define (q0? a b)
  (let ((d (simplify (list '- a b))))
    (or (equal? d 0) (< (abs (eval-num d)) 1e-10))))

(deftest "queue: CTMC — генератор, стационар πQ = 0 и вложенная цепь"
  (assert-true (ctmc-generator-check '((-2 2) (1 -1))))
  (assert-equal (ctmc-generator-check '((-1 1/2) (1/2 -1/2))) #f)
  (assert-equal (ctmc-stationary '((-2 2) (1 -1))) '((1/3 2/3)))
  (assert-true (ctmc-stationary-check '((-2 2) (1 -1)) '(1/3 2/3)))
  (assert-equal (ctmc-stationary-check '((-2 2) (1 -1)) '(1/2 1/2)) #f)
  (let ((Q '(((- a) a) (b (- b)))))
    (let ((pi (car (ctmc-stationary Q))))
      (assert-true (q0? (nth pi 0) (list '/ 'b (list '+ 'a 'b))))
      (assert-true (q0? (nth pi 1) (list '/ 'a (list '+ 'a 'b))))
      (assert-true (ctmc-stationary-check Q pi))))
  (assert-equal (ctmc-embedded '((-2 2) (1 -1))) '(markov_chain ((0 1) (1 0))))
  (assert-true (ctmc-embedded-check '((-2 2) (1 -1)) '((0 1) (1 0))))
  (assert-equal (ctmc-embedded-check '((-2 2) (1 -1)) '((1 0) (0 1))) #f))

(deftest "queue: рождение — гибель — конечный процесс и формулы p_n"
  (let ((r (birth-death-stationary '(2 2 2 2) '(3 3 3 3))))
    (assert-equal r '(birth_death finite (2 2 2 2) (3 3 3 3)
                               (81/211 54/211 36/211 24/211 16/211)))
    (assert-true (birth-death-stationary-check '(2 2 2 2) '(3 3 3 3) r))
    (assert-equal (birth-death-stationary-check '(2 2 2 2) '(3 3 3 3)
                     (list 'birth_death 'finite '(2 2 2 2) '(3 3 3 3) '(1/5 1/5 1/5 1/5 1/5)))
                  #f))
  (assert-true (birth-death-stationary-check '(1/2 1/2) '(1/2 1/2)
                 (birth-death-stationary '(1/2 1/2) '(1/2 1/2))))
  (assert-error (birth-death-stationary '(1/2 1) '(1/2))))        ; разная длина

(deftest "queue: бесконечный процесс — пуассоновское и геометрическое стационарное"
  (let ((r (birth-death-stationary '2 '(* n 3))))
    (assert-equal r '(birth_death infinite 2 (* n 3) (poisson 2/3)))
    (assert-equal (birth-death-prob r 0) '(exp -2/3))
    (assert-equal (birth-death-prob r 1) '(* 2/3 (exp -2/3)))
    (assert-true (birth-death-stationary-check '2 '(* n 3) r))
    (assert-equal (birth-death-stationary-check '2 '(* n 3)
                     (list 'birth_death 'infinite '2 '(* n 3) '(geometric 2/3))) #f))
  (let ((r (birth-death-stationary '2 '3)))
    (assert-equal r '(birth_death infinite 2 3 (geometric 2/3)))
    (assert-equal (birth-death-prob r 0) 1/3)
    (assert-true (birth-death-stationary-check '2 '3 r))
    (assert-equal (birth-death-stationary-check '2 '3
                   (list 'birth_death 'infinite '2 '3 '(geometric 2))) #f))
  (assert-error (birth-death-stationary '0.5 '(* n 2))))

(deftest "queue: M/M/1 — L = ρ/(1−ρ), W = 1/(μ−λ), сертификат и подделка"
  (let ((r (queue-mm1 3 4)))
    (assert-equal r '(mm1 3 4 3/4 3 9/4 1 3/4))
    (assert-true (queue-mm1-check 3 4 r))
    (assert-equal (queue-mm1-check 3 4 (list 'mm1 3 4 3/4 3 9/4 1 1/2)) #f))
  (assert-equal (car (queue-mm1 4 3)) 'unknown)                    ; ρ ≥ 1
  (assert-equal (car (queue-mm1 3/2 1)) 'unknown))                ; ρ = 3/2

(deftest "queue: M/M/2 при λ = 3, μ = 2 — Эрланг C и формула Литтла"
  (let ((r (queue-mmc 3 2 2)))
    (assert-equal r '(mmc 3 2 2 3/2 3/4 9/14 27/14 9/14 8/7 24/7))
    (assert-true (queue-mmc-check 3 2 2 r))
    (assert-equal (queue-mmc-check 3 2 2 (queue-mmc 3 2 1)) #f)     ; ответ для c−1
    (assert-equal (nth r 6) 9/14)                                  ; P(ждать) = C
    (assert-equal (nth r 8) 9/14))                                 ; W_q
  (assert-equal (car (queue-mmc 3 2 1)) 'unknown))                ; ρ = 3/2

(deftest "queue: M/M/c/K — конечная ёмкость, отказ и сертификат баланса"
  (let ((r (queue-mmck 2 3 1 4)))
    (assert-equal (nth r 7) '(81/211 54/211 36/211 24/211 16/211))
    (assert-equal (nth r 8) 16/211)                               ; P_K
    (assert-equal (nth r 13) 390/211)                             ; λ(1−P_K)
    (assert-true (queue-mmck-check 2 3 1 4 r))
    (assert-equal (nth r 9) 262/211)
    (assert-equal (nth r 10) 132/211)
    (assert-equal (queue-mmck-check 2 3 1 4
                   (list 'mmck 2 3 1 4 2/3 81/211 (nth r 7) 1/211
                         262/211 132/211 131/195 22/65 390/211)) #f))
  (assert-error (queue-mmck 2 3 2 1)))                            ; K < c

(deftest "queue: M/M/∞ и подбор серверов под P(ждать) ≤ 1/5"
  (let ((r (queue-mminf 3 2)))
    (assert-equal r '(mminf 3 2 3/2 3/2 0 1/2 0))
    (assert-true (queue-mminf-check 3 2 r))
    (assert-equal (queue-mminf-check 3 2 (list 'mminf 3 2 3/2 3/2 0 1 0)) #f))
  (let ((s (queue-servers 10 3 1/5 'wait)))
    (assert-equal (nth s 5) 6)
    (assert-equal (nth s 6) 3125/21084)
    (assert-true (queue-servers-check 10 3 1/5 'wait s))
    ; c = 7 не минимально: при c = 6 норматив уже выполнен
    (assert-equal (queue-servers-check 10 3 1/5 'wait
                   (list 'servers 10 3 'wait 1/5 7 (nth (queue-mmc 10 3 7) 6))) #f))
  (let ((s (queue-servers 10 3 1 'wq)))
    (assert-true (queue-servers-check 10 3 1 'wq s))))

(deftest "queue: шаги записываются и переводятся"
  (let ((r (capture-step-log (lambda () (queue-mm1 3 4)) 'brief)))
    (assert-true (pair? r))
    (assert-true (pair? (cadr r)))))
