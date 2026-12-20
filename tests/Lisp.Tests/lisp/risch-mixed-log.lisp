; risch-mixed-log.lisp — тесты шага RISCH.MIXED.1 (M1): поле K(t) над кривой y^n = P,
; производная с t′ = u′/u, Эрмит по t на искусственных примерах с известным ответом.

; K = Q(x)[y]/(y^2 − x), t′ = 1: обратный к y и производная
(deftest "risch-mixed-log: арифметика K и производная t"
  (integrate::mxl-init 'x 2 'x 1)
  (assert-true (integrate::mxl-keq? (integrate::mxl-kmul 'y (integrate::mxl-kinv 'y)) 1))
  (assert-true (not (integrate::mxl-keq? (integrate::mxl-kder 'y) 0)))
  (assert-true (integrate::mxl-keq?
                (integrate::mxl-kmul (integrate::mxl-kder 'y) (list '* 2 'y)) 1)))

; Эрмит 1/t²: G = −1/t, H = 0
(deftest "risch-mixed-log: Эрмит 1/t^2 — точная производная"
  (integrate::mxl-init 'x 2 'x 1)
  (let* ((N '(1)) (D '(0 0 1))
         (R (integrate::mxl-hermite-t N D)))
    (assert-true R)
    (assert-true (integrate::mxl-herm-check N D R))
    (assert-true (integrate::mxl-pzero? (integrate::mxl-rfnum (cdr R))))
    (assert-true (integrate::mxl-keq? (car (integrate::mxl-rfnum (car R))) -1))
    (assert-true (equal? (integrate::mxl-pnorm (integrate::mxl-rfden (car R))) (list 0 1)))))

; Эрмит 1/(t²(t+1)): остаётся простая часть, тождество D(G)+H = N/D
(deftest "risch-mixed-log: Эрмит 1/(t^2(t+1)) — снятие кратности"
  (integrate::mxl-init 'x 2 'x 1)
  (let* ((N '(1)) (D '(0 0 1 1))
         (R (integrate::mxl-hermite-t N D)))
    (assert-true R)
    (assert-true (integrate::mxl-herm-check N D R))))

; нетривиальное K: y² = x+1, t′ = 1/(1+x); тождество Эрмита
(deftest "risch-mixed-log: Эрмит при t′ = 1/(1+x) над кривой"
  (integrate::mxl-init '(+ x 1) 2 'x '(/ 1 (+ 1 x)))
  (let* ((N '(1)) (D '(0 0 1))
         (R (integrate::mxl-hermite-t N D)))
    (assert-true R)
    (assert-true (integrate::mxl-herm-check N D R))))

; M2: вычет при t = 0 не постоянен при t′ = 1/(1+x) → сертификат; при t′ = 1 — постоянен
(deftest "risch-mixed-log: M2 — критерий вычетов по t"
  (integrate::mxl-init 'x 2 'x '(/ 1 (+ 1 x)))
  (let ((r (integrate::mxl-rt-classify '(1) '(0 1))))
    (assert-true (and (pair? r) (equal? (car r) 'nonelementary))))
  (integrate::mxl-init 'x 2 'x 1)
  (let ((r (integrate::mxl-rt-classify '(1) '(0 1))))
    (assert-true (and (pair? r) (equal? (car r) 'constant))))
  ; полюс t = 2 при t′ = 1/(1+x): вычет 1+x не постоянен
  (integrate::mxl-init 'x 2 'x '(/ 1 (+ 1 x)))
  (let ((r (integrate::mxl-rt-classify '(1) '(-2 1))))
    (assert-true (and (pair? r) (equal? (car r) 'nonelementary))))
  ; резольвента R(z) для D = t: 1 + x − z (корень z = 1 + x)
  (assert-true (pair? (integrate::mxl-rt-resolvent '(1) '(0 1)))))

; M3: многочленная часть по t — ответ для t² (K=Q(x)[y]/(y²−x), t′=1) и проверка производной
(deftest "risch-mixed-log: M3 — многочленная часть t^2 и t*y"
  (integrate::mxl-init 'x 2 'x 1)
  (let* ((N '(0 0 1))
         (R (integrate::mxl-poly-part N)))
    (assert-true (and (pair? R) (equal? (car R) 'answer)))
    (assert-true (integrate::mxl-pzero?
                  (integrate::mxl-psub (integrate::mxl-pder-total (nth R 1)) N))))
  (let* ((N '(0 y))
         (R (integrate::mxl-poly-part N)))
    (assert-true (and (pair? R) (equal? (car R) 'answer)))
    (assert-true (integrate::mxl-pzero?
                  (integrate::mxl-psub (integrate::mxl-pder-total (nth R 1)) N)))))

; M3: ограниченное интегрирование — нет решения b′ + c·g = a (случай t_4_2_10/82)
(deftest "risch-mixed-log: M3 — ограниченное интегрирование без решения"
  (integrate::mxl-init '(+ 1 (* -1 (^ %tg-t 4))) 2 integrate::tg-v
                       '(/ 2 (* 3 (+ 1 (^ %tg-t 2)))))
  (let ((r (integrate::mxl-limited-k
            '(/ (* 2 y) (* 3 (+ 1 (* -1 (^ %tg-t 4)))))
            '(/ 4 (* 3 (+ 1 (^ %tg-t 2)))))))
    (assert-true (and (pair? r) (equal? (car r) 'no-solution)))))

; (применимость mxm-trig-arg, разбор mxm-analyze на двух специализациях, вердикт mxm-verdict).

(deftest "risch-mixed-trig: применимость — тригонометрия/гиперболика с x снаружи, exp/log и чистая тригонометрия отсекаются"
  (assert-true (integrate::mxm-trig-arg '(* (^ x -1) (^ (sqrt (cos x)) -1)) 'x))
  (assert-true (integrate::mxm-trig-arg '(* x (^ (sqrt (cos (+ a (* b x)))) -1)) 'x))
  (assert-true (integrate::mxm-trig-arg
                '(* (^ x 2) (cos (+ a (* b x)))
                    (^ (sqrt (+ (^ x 3) (* 3 (sin (+ a (* b x)))))) -1))
                'x))
  (assert-true (integrate::mxm-trig-arg '(* x (sqrt (sinh x))) 'x))
  ; x только внутри аргумента тригонометрии — не смешанный случай
  (assert-true (not (integrate::mxm-trig-arg '(* (sqrt (cos x))) 'x)))
  ; чужие головы exp/log
  (assert-true (not (integrate::mxm-trig-arg '(* x (cos x) (exp x)) 'x)))
  (assert-true (not (integrate::mxm-trig-arg '(* x (sqrt (cos x)) (log x)) 'x)))
  ; нелинейный аргумент
  (assert-true (not (integrate::mxm-trig-arg '(* x (sqrt (cos (^ x 2)))) 'x)))
  ; смесь тригонометрии и гиперболики
  (assert-true (not (integrate::mxm-trig-arg '(* x (sqrt (cos x)) (sqrt (sinh x))) 'x))))

(deftest "risch-mixed-trig: 1/(x√cos x) — nonelementary на обеих специализациях"
  (let* ((e '(* (^ x -1) (^ (sqrt (cos x)) -1)))
         (r (integrate::mxm-analyze e 'x)))
    (assert-equal (integrate::mxm-status r) 'nonelementary)
    (assert-equal (integrate::mxm-get r 'status0) 'nonelementary)
    (assert-equal (integrate::mxm-get r 'status1) 'nonelementary)
    (assert-equal (integrate::mxm-verdict e 'x) 'nonelementary)))

(deftest "risch-mixed-trig: x/√cos(a+bx) (4.2.10/82) — nonelementary по многочленной части по t"
  (let* ((e '(* x (^ (sqrt (cos (+ a (* b x)))) -1)))
         (r (integrate::mxm-analyze e 'x)))
    (assert-equal (integrate::mxm-status r) 'nonelementary)
    (assert-equal (integrate::mxm-get r 'reason) 'poly-nonelementary)
    (assert-equal (integrate::mxm-get r 'status0) 'nonelementary)
    (assert-equal (integrate::mxm-get r 'status1) 'nonelementary)
    (assert-equal (integrate::mxm-verdict e 'x) 'nonelementary)))

(deftest "risch-mixed-trig: 4.7.7/916 — радикал зависит от t, статус outside, вердикт unknown"
  (let* ((e '(* (^ x 2) (cos (+ a (* b x)))
                (^ (sqrt (+ (^ x 3) (* 3 (sin (+ a (* b x)))))) -1)))
         (r (integrate::mxm-analyze e 'x)))
    (assert-equal (integrate::mxm-status r) 'outside)
    (assert-equal (integrate::mxm-get r 'reason) 't-in-radical)
    (assert-equal (integrate::mxm-get r 'status0) 'outside)
    (assert-equal (integrate::mxm-get r 'status1) 'outside)
    (assert-equal (integrate::mxm-verdict e 'x) 'unknown)))

; искусственный элементарный пример M3 в гиперболической форме:
; G = y·t/(1−θ), y² = 4(1−θ²), θ = th(x/2) → f = dG/dx = (1+x/2)·√(2(cosh x+1))/(cosh x+1−sinh x)
(deftest "risch-mixed-trig: элементарный искусственный пример M3 — answer, производная G совпадает с f"
  (let* ((e '(* (+ 1 (* 1/2 x))
                (^ (* 2 (+ (cosh x) 1)) 1/2)
                (^ (+ (cosh x) 1 (* -1 (sinh x))) -1)))
         (r (integrate::mxm-analyze e 'x))
         (G (integrate::mxm-answer e 'x)))
    (assert-equal (integrate::mxm-status r) 'answer)
    (assert-equal (integrate::mxm-get r 'reason) 'poly-answer)
    (assert-equal (integrate::mxm-get r 'status0) 'answer)
    (assert-equal (integrate::mxm-get r 'status1) 'answer)
    (assert-true (pair? (integrate::mxm-get r 'Gpoly)))
    (assert-equal (integrate::mxm-verdict e 'x) 'answer)
    (assert-true G)
    ; сертификата неэлементарности нет; ответ подтверждается int-check
    (assert-true (int-check G e 'x))
    ; производная G, посчитанная diff, численно равна f в трёх точках
    (let ((d (diff 'x G)))
      (for-each (lambda (p)
                  (let ((a (eval-num (subst (list (list 'x p)) d)))
                        (b (eval-num (subst (list (list 'x p)) e))))
                    (assert-true (< (abs (- a b)) 0.000000001))))
                '(1/2 1 2)))))

(deftest "risch-mixed-trig: не наш класс (exp/log) и форма без радикала — вердикт unknown"
  (assert-equal (integrate::mxm-verdict '(* x (cos x) (exp x)) 'x) 'unknown)
  (assert-equal (integrate::mxm-verdict '(* x (log x)) 'x) 'unknown)
  (assert-equal (integrate::mxm-verdict '(* x (cos x)) 'x) 'unknown))

; M4: встройка ступени в каскад через int-mixed-fallback
(deftest "risch-mixed-log: встройка int-mixed-fallback — сертификат и элементарный ответ"
  (conditions-clear)
  (let ((e '(* (^ x -1) (^ (sqrt (cos x)) -1))))
    (assert-true (not (integrate::int-mixed-fallback e 'x)))
    (assert-true (risch::rs-ne-known? (integrate::int-norm e) 'x)))
  (conditions-clear)
  (let* ((e '(* (+ 1 (* 1/2 x))
                 (^ (* 2 (+ (cosh x) 1)) 1/2)
                 (^ (+ (cosh x) 1 (* -1 (sinh x))) -1)))
         (r (integrate::int-mixed-fallback e 'x)))
    (assert-true r)
    (assert-true (int-check r e 'x))
    (assert-true (not (risch::rs-ne-known? (integrate::int-norm e) 'x)))))
