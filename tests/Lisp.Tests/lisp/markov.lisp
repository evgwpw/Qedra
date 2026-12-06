; markov.lisp — тесты шага PROB.2.1: конечные марковские цепи с сертификатом.
; Эталоны: разорение игрока N = 4, p = 1/2 и p = 2/5 (вероятности и среднее время — точные формулы),
; «погода» 2×2 с параметрами a, b (π = (b, a)/(a+b)), 3-цикл (период 3), цепь с двумя замкнутыми классами.
; Подделки: π не нормирована / не баланс, строка B не в сумме 1, неверные t и N, неверный период,
; класс помечен замкнутым при выходе, неверная матрица P^n — проверки дают #f.

(define (mk-zero? a b)
  (let ((d (simplify (list '+ a (list '* -1 b)))))
    (or (equal? d 0) (< (abs (eval-num d)) 1e-10))))

(define mk-weather '(((- 1 a) a) (b (- 1 b))))
(define mk-cyc '((0 1 0) (0 0 1) (1 0 0)))
(define mk-gam '((1 0 0 0 0) (1/2 0 1/2 0 0) (0 1/2 0 1/2 0) (0 0 1/2 0 1/2) (0 0 0 0 1)))
(define mk-gam25 '((1 0 0 0 0) (3/5 0 2/5 0 0) (0 3/5 0 2/5 0) (0 0 3/5 0 2/5) (0 0 0 0 1)))
(define mk-two '((1 0 0 0) (0 1 0 0) (1/2 0 0 1/2) (0 1/2 1/2 0)))

(deftest "markov: задание цепи — проверка строк (точные числа, сумма 1); подделки → ошибка/#f"
  (assert-true (markov-chain-check mk-weather))
  (assert-true (markov-chain-check mk-gam))
  (assert-equal (markov-chain-check '((1/2 1/2) (1/3 1/3))) #f)       ; сумма второй строки ≠ 1
  (assert-equal (markov-chain-check '((3/2 -1/2) (0 1))) #f)          ; отрицательная вероятность
  (assert-equal (markov-chain-check '((1/2 1/2) (1 0) (0 1))) #f)     ; не квадратная
  (assert-error (markov-chain '((1/2 1/2) (0.5 0.5))))                ; float запрещён
  (assert-true (markov-chain? (markov-chain mk-two)))
  (assert-equal (markov-stationary (markov-chain mk-two)) '((1 0 0 0) (0 1 0 0))))

(deftest "markov: классы сообщаемости, замкнутость и период"
  (assert-equal (markov-classes mk-cyc) '((class (0 1 2) #t 3 (3))))
  (assert-equal (markov-period mk-cyc '(0 1 2)) 3)
  (assert-equal (markov-period '((0 1) (1 0)) '(0 1)) 2)
  (assert-equal (markov-classes mk-weather) '((class (0 1) #t 1 (2 1))))
  (assert-equal (markov-classes mk-gam)
                '((class (0) #t 1 (1)) (class (1 2 3) #f 2 (2)) (class (4) #t 1 (1))))
  (assert-equal (markov-classes mk-two)
                '((class (0) #t 1 (1)) (class (1) #t 1 (1)) (class (2 3) #f 2 (2))))
  (assert-true (markov-classes-check mk-gam (markov-classes mk-gam)))
  (assert-equal (markov-period-check mk-cyc '(0 1 2) 1) #f)            ; подделка периода
  (assert-equal (markov-period-check mk-cyc '(0 1) 3) #f)              ; не класс
  (assert-equal (markov-classes-check mk-gam '((class (0) #f 1 (1)))) #f)     ; замкнутый с выходом
  (assert-equal (markov-classes-check mk-gam
                  '((class (0) #t 1 (1)) (class (1 2 3) #f 2 (2)) (class (4) #t 1 (4))))
                #f))

(deftest "markov: поглощающие состояния"
  (assert-equal (markov-absorbing-states mk-gam) '(0 4))
  (assert-equal (markov-absorbing-states '((1 0 0) (1/2 0 1/2) (0 0 1))) '(0 2))
  (assert-equal (markov-absorbing-states mk-weather) '()))

(deftest "markov: стационарное распределение — погода (a, b), 3-цикл, приводимые цепи"
  (let ((pis (markov-stationary mk-weather)))
    (assert-equal (length pis) 1)
    (assert-true (mk-zero? (nth (car pis) 0) (list '/ 'b (list '+ 'a 'b))))
    (assert-true (mk-zero? (nth (car pis) 1) (list '/ 'a (list '+ 'a 'b))))
    (assert-equal (markov-stationary-check mk-weather (car pis)) #t))
  (assert-equal (markov-stationary mk-cyc) '((1/3 1/3 1/3)))
  (assert-equal (markov-stationary mk-gam) '((1 0 0 0 0) (0 0 0 0 1)))
  (assert-equal (markov-stationary mk-two) '((1 0 0 0) (0 1 0 0)))
  (assert-equal (markov-stationary-check mk-cyc '(1/2 1/2 0)) #f)      ; не нормирована
  (assert-equal (markov-stationary-check mk-cyc '(1/2 1/4 1/4)) #f)    ; не баланс
  (assert-equal (markov-stationary-check mk-cyc '(1/3 1/3 1/3 0)) #f))

(deftest "markov: разорение игрока N = 4, p = 1/2 — N, B, t"
  (let* ((res (markov-absorption mk-gam))
         (N (nth res 3)) (B (nth res 4)) (t (nth res 5)))
    (assert-equal (car res) 'absorption)
    (assert-equal (take B 1) '((3/4 1/4)))
    (assert-equal (nth B 1) '(1/2 1/2))
    (assert-equal (nth B 2) '(1/4 3/4))
    (assert-equal t '(3 4 3))                                        ; t_k = k(N − k)
    (assert-equal N '((3/2 1 1/2) (1 2 1) (1/2 1 3/2)))
    (assert-true (markov-absorption-check mk-gam res)))
  ; подделки: t, B, N
  (let* ((res (markov-absorption mk-gam))
         (N (nth res 3)) (B (nth res 4)) (t (nth res 5)))
    (assert-equal (markov-absorption-check mk-gam (list 'absorption '(1 2 3) '(0 4) N B '(3 4 4))) #f)
    (assert-equal (markov-absorption-check mk-gam
                    (list 'absorption '(1 2 3) '(0 4) N '((1 0) (1/2 1/2) (0 1)) t)) #f)
    (assert-equal (markov-absorption-check mk-gam
                    (list 'absorption '(1 2 3) '(0 4) '((1 0 0) (0 1 0) (0 0 1)) B t)) #f)))

(deftest "markov: разорение игрока N = 4, p = 2/5 — формула (q/p)"
  (let* ((res (markov-absorption mk-gam25))
         (B (nth res 4)) (t (nth res 5))
         (r4 (list '/ (^ 3 4) (^ 2 4))))
    ; P(разорение при старте k) = (r^k − r^N)/(1 − r^N), r = q/p = 3/2
    (for-each (lambda (k)
                (let ((rk (list '/ (^ 3 k) (^ 2 k))))
                  (assert-true (mk-zero? (nth (nth B (- k 1)) 0)
                                         (list '/ (list '- rk r4) (list '- 1 r4))))))
              (list 1 2 3))
    (assert-equal (map car B) '(57/65 9/13 27/65))
    ; E_k = [k(1 − r^N) − N(1 − r^k)] / ((q − p)(1 − r^N)), q − p = 1/5
    (for-each (lambda (k)
                (let* ((rk (list '/ (^ 3 k) (^ 2 k)))
                       (e (list '/ (list '- (list '* k (list '- 1 r4))
                                          (list '* 4 (list '- 1 rk)))
                                (list '* 1/5 (list '- 1 r4)))))
                  (assert-true (mk-zero? (nth t (- k 1)) e))))
              (list 1 2 3))
    (assert-true (markov-absorption-check mk-gam25 res)))
  ; два замкнутых класса: поглощение в любой из них
  (let ((res (markov-absorption mk-two)))
    (assert-equal (nth res 4) '((2/3 1/3) (1/3 2/3)))
    (assert-equal (nth res 5) '(2 2))
    (assert-true (markov-absorption-check mk-two res))))

(deftest "markov: n-шаговые вероятности — число и символьное n"
  (assert-equal (markov-power mk-gam 0) '((1 0 0 0 0) (0 1 0 0 0) (0 0 1 0 0) (0 0 0 1 0) (0 0 0 0 1)))
  (assert-equal (markov-power mk-gam 1) mk-gam)
  (assert-equal (markov-power '((1/2 1/2) (1/4 3/4)) 2) '((3/8 5/8) (5/16 11/16)))
  (assert-equal (markov-power-check '((1/2 1/2) (1/4 3/4)) 2 '((1 0) (0 1))) #f)
  ; погода: P^n через диагонализацию; проверка подстановкой n = 0…3
  (let ((pn (markov-power mk-weather 'n)))
    (assert-true (pair? pn))
    (assert-equal (and (pair? pn) (equal? (car pn) 'unknown)) #f)    ; не unknown
    (assert-true (markov-power-check mk-weather 'n pn))
    (assert-equal (markov-power-check mk-weather 'n '((0 0) (0 0))) #f))
  ; недиагонализуемая цепь: символьное n — unknown с причиной
  (let ((pn (markov-power '((1/2 1/2 0) (0 1/2 1/2) (0 0 1)) 'n)))
    (assert-equal (car pn) 'unknown)
    (assert-true (string? (cadr pn)))))

(deftest "markov: шаги записываются и переводятся"
  (let ((r (capture-step-log (lambda () (markov-classes mk-cyc)) 'brief)))
    (assert-true (pair? r))
    (assert-true (pair? (cadr r)))))

