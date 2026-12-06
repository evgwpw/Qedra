; markov.lisp — Шаг PROB.2.1: конечные марковские цепи (дискретное время) с точной арифметикой
; и сертификатом каждого ответа.
;
; Цепь — матрица переходов P (список строк; строки — распределения: неотрицательные числа,
; суммы = 1). Конструктор `markov-chain` проверяет это и не меняет форму; матрицу можно
; передавать и без обёртки. Состояния — индексы 0 … n−1.
;
; Ответы:
;   markov-classes       — классы сообщаемости: (class состояния замкнут период длины-циклов);
;   markov-absorbing-states — поглощающие состояния (замкнутый класс из одного состояния);
;   markov-stationary    — по одному стационарному распределению на каждый замкнутый класс
;                          (πP = π, Σπ = 1); символьная система не решилась — (unknown причина);
;   markov-absorption    — (absorption T A N B t): N = (I − Q)⁻¹, B = N·R, t = N·1;
;   markov-power         — Pⁿ (число n; символьное n — через диагонализацию, иначе unknown).
;
; Сертификаты (ответ без проверки не выдаётся; подделка → проверка #f):
;   markov-classes-check    — классы = сильные компоненты, замкнутость, период как НОД длин
;                             замкнутых обходов (в записи все минимальные длины циклов);
;   markov-period-check     — d = НОД длин циклов (и все минимальные длины входят в запись);
;   markov-stationary-check — подстановка в πP = π и Σπ = 1, неотрицательность чисел;
;   markov-absorption-check — N·(I − Q) = I, B = Q·B + R, t = 1 + Q·t, строки B в сумме 1;
;   markov-power-check      — Pⁿ совпадает с прямым произведением (для символьного n —
;                             подстановкой n = 0, 1, 2, 3), строки стохастические.

(module markov
  (export markov-chain markov-chain? markov-chain-check
          markov-classes markov-classes-check markov-period markov-period-check markov-absorbing-states
          markov-stationary markov-stationary-check
          markov-absorption markov-absorption-check
          markov-power markov-power-check
          ctmc-generator ctmc-generator? ctmc-generator-check
          ctmc-stationary ctmc-stationary-check
          ctmc-embedded ctmc-embedded-check
          birth-death-stationary birth-death-stationary-check birth-death-prob))

; ---------- общее ----------

(define (mc-err name msg) (error (string-append name ": " msg)))
(define (mc-req ok name msg) (if ok #t (mc-err name msg)))

(define (mc-matrix x)
  (if (and (pair? x) (equal? (car x) 'markov_chain)) (cadr x) x))

; ноль: simplify/together дали 0 либо численно < 1e-9 (радикалы)
(define (mc-zero? e)
  (or (equal? (simplify e) 0)
      (equal? (together (simplify e)) 0)
      (let ((v (try (eval-num e) (lambda (err) #f))))
        (and (number? v) (< (abs v) 0.000000001)))))

(define (mc-nrow row n name)
  (mc-req (and (pair? row) (= (length row) n)) name "матрица должна быть квадратной: строки одной длины"))

; проверка матрицы переходов: квадрат, точные неотрицательные числа, суммы строк = 1
(define (mc-valid! P0)
  (let* ((P (mc-matrix P0))
         (n (if (pair? P) (length P) 0)))
    (mc-req (and (pair? P) (> n 0)) "markov-chain" "ожидается непустая матрица переходов (список строк)")
    (for-each (lambda (row) (mc-nrow row n "markov-chain")) P)
    (let loop ((rows P) (i 0))
      (if (null? rows) #t
          (begin
            (for-each (lambda (x)
                        (mc-req (not (and (number? x) (equal? (type-of x) 'float)))
                                "markov-chain" "нужны точные числа (дроби), а не числа с плавающей точкой")
                        (mc-req (or (not (number? x)) (>= x 0))
                                "markov-chain" (string-append "отрицательная вероятность в строке " (to-string i))))
                      (car rows))
            (let ((s (simplify (cons '+ (car rows)))))
              (mc-req (mc-zero? (list '- s 1)) "markov-chain"
                      (string-append "сумма строки " (to-string i) " = " (to-string s) ", а не 1")))
            (loop (cdr rows) (+ i 1)))))
    P))

(define (markov-chain? x) (and (pair? x) (equal? (car x) 'markov_chain) #t))

(define (markov-chain P)
  (let ((rows (mc-valid! P))) (list 'markov_chain rows)))

(define (markov-chain-check P)
  (try (begin (mc-valid! P) #t) (lambda (e) #f)))

(define (mc-entry P i j) (nth (nth P i) j))
(define (mc-rowsum row) (simplify (cons '+ row)))
(define (mc-identity n) (linalg::l-identity n))
(define (mc-matmul a b) (linalg::l-matmul a b))

(define (mc-mat-sub a b)
  (map2 (lambda (r s) (map2 (lambda (x y) (simplify (list '- x y))) r s)) a b))

(define (mc-mat-add a b)
  (map2 (lambda (r s) (map2 (lambda (x y) (simplify (list '+ x y))) r s)) a b))

(define (mc-mat-eq? a b)
  (and (= (length a) (length b))
       (every? (lambda (pair) (and (= (length (car pair)) (length (cadr pair)))
                                   (every? (lambda (p) (mc-zero? (list '- (car p) (cadr p))))
                                           (map2 list (car pair) (cadr pair)))))
               (map2 list a b))))

(define (mc-vec-eq? a b)
  (and (= (length a) (length b))
       (every? (lambda (p) (mc-zero? (list '- (car p) (cadr p)))) (map2 list a b))))

(define (mc-symbolic? P)
  (any? (lambda (row) (any? (lambda (x) (not (number? x))) row)) P))

; ---------- граф переходов ----------

(define (mc-adj P)
  (map (lambda (row)
         (let loop ((xs row) (j 0) (acc '()))
           (if (null? xs) (reverse acc)
               (loop (cdr xs) (+ j 1) (if (mc-zero? (car xs)) acc (cons j acc))))))
       P))

(define (mc-reach adj s)
  (let loop ((stack (list s)) (seen '()))
    (cond ((null? stack) seen)
          ((member? (car stack) seen) (loop (cdr stack) seen))
          (else (loop (append (nth adj (car stack)) (cdr stack)) (cons (car stack) seen))))))

(define (mc-reach-all rows)
  (let* ((adj (mc-adj rows)))
    (map (lambda (i) (mc-reach adj i)) (range (length rows)))))

(define (mc-class-states s reach n)
  (filter (lambda (j) (and (member? j (nth reach s)) (member? s (nth reach j))))
          (range n)))

; сильные компоненты: классы в порядке первого состояния, состояния по возрастанию
(define (mc-raw-classes rows)
  (let* ((n (length rows))
         (reach (mc-reach-all rows)))
    (let loop ((left (range n)) (acc '()))
      (if (null? left) (reverse acc)
          (let* ((s (car left))
                 (cl (sort (mc-class-states s reach n) <)))
            (loop (filter (lambda (j) (not (member? j cl))) left) (cons cl acc)))))))

(define (mc-closed? adj states)
  (every? (lambda (i) (every? (lambda (j) (member? j states)) (nth adj i))) states))

(define (mc-absorbing? P i)
  (let ((n (length P)))
    (and (not (mc-zero? (mc-entry P i i)))
         (every? (lambda (j) (or (= i j) (mc-zero? (mc-entry P i j)))) (range n))
         #t)))

(define (markov-absorbing-states P0)
  (let* ((P (mc-valid! P0)))
    (filter (lambda (i) (mc-absorbing? P i)) (range (length P)))))

; ---------- период ----------

; BFS по классу: список (состояние . расстояние) от src
(define (mc-bfs adj allowed src)
  (let loop ((q (list src)) (seen (list (cons src 0))))
    (if (null? q) seen
        (let* ((u (car q))
               (du (cdr (assoc u seen)))
               (new (filter (lambda (v) (and (member? v allowed) (not (assoc v seen))))
                            (nth adj u)))
               (seen2 (append seen (map (lambda (v) (cons v (+ du 1))) new))))
          (loop (append (cdr q) new) seen2)))))

(define (mc-dist adj allowed from to)
  (let ((p (assoc to (mc-bfs adj allowed from))))
    (if p (cdr p) #f)))

; все минимальные длины замкнутых обходов через первое состояние класса:
; для каждого ребра u→v — 1 + кратчайший путь v→u
(define (mc-add-cycle-lens adj states u vs acc)
  (if (null? vs) acc
      (let* ((v (car vs))
             (d (mc-dist adj states v u))
             (acc2 (if d
                     (let ((len (+ d 1)))
                       (if (member? len acc) acc (cons len acc)))
                     acc)))
        (mc-add-cycle-lens adj states u (cdr vs) acc2))))

(define (mc-cycle-lengths adj states)
  (if (null? states) '()
      (let loop ((us states) (acc '()))
        (if (null? us) acc
            (let* ((u (car us))
                   (vs (filter (lambda (v) (member? v states)) (nth adj u))))
              (loop (cdr us) (mc-add-cycle-lens adj states u vs acc)))))))

(define (mc-gcd-list ls)
  (if (null? ls) 0 (foldl gcd 0 ls)))

; замкнутый обход длины l из s внутри allowed?
(define (mc-next-states adj allowed cur)
  (let loop ((us cur) (acc '()))
    (if (null? us) acc
        (let* ((ns (filter (lambda (v) (member? v allowed)) (nth adj (car us))))
               (acc2 (let loop2 ((ws ns) (a acc))
                       (if (null? ws) a
                           (loop2 (cdr ws) (if (member? (car ws) a) a (cons (car ws) a)))))))
          (loop (cdr us) acc2)))))

(define (mc-walk? adj allowed s l)
  (let loop ((k 0) (cur (list s)))
    (cond ((= k l) (member? s cur))
          (else (loop (+ k 1) (mc-next-states adj allowed cur))))))

; ---------- классы: запись и сертификат ----------

(define (mc-class-record P adj states)
  (list 'class states (mc-closed? adj states)
        (mc-gcd-list (mc-cycle-lengths adj states))
        (mc-cycle-lengths adj states)))

(define (markov-classes P0)
  (let* ((P (mc-valid! P0)))
    (with-step ('markov-classes "Классы сообщаемости" P)
      (let* ((adj (mc-adj P))
             (raw (mc-raw-classes P))
             (recs (map (lambda (st) (mc-class-record P adj st)) raw)))
        (mc-req (markov-classes-check P recs) "markov-classes" "сертификат классов не прошёл")
        recs))))

(define (mc-class-in? rec raw)
  (and (pair? rec) (= (length rec) 5) (equal? (car rec) 'class)
       (let ((st (sort (cadr rec) <)))
         (and (member? st raw) #t))))

(define (mc-class-ok? P adj raw rec)
  (and (mc-class-in? rec raw)
       (let* ((states (sort (cadr rec) <))
              (closed (caddr rec))
              (d (cadddr rec))
              (lens (nth rec 4))
              (actual (mc-cycle-lengths adj states))
              (s0 (car states)))
         (and (equal? closed (mc-closed? adj states))
              (equal? d (mc-gcd-list actual))
              (every? (lambda (l) (and (integer? l) (> l 0) (member? l actual)
                                       (mc-walk? adj states s0 l)))
                      lens)
              (equal? d (mc-gcd-list lens))))))

(define (markov-classes-check P0 classes)
  (try
   (let* ((P (mc-valid! P0))
          (adj (mc-adj P))
          (raw (mc-raw-classes P)))
     (and (pair? classes)
          (= (length classes) (length raw))
          (every? (lambda (rec) (mc-class-ok? P adj raw rec)) classes)
          (let ((flat (append-map cadr classes)))
            (and (= (length flat) (length P))
                 (every? (lambda (i) (= 1 (length (filter (lambda (j) (= i j)) flat))))
                         (range (length P)))))))
   (lambda (e) #f)))

(define (markov-period P0 states)
  (let* ((P (mc-valid! P0))
         (adj (mc-adj P))
         (d (mc-gcd-list (mc-cycle-lengths adj states))))
    (mc-req (markov-period-check P states d) "markov-period" "сертификат периода не прошёл")
    d))

(define (markov-period-check P0 states d)
  (try
   (let* ((P (mc-valid! P0))
          (n (length P))
          (adj (mc-adj P))
          (reach (mc-reach-all P)))
     (and (pair? states) (not (null? states))
          (every? (lambda (i) (and (integer? i) (>= i 0) (< i n))) states)
          ; состояния сообщаются попарно
          (every? (lambda (i) (every? (lambda (j) (and (member? j (nth reach i)) (member? i (nth reach j))))
                                      states))
                  states)
          (integer? d) (>= d 0)
          (= d (mc-gcd-list (mc-cycle-lengths adj states)))
          ; все минимальные длины — действительно замкнутые обходы через первое состояние
          (every? (lambda (l) (mc-walk? adj states (car states) l))
                  (mc-cycle-lengths adj states))))
   (lambda (e) #f)))

; ---------- стационарное распределение ----------

(define (mc-sym-var i) (string->symbol (string-append "%p" (to-string i))))

(define (mc-sol-value eqs v)
  (let ((p (assoc v (map (lambda (eq) (cons (cadr eq) (caddr eq))) eqs))))
    (if p (cdr p) #f)))

; стационарное распределение на одном замкнутом классе
(define (mc-solve-class P cls)
  (let* ((vars (map mc-sym-var cls))
         (eqs (map (lambda (j)
                     (append (map (lambda (i)
                                    (simplify (list '- (mc-entry P i j) (if (= i j) 1 0))))
                                  cls)
                             (list 0)))
                   cls))
         (rows (append eqs (list (append (map (lambda (x) 1) cls) (list 1)))))
         (sol (solve::solve-linear rows vars)))
    (if (null? sol) #f
        (let* ((eqs (car sol))
               (vals (map (lambda (i)
                            (let ((v (mc-sol-value eqs (mc-sym-var i))))
                              (simplify (if v v 0))))
                          (range (length P)))))
          ; свободные переменные остались — система не решилась в замкнутом виде
          (if (any? (lambda (v) (any? (lambda (u) (contains-sym? v u)) vars)) vals)
              #f
              vals)))))

(define (markov-stationary P0)
  (let* ((P (mc-valid! P0)))
    (with-step ('markov-stationary "Стационарное распределение" P)
      (let* ((adj (mc-adj P))
             (closed (filter (lambda (cl) (mc-closed? adj cl)) (mc-raw-classes P)))
             (dists (map (lambda (cl) (mc-solve-class P cl)) closed)))
        (if (any? (lambda (x) (not x)) dists)
            (if (mc-symbolic? P)
                (list 'unknown "символьная система πP = π не решена в замкнутом виде")
                (mc-err "markov-stationary" "система πP = π, Σπ = 1 не решена"))
            (begin
              (for-each (lambda (pi)
                          (mc-req (markov-stationary-check P pi) "markov-stationary"
                                  "сертификат стационарного распределения не прошёл"))
                        dists)
              dists))))))

(define (mc-prob-entry? x)
  (or (not (number? x)) (>= x 0)))

(define (markov-stationary-check P0 pi)
  (try
   (let* ((P (mc-valid! P0))
          (n (length P)))
     (and (pair? pi) (= (length pi) n) (not (null? pi))
          (every? mc-prob-entry? pi)
          (mc-zero? (list '- (mc-rowsum pi) 1))
          (every? (lambda (j)
                    (let ((lhs (simplify (cons '+ (map2 (lambda (pi_i row) (list '* pi_i (nth row j)))
                                                       pi P)))))
                      (mc-zero? (list '- lhs (nth pi j)))))
                  (range n))))
   (lambda (e) #f)))

; ---------- поглощение ----------

(define (mc-closed-states adj rows)
  (let loop ((left (mc-raw-classes rows)) (acc '()))
    (if (null? left) (sort acc <)
        (let ((cl (car left)))
          (loop (cdr left) (if (mc-closed? adj cl) (append cl acc) acc))))))

(define (mc-restrict P is js)
  (map (lambda (i) (map (lambda (j) (mc-entry P i j)) js)) is))

(define (mc-matvec rows v)
  (map (lambda (row) (simplify (cons '+ (map2 (lambda (a b) (list '* a b)) row v)))) rows))

(define (mc-vec-add a b) (map2 (lambda (x y) (simplify (list '+ x y))) a b))

(define (mc-ones n) (map (lambda (i) 1) (range n)))

(define (mc-absorption-result P)
  (let* ((n (length P))
         (adj (mc-adj P))
         (closed (mc-closed-states adj P))
         (trans (filter (lambda (i) (not (member? i closed))) (range n))))
    (if (null? trans)
        (list 'unknown "цепь не имеет переходных состояний: поглощения нет")
        (let* ((nt (length trans))
               (Q (mc-restrict P trans trans))
               (R (mc-restrict P trans closed))
               (ImQ (mc-mat-sub (mc-identity nt) Q))
               (N (try (tensor->list (inv (tensor ImQ))) (lambda (e) #f))))
          (if (not N)
              (list 'unknown "матрица I − Q не обратилась в замкнутом виде")
              (let* ((B (mc-matmul N R))
                     (t (map mc-rowsum N)))
                (list 'absorption trans closed N B t)))))))

(define (markov-absorption P0)
  (let* ((P (mc-valid! P0)))
    (with-step ('markov-absorption "Поглощение: N, B, t" P)
      (let ((res (mc-absorption-result P)))
        (if (equal? (car res) 'absorption)
            (begin
              (mc-req (markov-absorption-check P res) "markov-absorption"
                      "сертификат поглощения не прошёл")
              res)
            res)))))

(define (mc-shape? m r c)
  (and (pair? m) (= (length m) r) (every? (lambda (row) (and (pair? row) (= (length row) c))) m)))

(define (markov-absorption-check P0 res)
  (try
   (let* ((P (mc-valid! P0))
          (adj (mc-adj P))
          (closed (mc-closed-states adj P))
          (trans (filter (lambda (i) (not (member? i closed))) (range (length P)))))
     (and (pair? res) (= (length res) 6) (equal? (car res) 'absorption)
          (let ((T (cadr res)) (A (caddr res)) (N (cadddr res)) (B (nth res 4)) (t (nth res 5)))
            (and (equal? (sort T <) trans)
                 (equal? (sort A <) closed)
                 (let* ((nt (length T))
                        (na (length A))
                        (Q (mc-restrict P T T))
                        (R (mc-restrict P T A))
                        (ImQ (mc-mat-sub (mc-identity nt) Q)))
                   (and (mc-shape? N nt nt)
                        (mc-shape? B nt na)
                        (pair? t) (= (length t) nt)
                        ; N — обратная к I − Q
                        (mc-mat-eq? (mc-matmul N ImQ) (mc-identity nt))
                        ; B и t — подстановка в уравнения первого шага
                        (mc-mat-eq? B (mc-mat-add (mc-matmul Q B) R))
                        (mc-vec-eq? t (mc-vec-add (mc-ones nt) (mc-matvec Q t)))
                        ; поглощение достоверно: строки B в сумме 1
                        (every? (lambda (row) (mc-zero? (list '- (mc-rowsum row) 1))) B)))))))
   (lambda (e) #f)))

; ---------- n-шаговые вероятности ----------

(define (mc-matpow-int rows e)
  (cond ((= e 0) (mc-identity (length rows)))
        ((= e 1) rows)
        ((= (modulo e 2) 0)
         (let ((h (mc-matpow-int rows (quotient e 2)))) (mc-matmul h h)))
        (else (mc-matmul rows (mc-matpow-int rows (- e 1))))))

; независимая проверка: прямое произведение n множителей (без быстрого возведения в степень)
(define (mc-matpow-direct rows e)
  (let loop ((k 0) (acc (mc-identity (length rows))))
    (if (= k e) acc
        (loop (+ k 1) (mc-matmul acc rows)))))

(define (mc-as-list x) (if (tensor? x) (tensor->list x) x))

(define (mc-subst-matrix e k m)
  (map (lambda (row) (map (lambda (x) (simplify (subst (list e k) x))) row)) m))

(define (mc-symbolic-power P e)
  (let ((d (try (diagonalize (tensor P)) (lambda (err) #f))))
    (if (not d)
        (list 'unknown "матрица не диагонализуется: P^n для символьного n не найдено")
        (let* ((S (mc-as-list (car d)))
               (D (mc-as-list (cadr d)))
               (n (length P))
               (Dn (map2 (lambda (row i)
                           (map2 (lambda (x j) (if (= i j) (simplify (list '^ x e)) 0)) row (range n)))
                         D (range n)))
               (Si (try (tensor->list (inv (tensor S))) (lambda (err) #f))))
          (if (not Si)
              (list 'unknown "матрица собственных векторов не обратилась: P^n не найдено")
              (let ((res (mc-matmul (mc-matmul S Dn) Si)))
                (if (markov-power-check P e res)
                    res
                    (list 'unknown "символьный P^n не прошёл проверку подстановкой n = 0, 1, 2, 3"))))))))

(define (markov-power P0 e)
  (let* ((P (mc-valid! P0)))
    (with-step ('markov-power "n-шаговые вероятности P^n" P)
      (if (number? e)
          (begin
            (mc-req (and (integer? e) (>= e 0)) "markov-power" "n — целое ≥ 0")
            (let ((res (mc-matpow-int P e)))
              (mc-req (markov-power-check P e res) "markov-power" "сертификат P^n не прошёл")
              res))
          (mc-symbolic-power P e)))))

(define (markov-power-check P0 e res)
  (try
   (let* ((P (mc-valid! P0))
          (n (length P)))
     (and (mc-shape? res n n)
          (if (number? e)
              (and (integer? e) (>= e 0)
                   (mc-mat-eq? res (mc-matpow-direct P e))
                   (every? (lambda (row) (mc-zero? (list '- (mc-rowsum row) 1))) res))
              (and (every? (lambda (k)
                             (mc-mat-eq? (mc-subst-matrix e k res) (mc-matpow-int P k)))
                           (list 0 1 2 3))
                   (every? (lambda (row) (mc-zero? (list '- (mc-rowsum row) 1))) res)))))
   (lambda (err) #f)))


; ---------- непрерывное время: матрица интенсивностей ----------

(define (ctmc-matrix x)
  (if (and (pair? x) (equal? (car x) 'ctmc_generator)) (cadr x) x))

; Q: квадратная матрица; вне диагонали — неотрицательные интенсивности, строки в сумме 0
(define (ctmc-valid! Q0)
  (let* ((Q (ctmc-matrix Q0))
         (n (if (pair? Q) (length Q) 0)))
    (mc-req (and (pair? Q) (> n 0)) "ctmc-generator" "ожидается непустая матрица интенсивностей (список строк)")
    (for-each (lambda (row) (mc-nrow row n "ctmc-generator")) Q)
    (let loop ((i 0))
      (if (= i n) #t
          (begin
            (map2 (lambda (x j)
                    (mc-req (not (and (number? x) (equal? (type-of x) 'float)))
                            "ctmc-generator" "нужны точные числа (дроби), а не числа с плавающей точкой")
                    (mc-req (or (= i j) (not (number? x)) (>= x 0))
                            "ctmc-generator" (string-append "отрицательная интенсивность вне диагонали в строке " (to-string i))))
                  (nth Q i) (range n))
            (let ((s (simplify (cons '+ (nth Q i)))))
              (mc-req (mc-zero? s) "ctmc-generator"
                      (string-append "сумма строки " (to-string i) " = " (to-string s) ", а не 0")))
            (loop (+ i 1)))))
    Q))

(define (ctmc-generator? x) (and (pair? x) (equal? (car x) 'ctmc_generator) #t))

(define (ctmc-generator Q)
  (let ((rows (ctmc-valid! Q))) (list 'ctmc_generator rows)))

(define (ctmc-generator-check Q)
  (try (begin (ctmc-valid! Q) #t) (lambda (e) #f)))

; стационарное распределение на одном замкнутом классе: πQ = 0, Σπ = 1
(define (ctmc-solve-class Q cls)
  (let* ((vars (map mc-sym-var cls))
         (eqs (map (lambda (j)
                     (append (map (lambda (i) (simplify (mc-entry Q i j))) cls)
                             (list 0)))
                   cls))
         (rows (append eqs (list (append (map (lambda (x) 1) cls) (list 1)))))
         (sol (solve::solve-linear rows vars)))
    (if (null? sol) #f
        (let* ((eqs (car sol))
               (vals (map (lambda (i)
                            (let ((v (mc-sol-value eqs (mc-sym-var i))))
                              (simplify (if v v 0))))
                          (range (length Q)))))
          (if (any? (lambda (v) (any? (lambda (u) (contains-sym? v u)) vars)) vals)
              #f
              vals)))))

(define (ctmc-stationary Q0)
  (let* ((Q (ctmc-valid! Q0)))
    (with-step ('ctmc-stationary "Стационарное распределение (непрерывное время)" Q)
      (let* ((adj (mc-adj Q))
             (closed (filter (lambda (cl) (mc-closed? adj cl)) (mc-raw-classes Q)))
             (dists (map (lambda (cl) (ctmc-solve-class Q cl)) closed)))
        (if (any? (lambda (x) (not x)) dists)
            (if (mc-symbolic? Q)
                (list 'unknown "символьная система πQ = 0 не решена в замкнутом виде")
                (mc-err "ctmc-stationary" "система πQ = 0, Σπ = 1 не решена"))
            (begin
              (for-each (lambda (pi)
                          (mc-req (ctmc-stationary-check Q pi) "ctmc-stationary"
                                  "сертификат стационарного распределения не прошёл"))
                        dists)
              dists))))))

(define (ctmc-stationary-check Q0 pi)
  (try
   (let* ((Q (ctmc-valid! Q0))
          (n (length Q)))
     (and (pair? pi) (= (length pi) n) (not (null? pi))
          (every? mc-prob-entry? pi)
          (mc-zero? (list '- (mc-rowsum pi) 1))
          (every? (lambda (j)
                    (let ((lhs (simplify (cons '+ (map2 (lambda (pi_i row) (list '* pi_i (nth row j)))
                                                       pi Q)))))
                      (mc-zero? lhs)))
                  (range n))))
   (lambda (e) #f)))


(define (ctmc-embedded-row Q i)
  (let* ((n (length Q))
         (q (simplify (list '- 0 (mc-entry Q i i)))))
    (if (mc-zero? q)
        (map (lambda (j) (if (= i j) 1 0)) (range n))
        (map2 (lambda (x j)
                (if (= i j) 0 (simplify (list '/ x q))))
              (nth Q i) (range n)))))

(define (ctmc-embedded Q0)
  (let* ((Q (ctmc-valid! Q0)))
    (with-step ('ctmc-embedded "Вложенная цепь скачков" Q)
      (let* ((P (map2 (lambda (row i) (ctmc-embedded-row Q i)) Q (range (length Q)))))
        (mc-req (ctmc-embedded-check Q P) "ctmc-embedded" "сертификат вложенной цепи не прошёл")
        (markov-chain P)))))

(define (ctmc-embedded-check Q0 P0)
  (try
   (let* ((Q (ctmc-valid! Q0))
          (P (mc-matrix P0))
          (n (length Q)))
     (and (mc-shape? P n n)
          (markov-chain-check P)
          (every? (lambda (i)
                    (mc-vec-eq? (nth P i) (ctmc-embedded-row Q i)))
                  (range n))))
   (lambda (e) #f)))

; ---------- процесс рождения и гибели ----------

(define (bd-finite-args? lambda mu)
  (and (pair? lambda) (pair? mu)
       (every? number? lambda) (every? number? mu)))

(define (bd-has-float? e)
  (or (and (number? e) (equal? (type-of e) 'float))
      (and (pair? e) (any? bd-has-float? (cdr e)))))

(define (bd-valid-lists! lambda mu)
  (mc-req (and (pair? lambda) (pair? mu) (= (length lambda) (length mu)))
          "birth-death-stationary" "нужны списки λ₀…λ_{N−1} и μ₁…μ_N одной длины")
  (let loop ((xs lambda))
    (if (null? xs) #t
        (let ((x (car xs)))
          (mc-req (and (number? x) (not (equal? (type-of x) 'float)))
                  "birth-death-stationary" "интенсивности — точные числа")
          (mc-req (>= x 0) "birth-death-stationary" "λₙ ≥ 0")
          (loop (cdr xs)))))
  (let loop ((xs mu))
    (if (null? xs) #t
        (let ((x (car xs)))
          (mc-req (and (number? x) (not (equal? (type-of x) 'float)))
                  "birth-death-stationary" "интенсивности — точные числа")
          (mc-req (> x 0) "birth-death-stationary" "μₙ > 0")
          (loop (cdr xs)))))
  #t)

(define (bd-finite-dist lambda mu)
  (let loop ((ls lambda) (ms mu) (p 1) (acc (list 1)))
    (if (null? ls)
        (let* ((q (reverse acc))
               (S (simplify (cons '+ q)))
               (p0 (simplify (list '/ 1 S))))
          (list 'birth_death 'finite lambda mu (map (lambda (x) (simplify (list '* p0 x))) q)))
        (let ((p2 (simplify (list '* p (list '/ (car ls) (car ms))))))
          (loop (cdr ls) (cdr ms) p2 (cons p2 acc))))))

(define (bd-ratio lambda mu)
  (simplify (list '/ (simplify (subst (list 'n (list '- 'n 1)) lambda)) mu)))


(define (bd-type lambda mu)
  (let* ((r (bd-ratio lambda mu))
         (rn (simplify (list '* r 'n))))
    (cond ((not (contains-sym? r 'n))
           (if (and (number? r) (not (and (> r 0) (< r 1))))
               (list 'unknown "ρ = λ/μ вне (0,1): геометрическая сумма расходится")
               (begin
                 (if (not (number? r))
                     (record-condition (list '< r 1) "ρ < 1 — сходимость геометрической суммы"))
                 (list 'geometric r))))
          ((not (contains-sym? rn 'n))
           (if (and (number? rn) (< rn 0))
               (list 'unknown "отрицательная нагрузка в рекуррентности")
               (list 'poisson rn)))
          (else (list 'unknown "рекуррентность pₙ не распознана как геометрическая или пуассоновская")))))

(define (birth-death-stationary lambda mu)
  (with-step ('birth-death-stationary "Стационарное распределение процесса рождения и гибели" (list lambda mu))
    (let ((res
           (if (bd-finite-args? lambda mu)
               (begin (bd-valid-lists! lambda mu) (bd-finite-dist lambda mu))
               (begin
                 (mc-req (not (or (bd-has-float? lambda) (bd-has-float? mu)))
                         "birth-death-stationary" "интенсивности — точные выражения (без чисел с плавающей точкой)")
                 (let ((ty (bd-type lambda mu)))
                   (if (equal? (car ty) 'unknown)
                       ty
                       (list 'birth_death 'infinite lambda mu ty)))))))
      (if (equal? (car res) 'birth_death)
          (begin
            (mc-req (birth-death-stationary-check lambda mu res) "birth-death-stationary"
                    "сертификат стационарного распределения не прошёл")
            res)
          res))))

(define (bd-fact n)
  (if (and (integer? n) (>= n 0)) (factorial n) (list 'factorial n)))

(define (bd-pow a n)
  (if (and (integer? n) (= n 0)) 1 (list '^ a n)))

(define (birth-death-prob res n)
  (let ((kind (cadr res)))
    (cond ((equal? kind 'finite)
           (if (and (integer? n) (>= n 0) (< n (length (nth res 4))))
               (nth (nth res 4) n) 0))
          ((equal? kind 'infinite)
           (let ((ty (nth res 4)))
             (cond ((equal? (car ty) 'geometric)
                    (let ((rho (cadr ty)))
                      (simplify (list '* (list '- 1 rho) (bd-pow rho n)))))
                   ((equal? (car ty) 'poisson)
                    (let ((a (cadr ty)))
                      (simplify (list '* (list 'exp (list '- a))
                                      (bd-pow a n) (list '^ (bd-fact n) -1)))))
                   (else (list 'unknown "неизвестный тип стационарного распределения")))))
          (else (list 'unknown "не birth_death-результат")))))


(define (bd-finite-balance? lambda mu probs n N)
  (or (= n N)
      (and (mc-zero? (list '- (list '* (nth lambda n) (nth probs n))
                           (list '* (nth mu n) (nth probs (+ n 1)))))
           (bd-finite-balance? lambda mu probs (+ n 1) N))))

(define (bd-finite-check lambda mu probs)
  (let ((N (length lambda)))
    (and (pair? probs) (= (length probs) (+ N 1))
         (every? mc-prob-entry? probs)
         (mc-zero? (list '- (mc-rowsum probs) 1))
         (bd-finite-balance? lambda mu probs 0 N))))

(define (bd-detail-ok? lambda mu res k)
  (mc-zero? (list '- (list '* (simplify (subst (list 'n k) lambda))
                          (birth-death-prob res k))
                   (list '* (simplify (subst (list 'n (+ k 1)) mu))
                          (birth-death-prob res (+ k 1))))))

(define (bd-first-details? lambda mu res)
  (let loop ((k 0))
    (or (> k 5)
        (and (bd-detail-ok? lambda mu res k) (loop (+ k 1))))))

(define (bd-infinite-check lambda mu res)
  (let ((ty (nth res 4)))
    (and (equal? (nth res 2) lambda) (equal? (nth res 3) mu)
         (cond
          ((equal? (car ty) 'geometric)
           (let ((rho (cadr ty)))
             (and (mc-zero? (list '- (birth-death-prob res 0) (list '- 1 rho)))
                  (if (number? rho) (and (> rho 0) (< rho 1)) #t)
                  (bd-first-details? lambda mu res)
                  (mc-zero? (list '- (bd-ratio lambda mu) rho)))))
          ((equal? (car ty) 'poisson)
           (let ((a (cadr ty)))
             (and (mc-zero? (list '- (birth-death-prob res 0) (list 'exp (list '- a))))
                  (if (number? a) (>= a 0) #t)
                  (bd-first-details? lambda mu res)
                  (mc-zero? (list '- (bd-ratio lambda mu) (list '/ a 'n))))))
          (else #f)))))

(define (birth-death-stationary-check lambda mu res)
  (try
   (and (pair? res) (equal? (car res) 'birth_death)
        (if (bd-finite-args? lambda mu)
            (and (equal? (nth res 1) 'finite)
                 (equal? (nth res 2) lambda) (equal? (nth res 3) mu)
                 (bd-finite-check lambda mu (nth res 4)))
            (and (equal? (nth res 1) 'infinite)
                 (bd-infinite-check lambda mu res))))
   (lambda (e) #f)))

