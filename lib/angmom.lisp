; angmom.lisp — Шаг LL.5a: угловой момент SU(2)/SO(3) — коэффициенты Клебша — Гордана, символы 3j, 6j, 9j Вигнера,
; малые и полные D-функции Вигнера. Точные ответы для любых целых и полуцелых j (рациональные числа или c·√s),
; сертификаты независимыми тождествами (подделка → #f).
;
; Соглашения. Момент j, проекция m — целое или полуцелое (рациональное) число; |m| ≤ j, j − m целое.
; Фаза — Кондон — Шортли: ⟨j1 j1; j2 (J−j1) | J J⟩ > 0, лестничные операторы J± с вещественными положительными элементами.
; 3j: (j1 j2 j3; m1 m2 m3) = (−1)^{j1−j2−m3}/√(2j3+1) · ⟨j1 m1; j2 m2 | j3 −m3⟩.
; Малая d: d^j_{m'm}(β) = ⟨j m'| e^{−iβJ_y} |j m⟩ (формула Вигнера, сумма по s); полная D^j_{m'm}(α,β,γ) = e^{−i m'α} d^j_{m'm}(β) e^{−i mγ}
; (вращения z–y–z, активные; D^j(R1) D^j(R2) = D^j(R1 R2)).
;
; Точное представление ответа: «радикальная сумма» — список (c . s), c рациональное, s свободное от квадратов целое, различные s;
; √s с разными s линейно независимы над ℚ, поэтому сумма равна нулю ровно тогда, когда нулевые все c: так проверяются
; ортогональность и лестничные соотношения точно, без чисел с плавающей точкой. Внутренние имена: am-.
;
; Формулы: Рака для ⟨..|..⟩, 3j, 6j (сумма по k или t, факториалы целых аргументов); 9j — сумма по x из трёх 6j.
; Независимый путь для 6j — сумма четырёх 3j (am-6j-from-3j), для 3j — связь с КГ.

(module angmom
  (export clebsch-gordan clebsch-gordan-table clebsch-gordan-table-check
          wigner-3j wigner-3j-check wigner-6j wigner-6j-check wigner-9j wigner-9j-check
          wigner-small-d wigner-small-d-matrix wigner-small-d-matrix-check
          wigner-big-d wigner-big-d-matrix wigner-euler-compose wigner-big-d-group-check
          angmom-triangle? angmom-projection?))

; ---------- допустимость ----------

(define (am-abs x) (if (< x 0) (- 0 x) x))
(define (am-float? x) (equal? (type-of x) 'float))
(define (am-j? x) (and (number? x) (not (am-float? x)) (integer? (* 2 x)) (>= x 0)))
(define (am-need-j! name x)
  (if (am-j? x) #t
      (error (string-append name ": момент должен быть целым или полуцелым числом ≥ 0, получено " (to-string x)))))
(define (am-need-m! name x)
  (if (and (number? x) (not (am-float? x)) (integer? (* 2 x))) #t
      (error (string-append name ": проекция должна быть целым или полуцелым числом, получено " (to-string x)))))

(define (am-tri? a b c) (and (integer? (+ a b c)) (<= (am-abs (- a b)) c) (<= c (+ a b))))
(define (am-m? j m) (and (integer? (- j m)) (<= (am-abs m) j)))

; (angmom-triangle? a b c) — правило треугольника с целой суммой; (angmom-projection? j m) — |m| ≤ j и j − m целое
(define (angmom-triangle? a b c) (am-need-j! "angmom-triangle?" a) (am-need-j! "angmom-triangle?" b) (am-need-j! "angmom-triangle?" c)
  (am-tri? a b c))
(define (angmom-projection? j m) (am-need-j! "angmom-projection?" j) (am-need-m! "angmom-projection?" m) (am-m? j m))

(define (am-f n) (factorial n))
(define (am-ph n) (if (= 0 (remainder n 2)) 1 -1))          ; (−1)^n, n целое
(define (am-max2 a b) (if (> a b) a b))
(define (am-min2 a b) (if (< a b) a b))
(define (am-max3 a b c) (am-max2 a (am-max2 b c)))
(define (am-min3 a b c) (am-min2 a (am-min2 b c)))

; значения m от −j до j (по возрастанию)
(define (am-ms j) (let loop ((m (- 0 j)) (acc '())) (if (> m j) (reverse acc) (loop (+ m 1) (cons m acc)))))
; значения J от |a−b| до a+b
(define (am-js a b) (let loop ((x (am-abs (- a b))) (acc '())) (if (> x (+ a b)) (reverse acc) (loop (+ x 1) (cons x acc)))))

; ---------- радикальные суммы ----------

; N = f²·s, s свободное от квадратов (пробное деление по малым простым — в формулах Рака все простые малы)
(define (am-sqfree n)
  (let loop ((p 2) (n n) (f 1) (s 1))
    (cond ((= n 1) (cons f s))
          ((> p 4000) (cons f (* s n)))
          (else
           (let cnt ((n n) (e 0))
             (if (= 0 (remainder n p))
                 (cnt (quotient n p) (+ e 1))
                 (loop (if (= p 2) 3 (+ p 2)) n
                       (* f (^ p (quotient e 2)))
                       (if (= 1 (remainder e 2)) (* s p) s))))))))

; √(r), r ≥ 0 рациональное → терм (c . s)
(define (am-sqrt-term r)
  (if (= r 0) (cons 0 1)
      (let* ((a (numer r)) (b (denom r)) (fs (am-sqfree (* a b))))
        (cons (/ (car fs) b) (cdr fs)))))

(define (am-rs-norm ts)
  (sort (filter (lambda (t) (not (= 0 (car t)))) ts) (lambda (x y) (< (cdr x) (cdr y)))))
(define (am-rs-add a b)
  (let loop ((rest b) (acc a))
    (if (null? rest) (am-rs-norm acc)
        (let* ((t (car rest)) (hit (filter (lambda (u) (= (cdr u) (cdr t))) acc)))
          (if (null? hit)
              (loop (cdr rest) (cons t acc))
              (loop (cdr rest)
                    (cons (cons (+ (car (car hit)) (car t)) (cdr t))
                          (filter (lambda (u) (not (= (cdr u) (cdr t)))) acc))))))))
(define (am-rs-scale q rs) (if (= q 0) '() (map (lambda (t) (cons (* q (car t)) (cdr t))) rs)))
(define (am-t-mul a b)
  (let ((g (gcd (cdr a) (cdr b))))
    (cons (* (car a) (car b) g) (* (quotient (cdr a) g) (quotient (cdr b) g)))))
(define (am-rs-mul a b)
  (foldl (lambda (acc t) (am-rs-add acc (map (lambda (u) (am-t-mul t u)) b))) '() a))
(define (am-rs-sum l) (foldl am-rs-add '() l))
(define (am-rs-neg rs) (am-rs-scale -1 rs))
(define (am-rs-eq? a b) (null? (am-rs-add a (am-rs-neg b))))
(define (am-rs-rat q) (if (= q 0) '() (list (cons q 1))))
(define (am-rs-rat? rs) (or (null? rs) (and (null? (cdr rs)) (= 1 (cdr (car rs))))))
(define (am-rs-coef rs) (if (null? rs) 0 (car (car rs))))   ; для рационального

(define (am-t->expr t)
  (if (= 1 (cdr t)) (car t) (simplify (list '* (car t) (list '^ (cdr t) 1/2)))))
(define (am-rs->expr rs)
  (cond ((null? rs) 0)
        ((null? (cdr rs)) (am-t->expr (car rs)))
        (else (simplify (cons '+ (map am-t->expr rs))))))

; выражение (число, √ рационального, c·√s, суммы таких) → радикальная сумма
(define (am-expr->term e)
  (cond ((number? e) (cons e 1))
        ((and (pair? e) (equal? (car e) '^) (equal? (caddr e) 1/2) (number? (cadr e)))
         (let ((t (am-sqrt-term (cadr e)))) t))
        ((and (pair? e) (equal? (car e) '*) (= (length e) 3) (number? (cadr e)))
         (let ((t (am-expr->term (caddr e)))) (cons (* (cadr e) (car t)) (cdr t))))
        (else (error "angmom: значение не распознано как c·√s" e))))
(define (am-expr->rs e0)
  (let ((e (simplify e0)))
    (cond ((and (number? e) (am-float? e)) (error "angmom: ожидалось точное значение, а не число с плавающей точкой" e))
          ((and (pair? e) (equal? (car e) '+)) (am-rs-norm (foldl am-rs-add '() (map (lambda (x) (list (am-expr->term x))) (cdr e)))))
          (else (am-rs-norm (list (am-expr->term e)))))))

; √P · S (P ≥ 0, S рациональные)
(define (am-sp->rs S P) (if (= S 0) '() (am-rs-scale S (am-rs-norm (list (am-sqrt-term P))))))
(define (am-try-rs v) (try (am-expr->rs v) (lambda (e) #f)))

; ---------- Клебш — Гордан (Рака) ----------

(define (am-cg-rs j1 m1 j2 m2 J M)
  (if (and (am-tri? j1 j2 J) (am-m? j1 m1) (am-m? j2 m2) (am-m? J M) (= M (+ m1 m2)))
      (let* ((lo (am-max3 0 (- j2 J m1) (+ (- j1 J) m2)))
             (hi (am-min3 (- (+ j1 j2) J) (- j1 m1) (+ j2 m2)))
             (S (let loop ((k lo) (s 0))
                  (if (> k hi) s
                      (loop (+ k 1)
                            (+ s (/ (am-ph k)
                                    (* (am-f k) (am-f (- (+ j1 j2) J k)) (am-f (- (- j1 m1) k)) (am-f (- (+ j2 m2) k))
                                       (am-f (+ (- J j2) m1 k)) (am-f (+ (- J j1) (- 0 m2) k)))))))))
             (P (* (/ (* (+ (* 2 J) 1) (am-f (+ (- J j2) j1)) (am-f (+ (- J j1) j2)) (am-f (- (+ j1 j2) J)))
                      (am-f (+ j1 j2 J 1)))
                   (am-f (+ J M)) (am-f (- J M)) (am-f (- j1 m1)) (am-f (+ j1 m1)) (am-f (- j2 m2)) (am-f (+ j2 m2)))))
        (am-sp->rs S P))
      '()))

; (clebsch-gordan j1 m1 j2 m2 J M) = ⟨j1 m1; j2 m2 | J M⟩ — точное значение (число или c·√s); 0 вне правил отбора
(define (clebsch-gordan j1 m1 j2 m2 J M)
  (am-need-j! "clebsch-gordan" j1) (am-need-j! "clebsch-gordan" j2) (am-need-j! "clebsch-gordan" J)
  (am-need-m! "clebsch-gordan" m1) (am-need-m! "clebsch-gordan" m2) (am-need-m! "clebsch-gordan" M)
  (am-rs->expr (am-cg-rs j1 m1 j2 m2 J M)))

; таблица всех ненулевых коэффициентов: список (m1 m2 J M значение)
(define (clebsch-gordan-table j1 j2)
  (am-need-j! "clebsch-gordan-table" j1) (am-need-j! "clebsch-gordan-table" j2)
  (append-map
   (lambda (J)
     (append-map
      (lambda (m1)
        (filter (lambda (x) x)
                (map (lambda (m2)
                       (let ((M (+ m1 m2)))
                         (if (and (am-m? J M) (am-m? j2 m2))
                             (let ((v (am-cg-rs j1 m1 j2 m2 J M)))
                               (if (null? v) #f (list m1 m2 J M (am-rs->expr v))))
                             #f)))
                     (am-ms j2))))
      (am-ms j1)))
   (am-js j1 j2)))

; ---------- сертификат таблицы ----------

(define (am-tkey m1 m2 J) (list m1 m2 J))

; Σ по m1 (m2 = M − m1) коэффициентов (J, M) и (J', M)
(define (am-row-dot tab j1 j2 J1 J2 M)
  (am-rs-sum
   (map (lambda (m1)
          (let ((m2 (- M m1)))
            (if (am-m? j2 m2)
                (am-rs-mul (hash-ref tab (am-tkey m1 m2 J1) '()) (hash-ref tab (am-tkey m1 m2 J2) '()))
                '())))
        (am-ms j1))))

; clebsch-gordan-table-check j1 j2 таблица — #t, если таблица (список (m1 m2 J M значение), нули опущены) верна:
; (1) каждая запись допустима (треугольник, M = m1+m2, диапазоны m), без повторов;
; (2) ортогональность по (m1,m2) при каждом M: Σ ⟨..|J M⟩⟨..|J' M⟩ = δ_{JJ'} — точно;
; (3) лестничное соотношение √((J+M)(J−M+1))⟨m1 m2|J M−1⟩ = √((j1+m1+1)(j1−m1))⟨m1+1 m2|J M⟩ + √((j2+m2+1)(j2−m2))⟨m1 m2+1|J M⟩ — точно;
; (4) фаза Кондона — Шортли: ⟨j1 j1; j2 (J−j1) | J J⟩ > 0.
(define (clebsch-gordan-table-check j1 j2 table)
  (am-need-j! "clebsch-gordan-table-check" j1) (am-need-j! "clebsch-gordan-table-check" j2)
  (let ((tab (make-hash)) (ok #t))
    (for-each
     (lambda (r)
       (if (and (pair? r) (= (length r) 5))
           (let* ((m1 (nth r 0)) (m2 (nth r 1)) (J (nth r 2)) (M (nth r 3)) (v (am-try-rs (nth r 4))))
             (cond ((not (and (am-j? J) (am-m? j1 m1) (am-m? j2 m2) (am-tri? j1 j2 J) (am-m? J M) (= M (+ m1 m2)) v))
                    (if (and v (null? v)) #t (set! ok #f)))
                   ((hash-has? tab (am-tkey m1 m2 J)) (set! ok #f))
                   (else (hash-set! tab (am-tkey m1 m2 J) v))))
           (set! ok #f)))
     table)
    (and ok
         (let ((Js (am-js j1 j2)))
           (and
            ; (2) ортогональность
            (every? (lambda (J1)
                      (every? (lambda (J2)
                                (every? (lambda (M)
                                          (if (and (am-m? J1 M) (am-m? J2 M))
                                              (am-rs-eq? (am-row-dot tab j1 j2 J1 J2 M) (am-rs-rat (if (= J1 J2) 1 0)))
                                              #t))
                                        (am-ms (+ j1 j2))))
                              Js))
                    Js)
            ; (3) лестница
            (every? (lambda (J)
                      (every? (lambda (M)
                                (if (> M (- 0 J))
                                    (every? (lambda (m1)
                                              (let ((m2 (- (- M 1) m1)))
                                                (if (am-m? j2 m2)
                                                    (let ((lhs (am-rs-mul (list (am-sqrt-term (* (+ J M) (+ (- J M) 1))))
                                                                          (hash-ref tab (am-tkey m1 m2 J) '())))
                                                          (a (if (< m1 j1)
                                                                 (am-rs-mul (list (am-sqrt-term (* (+ j1 m1 1) (- j1 m1))))
                                                                            (hash-ref tab (am-tkey (+ m1 1) m2 J) '()))
                                                                 '()))
                                                          (b (if (< m2 j2)
                                                                 (am-rs-mul (list (am-sqrt-term (* (+ j2 m2 1) (- j2 m2))))
                                                                            (hash-ref tab (am-tkey m1 (+ m2 1) J) '()))
                                                                 '())))
                                                      (am-rs-eq? lhs (am-rs-add a b)))
                                                    #t)))
                                            (am-ms j1))
                                    #t))
                              (am-ms J)))
                    Js)
            ; (4) Кондон — Шортли
            (every? (lambda (J)
                      (let ((v (hash-ref tab (am-tkey j1 (- J j1) J) '())))
                        (and (pair? v) (null? (cdr v)) (> (car (car v)) 0))))
                    Js))))))

; ---------- 3j ----------

(define (am-3j-adm? j1 j2 j3 m1 m2 m3)
  (and (am-tri? j1 j2 j3) (am-m? j1 m1) (am-m? j2 m2) (am-m? j3 m3) (= 0 (+ m1 m2 m3))))

; прямая формула Рака для 3j
(define (am-3j-rs j1 j2 j3 m1 m2 m3)
  (if (am-3j-adm? j1 j2 j3 m1 m2 m3)
      (let* ((lo (am-max3 0 (- j2 j3 m1) (+ (- j1 j3) m2)))
             (hi (am-min3 (- (+ j1 j2) j3) (- j1 m1) (+ j2 m2)))
             (S (let loop ((k lo) (s 0))
                  (if (> k hi) s
                      (loop (+ k 1)
                            (+ s (/ (am-ph k)
                                    (* (am-f k) (am-f (- (+ j1 j2) j3 k)) (am-f (- (- j1 m1) k)) (am-f (- (+ j2 m2) k))
                                       (am-f (+ (- j3 j2) m1 k)) (am-f (+ (- j3 j1) (- 0 m2) k)))))))))
             (P (* (/ (* (am-f (- (+ j1 j2) j3)) (am-f (+ (- j1 j2) j3)) (am-f (+ (- j2 j1) j3)))
                      (am-f (+ j1 j2 j3 1)))
                   (am-f (+ j1 m1)) (am-f (- j1 m1)) (am-f (+ j2 m2)) (am-f (- j2 m2)) (am-f (+ j3 m3)) (am-f (- j3 m3)))))
        (am-sp->rs (* (am-ph (- (- j1 j2) m3)) S) P))
      '()))

; 3j через КГ: (−1)^{j1−j2−m3}/√(2j3+1) · ⟨j1 m1; j2 m2 | j3 −m3⟩
(define (am-3j-via-cg j1 j2 j3 m1 m2 m3)
  (if (am-3j-adm? j1 j2 j3 m1 m2 m3)
      (am-rs-mul (am-rs-rat (am-ph (- (- j1 j2) m3)))
                 (am-rs-mul (list (am-sqrt-term (/ 1 (+ (* 2 j3) 1)))) (am-cg-rs j1 m1 j2 m2 j3 (- 0 m3))))
      '()))

; (wigner-3j j1 j2 j3 m1 m2 m3) — символ 3j; 0 вне правил отбора
(define (wigner-3j j1 j2 j3 m1 m2 m3)
  (am-need-j! "wigner-3j" j1) (am-need-j! "wigner-3j" j2) (am-need-j! "wigner-3j" j3)
  (am-need-m! "wigner-3j" m1) (am-need-m! "wigner-3j" m2) (am-need-m! "wigner-3j" m3)
  (am-rs->expr (am-3j-rs j1 j2 j3 m1 m2 m3)))

; (wigner-3j-check j1 j2 j3 m1 m2 m3 v) — #t, если v — верное значение символа, по независимым тождествам:
; вне правил отбора v = 0; иначе v совпадает с прямой формулой Рака и со связью через КГ; нечётная перестановка столбцов и смена знаков
; всех m дают множитель (−1)^{j1+j2+j3}; правило сумм Σ_{m1,m2} (3j)² = 1/(2j3+1) с v на месте своей записи.
(define (wigner-3j-check j1 j2 j3 m1 m2 m3 v)
  (am-need-j! "wigner-3j-check" j1) (am-need-j! "wigner-3j-check" j2) (am-need-j! "wigner-3j-check" j3)
  (let ((rv (am-try-rs v)))
    (cond ((not rv) #f)
          ((not (am-3j-adm? j1 j2 j3 m1 m2 m3)) (null? rv))
          (else
           (let ((J (+ j1 j2 j3)))
             (and (am-rs-eq? rv (am-3j-rs j1 j2 j3 m1 m2 m3))
                  (am-rs-eq? rv (am-3j-via-cg j1 j2 j3 m1 m2 m3))
                  (am-rs-eq? rv (am-rs-scale (am-ph J) (am-3j-rs j2 j1 j3 m2 m1 m3)))
                  (am-rs-eq? rv (am-rs-scale (am-ph J) (am-3j-rs j1 j3 j2 m1 m3 m2)))
                  (am-rs-eq? rv (am-rs-scale (am-ph J) (am-3j-rs j3 j2 j1 m3 m2 m1)))
                  (am-rs-eq? rv (am-3j-rs j2 j3 j1 m2 m3 m1))
                  (am-rs-eq? rv (am-rs-scale (am-ph J) (am-3j-rs j1 j2 j3 (- 0 m1) (- 0 m2) (- 0 m3))))
                  (let ((sq (am-rs-sum
                             (map (lambda (a)
                                    (let ((b (- 0 (+ a m3))))
                                      (if (and (am-m? j2 b) (not (and (= a m1) (= b m2))))
                                          (let ((x (am-3j-rs j1 j2 j3 a b m3))) (am-rs-mul x x))
                                          '())))
                                  (am-ms j1)))))
                    (am-rs-eq? (am-rs-add sq (am-rs-mul rv rv)) (am-rs-rat (/ 1 (+ (* 2 j3) 1)))))))))))

; ---------- 6j ----------

(define (am-delta a b c)
  (/ (* (am-f (- (+ a b) c)) (am-f (+ (- a b) c)) (am-f (+ (- b a) c))) (am-f (+ a b c 1))))

(define (am-6j-adm? j1 j2 j3 j4 j5 j6)
  (and (am-tri? j1 j2 j3) (am-tri? j1 j5 j6) (am-tri? j4 j2 j6) (am-tri? j4 j5 j3)))

; формула Рака: {j1 j2 j3; j4 j5 j6}
(define (am-6j-rs j1 j2 j3 j4 j5 j6)
  (if (am-6j-adm? j1 j2 j3 j4 j5 j6)
      (let* ((a1 (+ j1 j2 j3)) (a2 (+ j1 j5 j6)) (a3 (+ j4 j2 j6)) (a4 (+ j4 j5 j3))
             (b1 (+ j1 j2 j4 j5)) (b2 (+ j2 j3 j5 j6)) (b3 (+ j3 j1 j6 j4))
             (lo (am-max2 (am-max2 a1 a2) (am-max2 a3 a4)))
             (hi (am-min3 b1 b2 b3))
             (S (let loop ((t lo) (s 0))
                  (if (> t hi) s
                      (loop (+ t 1)
                            (+ s (/ (* (am-ph t) (am-f (+ t 1)))
                                    (* (am-f (- t a1)) (am-f (- t a2)) (am-f (- t a3)) (am-f (- t a4))
                                       (am-f (- b1 t)) (am-f (- b2 t)) (am-f (- b3 t)))))))))
             (P (* (am-delta j1 j2 j3) (am-delta j1 j5 j6) (am-delta j4 j2 j6) (am-delta j4 j5 j3))))
        (am-sp->rs S P))
      '()))

; 6j как сумма четырёх 3j по проекциям (независимый путь)
(define (am-6j-from-3j j1 j2 j3 l1 l2 l3)
  (if (am-6j-adm? j1 j2 j3 l1 l2 l3)
      (am-rs-sum
       (append-map
        (lambda (m1)
          (append-map
           (lambda (m2)
             (let ((m3 (- 0 (+ m1 m2))))
               (if (am-m? j3 m3)
                   (map (lambda (u3)
                          (let* ((u2 (- u3 m1)) (u1 (+ m2 u3)))
                            (if (and (am-m? l2 u2) (am-m? l1 u1))
                                (let ((t1 (am-3j-rs j1 j2 j3 m1 m2 m3)))
                                  (if (null? t1) '()
                                      (let ((t2 (am-3j-rs j1 l2 l3 m1 u2 (- 0 u3))))
                                        (if (null? t2) '()
                                            (let ((t3 (am-3j-rs l1 j2 l3 (- 0 u1) m2 u3)))
                                              (if (null? t3) '()
                                                  (let ((t4 (am-3j-rs l1 l2 j3 u1 (- 0 u2) m3)))
                                                    (am-rs-scale (am-ph (+ l1 l2 l3 u1 u2 u3))
                                                                 (am-rs-mul (am-rs-mul t1 t2) (am-rs-mul t3 t4))))))))))
                                '())))
                        (am-ms l3))
                   '())))
           (am-ms j2)))
        (am-ms j1)))
      '()))

; (wigner-6j j1 j2 j3 j4 j5 j6) — символ {j1 j2 j3; j4 j5 j6}; 0, если нарушен один из четырёх треугольников
(define (wigner-6j j1 j2 j3 j4 j5 j6)
  (for-each (lambda (j) (am-need-j! "wigner-6j" j)) (list j1 j2 j3 j4 j5 j6))
  (am-rs->expr (am-6j-rs j1 j2 j3 j4 j5 j6)))

; (wigner-6j-check j1 j2 j3 j4 j5 j6 v) — #t, если v верно: вне треугольников v = 0; иначе v равно формуле Рака и сумме четырёх 3j;
; симметрии (перестановки столбцов; обмен верхней и нижней строк в двух столбцах); сумма ортогональности
; Σ_x (2x+1)(2j6+1){j1 j2 x; j4 j5 j6}² = 1 с v на месте записи x = j3 (точно).
(define (wigner-6j-check j1 j2 j3 j4 j5 j6 v)
  (for-each (lambda (j) (am-need-j! "wigner-6j-check" j)) (list j1 j2 j3 j4 j5 j6))
  (let ((rv (am-try-rs v)))
    (cond ((not rv) #f)
          ((not (am-6j-adm? j1 j2 j3 j4 j5 j6)) (null? rv))
          (else
           (and (am-rs-eq? rv (am-6j-rs j1 j2 j3 j4 j5 j6))
                (am-rs-eq? rv (am-6j-from-3j j1 j2 j3 j4 j5 j6))
                (am-rs-eq? rv (am-6j-rs j2 j1 j3 j5 j4 j6))
                (am-rs-eq? rv (am-6j-rs j1 j3 j2 j4 j6 j5))
                (am-rs-eq? rv (am-6j-rs j4 j5 j3 j1 j2 j6))
                (am-rs-eq? rv (am-6j-rs j1 j5 j6 j4 j2 j3))
                (am-rs-eq? rv (am-6j-rs j4 j2 j6 j1 j5 j3))
                (let ((sq (am-rs-sum
                           (map (lambda (x)
                                  (if (= x j3) '()
                                      (let ((y (am-6j-rs j1 j2 x j4 j5 j6)))
                                        (am-rs-scale (* (+ (* 2 x) 1) (+ (* 2 j6) 1)) (am-rs-mul y y)))))
                                (am-js j1 j2)))))
                  (am-rs-eq? (am-rs-add sq (am-rs-scale (* (+ (* 2 j3) 1) (+ (* 2 j6) 1)) (am-rs-mul rv rv)))
                             (am-rs-rat 1))))))))

; ---------- 9j ----------

(define (am-9j-adm? a b c d e f g h i)
  (and (am-tri? a b c) (am-tri? d e f) (am-tri? g h i) (am-tri? a d g) (am-tri? b e h) (am-tri? c f i)))

(define (am-9j-rs a b c d e f g h i)
  (if (am-9j-adm? a b c d e f g h i)
      (let ((lo (am-max3 (am-abs (- a i)) (am-abs (- d h)) (am-abs (- b f))))
            (hi (am-min3 (+ a i) (+ d h) (+ b f))))
        (let loop ((x lo) (acc '()))
          (if (> x hi) (am-rs-sum acc)
              (loop (+ x 1)
                    (cons (am-rs-scale (* (am-ph (* 2 x)) (+ (* 2 x) 1))
                                       (am-rs-mul (am-rs-mul (am-6j-rs a d g h i x) (am-6j-rs b e h d x f))
                                                  (am-6j-rs c f i x a b)))
                          acc)))))
      '()))

; (wigner-9j a b c d e f g h i) — символ 9j (строки a b c / d e f / g h i): Σ_x (−1)^{2x}(2x+1){a d g; h i x}{b e h; d x f}{c f i; x a b}
(define (wigner-9j a b c d e f g h i)
  (for-each (lambda (j) (am-need-j! "wigner-9j" j)) (list a b c d e f g h i))
  (am-rs->expr (am-9j-rs a b c d e f g h i)))

; (wigner-9j-check a b c d e f g h i v) — #t, если v равно сумме и симметриям: транспонирование инвариантно;
; перестановка двух строк или двух столбцов даёт (−1)^{сумма всех девяти}; чётные (циклические) перестановки инвариантны.
(define (wigner-9j-check a b c d e f g h i v)
  (for-each (lambda (j) (am-need-j! "wigner-9j-check" j)) (list a b c d e f g h i))
  (let ((rv (am-try-rs v)))
    (cond ((not rv) #f)
          ((not (am-9j-adm? a b c d e f g h i)) (null? rv))
          (else
           (let ((sg (am-ph (+ a b c d e f g h i))))
             (and (am-rs-eq? rv (am-9j-rs a b c d e f g h i))
                  (am-rs-eq? rv (am-9j-rs a d g b e h c f i))
                  (am-rs-eq? rv (am-rs-scale sg (am-9j-rs d e f a b c g h i)))
                  (am-rs-eq? rv (am-rs-scale sg (am-9j-rs b a c e d f h g i)))
                  (am-rs-eq? rv (am-9j-rs d e f g h i a b c))
                  (am-rs-eq? rv (am-9j-rs b c a e f d h i g))))))))

; ---------- малые и полные D-функции ----------

; числитель формулы Вигнера: список (s коэффициент a b), член = коэффициент · cos^a(β/2) · sin^b(β/2); общий множитель √((j+m')!(j−m')!(j+m)!(j−m)!)
(define (am-d-terms j mp m)
  (let ((lo (am-max2 0 (- m mp))) (hi (am-min2 (+ j m) (- j mp))))
    (let loop ((s lo) (acc '()))
      (if (> s hi) (reverse acc)
          (loop (+ s 1)
                (cons (list (/ (am-ph (+ (- mp m) s))
                               (* (am-f (- (+ j m) s)) (am-f s) (am-f (+ (- mp m) s)) (am-f (- (- j mp) s))))
                            (- (+ (* 2 j) m) mp (* 2 s))
                            (+ (- mp m) (* 2 s)))
                      acc))))))

(define (am-d-pre j mp m)
  (am-sqrt-term (* (am-f (+ j mp)) (am-f (- j mp)) (am-f (+ j m)) (am-f (- j m)))))

(define (am-fpow x n) (let loop ((k 0) (r 1.0)) (if (= k n) r (loop (+ k 1) (* r x)))))

; число d^j_{m'm}(β), β вещественное с плавающей точкой
(define (am-d-num j mp m beta)
  (if (and (am-m? j mp) (am-m? j m))
      (let* ((c (cos (* 0.5 beta))) (s (sin (* 0.5 beta)))
             (pre (am-d-pre j mp m))
             (sum (foldl (lambda (acc t) (+ acc (* 1.0 (car t) (am-fpow c (cadr t)) (am-fpow s (caddr t))))) 0.0 (am-d-terms j mp m))))
        (* 1.0 (car pre) (sqrt (* 1.0 (cdr pre))) sum))
      0.0))

; (wigner-small-d j m' m beta) — d^j_{m'm}(β): выражение по cos(β/2), sin(β/2) (β символьное) либо число (β с плавающей точкой)
(define (wigner-small-d j mp m beta)
  (am-need-j! "wigner-small-d" j) (am-need-m! "wigner-small-d" mp) (am-need-m! "wigner-small-d" m)
  (cond ((not (and (am-m? j mp) (am-m? j m))) 0)
        ((am-float? beta) (am-d-num j mp m beta))
        (else
         (let* ((pre (am-d-pre j mp m))
                (hb (list '* 1/2 beta))
                (terms (map (lambda (t) (list '* (car t) (list '^ (list 'cos hb) (cadr t)) (list '^ (list 'sin hb) (caddr t))))
                            (am-d-terms j mp m))))
           (simplify (list '* (am-t->expr pre) (cons '+ terms)))))))

; матрица d^j(β): строки m' = j … −j, столбцы m = j … −j
(define (wigner-small-d-matrix j beta)
  (am-need-j! "wigner-small-d-matrix" j)
  (let ((ms (reverse (am-ms j))))
    (map (lambda (mp) (map (lambda (m) (wigner-small-d j mp m beta)) ms)) ms)))

; числовая матрица
(define (am-dm-num j beta)
  (let ((ms (reverse (am-ms j))))
    (map (lambda (mp) (map (lambda (m) (am-d-num j mp m beta)) ms)) ms)))

(define (am-near? a b) (< (am-abs (- a b)) 0.000000001))
(define (am-mat-ref M i k) (nth (nth M i) k))
(define (am-mat-mul A B)
  (let ((n (length A)))
    (map (lambda (i)
           (map (lambda (k) (foldl (lambda (acc l) (+ acc (* (am-mat-ref A i l) (am-mat-ref B l k)))) 0.0 (range n)))
                (range n)))
         (range n))))
(define (am-mat-near? A B)
  (let ((n (length A)))
    (every? (lambda (i) (every? (lambda (k) (am-near? (am-mat-ref A i k) (am-mat-ref B i k))) (range n))) (range n))))

; (wigner-small-d-matrix-check j beta M) — #t, если M (числа или выражения; β — число с плавающей точкой) равна d^j(β):
; квадрат нужного порядка; унитарность (ортогональность); симметрии d_{m'm} = (−1)^{m'−m} d_{m m'} = d_{−m,−m'};
; групповое свойство вдоль оси y: M·d(γ) = d(β+γ) (γ = 0.37); при целом j столбец m = 0 равен √((l−m')!/(l+m')!) P_l^{m'}(cos β) (legendre-p).
(define (wigner-small-d-matrix-check j beta M)
  (am-need-j! "wigner-small-d-matrix-check" j)
  (let ((n (+ (* 2 j) 1)))
    (and (pair? M) (= (length M) n) (every? (lambda (r) (and (pair? r) (= (length r) n))) M)
         (let ((N (map (lambda (r) (map (lambda (x) (try (eval-num x) (lambda (e) 1e30))) r)) M)))
           (and (every? (lambda (r) (every? number? r)) N)
                (am-mat-near? (am-mat-mul N (map (lambda (i) (map (lambda (k) (am-mat-ref N k i)) (range n))) (range n)))
                              (map (lambda (i) (map (lambda (k) (if (= i k) 1.0 0.0)) (range n))) (range n)))
                (every? (lambda (i)
                          (every? (lambda (k)
                                    (let ((mp (- j i)) (m (- j k)))
                                      (and (am-near? (am-mat-ref N i k) (* (am-ph (- mp m)) (am-mat-ref N k i)))
                                           (am-near? (am-mat-ref N i k) (am-mat-ref N (- n 1 k) (- n 1 i))))))
                                  (range n)))
                        (range n))
                (am-mat-near? (am-mat-mul N (am-dm-num j 0.37)) (am-dm-num j (+ beta 0.37)))
                (if (integer? j)
                    (every? (lambda (i)
                              (let ((mp (- j i)))
                                (am-near? (am-mat-ref N i j)
                                          (* (sqrt (/ (am-f (- j mp)) (* 1.0 (am-f (+ j mp)))))
                                             (legendre-p j mp (cos beta))))))
                            (range n))
                    #t))))))

; D^j_{m'm}(α,β,γ) = e^{−i m'α} d^j_{m'm}(β) e^{−i mγ}: выражение, при числах с плавающей точкой — комплексное число
(define (wigner-big-d j mp m alpha beta gamma)
  (am-need-j! "wigner-big-d" j) (am-need-m! "wigner-big-d" mp) (am-need-m! "wigner-big-d" m)
  (if (not (and (am-m? j mp) (am-m? j m)))
      0
      (let ((e (simplify (list '* (list 'exp (list '* -1 '%i mp alpha)) (wigner-small-d j mp m beta)
                               (list 'exp (list '* -1 '%i m gamma))))))
        (if (or (am-float? alpha) (am-float? beta) (am-float? gamma)) (eval-num e) e))))

(define (wigner-big-d-matrix j alpha beta gamma)
  (am-need-j! "wigner-big-d-matrix" j)
  (let ((ms (reverse (am-ms j))))
    (map (lambda (mp) (map (lambda (m) (wigner-big-d j mp m alpha beta gamma)) ms)) ms)))

; --- комплексные числа-пары (re . im) и SU(2) ---
(define (am-cx re im) (cons re im))
(define (am-cmul a b) (cons (- (* (car a) (car b)) (* (cdr a) (cdr b))) (+ (* (car a) (cdr b)) (* (cdr a) (car b)))))
(define (am-cadd a b) (cons (+ (car a) (car b)) (+ (cdr a) (cdr b))))
(define (am-cexp th) (cons (cos th) (sin th)))
(define (am-cabs a) (sqrt (+ (* (car a) (car a)) (* (cdr a) (cdr a)))))

; U(α,β,γ) = e^{−iασz/2} e^{−iβσy/2} e^{−iγσz/2}: (u++ u+- u-+ u--)
(define (am-su2 al be ga)
  (let ((c (cos (* 0.5 be))) (s (sin (* 0.5 be))))
    (list (am-cmul (am-cexp (* -0.5 (+ al ga))) (am-cx c 0.0))
          (am-cmul (am-cexp (* -0.5 (- al ga))) (am-cx (- 0.0 s) 0.0))
          (am-cmul (am-cexp (* 0.5 (- al ga))) (am-cx s 0.0))
          (am-cmul (am-cexp (* 0.5 (+ al ga))) (am-cx c 0.0)))))
(define (am-su2-mul A B)
  (list (am-cadd (am-cmul (nth A 0) (nth B 0)) (am-cmul (nth A 1) (nth B 2)))
        (am-cadd (am-cmul (nth A 0) (nth B 1)) (am-cmul (nth A 1) (nth B 3)))
        (am-cadd (am-cmul (nth A 2) (nth B 0)) (am-cmul (nth A 3) (nth B 2)))
        (am-cadd (am-cmul (nth A 2) (nth B 1)) (am-cmul (nth A 3) (nth B 3)))))
(define (am-arg z) (if (< (am-cabs z) 0.000000000001) 0.0 (atan2 (cdr z) (car z))))
; углы (α β γ) с U(α,β,γ) = U точно (а не с точностью до знака): α+γ = −2 arg u++, α−γ = 2 arg u-+
(define (am-su2-angles U)
  (let* ((p (* -2.0 (am-arg (nth U 0)))) (q (* 2.0 (am-arg (nth U 2))))
         (be (* 2.0 (atan2 (am-cabs (nth U 2)) (am-cabs (nth U 0))))))
    (list (* 0.5 (+ p q)) be (* 0.5 (- p q)))))

; (wigner-euler-compose (α1 β1 γ1) (α2 β2 γ2)) — углы произведения вращений R1·R2 (z–y–z, через SU(2); числа с плавающей точкой)
(define (wigner-euler-compose R1 R2)
  (am-su2-angles (am-su2-mul (am-su2 (* 1.0 (nth R1 0)) (* 1.0 (nth R1 1)) (* 1.0 (nth R1 2)))
                             (am-su2 (* 1.0 (nth R2 0)) (* 1.0 (nth R2 1)) (* 1.0 (nth R2 2))))))

; числовая D-матрица из пар (re . im)
(define (am-dbig-num j al be ga)
  (let ((ms (reverse (am-ms j))))
    (map (lambda (mp)
           (map (lambda (m)
                  (let ((d (am-d-num j mp m be)))
                    (am-cmul (am-cexp (* -1.0 mp al)) (am-cmul (am-cx d 0.0) (am-cexp (* -1.0 m ga))))))
                ms))
         ms)))
(define (am-cmat-mul A B)
  (let ((n (length A)))
    (map (lambda (i)
           (map (lambda (k) (foldl (lambda (acc l) (am-cadd acc (am-cmul (am-mat-ref A i l) (am-mat-ref B l k)))) (am-cx 0.0 0.0) (range n)))
                (range n)))
         (range n))))
(define (am-cmat-near? A B)
  (let ((n (length A)))
    (every? (lambda (i) (every? (lambda (k)
                                  (let ((x (am-mat-ref A i k)) (y (am-mat-ref B i k)))
                                    (and (am-near? (car x) (car y)) (am-near? (cdr x) (cdr y)))))
                                (range n)))
            (range n))))

; (wigner-big-d-group-check j R1 R2 [R3]) — #t, если D^j(R1)·D^j(R2) = D^j(R3); R3 по умолчанию — (wigner-euler-compose R1 R2);
; с чужим R3 (подделка) — #f. Углы — числа с плавающей точкой.
(define (wigner-big-d-group-check j R1 R2 &rest r)
  (am-need-j! "wigner-big-d-group-check" j)
  (let* ((R3 (if (null? r) (wigner-euler-compose R1 R2) (car r)))
         (D1 (am-dbig-num j (* 1.0 (nth R1 0)) (* 1.0 (nth R1 1)) (* 1.0 (nth R1 2))))
         (D2 (am-dbig-num j (* 1.0 (nth R2 0)) (* 1.0 (nth R2 1)) (* 1.0 (nth R2 2))))
         (D3 (am-dbig-num j (* 1.0 (nth R3 0)) (* 1.0 (nth R3 1)) (* 1.0 (nth R3 2)))))
    (am-cmat-near? (am-cmat-mul D1 D2) D3)))
