; Шаг DG.2.3: производная Ли, уравнения Киллинга, векторы Киллинга, алгебра Ли и первые интегралы геодезических.
; Соглашения — как в модуле curvature: координаты — список символов, метрика — матрица/тензор ранга 2,
; вариантность тензора — список up/down по индексам (вектор — (up), 1-форма — (down), g — (down down)).
;   (L_X T)^{a…}_{b…} = X^c ∂_c T − Σ_{верхние} T^{…c…} ∂_c X^a + Σ_{нижние} T_{…c…} ∂_b X^c;   L_X Y = [X, Y].
;   Уравнения Киллинга: L_ξ g_{ab} = ξ^c ∂_c g_{ab} + g_{cb} ∂_a ξ^c + g_{ac} ∂_b ξ^c = 0 (эквивалентно ∇_(a ξ_b) = 0).
; Решение (killing-summary): анзац — сепарабельные произведения функций от одной координаты с неизвестными
; коэффициентами; линейная система собирается в точках выборки (числа с плавающей точкой), нуль-пространство
; приводится к рациональным коэффициентам и КАЖДЫЙ вектор проверяется точно (L_ξ g = 0 после упрощения).
; Полнота — только через оценку сверху: вектор Киллинга определяется набором (ξ, ∇ξ) в точке и обязан
; удовлетворять L_ξ R = 0 и L_ξ dS = 0 для инвариантов S (Риччи, Кречмана); числовой ранг этих условий в двух
; точках даёт размерность ≤ N. «Полный базис» заявляется только при найденных k = N.
(module killing
  (export lie-derivative lie-bracket killing-residual killing-equations killing-check
          killing-vectors killing-bound killing-summary killing-algebra killing-algebra-check killing-jacobi?
          geodesic-integrals geodesic-integral-check))

; ---------- общее ----------

(define (kl-norm e) (curvature-normalize e))
(define (kl-list x) (if (tensor? x) (tensor->list x) x))
(define (kl-sum ts) (curvature::cv-sum ts))
(define (kl-mul a b) (curvature::cv-mul a b))
(define (kl-neg e) (curvature::cv-neg e))
(define (kl-replace l i v) (curvature::cv-replace l i v))
(define (kl-vabs x) (if (< x 0) (- x) x))

(define (kl-variance-ok? v) (every? (lambda (s) (or (equal? s 'up) (equal? s 'down))) v))

; ---------- производная Ли ----------

; (lie-derivative X T variance coords): X — список компонент поля, T — скаляр, список/тензор;
; variance — список up/down по индексам T ('() у скаляра). Результат — выражение (скаляр) или тензор той же формы.
(define (lie-derivative x tt variance xs)
  (let* ((xs (kl-list xs)) (x (kl-list x)) (n (length xs)) (variance (kl-list variance)) (k (length variance)))
    (cond ((not (and (list? xs) (not (null? xs)) (every? symbol? xs)))
           (error "lie-derivative: координаты — непустой список символов"))
          ((not (= (length x) n))
           (error "lie-derivative: у поля столько компонент, сколько координат"))
          ((not (kl-variance-ok? variance))
           (error "lie-derivative: вариантность — список up/down")))
    (if (= k 0)
        (kl-norm (kl-sum (map (lambda (c) (kl-mul (nth x c) (diff (nth xs c) tt))) (range n))))
        (let* ((tn (as-tensor tt)) (sh (tensor-shape-list tn)))
          (cond ((not (= (length sh) k))
                 (error "lie-derivative: длина списка вариантности не равна рангу тензора"))
                ((not (every? (lambda (d) (= d n)) sh))
                 (error "lie-derivative: размерности тензора не равны числу координат")))
          (make-tensor
           sh
           (lambda (idx)
             (let ((get (lambda (i) (apply tref (cons tn i)))))
               (kl-norm
                (kl-sum
                 (append
                  (map (lambda (c) (kl-mul (nth x c) (diff (nth xs c) (get idx)))) (range n))
                  (append-map
                   (lambda (p)
                     (let ((ip (nth idx p)))
                       (map (lambda (c)
                              (if (equal? (nth variance p) 'up)
                                  (kl-neg (kl-mul (get (kl-replace idx p c)) (diff (nth xs c) (nth x ip))))
                                  (kl-mul (get (kl-replace idx p c)) (diff (nth xs ip) (nth x c)))))
                            (range n))))
                   (range k))))))))))))

; (lie-bracket X Y coords) — коммутатор [X, Y]^a = X^c ∂_c Y^a − Y^c ∂_c X^a (= L_X Y), список компонент
(define (lie-bracket x y xs)
  (tensor->list (lie-derivative x y '(up) xs)))

; ---------- уравнения Киллинга ----------

; L_ξ g — тензор ранга 2
(define (killing-residual g xs xi)
  (let* ((gl (curvature::cv-metric g xs "killing-residual")) (xs (kl-list xs)))
    (lie-derivative xi gl '(down down) xs)))

; неизвестные функции ξ^c(x₁ … x_n) — (xi1 x y …)
(define (kl-unknown-xi xs)
  (map (lambda (c) (cons (string->symbol (string-append "xi" (number->string (+ c 1)))) xs))
       (range (length xs))))

; (killing-equations g coords [xi]) — список равенств (= (L_ξ g)_{ab} 0), a ≤ b, ненулевых;
; без xi — для неизвестных функций ξ^c = (xi1 x₁ … x_n)
(define (killing-equations g xs &rest opt)
  (let* ((xs (kl-list xs))
         (xi (if (null? opt) (kl-unknown-xi xs) (car opt)))
         (res (killing-residual g xs xi)) (n (length xs)))
    (filter (lambda (e) (not (equal? (cadr e) 0)))
            (append-map (lambda (a)
                          (append-map (lambda (b)
                                        (if (<= a b) (list (list '= (tref res a b) 0)) '()))
                                      (range n)))
                        (range n)))))

; подстановка Вейерштрасса: sin u, cos u, … для символа u → рациональные функции t_u (sin²+cos² = 1 выполнено тождественно)
(define (kl-weier e)
  (cond ((not (list? e)) e)
        ((null? e) e)
        ((and (member? (car e) '(sin cos tan cot sec csc)) (= (length e) 2) (symbol? (cadr e)))
         (let* ((t (string->symbol (string-append "kt-" (symbol->string (cadr e)))))
                (q (list '^ (list '+ 1 (list '^ t 2)) -1))
                (s (list '* 2 t q))
                (c (list '* (list '+ 1 (list '* -1 (list '^ t 2))) q)))
           (cond ((equal? (car e) 'sin) s)
                 ((equal? (car e) 'cos) c)
                 ((equal? (car e) 'tan) (list '* s (list '^ c -1)))
                 ((equal? (car e) 'cot) (list '* c (list '^ s -1)))
                 ((equal? (car e) 'sec) (list '^ c -1))
                 (else (list '^ s -1)))))
        (else (map kl-weier e))))

; точная проверка нуля: нормализация кривизны, затем рациональная функция от t_u
(define (kl-zero? e)
  (or (curvature::cv-zero? e)
      (equal? (try (simplify (together (kl-weier e))) (lambda (er) 'unknown)) 0)))

; #t, только если L_ξ g тождественно равна нулю (точно)
(define (killing-check g xs xi)
  (let* ((xs (kl-list xs)) (xi (kl-list xi)) (n (length xs)) (res (killing-residual g xs xi)))
    (every? (lambda (a) (every? (lambda (b) (kl-zero? (tref res a b))) (range n))) (range n))))

; ---------- числовой слой: выборка точек и линейная алгебра с плавающей точкой ----------

(define (kl-fl x) (* 1.0 x))

; значение выражения в точке (rules — список (символ число)); не число — ошибка
(define (kl-ev e rules)
  (if (number? e)
      (kl-fl e)
      (let ((v (eval-num (subst rules e))))
        (if (number? v) (kl-fl v) (error "killing: выражение не вычисляется в точке выборки" e)))))

(define (kl-alpha i)
  (nth '(0.6180339887 0.7548776662 0.5698402910 0.8191725134 0.6710436067 0.5497004779 0.7071067812 0.4142135624)
       (modulo i 8)))

; k-я точка выборки: n координат в (0.7, 2.3), детерминированная последовательность
(define (kl-point k n)
  (map (lambda (i)
         (let ((v (+ (* (kl-alpha i) (+ k 1)) (* 0.17 i))))
           (+ 0.7 (* 1.6 (- v (floor v))))))
       (range n)))

(define (kl-param-rules params)
  (let loop ((l params) (i 0) (acc '()))
    (if (null? l) acc
        (loop (cdr l) (+ i 1) (cons (list (car l) (+ 0.15 (* 0.07 i))) acc)))))

(define (kl-point-rules xs params k)
  (append (map2 (lambda (x v) (list x v)) xs (kl-point k (length xs))) (kl-param-rules params)))

; строки — векторы векторов; приведение к ступенчатому виду Гаусса — Жордана, возвращает опорные столбцы
(define (kl-swap-rows! a i j)
  (unless (= i j)
    (let ((t (vref a i))) (vset! a i (vref a j)) (vset! a j t))))

(define (kl-rref! a nr nc tol)
  (let loop ((col 0) (rank 0) (pivs '()))
    (if (or (= col nc) (= rank nr))
        (reverse pivs)
        (let ((best (let find ((i rank) (bi -1) (bv 0.0))
                      (if (= i nr) bi
                          (let ((v (kl-vabs (vref (vref a i) col))))
                            (if (> v bv) (find (+ i 1) i v) (find (+ i 1) bi bv)))))))
          (if (or (< best 0) (< (kl-vabs (vref (vref a best) col)) tol))
              (loop (+ col 1) rank pivs)
              (begin
                (kl-swap-rows! a rank best)
                (let* ((pr (vref a rank)) (pv (vref pr col)))
                  (let nrm ((j col))
                    (when (< j nc) (vset! pr j (/ (vref pr j) pv)) (nrm (+ j 1))))
                  (let elim ((i 0))
                    (when (< i nr)
                      (unless (= i rank)
                        (let* ((ri (vref a i)) (f (vref ri col)))
                          (unless (< (kl-vabs f) 1e-15)
                            (let sub ((j col))
                              (when (< j nc)
                                (vset! ri j (- (vref ri j) (* f (vref pr j))))
                                (sub (+ j 1)))))))
                      (elim (+ i 1)))))
                (loop (+ col 1) (+ rank 1) (cons col pivs))))))))

; строки (списки чисел) → нормированная матрица (строки со шкалой < eps отбрасываются); тип — вектор векторов
(define (kl-matrix rows nc eps)
  (let* ((rs (filter (lambda (r) (> (kl-row-max r) eps)) rows)))
    (list->vector (map (lambda (r)
                         (let ((m (kl-row-max r)))
                           (list->vector (map (lambda (x) (/ x m)) (vector->list r)))))
                       rs))))
(define (kl-row-max r)
  (let loop ((i 0) (m 0.0))
    (if (= i (vlength r)) m
        (loop (+ i 1) (let ((v (kl-vabs (vref r i)))) (if (> v m) v m))))))

; нуль-пространство по приведённой матрице: список векторов
(define (kl-nullspace a nc pivs)
  (let ((free (filter (lambda (j) (not (member? j pivs))) (range nc))))
    (map (lambda (f)
           (let ((v (make-vector nc 0.0)))
             (vset! v f 1.0)
             (let loop ((ps pivs) (r 0))
               (unless (null? ps)
                 (vset! v (car ps) (- 0.0 (vref (vref a r) f)))
                 (loop (cdr ps) (+ r 1))))
             v))
         free)))

; число с плавающей точкой → простая дробь (цепная дробь), либо #f
(define (kl-rat x)
  (if (< (kl-vabs x) 1e-9) 0
      (let loop ((y x) (h1 1) (h0 0) (k1 0) (k0 1) (it 0))
        (let* ((a (floor y)) (h (+ (* a h1) h0)) (k (+ (* a k1) k0)))
          (cond ((and (> k 0) (< k 100000) (< (kl-vabs (- x (kl-fl (/ h k)))) 1e-7)) (/ h k))
                ((or (> it 25) (>= k 100000)) #f)
                (else
                 (let ((fr (- y a)))
                   (if (< fr 1e-12) #f
                       (loop (/ 1.0 fr) h h1 k k1 (+ it 1))))))))))

; ---------- анзац: сепарабельные произведения функций от одной координаты ----------

(define (kl-occurs? e x)
  (cond ((equal? e x) #t)
        ((list? e) (any? (lambda (s) (kl-occurs? s x)) e))
        (else #f)))

(define (kl-has-trig? e x)
  (cond ((not (list? e)) #f)
        ((null? e) #f)
        ((and (member? (car e) '(sin cos tan cot sec csc)) (kl-occurs? (cdr e) x)) #t)
        (else (any? (lambda (s) (kl-has-trig? s x)) e))))

; словарь функций координаты x (первая — константа 1); lin — добавить x для «игнорируемой» координаты
(define (kl-dict-rich gl x lin)
  (cond ((kl-has-trig? gl x)
         (list 1 (list 'sin x) (list 'cos x) (list 'cot x) (list '^ (list 'sin x) -1)))
        ((kl-occurs? gl x) (list 1 x (list '^ x -1)))
        (lin (list 1 x (list 'sin x) (list 'cos x)))
        (else (list 1 (list 'sin x) (list 'cos x)))))

; индекс-списки j₀…j_{n−1} с не более deg ненулевых (0 — константа), по возрастанию числа множителей
(define (kl-monos sizes deg)
  (let ((all (let gen ((ss sizes) (budget deg))
               (if (null? ss) (list '())
                   (append-map
                    (lambda (j)
                      (if (and (> j 0) (= budget 0)) '()
                          (map (lambda (rest) (cons j rest))
                               (gen (cdr ss) (if (> j 0) (- budget 1) budget)))))
                    (range (car ss)))))))
    (sort all (lambda (a b) (< (kl-nonconst a) (kl-nonconst b))))))
(define (kl-nonconst m) (length (filter (lambda (j) (> j 0)) m)))

(define (kl-mono-expr dicts m)
  (let ((fs (filter (lambda (f) (not (equal? f 1)))
                    (map2 (lambda (d j) (nth d j)) dicts m))))
    (cond ((null? fs) 1) ((null? (cdr fs)) (car fs)) (else (cons '* fs)))))

; метрика с пробными функциями вместо неизвестных f(u) (для выборки; точная проверка идёт по исходной метрике)
(define (kl-test-metric gl)
  (let* ((wrapped (cons 'list (map (lambda (r) (cons 'list r)) gl)))
         (heads (curvature::cv-heads wrapped '())))
    (if (null? heads) gl
        (let loop ((hs heads) (i 1) (acc gl))
          (if (null? hs) acc
              (loop (cdr hs) (+ i 1) (curvature::replace-fun acc (car hs) i)))))))

(define (kl-params gl xs)
  (filter (lambda (s) (not (member? s xs)))
          (const-free-syms (cons '+ (append-map (lambda (r) r) gl)))))

(define (kl-vec3 n f)
  (list->vector (map (lambda (a) (list->vector (map (lambda (b) (f a b)) (range n)))) (range n))))

; Один уровень анзаца: dicts — словари по координатам, deg — число нетривиальных множителей.
; Возвращает список проверенных точно векторов Киллинга (списки компонент).
(define (kl-solve-level g gl glt xs params dicts deg)
  (let* ((n (length xs))
         (monos (kl-monos (map length dicts) deg))
         (nm (length monos))
         (unk (append-map (lambda (mi) (map (lambda (c) (cons c mi)) (range n))) (range nm)))
         (nu (length unk))
         (uc (list->vector (map car unk)))
         (um (list->vector (map cdr unk)))
         (dds (map2 (lambda (x d) (map (lambda (e) (diff x e)) d)) xs dicts))
         (dgs (map (lambda (c) (map (lambda (r) (map (lambda (e) (diff (nth xs c) e)) r)) glt)) (range n)))
         (per (/ (* n (+ n 1)) 2))
         (npts (+ 6 (floor (/ (* 14 nu) (* 10 per)))))
         (rows
          (append-map
           (lambda (k)
             (let* ((pt (kl-point k n))
                    (rules (kl-point-rules xs params k))
                    (gv (kl-vec3 n (lambda (a b) (kl-ev (nth (nth glt a) b) rules))))
                    (dgv (list->vector
                          (map (lambda (c)
                                 (kl-vec3 n (lambda (a b) (if (<= a b) (kl-ev (nth (nth (nth dgs c) a) b) rules) 0.0))))
                               (range n))))
                    (dv (kl-dict-values xs dicts pt))
                    (ddv (kl-dict-values xs dds pt))
                    (mv (list->vector (map (lambda (m) (kl-mono-val dv m)) monos)))
                    (dmv (list->vector (map (lambda (m) (kl-mono-grad dv ddv m n)) monos))))
               (append-map
                (lambda (a)
                  (map (lambda (b)
                         (let ((row (make-vector nu 0.0)))
                           (let fill ((u 0))
                             (when (< u nu)
                               (let* ((c (vref uc u)) (mi (vref um u))
                                      (m (vref mv mi)) (dm (vref dmv mi)))
                                 (vset! row u
                                        (+ (* m (vref (vref (vref dgv c) a) b))
                                           (* (vref (vref gv c) b) (vref dm a))
                                           (* (vref (vref gv a) c) (vref dm b)))))
                               (fill (+ u 1))))
                           row))
                       (filter (lambda (b) (<= a b)) (range n))))
                (range n))))
           (range npts)))
         (a (kl-matrix rows nu 1e-10))
         (pivs (kl-rref! a (vlength a) nu 1e-8))
         (ns (kl-nullspace a nu pivs)))
    (let ((cands (map (lambda (v) (kl-vector-from-null v unk monos dicts n)) ns)))
      (filter (lambda (xi) (and xi (killing-check g xs xi))) cands))))

; значения функций словарей в точке: список векторов (по координатам)
(define (kl-dict-values xs dicts pt)
  (map3 (lambda (x d p) (list->vector (map (lambda (e) (kl-ev e (list (list x p)))) d))) xs dicts pt))
(define (map3 f a b c)
  (if (null? a) '() (cons (f (car a) (car b) (car c)) (map3 f (cdr a) (cdr b) (cdr c)))))

(define (kl-mono-val dv m)
  (let loop ((d dv) (m m) (p 1.0))
    (if (null? d) p (loop (cdr d) (cdr m) (* p (vref (car d) (car m)))))))

; ∂_a моном: вектор по a
(define (kl-mono-grad dv ddv m n)
  (list->vector
   (map (lambda (a)
          (let loop ((d dv) (dd ddv) (m m) (i 0) (p 1.0))
            (if (null? d) p
                (loop (cdr d) (cdr dd) (cdr m) (+ i 1)
                      (* p (vref (if (= i a) (car dd) (car d)) (car m)))))))
        (range n))))

; нулевой вектор коэффициентов → компоненты ξ (рациональные целые коэффициенты) либо #f
(define (kl-vector-from-null v unk monos dicts n)
  (let* ((nu (vlength v))
         (rats (map (lambda (u) (kl-rat (vref v u))) (range nu))))
    (if (member? #f rats) #f
        (let* ((den (foldl (lambda (acc r) (lcm acc (denom r))) 1 rats))
               (cs (map (lambda (r) (* r den)) rats))
               (gc (foldl (lambda (acc r) (gcd acc (numer r))) 0 cs))
               (cs (if (= gc 0) cs (map (lambda (r) (/ r gc)) cs))))
          (if (every? (lambda (r) (= r 0)) cs) #f
              (map (lambda (c)
                     (let ((terms
                            (filter (lambda (t) (not (equal? t 0)))
                                    (map (lambda (u)
                                           (let ((cf (nth cs u)) (pr (nth unk u)))
                                             (if (or (= cf 0) (not (= (car pr) c))) 0
                                                 (let ((me (kl-mono-expr dicts (nth monos (cdr pr)))))
                                                   (if (equal? me 1) cf (list '* cf me))))))
                                         (range nu)))))
                       (if (null? terms) 0 (kl-norm (cons '+ terms)))))
                   (range n)))))))

; ---------- оценка размерности сверху ----------
; Вектор Киллинга определён (ξ^d, K_{ab} = ∇_b ξ_a) в одной точке и обязан удовлетворять
;   L_ξ R^a_{bce} = ξ^d ∇_d R^a_{bce} − R^d_{bce} K^a_d + R^a_{dce} K^d_b + R^a_{bde} K^d_c + R^a_{bcd} K^d_e = 0,
;   ξ^d ∂_d S = 0 и ξ^d ∇_d ∇_a S + K^d_a ∂_d S = 0  (S — инварианты: скаляр Риччи, Кречман).
; Число свободных параметров (ξ, K) в точке — оценка сверху; берётся минимум по двум точкам (числовой ранг).

(define (kl-diff-deep x e depth)
  (if (= depth 0) (diff x e) (map (lambda (s) (kl-diff-deep x s (- depth 1))) e)))
(define (kl-ev-deep e depth rules)
  (if (= depth 0) (kl-ev e rules) (map (lambda (s) (kl-ev-deep s (- depth 1) rules)) e)))

(define (kl-bound-data glt xs)
  (let* ((p (curvature::cv-prep glt xs "killing-bound"))
         (gi (nth p 1)) (gm (nth p 3)) (rup (nth p 4)) (n (length xs))
         (ric (curvature::cv-ricci rup xs))
         (rs (curvature::cv-scalar gi ric xs))
         (kk (curvature::cv-square-up gi rup xs))
         (scal (filter (lambda (s) (not (equal? s 0))) (list rs kk))))
    (list gi gm rup
          (map (lambda (e) (kl-diff-deep (nth xs e) rup 4)) (range n))
          (map (lambda (s) (map (lambda (d) (diff (nth xs d) s)) (range n))) scal)
          (map (lambda (s) (map (lambda (d) (map (lambda (a) (diff (nth xs d) (diff (nth xs a) s))) (range n))) (range n))) scal))))

(define (kl-g4 r a b c d) (nth (nth (nth (nth r a) b) c) d))
(define (kl-g3 r a b c) (nth (nth (nth r a) b) c))
(define (kl-g2 r a b) (nth (nth r a) b))

(define (kl-sum-range n f)
  (let loop ((i 0) (s 0.0)) (if (= i n) s (loop (+ i 1) (+ s (f i))))))

(define (kl-rows-clean rows rel)
  (if (null? rows) '()
      (let* ((mx (foldl (lambda (m r) (let ((v (kl-row-max r))) (if (> v m) v m))) 0.0 rows)))
        (filter (lambda (r) (> (kl-row-max r) (max 1e-10 (* rel mx)))) rows))))

; число свободных параметров (ξ, K) в точке выборки k
(define (kl-bound-at data xs params k)
  (let* ((n (length xs)) (rules (kl-point-rules xs params k))
         (gi (kl-ev-deep (nth data 0) 2 rules))
         (gm (kl-ev-deep (nth data 1) 3 rules))
         (r (kl-ev-deep (nth data 2) 4 rules))
         (dr (map (lambda (d) (kl-ev-deep d 4 rules)) (nth data 3)))
         (dscal (map (lambda (g) (map (lambda (e) (kl-ev e rules)) g)) (nth data 4)))
         (hscal (map (lambda (h) (kl-ev-deep h 2 rules)) (nth data 5)))
         (pairs (append-map (lambda (p) (map (lambda (q) (cons p q)) (filter (lambda (q) (< p q)) (range n)))) (range n)))
         (nu (+ n (length pairs)))
         (kms (map (lambda (pq)
                     (map (lambda (a)
                            (map (lambda (d)
                                   (- (if (= d (cdr pq)) (kl-g2 gi a (car pq)) 0.0)
                                      (if (= d (car pq)) (kl-g2 gi a (cdr pq)) 0.0)))
                                 (range n)))
                          (range n)))
                   pairs))
         (cd (lambda (e a b c d)
               (+ (kl-g4 (nth dr e) a b c d)
                  (kl-sum-range n (lambda (f) (* (kl-g3 gm a e f) (kl-g4 r f b c d))))
                  (- (kl-sum-range n (lambda (f) (* (kl-g3 gm f e b) (kl-g4 r a f c d)))))
                  (- (kl-sum-range n (lambda (f) (* (kl-g3 gm f e c) (kl-g4 r a b f d)))))
                  (- (kl-sum-range n (lambda (f) (* (kl-g3 gm f e d) (kl-g4 r a b c f))))))))
         (rrows
          (append-map
           (lambda (a)
             (append-map
              (lambda (b)
                (append-map
                 (lambda (c)
                   (map (lambda (e)
                          (let ((row (make-vector nu 0.0)))
                            (for-each (lambda (d) (vset! row d (cd d a b c e))) (range n))
                            (let fill ((j 0) (ms kms))
                              (unless (null? ms)
                                (let ((km (car ms)))
                                  (vset! row (+ n j)
                                         (+ (- (kl-sum-range n (lambda (f) (* (kl-g4 r f b c e) (kl-g2 km a f)))))
                                            (kl-sum-range n (lambda (f) (* (kl-g4 r a f c e) (kl-g2 km f b))))
                                            (kl-sum-range n (lambda (f) (* (kl-g4 r a b f e) (kl-g2 km f c))))
                                            (kl-sum-range n (lambda (f) (* (kl-g4 r a b c f) (kl-g2 km f e)))))))
                                (fill (+ j 1) (cdr ms))))
                            row))
                        (filter (lambda (e) (< c e)) (range n))))
                 (range n)))
              (range n)))
           (range n)))
         (srows
          (append-map
           (lambda (dh)
             (define ds (car dh))
             (define hs (cdr dh))
             (cons (let ((row (make-vector nu 0.0)))
                     (for-each (lambda (d) (vset! row d (nth ds d))) (range n))
                     row)
                   (map (lambda (a)
                          (let ((row (make-vector nu 0.0)))
                            (for-each (lambda (d)
                                        (vset! row d (- (kl-g2 hs d a)
                                                        (kl-sum-range n (lambda (f) (* (kl-g3 gm f d a) (nth ds f)))))))
                                      (range n))
                            (let fill ((j 0) (ms kms))
                              (unless (null? ms)
                                (vset! row (+ n j) (kl-sum-range n (lambda (f) (* (kl-g2 (car ms) f a) (nth ds f)))))
                                (fill (+ j 1) (cdr ms))))
                            row))
                        (range n))))
           (map2 cons dscal hscal)))
         (rows (append (kl-rows-clean rrows 1e-9) (kl-rows-clean srows 1e-9)))
         (a (kl-matrix rows nu 0.0))
         (pivs (kl-rref! a (vlength a) nu 1e-7)))
    (- nu (length pivs))))

(define (kl-bound-of gl xs)
  (let* ((glt (kl-test-metric gl)) (params (kl-params gl xs))
         (data (kl-bound-data glt xs)))
    (min (kl-bound-at data xs params 1) (kl-bound-at data xs params 4))))

; (killing-bound g coords) — верхняя оценка размерности алгебры Киллинга (числовой ранг условий в двух точках)
(define (killing-bound g xs)
  (let ((xs (kl-list xs)))
    (kl-bound-of (curvature::cv-metric g xs "killing-bound") xs)))

; ---------- решение ----------

; уровни анзаца: список (словари . степень)
(define (kl-levels gl xs opt)
  (let ((n (length xs)))
    (if (not (null? opt))
        (list (cons (car opt) (if (null? (cdr opt)) n (cadr opt))))
        (list (cons (map (lambda (x) (list 1 x)) xs) 1)
              (cons (map (lambda (x) (kl-dict-rich gl x #f)) xs) 2)
              (cons (map (lambda (x) (kl-dict-rich gl x #f)) xs) 3)
              (cons (map (lambda (x) (kl-dict-rich gl x #t)) xs) 2)))))

(define (kl-level-size dicts deg) (length (kl-monos (map length dicts) deg)))

; (killing-summary g coords [atoms [deg]]) — ((vectors v …) (found . k) (bound . N) (complete . #t/#f)).
; atoms — список функций по каждой координате (первая — 1); без них — уровни: линейные, тригонометрические/степенные.
(define (killing-summary g xs &rest opt)
  (let* ((xs (kl-list xs)) (n (length xs))
         (gl (curvature::cv-metric g xs "killing-summary"))
         (glt (kl-test-metric gl)) (params (kl-params gl xs))
         (bound (kl-bound-of gl xs)))
    (let loop ((ls (kl-levels gl xs opt)) (best '()))
      (if (or (null? ls) (= (length best) bound))
          (begin
            (when (> (length best) bound)
              (error "killing-summary: найдено больше векторов, чем допускает оценка сверху"))
            (list (cons 'vectors best) (cons 'found (length best)) (cons 'bound bound)
                  (cons 'complete (= (length best) bound))))
          (let ((dicts (car (car ls))) (deg (cdr (car ls))))
            (if (and (null? opt) (> (* n (kl-level-size dicts deg)) 330))
                (loop (cdr ls) best)
                (let ((vs (kl-solve-level g gl glt xs params dicts deg)))
                  (loop (cdr ls) (if (> (length vs) (length best)) vs best)))))))))

; базис векторов Киллинга (список полей) — найденные и проверенные точно
(define (killing-vectors g xs &rest opt)
  (cdr (assoc 'vectors (apply killing-summary (cons g (cons xs opt))))))

; ---------- алгебра Ли ----------

(define (kl-all-killing? g xs vecs)
  (every? (lambda (v) (killing-check g xs v)) vecs))

; разложение поля br по базису vecs: список рациональных коэффициентов либо #f (не раскладывается)
(define (kl-express br vecs xs)
  (let* ((m (length vecs)) (n (length xs)))
    (if (= m 0)
        (if (every? (lambda (e) (kl-zero? e)) br) '() #f)
        (let* ((params (kl-params (list (append br (append-map (lambda (v) v) vecs))) xs))
               (npts (+ m 3))
               (rows
                (append-map
                 (lambda (k)
                   (let ((rules (kl-point-rules xs params k)))
                     (map (lambda (a)
                            (list->vector
                             (append (map (lambda (v) (kl-ev (nth v a) rules)) vecs)
                                     (list (kl-ev (nth br a) rules)))))
                          (range n))))
                 (range npts)))
               (a (kl-matrix rows (+ m 1) 1e-12))
               (pivs (kl-rref! a (vlength a) (+ m 1) 1e-8)))
          (if (not (equal? pivs (range m)))
              #f
              (let ((cs (map (lambda (k) (kl-rat (vref (vref a k) m))) (range m))))
                (if (member? #f cs) #f
                    (let ((res (map (lambda (c)
                                      (kl-norm
                                       (cons '+ (cons (nth br c)
                                                      (map2 (lambda (cf v) (kl-mul (kl-neg cf) (nth v c))) cs vecs)))))
                                    (range n))))
                      (if (every? kl-zero? res) cs #f)))))))))

(define (kl-combo cs)
  (let loop ((l cs) (k 0) (acc '()))
    (cond ((null? l) (reverse acc))
          ((equal? (car l) 0) (loop (cdr l) (+ k 1) acc))
          (else (loop (cdr l) (+ k 1) (cons (cons k (car l)) acc))))))

; (killing-algebra g coords vectors) — структурные константы: список ((i j) ((k . c) …)) для i < j с ненулевым
; [ξ_i, ξ_j] = Σ c ξ_k (индексы с 0); #f, если поля не киллинговы или алгебра не замкнута
(define (killing-algebra g xs vecs)
  (let* ((xs (kl-list xs)) (m (length vecs)))
    (if (not (kl-all-killing? g xs vecs)) #f
        (let loop ((pairs (append-map (lambda (i) (map (lambda (j) (list i j)) (filter (lambda (j) (< i j)) (range m)))) (range m)))
                   (acc '()))
          (if (null? pairs) (reverse acc)
              (let* ((p (car pairs))
                     (br (lie-bracket (nth vecs (car p)) (nth vecs (cadr p)) xs))
                     (cs (kl-express br vecs xs)))
                (cond ((not cs) #f)
                      ((null? (kl-combo cs)) (loop (cdr pairs) acc))
                      (else (loop (cdr pairs) (cons (list p (kl-combo cs)) acc))))))))))

; (killing-algebra-check g coords vectors consts) → #t, только если все поля киллинговы и для каждой пары i < j
; [ξ_i, ξ_j] = Σ c ξ_k ровно по таблице consts (отсутствующая пара — коммутируют), точно
(define (killing-algebra-check g xs vecs consts)
  (let* ((xs (kl-list xs)) (m (length vecs)) (n (length xs)))
    (and (kl-all-killing? g xs vecs)
         (every? (lambda (e)
                   (and (list? e) (= (length e) 2) (list? (car e)) (= (length (car e)) 2)
                        (< (car (car e)) (cadr (car e))) (< (cadr (car e)) m) (>= (car (car e)) 0)))
                 consts)
         (every? (lambda (p)
                   (let* ((e (assoc p consts)) (combo (if e (cadr e) '()))
                          (br (lie-bracket (nth vecs (car p)) (nth vecs (cadr p)) xs)))
                     (and (every? (lambda (c) (and (pair? c) (< (car c) m) (>= (car c) 0))) combo)
                          (every? (lambda (a)
                                    (kl-zero?
                                     (cons '+ (cons (nth br a)
                                                    (map (lambda (c) (kl-mul (kl-neg (cdr c)) (nth (nth vecs (car c)) a)))
                                                         combo)))))
                                  (range n)))))
                 (append-map (lambda (i) (map (lambda (j) (list i j)) (filter (lambda (j) (< i j)) (range m)))) (range m))))))

; [e_i, e_j] по таблице: список (k . c)
(define (kl-struct consts i j)
  (cond ((= i j) '())
        ((< i j) (let ((e (assoc (list i j) consts))) (if e (cadr e) '())))
        (else (map (lambda (p) (cons (car p) (- (cdr p)))) (kl-struct consts j i)))))

(define (kl-al-add al k c)
  (let ((e (assoc k al)))
    (if e
        (map (lambda (p) (if (equal? (car p) k) (cons k (+ (cdr p) c)) p)) al)
        (cons (cons k c) al))))

; [Σ c_m e_m, e_k]
(define (kl-br-al consts al k)
  (foldl (lambda (acc p)
           (foldl (lambda (acc2 q) (kl-al-add acc2 (car q) (* (cdr p) (cdr q))))
                  acc (kl-struct consts (car p) k)))
         '() al))

; тождество Якоби для таблицы структурных констант на m образующих
(define (killing-jacobi? consts m)
  (every?
   (lambda (t)
     (let* ((i (car t)) (j (cadr t)) (k (caddr t))
            (a (kl-br-al consts (kl-struct consts i j) k))
            (b (kl-br-al consts (kl-struct consts j k) i))
            (c (kl-br-al consts (kl-struct consts k i) j))
            (all (append a (append b c)))
            (keys (foldl (lambda (acc p) (if (member? (car p) acc) acc (cons (car p) acc))) '() all)))
       (every? (lambda (key)
                 (= 0 (foldl (lambda (s p) (if (equal? (car p) key) (+ s (cdr p)) s)) 0 all)))
               keys)))
   (append-map (lambda (i)
                 (append-map (lambda (j)
                               (map (lambda (k) (list i j k)) (filter (lambda (k) (< j k)) (range m))))
                             (filter (lambda (j) (< i j)) (range m))))
               (range m))))

; ---------- первые интегралы геодезических ----------

(define (kl-vel x tau) (list 'diff (list x tau) tau))
(define (kl-vsym x) (string->symbol (string-append (symbol->string x) "-dot")))

; (geodesic-integrals g coords vectors tau) — для каждого ξ: I = g_{ab} ξ^a (dx^b/dτ), x^a — функции (x tau)
(define (geodesic-integrals g xs vecs tau)
  (let* ((xs (kl-list xs)) (n (length xs))
         (gl (curvature::cv-metric g xs "geodesic-integrals"))
         (rules (map (lambda (x) (list x (list x tau))) xs)))
    (map (lambda (xi)
           (simplify
            (kl-sum
             (map (lambda (b)
                    (let ((low (kl-norm (kl-sum (map (lambda (a) (kl-mul (nth (nth gl a) b) (nth xi a))) (range n))))))
                      (kl-mul (subst rules low) (kl-vel (nth xs b) tau))))
                  (range n)))))
         vecs)))

; (geodesic-integral-check g coords tau expr) → #t, только если dI/dτ = 0 вдоль уравнений геодезических
; (I записан через (x tau) и (diff (x tau) tau)); #f иначе или если нуль не доказан
(define (geodesic-integral-check g xs tau expr)
  (let* ((xs (kl-list xs)) (n (length xs))
         (gl (curvature::cv-metric g xs "geodesic-integral-check"))
         (gi (curvature::cv-inverse gl))
         (gm (curvature::cv-gamma gl gi xs))
         (vs (map kl-vsym xs))
         (e1 (foldl (lambda (e x) (replace-expr e (kl-vel x tau) (kl-vsym x))) expr xs))
         (e2 (foldl (lambda (e x) (replace-expr e (list x tau) x)) e1 xs))
         (dI (kl-sum
              (append
               (map (lambda (c) (kl-mul (diff (nth xs c) e2) (nth vs c))) (range n))
               (map (lambda (a)
                      (kl-mul (diff (nth vs a) e2)
                              (kl-neg (kl-sum (append-map
                                               (lambda (b)
                                                 (map (lambda (c) (kl-mul (curvature::cv-g3 gm a b c) (list '* (nth vs b) (nth vs c))))
                                                      (range n)))
                                               (range n))))))
                    (range n))))))
    (kl-zero? dI)))
