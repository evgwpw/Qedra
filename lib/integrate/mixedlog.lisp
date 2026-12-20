; mixedlog.lisp — RISCH.MIXED M1: поле K(t), K = Q(x)[y]/(y^n − P), t — логарифмический моном
; (t′ = u′/u ∈ K). Элементы K — выражения от x, y, нормализованные alg-normalize; элементы K(t) —
; рациональные функции (числитель . знаменатель), многочлены по t — списки коэффициентов K.
; Эрмит по t: N/D = G′ + H, G, H ∈ K(t), знаменатель H бесквадратен по t (полюса простые).
(module integrate)

; ---------- параметры текущего поля K(t) ----------

(define mxl-P #f)          ; многочлен P(x) кривой y^n = P
(define mxl-n 2)           ; степень радикала n
(define mxl-x 'x)          ; переменная поля K
(define mxl-y 'y)          ; символ радикала
(define mxl-t '%mlt)       ; переменная t
(define mxl-tp 1)          ; производная t′ ∈ K (выражение от x, y)

; (mxl-init P n x tp) — задать поле K и производную t
(define (mxl-init P n x tp)
  (set! mxl-P P) (set! mxl-n n) (set! mxl-x x) (set! mxl-tp tp)
  #t)

; ---------- арифметика поля K = Q(x, y), y^n = P ----------

; нормальная форма элемента K (вектор по y^i с общим знаменателем, alg-normalize)
(define (mxl-knorm e)
  (try (alg-normalize e mxl-P mxl-n mxl-x) (lambda (err) (simplify e))))

; нулевой ли элемент K
(define (mxl-kzero? a) (equal? (mxl-knorm a) 0))

; равенство элементов K
(define (mxl-keq? a b) (mxl-kzero? (mxl-knorm (list '- a b))))

; минус элемента K
(define (mxl-kneg a) (mxl-knorm (list '- a)))

; сумма элементов K
(define (mxl-kadd a b)
  (cond ((mxl-kzero? a) (mxl-knorm b))
        ((mxl-kzero? b) (mxl-knorm a))
        (else (mxl-knorm (list '+ a b)))))

; разность элементов K
(define (mxl-ksub a b) (mxl-knorm (list '- a b)))

; произведение элементов K
(define (mxl-kmul a b)
  (cond ((or (mxl-kzero? a) (mxl-kzero? b)) 0)
        ((mxl-keq? a 1) (mxl-knorm b))
        ((mxl-keq? b 1) (mxl-knorm a))
        (else (mxl-knorm (list '* a b)))))

; вектор коэффициентов по y^i → выражение от x, y
(define (mxl-vexpr vec)
  (simplify (cons '+ (map2 (lambda (a i) (list '* a (list '^ mxl-y i))) vec (range (length vec))))))

; обратный элемент K: a·b ≡ 1 (mod y^n − P); #f — вырождение/не поле
(define (mxl-kinv a)
  (if (not (contains-sym? a mxl-y))
      (mxl-knorm (list '/ 1 a))
      (let* ((F (list '- (list '^ mxl-y mxl-n) mxl-P))
             (vec (try (alg-g-inv-mod a F mxl-n mxl-x mxl-y) (lambda (err) #f))))
        (and vec (mxl-knorm (mxl-vexpr vec))))))

; частное элементов K
(define (mxl-kdiv a b)
  (let ((ib (mxl-kinv b))) (and ib (mxl-kmul a ib))))

; производная элемента K по x (y′ = P′y/(nP))
(define (mxl-kder a)
  (try (alg-der-e a mxl-P mxl-n mxl-x) (lambda (err) #f)))

; ---------- многочлены по t с коэффициентами K (списки low→high, нулевой = ()) ----------

; убрать старшие нулевые коэффициенты
(define (mxl-pnorm p)
  (let loop ((l (reverse p)) (acc '()))
    (cond ((null? l) acc)
          ((and (null? acc) (mxl-kzero? (car l))) (loop (cdr l) acc))
          (else (loop (cdr l) (cons (car l) acc))))))

; нулевой полином?
(define (mxl-pzero? p) (null? (mxl-pnorm p)))

; степень полинома (-1 для нуля)
(define (mxl-pdeg p)
  (let ((q (mxl-pnorm p))) (if (null? q) -1 (- (length q) 1))))

; старший коэффициент
(define (mxl-plc p) (car (reverse (mxl-pnorm p))))

; коэффициент при t^i (0 вне степени)
(define (mxl-pcoeff p i)
  (if (and (>= i 0) (< i (length p))) (nth p i) 0))

; сумма полиномов
(define (mxl-padd a b)
  (let* ((la (length a)) (lb (length b)) (n (if (> la lb) la lb)))
    (mxl-pnorm (map (lambda (i)
                      (mxl-kadd (mxl-pcoeff a i) (mxl-pcoeff b i)))
                    (range n)))))

; минус полинома
(define (mxl-pneg a) (mxl-pnorm (map mxl-kneg (mxl-pnorm a))))

; разность полиномов
(define (mxl-psub a b) (mxl-padd a (mxl-pneg b)))

; умножение полинома на элемент K
(define (mxl-pscale a c)
  (if (mxl-kzero? c) '()
      (mxl-pnorm (map (lambda (x) (mxl-kmul x c)) a))))

; умножение полинома на t^k (сдвиг)
(define (mxl-pshift a k)
  (if (null? a) '() (append (map (lambda (i) 0) (range k)) a)))

; произведение полиномов
(define (mxl-pmul a b)
  (let ((aa (mxl-pnorm a)) (bb (mxl-pnorm b)))
    (if (or (null? aa) (null? bb)) '()
        (let loop ((i 0) (ai aa) (acc '()))
          (if (null? ai) (mxl-pnorm acc)
              (loop (+ i 1) (cdr ai)
                    (mxl-padd acc (mxl-pshift (mxl-pscale bb (car ai)) i))))))))

; деление с остатком (a = q·b + r), b ≠ 0
(define (mxl-pdivmod a b)
  (let* ((bb (mxl-pnorm b)) (db (mxl-pdeg bb)) (lb (mxl-plc bb)))
    (if (< db 0) (error "mxl-pdivmod: деление на нулевой полином")
        (let ((invb (mxl-kinv lb)))
          (if (not invb) (error "mxl-pdivmod: необратимый старший коэффициент")
              (let loop ((cur (mxl-pnorm a)) (q '()))
                (if (or (null? cur) (< (mxl-pdeg cur) db))
                    (cons (mxl-pnorm q) cur)
                    (let* ((k (- (mxl-pdeg cur) db))
                           (c (mxl-kmul (mxl-plc cur) invb))
                           (sub (mxl-pshift (mxl-pscale bb c) k))
                           (cur2 (mxl-psub cur sub))
                           (q2 (mxl-padd q (mxl-pscale (mxl-pshift '(1) k) c))))
                      (loop cur2 q2)))))))))

; точное частное (остаток обязан быть нулём)
(define (mxl-pquo a b)
  (let ((qr (mxl-pdivmod a b)))
    (if (mxl-pzero? (cdr qr)) (car qr) #f)))

; привести полином к унитарному (старший коэффициент 1)
(define (mxl-pmonic a)
  (let ((aa (mxl-pnorm a)))
    (if (null? aa) '()
        (let ((il (mxl-kinv (mxl-plc aa)))) (and il (mxl-pscale aa il))))))

; полином — единица?
(define (mxl-pone? a)
  (let ((aa (mxl-pnorm a))) (and (= (length aa) 1) (mxl-keq? (car aa) 1))))

; полином — константа?
(define (mxl-pconst? a) (<= (mxl-pdeg a) 0))

; НОД полиномов над K (унитарный)
(define (mxl-pgcd a b)
  (let loop ((a (mxl-pnorm a)) (b (mxl-pnorm b)))
    (if (null? b) (mxl-pmonic a) (loop b (cdr (mxl-pdivmod a b))))))

; расширенный НОД: (g s t) с s·a + t·b = g (g не обязан быть 1)
(define (mxl-pegcd a b)
  (let ((aa (mxl-pnorm a)) (bb (mxl-pnorm b)))
    (if (null? bb)
        (list aa '(1) '())
        (let* ((qr (mxl-pdivmod aa bb))
               (rec (mxl-pegcd bb (cdr qr)))
               (g (car rec)) (s (cadr rec)) (t (caddr rec)))
          (list g t (mxl-psub s (mxl-pmul (car qr) t)))))))

; частная производная по t (коэффициент i·a_i сдвигается в t^{i-1})
(define (mxl-pder-t a)
  (let ((aa (mxl-pnorm a)))
    (if (null? aa)
        '()
        (let loop ((l (cdr aa)) (i 1) (acc '()))
          (if (null? l)
              (mxl-pnorm (reverse acc))
              (loop (cdr l) (+ i 1) (cons (mxl-kmul (car l) i) acc)))))))

; полная производная D по x (t′ = mxl-tp): D_K(a) + a_t·t′
(define (mxl-pder-total a)
  (mxl-padd
   (mxl-pnorm (map (lambda (c) (or (mxl-kder c) 0)) (mxl-pnorm a)))
   (mxl-pscale (mxl-pder-t a) mxl-tp)))

; степень полинома U^m
(define (mxl-upow U m)
  (let loop ((k 0) (p '(1)))
    (if (= k m) p (loop (+ k 1) (mxl-pmul p U)))))

; ---------- рациональные функции K(t): пара (числитель . знаменатель) ----------

(define (mxl-rf num den) (cons (mxl-pnorm num) (mxl-pnorm den)))
(define (mxl-rfnum f) (car f))
(define (mxl-rfden f) (cdr f))

; сумма дробей
(define (mxl-rfadd f g)
  (let ((n1 (mxl-rfnum f)) (d1 (mxl-rfden f))
        (n2 (mxl-rfnum g)) (d2 (mxl-rfden g)))
    (mxl-rf (mxl-padd (mxl-pmul n1 d2) (mxl-pmul n2 d1)) (mxl-pmul d1 d2))))

; минус дроби
(define (mxl-rfneg f) (cons (mxl-pneg (mxl-rfnum f)) (mxl-rfden f)))

; разность дробей
(define (mxl-rfsub f g) (mxl-rfadd f (mxl-rfneg g)))

; производная дроби по x: (N′D − N D′)/D²
(define (mxl-rfder f)
  (let ((n (mxl-rfnum f)) (d (mxl-rfden f)))
    (mxl-rf (mxl-psub (mxl-pmul (mxl-pder-total n) d)
                      (mxl-pmul n (mxl-pder-total d)))
            (mxl-pmul d d))))

; дробь равна нулю?
(define (mxl-rfzero? f) (mxl-pzero? (mxl-rfnum f)))

; ---------- бесквадратное разложение и Эрмит по t ----------

; бесквадратное разложение унитарного D: список ((U . m) …), U унитарны, взаимно просты
(define (mxl-fsd D)
  (let* ((dd (mxl-pnorm D))
         (Dp (mxl-pder-t dd))
         (c (mxl-pgcd dd Dp))
         (w (mxl-pquo dd c)))
    (if (not w)
        #f
        (let loop ((i 1) (w w) (c c) (acc '()))
          (cond
            ((mxl-pone? w) (reverse acc))
            ((mxl-pconst? w) #f)
            (else
             (let* ((y (mxl-pgcd w c))
                    (z (mxl-pquo w y))
                    (c2 (mxl-pquo c y)))
               (if (or (not z) (not c2))
                   #f
                   (let ((acc2 (if (mxl-pone? z) acc (cons (cons z i) acc))))
                     (loop (+ i 1) y c2 acc2))))))))))

; разложение N/D на простейшие дроби по f_i = U_i^{m_i}: список (N_i . f_i)
(define (mxl-partial-frac N D fs)
  (let* ((ds (map (lambda (um) (mxl-upow (car um) (cdr um))) fs)))
    (let loop ((i 0) (acc '()))
      (if (>= i (length fs))
          (reverse acc)
          (let* ((fi (nth ds i))
                 (Vi (foldl (lambda (a j) (if (= j i) a (mxl-pmul a (nth ds j))))
                            '(1) (range (length ds))))
                 (eg (mxl-pegcd Vi fi))
                 (g (car eg)) (s (cadr eg))               ; s·Vi + t·fi = g
                 (ig (mxl-kinv (mxl-plc g))))
            (if (not ig)
                #f
                (let* ((s2 (mxl-pscale s ig))
                       (Ni (cdr (mxl-pdivmod (mxl-pmul N s2) fi))))
                  (loop (+ i 1) (cons (cons Ni fi) acc)))))))))

; одна ступень снятия кратности m полюса U^m: вернуть (G_rf . H_rf) для N/U^m
(define (mxl-herm-factor N U m)
  (let loop ((cur N) (mm m) (G (mxl-rf '(0) '(1))))
    (if (= mm 1)
        (cons G (mxl-rf cur U))
        (let* ((Du (mxl-pder-total U))
               (eg (mxl-pegcd U Du))
               (g (car eg)) (s (cadr eg)) (tt (caddr eg))
               (ig (mxl-kinv (mxl-plc g))))
          (if (not ig)
              #f
              (let* ((A (mxl-pscale s ig))
                     (B (mxl-pscale tt ig))
                     (A2 (mxl-pmul A cur))
                     (B2 (mxl-pmul B cur))
                     (dB (mxl-pder-total B2))
                     (ci (mxl-kinv (- mm 1)))
                     (N2 (mxl-padd A2 (mxl-pscale dB ci)))
                     (Um1 (mxl-upow U (- mm 1)))
                     (Gterm (mxl-rf (mxl-pscale B2 ci) Um1))
                     (qr (mxl-pdivmod N2 Um1))
                     (G2 (mxl-rfadd (mxl-rfadd G (mxl-rfneg Gterm)) (mxl-rf (car qr) '(1)))))
                (loop (cdr qr) (- mm 1) G2)))))))

; Эрмит по t: N/D = D(G) + H, G и H — дроби, знаменатель H бесквадратен по t; результат (G . H)
(define (mxl-hermite-t N D)
  (let ((fs (mxl-fsd D)))
    (if (not fs)
        #f
        (let ((terms (mxl-partial-frac N D fs)))
          (if (not terms)
              #f
              (let loop ((ts terms) (fs fs)
                         (G (mxl-rf '(0) '(1))) (H (mxl-rf '(0) '(1))))
                (if (null? ts)
                    (cons G H)
                    (let* ((um (car fs)) (U (car um)) (m (cdr um))
                           (res (mxl-herm-factor (car (car ts)) U m)))
                      (if (not res)
                          #f
                          (loop (cdr ts) (cdr fs)
                                (mxl-rfadd G (car res))
                                (mxl-rfadd H (cdr res))))))))))))

; проверка разложения: D(G) + H − N/D = 0 (как дробь)
(define (mxl-herm-check N D R)
  (let* ((G (car R)) (H (cdr R))
         (lhs (mxl-rfadd (mxl-rfder G) H))
         (diff (mxl-rfsub lhs (mxl-rf N D))))
    (mxl-rfzero? diff)))

; ---------- M2: резольвента Ротштейна–Трагера по t над K ----------

; полином по t → выражение от переменной var с коэффициентами K
(define (mxl-p->expr p var)
  (let ((pp (mxl-pnorm p)))
    (simplify (cons '+ (map2 (lambda (c i) (list '* c (list '^ var i)))
                             pp (range (length pp)))))))

; значение полинома по t в точке a ∈ K (схема Горнера)
(define (mxl-peval-k p a)
  (let loop ((l (reverse (mxl-pnorm p))) (acc 0))
    (if (null? l)
        acc
        (loop (cdr l) (mxl-kadd (mxl-kmul acc a) (car l))))))

; очистить знаменатели коэффициентов полинома по t (умножить на lcm знаменателей из K)
(define (mxl-pclear p)
  (let* ((pp (mxl-pnorm p))
         (ds (map (lambda (c)
                    (let ((u (try (together c) (lambda (e) #f))))
                      (and u (denom u))))
                  pp))
         (l (foldl (lambda (a d)
                     (if (or (not a) (not d)) #f (poly-lcm a d)))
                   1 ds)))
    (if (not l) #f (mxl-pscale pp l))))

; очистить знаменатели двух полиномов общим lcm (общий множитель не меняет корни резольвенты)
(define (mxl-pclear-pair p q)
  (let* ((pp (mxl-pnorm p)) (qq (mxl-pnorm q))
         (all (append pp qq))
         (ds (map (lambda (c)
                    (let ((u (try (together c) (lambda (e) #f))))
                      (and u (denom u))))
                  all))
         (l (foldl (lambda (a d)
                     (if (or (not a) (not d)) #f (poly-lcm a d)))
                   1 ds)))
    (if (not l) #f (list (mxl-pscale pp l) (mxl-pscale qq l)))))

; резольвента R(z) = Res_t(A − z·D(D), D) как выражение от z (коэффициенты K); #f при неудаче
(define (mxl-rt-resolvent A D)
  (let* ((Dtot (mxl-pder-total D))
         (pq (mxl-pclear-pair A Dtot))
         (Dc (and pq (mxl-pclear D))))
    (if (or (not pq) (not Dc))
        #f
        (let* ((AA (mxl-p->expr (car pq) mxl-t))
               (DD (mxl-p->expr (cadr pq) mxl-t))
               (Den (mxl-p->expr Dc mxl-t)))
          (try (expand (resultant (list '- AA (list '* 'z DD)) Den mxl-t))
               (lambda (err) #f))))))

; корень резольвенты для линейного D (D = d0 + d1·t): z = A(t0)/D(D)(t0), t0 = −d0/d1
(define (mxl-rt-linear-root A D)
  (let* ((dd (mxl-pnorm D)))
    (if (not (= (mxl-pdeg dd) 1))
        #f
        (let* ((d0 (nth dd 0)) (d1 (nth dd 1))
               (t0 (mxl-kdiv (mxl-kneg d0) d1)))
          (if (not t0)
              #f
              (let* ((num (mxl-peval-k A t0))
                     (den (mxl-peval-k (mxl-pder-total dd) t0)))
                (if (mxl-kzero? den)
                    #f
                    (mxl-kdiv num den))))))))

; элемент K постоянен (в Const(K) = Q; при специализации параметров — рациональное число)?
(define (mxl-constant-in-k? z)
  (let ((nz (try (mxl-knorm z) (lambda (e) z))))
    (and (not (contains-sym? nz mxl-x))
         (not (contains-sym? nz mxl-y)))))

; классификация логарифмической части H = A/D:
; ('nonelementary z) — корень резольвенты z не постоянен (сертификат);
; ('constant z) — единственный корень постоянен; 'unknown — D не линеен и резольвента не линейна по z
(define (mxl-rt-classify A D)
  (let ((dd (mxl-pnorm D)))
    (cond
      ((null? dd) 'unknown)
      ((= (mxl-pdeg dd) 1)
       (let ((z (mxl-rt-linear-root A dd)))
         (if (not z)
             'unknown
             (if (mxl-constant-in-k? z)
                 (list 'constant z)
                 (list 'nonelementary z)))))
      (else
       (let ((R (mxl-rt-resolvent A dd)))
         (if (not R)
             'unknown
             (let ((dz (try (degree (expand R) 'z) (lambda (e) -1))))
               (if (and (integer? dz) (= dz 1))
                   (let* ((c1 (try (expand (coeff R 'z 1)) (lambda (e) 0)))
                          (c0 (try (expand (coeff R 'z 0)) (lambda (e) R)))
                          (z (mxl-kdiv (mxl-kneg c0) c1)))
                     (if (not z)
                         'unknown
                         (if (mxl-constant-in-k? z)
                             (list 'constant z)
                             (list 'nonelementary z))))
                   'unknown))))))))

; ---------- M3: многочленная часть по t — ограниченное интегрирование в K ----------

; полный Эрмит в K (конечные полюсы + бесконечность): h = D(G) + H, H — простая часть;
; вернуть (G . H) или #f
(define (mxl-diff-reduce h)
  (let* ((r1 (try (alg-hermite-reduce h mxl-P mxl-n mxl-x) (lambda (e) #f))))
    (if (not r1)
        #f
        (let ((G1 (simplify (car r1)))
              (H1 (simplify (cadr r1))))
          (if (mxl-kzero? H1)
              (cons G1 0)
              (let ((r2 (try (alg-hermite-at-infinity H1 mxl-P mxl-n mxl-x)
                             (lambda (e) #f))))
                (if (not r2)
                    #f
                    (cons (simplify (list '+ G1 (car r2)))
                          (simplify (cadr r2))))))))))

; ограниченное интегрирование: найти b ∈ K и c ∈ Q с D b + c·g = a
; ('solution c b) | ((list 'no-solution)) | 'unknown
(define (mxl-limited-k a g)
  (let ((ra (mxl-diff-reduce a))
        (rg (mxl-diff-reduce g)))
    (if (or (not ra) (not rg))
        'unknown
        (let ((Ga (car ra)) (Ha (cdr ra))
              (Gg (car rg)) (Hg (cdr rg)))
          (cond
            ((mxl-kzero? Ha) (list 'solution 0 (simplify Ga)))
            ((mxl-kzero? Hg) (list 'no-solution))
            (else
             (let ((na (try (alg-nf Ha mxl-P mxl-n mxl-x) (lambda (e) #f)))
                   (ng (try (alg-nf Hg mxl-P mxl-n mxl-x) (lambda (e) #f))))
               (if (or (not na) (not ng))
                   'unknown
                   (let* ((va (car na)) (Da (cdr na))
                          (vg (car ng)) (Dg (cdr ng))
                          (idx (let loop ((i 0) (la va) (lg vg))
                                 (if (or (null? la) (null? lg)) #f
                                     (if (not (equal? (expand (car lg)) 0)) i
                                         (loop (+ i 1) (cdr la) (cdr lg)))))))
                     (if (not idx)
                         'unknown
                         (let* ((ui (nth va idx)) (vi (nth vg idx))
                                (c (try (simplify (list '/ (list '* ui Dg) (list '* vi Da)))
                                        (lambda (e) #f))))
                           (cond
                             ((or (not c) (not (mxl-constant-in-k? c))) (list 'no-solution))
                             ((mxl-kzero? (mxl-ksub Ha (mxl-kmul c Hg)))
                              (list 'solution c
                                    (simplify (list '- Ga (list '* c Gg)))))
                             (else (list 'no-solution))))))))))))))

; многочленная часть по t: найти G(t) с D(G)=N(t) (рекурсивное ограниченное интегрирование в K);
; ('answer Gpoly) | ('nonelementary) | 'unknown; Gpoly — список коэффициентов K по возрастанию
(define (mxl-poly-part Npoly)
  (let* ((np (mxl-pnorm Npoly)) (n (mxl-pdeg np)))
    (if (< n 0)
        (list 'answer '())
        (let loop ((d n) (parts (map (lambda (i) 0) (range (+ n 2)))) (finals (map (lambda (i) 0) (range (+ n 2)))))
          (if (< d 0)
              (list 'answer (mxl-pnorm (cons (nth parts 0) (cdr finals))))
              (let* ((ad (mxl-pcoeff np d))
                     (prev (nth parts (+ d 1)))
                     (d1 (+ d 1))
                     (rhs (mxl-ksub ad (mxl-kmul d1 (mxl-kmul prev mxl-tp))))
                     (g (mxl-kmul d1 mxl-tp))
                     (res (mxl-limited-k rhs g)))
                (cond
                  ((and (pair? res) (equal? (car res) 'solution))
                   (let* ((c (cadr res)) (bpart (caddr res))
                          (parts2 (let loop2 ((l parts) (i 0) (acc '()))
                                    (if (null? l) (reverse acc)
                                        (loop2 (cdr l) (+ i 1)
                                               (cons (if (= i d) bpart (car l)) acc)))))
                          (finals2 (let loop2 ((l finals) (i 0) (acc '()))
                                     (if (null? l) (reverse acc)
                                         (loop2 (cdr l) (+ i 1)
                                                (cons (if (= i (+ d 1))
                                                          (mxl-kadd prev c)
                                                          (car l))
                                                      acc))))))
                     (loop (- d 1) parts2 finals2)))
                  ((and (pair? res) (equal? (car res) 'no-solution))
                   (list 'nonelementary d rhs))
                  (else 'unknown))))))))
