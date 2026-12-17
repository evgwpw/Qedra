; trigq3-torsion.lisp — вспомогательные функции для проверки кручения вычет-дивизора
; ступени q=3 (задача 4.5.1.2/705, специализация a=8, b=9).
;
; Модель после u=θ², s=y/((a+b)+(b−a)u), квадратичного твиста w=i·v:
;   w² = −M(s) = (s³−1)(17s³+1) = 17s⁶−16s³−1,  точки θ=±i переходят в s³=−1/8, w=±9/8.
; Рациональный корень s=1 даёт нечётную модель степени 5:
;   s = 1 + 1/z, W = w·z³,  W² = P5(z) = (3z²+3z+1)(18z³+51z²+51z+17).
; Точки над K=Q(√−3): s_k = −ζ^k/2, z_k = 2(ζ^k−1)/3, W_k^+ = (9/8)z_k³.
; D_Q = Σ ζ^k A_k, A_k = P_k^+ − P_k^− (P_k^± = точки с w=±9/8), δ = (i/16)·D_Q.
; Q-базис K: {1, ζ}, ζ²=−1−ζ: D_Q = D_1 + ζ·D_2,
;   D_1 = A_0 − A_2, D_2 = A_1 − A_2 = 2(P_1^+ − P_2^+).
; Ниже — построение модели, точек, D_2 в формате Кантора/дивизоров и проверка кручения.

(module integrate)

; ---------- арифметика K = Q(√−3) в представлении ib-k (список (ключи . коэффициент)) ----------

; рациональное число c → элемент K
(define (q3-k-rat c)
  (if (= c 0) '() (ib-k-scale (ib-k-one) c)))

; сумма двух элементов K
(define (q3-k-add a b) (ib-k-add a b))

; разность двух элементов K
(define (q3-k-sub a b) (ib-k-add a (ib-k-scale b -1)))

; произведение двух элементов K
(define (q3-k-mul a b) (ib-k-mul a b))

; степень элемента K (n целое ≥ 0)
(define (q3-k-pow a n)
  (let loop ((k 0) (r (ib-k-one)))
    (if (= k n) r (loop (+ k 1) (ib-k-mul r a)))))

; элемент K → выражение (для печати)
(define (q3-k-expr a) (dv-k->expr a))

; значение многочлена с рациональными коэффициентами cs (по возрастанию степени) в точке x ∈ K
(define (q3-poly-eval-k cs x)
  (let loop ((rest (reverse cs)) (acc '()))
    (if (null? rest)
        acc
        (loop (cdr rest) (ib-k-add (ib-k-mul acc x) (q3-k-rat (car rest)))))))

; проверка W² = P5(z) в K (P5 задан списком коэффициентов по возрастанию степени)
(define (q3-on-p5? z W)
  (ib-k-zero? (q3-k-sub (ib-k-mul W W)
                        (q3-poly-eval-k '(17 102 255 324 207 54) z))))

; ---------- вычеты H dθ в точках θ = ±i (проверка формулы) ----------
; H = y·(−27θ⁴ − 52θ² + 43) / [136(θ²−1)(θ²+1)(θ²+17)];
; при θ=i числитель N(i) = 68, D′(θ²+1-части) = 136·2i·(−2)·16 = −8704i, N/D′ = i/128.
; y(i) = −8ζ^k ⇒ вычет при θ=i: −iζ^k/16; при θ=−i: +iζ^k/16.

; i = √−1 в представлении ib-k (Q(i, ζ))
(define (q3-i) (ib-k-sqrt-rat -1))

; проверка N(i)/D′(i) = i/128
(define (q3-residue-base-check)
  (let* ((i (q3-i))
         (i2 (ib-k-mul i i))
         (i4 (ib-k-mul i2 i2))
         (N (ib-k-add (q3-k-rat 43)
                      (ib-k-add (ib-k-scale i2 -52) (ib-k-scale i4 -27))))
         (Dd (ib-k-scale i -8704))
         (q (ib-k-mul N (ib-k-inv Dd))))
    (ib-k-zero? (ib-k-add q (ib-k-scale i -1/128)))))

; вычет H dθ при θ=i в ветви y = −8ζ^k (k=0,1,2): N(i)/D′(i) = i/128, y = −8ζ^k
(define (q3-residue-i k)
  (ib-k-mul (ib-k-scale (q3-i) 1/128) (ib-k-scale (q3-zeta-pow k) -8)))

; вычет H dθ при θ=−i в ветви y = −8ζ^k: N(−i)/D′(−i) = −i/128
(define (q3-residue-minus-i k)
  (ib-k-mul (ib-k-scale (q3-i) -1/128) (ib-k-scale (q3-zeta-pow k) -8)))

; проверка: при θ=i вычеты равны −iζ^k/16, при θ=−i равны +iζ^k/16, суммы по k равны 0
(define (q3-residue-check)
  (let loop ((ks '(0 1 2)) (ok #t) (s1 '()) (s2 '()))
    (if (null? ks)
        (and ok (ib-k-zero? s1) (ib-k-zero? s2))
        (let* ((k (car ks))
               (e (ib-k-mul (ib-k-scale (q3-i) -1/16) (q3-zeta-pow k))))
          (loop (cdr ks)
                (and ok
                     (ib-k-zero? (ib-k-add (q3-residue-i k) (ib-k-scale e -1)))
                     (ib-k-zero? (ib-k-add (q3-residue-minus-i k) e)))
                (ib-k-add s1 (q3-residue-i k))
                (ib-k-add s2 (q3-residue-minus-i k)))))))

; ---------- модель ----------

; Q(s) = −M(s) = (s³−1)(17s³+1) — квадратичный твист w² = Q(s)
(define (q3-Qw)
  '(-1 0 0 -16 0 0 17))

; Q(s) как выражение от s
(define (q3-Qw-expr)
  (ib-poly->expr (q3-Qw) 's))

; P5(z) = z⁶·Q(1 + 1/z): вывод нечётной модели степени 5 из Q(s)
(define (q3-P5-from-Qw)
  (let* ((sub (expand (subst (list (list 's (list '+ 1 (list '/ 1 'z))))
                              (q3-Qw-expr))))
         (res (simplify (expand (list '* (list '^ 'z 6) sub)))))
    res))

; P5(z) = (3z²+3z+1)(18z³+51z²+51z+17) — коэффициенты по возрастанию степени
(define q3-P5-coeffs '(17 102 255 324 207 54))

; P5 как выражение от z
(define (q3-P5-expr) (ib-poly->expr q3-P5-coeffs 'z))

; ---------- точки в нечётной модели над K = Q(√−3) ----------

; ζ = (−1 + √−3)/2
(define (q3-zeta)
  (ib-k-scale (ib-k-add (q3-k-rat -1) (ib-k-sqrt-rat -3)) 1/2))

; ζ^k (k = 0, 1, 2)
(define (q3-zeta-pow k) (q3-k-pow (q3-zeta) k))

; s_k = −ζ^k/2 (точка ветвления/полюсов исходной модели в s)
(define (q3-sk k)
  (ib-k-scale (q3-zeta-pow k) -1/2))

; z_k = 1/(s_k − 1) = −2/(ζ^k + 2): при k=0 это −2/3, при k=1,2 — 2(ζ^k − 1)/3
(define (q3-zk k)
  (if (= k 0)
      (q3-k-rat -2/3)
      (ib-k-scale (q3-k-sub (q3-zeta-pow k) (q3-k-rat 1)) 2/3)))

; W_k^+ = (9/8)·z_k³ — образ точки с w=+9/8 (θ=−i) в нечётной модели
(define (q3-Wplus k)
  (ib-k-scale (q3-k-pow (q3-zk k) 3) 9/8))

; W_k^− = −W_k^+ — гиперэллиптически сопряжённая точка (w=−9/8, θ=+i)
(define (q3-Wminus k)
  (ib-k-scale (q3-Wplus k) -1))

; список 6 точек нечётной модели: ((k плюс/минус z W) ...)
(define (q3-points)
  (append-map (lambda (k)
                (let ((z (q3-zk k)))
                  (list (list k '+ z (q3-Wplus k))
                        (list k '- z (q3-Wminus k)))))
              '(0 1 2)))

; проверка, что все 6 точек лежат на C5: W² = P5(z)
(define (q3-points-check)
  (every? (lambda (pt) (q3-on-p5? (nth pt 2) (nth pt 3))) (q3-points)))

; точки твист-модели w² = Q(s): s_k = −ζ^k/2, w = ±9/8
(define (q3-points-s)
  (append-map (lambda (k)
                (let ((s (q3-sk k)))
                  (list (list k '+ s (q3-k-rat 9/8))
                        (list k '- s (q3-k-rat -9/8)))))
              '(0 1 2)))

; проверка W² = Q(s) для всех 6 точек твист-модели
(define (q3-points-s-check)
  (every? (lambda (pt)
            (ib-k-zero? (q3-k-sub (q3-k-mul (nth pt 3) (nth pt 3))
                                  (q3-poly-eval-k (q3-Qw) (nth pt 2)))))
          (q3-points-s)))

; ---------- дивизор D_2 = A_1 − A_2 = 2(P_1^+ − P_2^+) над K ----------

; коэффициент при √−3 в элементе ib-k (0, если его нет)
(define (q3-k-sqrt-part x)
  (let ((t (ib-assoc (list -3) x)))
    (if t (cdr t) 0)))

; рациональная часть элемента ib-k (0, если её нет)
(define (q3-k-rat-part x)
  (let ((t (ib-assoc '() x)))
    (if t (cdr t) 0)))

; элемент K → пара (a b) для арифметики Кантора над K = Q(√−3) (d = −3)
(define (q3-k->pair x)
  (list (q3-k-rat-part x) (q3-k-sqrt-part x)))

; кривая Кантора над K: W² = P5(z), d = −3
(define (q3-curve-k)
  (cn-curve-k (q3-P5-expr) 'z -3))

; пара Мамфорда точки (z0, W0) над K: u = z − z0, v = W0
(define (q3-point-mumford-k pt)
  (let ((z0 (q3-k->pair (nth pt 2)))
        (W0 (q3-k->pair (nth pt 3))))
    (list (list (list (- (car z0)) (- (cadr z0))) (list 1 0))
          (if (equal? W0 '(0 0)) '() (list W0)))))

; класс A_k = 2·P_k^+ = P_k^+ − P_k^− в J(K) (P_k^± — образы точек с w=±9/8)
(define (q3-a-mumford-k CK k)
  (let ((pk (q3-point-mumford-k (list k '+ (q3-zk k) (q3-Wplus k)))))
    (cn-add-raw CK pk pk)))

; пара Мамфорда D_1 = A_0 − A_2 в J(K)
(define (q3-d1-mumford-k)
  (let ((CK (q3-curve-k)))
    (cn-add-raw CK (q3-a-mumford-k CK 0) (cn-neg-raw CK (q3-a-mumford-k CK 2)))))

; пара Мамфорда D_2 = A_1 − A_2 = 2(P_1^+ − P_2^+) в J(K)
(define (q3-d2-mumford-k)
  (let ((CK (q3-curve-k)))
    (cn-add-raw CK (q3-a-mumford-k CK 1) (cn-neg-raw CK (q3-a-mumford-k CK 2)))))

; ---------- D_2 как дивизор в формате hyp-torsion-order-ev ----------
; В нечётной модели D_2 сводится к одной точке с рациональной абсциссой:
;   D_2 = (z + 23/24, (65/128)√−3)  →  место (−23/24, (65/128)√−3), класс P − O.
; Возвращаем список ((место . 1) ((inf ram) . −1)) степени 0.

(define (q3-d2-divisor)
  (list (cons (list -23/24 (list (cons (list -3) 65/128))) 1)
        (cons (list 'inf 'ram) -1)))

; проверка, что редуцированная пара Мамфорда D_2 действительно (z + 23/24, (65/128)√−3)
(define (q3-d2-mumford-check)
  (let ((D (q3-d2-mumford-k)))
    (and (equal? (car D) '((23/24 0) (1 0)))
         (equal? (cadr D) '((0 65/128))))))

; ---------- проверка кручения D_2 ----------

; cantor-torsion-check над K = Q(√−3) для D_2 (возвращает сертификат или #f)
(define (q3-d2-cantor-check)
  (cantor-torsion-check (q3-P5-expr) 'z (q3-d2-divisor) -3))

; hyp-torsion-order-ev над K = Q(√−3) для D_2
(define (q3-d2-torsion-order)
  (hyp-torsion-order-ev (q3-d2-divisor) (q3-P5-expr) 'z -3))

; ---------- независимая Q-проверка комбинации P = 2D_1 − D_2 = 2(2Q_0 − D^+) ----------
; D^+ = (z²+2z+4/3, 3z+3) — образ пары точек P_1^+, P_2^+ (w=+9/8);
; Q_0 = (−2/3, −1/3) — образ точки P_0^+ (w=+9/8).

; кривая Кантора над Q: W² = P5(z)
(define (q3-curve-q) (cantor-curve (q3-P5-expr) 'z))

; класс Q_0 = (−2/3, −1/3) в J(Q)
(define (q3-q0)
  (cantor-reduce (q3-curve-q) '(2/3 1) '(-1/3)))

; класс D^+ = (z²+2z+4/3, 3z+3) в J(Q)
(define (q3-dplus)
  (cantor-reduce (q3-curve-q) '(4/3 2 1) '(3 3)))

; R = 2Q_0 − D^+ в J(Q) (P = 2R)
(define (q3-R)
  (let ((C (q3-curve-q)))
    (cantor-add C (cantor-double C (q3-q0)) (cantor-neg C (q3-dplus)))))

; порядок R по модулю хорошего простого p (или 'bad/'unknown)
(define (q3-R-order-mod-p p)
  (let ((P (q3-P5-expr)))
    (if (not (equal? (hyp-good-prime? P 'z p) #t))
        'bad
        (try (cantor-order-mod-p (q3-curve-q) (q3-R) p)
             (lambda (e) (list 'err (error-message e)))))))

; прямое произведение n·R mod p (ненулевое ⇒ R не кручение при n = ord_q(R))
(define (q3-R-mul-mod-p n p)
  (let ((C (q3-curve-q)))
    (let ((Cp (cantor-curve-mod-p C p))
          (Rp (cantor-mod-p (q3-R) p)))
      (and Cp Rp (not (cantor-zero? (cantor-mul Cp n Rp)))))))
