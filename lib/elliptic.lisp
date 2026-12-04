; elliptic.lisp — головы эллиптических интегралов Лежандра (шаг A3′.3).
; Численные значения (Карлсон RF/RD, Π — квадратура) и производные по φ — в F#
; (SolveNum.numEval, Differentiate); здесь — конструкторы выражений, чтобы имена были
; доступны в Lisp и выражения оставались данными (simplify их не вычисляет).
;
; ELL.3: при КОМПЛЕКСНЫХ аргументах встроенная ветвь считает F/E (Карлсон), но Π возвращает саму форму,
; а у Π крючок define-numeric не зовётся вовсе (проверено: eval-num перехватывает голову до крючка).
; Поэтому Π на Lisp — через симметричные интегралы Карлсона R_F, R_C, R_J (ELL.3.2, дублирование по
; Carlson 1995 / DLMF 19.36); квадратура Гаусса–Лежандра осталась оракулом (elliptic-pi-quad).
; Комплексные числа — пары (re . im) из double: `abs` чисел диалекта комплекс не принимает.

(module elliptic
  (export elliptic-f elliptic-e elliptic-pi elliptic-k elliptic-ec
          elliptic-pi-num elliptic-pi-quad elliptic-num-expr elliptic-atan2-num
          elliptic-f-num elliptic-e-num elliptic-k-num elliptic-ec-num elliptic-rf-num))

(define (elliptic-f phi k) (list 'elliptic-f phi k))
; A3′.7: EllipticE(k) (полный интеграл, один аргумент) и EllipticE(φ,k)
(define (elliptic-e phi &rest k)
  (if (null? k) (list 'elliptic-e phi) (list 'elliptic-e phi (car k))))
(define (elliptic-pi n phi k) (list 'elliptic-pi n phi k))
(define (elliptic-k k) (list 'elliptic-k k))
(define (elliptic-ec k) (list 'elliptic-ec k))

; ---------- ELL.3: комплексные пары и численное Π ----------

(define (en-pair? z) (and (pair? z) (number? (car z)) (number? (cdr z))))
(define (en-num z) (if (en-pair? z) z (cons z 0.0)))
(define (en-add a b) (cons (+ (car a) (car b)) (+ (cdr a) (cdr b))))
(define (en-sub a b) (cons (- (car a) (car b)) (- (cdr a) (cdr b))))
(define (en-mul a b)
  (cons (- (* (car a) (car b)) (* (cdr a) (cdr b)))
        (+ (* (car a) (cdr b)) (* (cdr a) (car b)))))
(define (en-div a b)
  (let ((d (+ (* (car b) (car b)) (* (cdr b) (cdr b)))))
    (cons (/ (+ (* (car a) (car b)) (* (cdr a) (cdr b))) d)
          (/ (- (* (cdr a) (car b)) (* (car a) (cdr b))) d))))
(define (en-scal s a) (cons (* s (car a)) (* s (cdr a))))
(define (en-abs a) (sqrt (+ (* (car a) (car a)) (* (cdr a) (cdr a)))))
; главный корень: re ≥ 0; на отрицательной вещественной оси — +i·√|z| (ветвь разреза «сверху»)
(define (en-sqrt a)
  (let* ((r (en-abs a)) (re (car a)))
    (if (< r 1e-300)
        (cons 0.0 0.0)
        (let ((u (sqrt (* 0.5 (+ r re)))))
          (if (< u 1e-150)
              (cons 0.0 (sqrt (* 0.5 (- r re))))
              (cons u (/ (cdr a) (* 2.0 u))))))))
; sin(a+bi) = sin a·cosh b + i·cos a·sinh b
(define (en-sin a) (cons (* (sin (car a)) (cosh (cdr a))) (* (cos (car a)) (sinh (cdr a)))))
; cos(a+bi) = cos a·cosh b − i·sin a·sinh b
(define (en-cos a) (cons (* (cos (car a)) (cosh (cdr a))) (- (* (sin (car a)) (sinh (cdr a))))))
(define (en-square a) (en-mul a a))

; 8-точечный Гаусс–Лежандр на [a, b]
(define en-gl-x '(0.1834346424956498 0.5255324099163290 0.7966664774136267 0.9602898564975363))
(define en-gl-w '(0.3626837833783620 0.3137066458778873 0.2223810344533745 0.1012285362903763))
(define (en-gl8 f a b)
  (let* ((c (* 0.5 (+ a b))) (h (* 0.5 (- b a))))
    (en-scal h
            (foldl (lambda (acc i)
                     (let ((x (nth en-gl-x i)) (w (nth en-gl-w i)))
                       (en-add acc (en-scal w (en-add (f (+ c (* h x))) (f (- c (* h x))))))))
                   (cons 0.0 0.0) (range (length en-gl-x))))))

; отрезок целиком против суммы половин; глубина ≤ 12
(define (en-integrate-rec f a b whole depth)
  (let* ((m (* 0.5 (+ a b)))
         (l (en-gl8 f a m))
         (r (en-gl8 f m b))
         (s (en-add l r)))
    (if (or (>= depth 12)
            (<= (en-abs (en-sub s whole)) (* 1e-13 (+ 1.0 (en-abs s)))))
        s
        (en-add (en-integrate-rec f a m l (+ depth 1))
                (en-integrate-rec f m b r (+ depth 1))))))
(define (en-integrate f a b) (en-integrate-rec f a b (en-gl8 f a b) 0))

; Π(n; φ, k) = ∫₀^φ dt / ((1 − n sin²t)·√(1 − k² sin²t)) по прямому пути t = φ·u, u ∈ [0,1];
; dt = φ·du. ОРАКУЛ для ELL.3.2: в проверке не используется, сверяет Карлсона. Числа или пары; #f — не сошлось.
(define (elliptic-pi-quad n phi k)
  (let* ((N (en-num n)) (P (en-num phi)) (K (en-num k))
         (f (lambda (u)
              (let* ((t (en-scal u P))
                     (s (en-sin t))
                     (s2 (en-square s))
                     (d1 (en-sub (cons 1.0 0.0) (en-mul N s2)))
                     (d2 (en-sqrt (en-sub (cons 1.0 0.0) (en-mul (en-square K) s2))))
                     (dd (en-abs (en-mul d1 d2))))
                (if (< dd 1e-300)
                    (cons 1e300 0.0)
                    (en-div P (en-mul d1 d2))))))
         (v (en-integrate f 0.0 1.0)))
    (if (and (number? (car v)) (number? (cdr v))
             (< (en-abs v) 1e300))   ; расходимость/мусор — отказ, не догадка
        v
        #f)))

; ---------- ELL.3.2: симметричные интегралы Карлсона R_F, R_C, R_J (комплексные пары) ----------
; Дублирование (B. C. Carlson, «Numerical computation of real or complex elliptic integrals»,
; Numer. Algorithms 10 (1995); DLMF 19.36): R_F(x,y,z) = R_F((x+λ)/4, (y+λ)/4, (z+λ)/4) с
; λ = √x√y + √y√z + √z√x; R_J(x,y,z,p) = (1/4)·R_J(…, p′) + R_C(α², β), где
; α = p(√x+√y+√z) + √x√y√z, β = p(p+λ)². Остаток после n шагов: A^{-1/2}(1 − E2/10) для R_F и
; A^{-3/2} для R_J; при ε = max|1−x/A| < 1e-8 следующие члены O(ε²) ≈ 1e-16 и не выписываются.
; Ветви — главный корень; где при комплексных аргументах ветвь не определена (p = 0), возвращается #f.
(define en-eps-rf 1e-6)   ; порог R_F/R_C: ряд начинается с E2/10 ~ δ², 1e-6 даёт ~1e-13
; пороги R_J — в его теле: экстраполяция начинается при ε ≤ 1e-3, запасной обычный ход идёт до 1e-12
(define (en-rf x y z)
  (let loop ((x x) (y y) (z z) (n 0))
    (if (> n 100)
        #f
        (let* ((sx (en-sqrt x)) (sy (en-sqrt y)) (sz (en-sqrt z))
               (l (en-add (en-mul sx (en-add sy sz)) (en-mul sy sz)))
               (x1 (en-scal 0.25 (en-add x l)))
               (y1 (en-scal 0.25 (en-add y l)))
               (z1 (en-scal 0.25 (en-add z l)))
               (a (en-scal (/ 1.0 3.0) (en-add (en-add x1 y1) z1))))
          (if (< (en-abs a) 1e-300)
              #f
              (let* ((dx (en-div (en-sub a x1) a))
                     (dy (en-div (en-sub a y1) a))
                     (dz (en-div (en-sub a z1) a)))
                (if (< (max (en-abs dx) (max (en-abs dy) (en-abs dz))) en-eps-rf)
                    (let ((e2 (en-add (en-mul dx dy) (en-add (en-mul dy dz) (en-mul dz dx)))))
                      (en-div (en-sub (cons 1.0 0.0) (en-scal 0.1 e2)) (en-sqrt a)))
                    (loop x1 y1 z1 (+ n 1)))))))))
; R_C(x,y) = R_F(x,y,y) своим циклом: два корня на шаг вместо трёх, тот же остаток (1 − E2/10)/√A,
; E2 = 2·δx·δy + δy² (два равных аргумента).
(define (en-rc x y)
  (let loop ((x x) (y y) (n 0))
    (if (> n 100)
        #f
        (let* ((sx (en-sqrt x)) (sy (en-sqrt y))
               (l (en-add (en-scal 2.0 (en-mul sx sy)) y))
               (x1 (en-scal 0.25 (en-add x l)))
               (y1 (en-scal 0.25 (en-add y l)))
               (a (en-scal (/ 1.0 3.0) (en-add x1 (en-scal 2.0 y1)))))
          (if (< (en-abs a) 1e-300)
              #f
              (let* ((dx (en-div (en-sub a x1) a))
                     (dy (en-div (en-sub a y1) a))
                     (e2 (en-add (en-scal 2.0 (en-mul dx dy)) (en-mul dy dy))))
                (if (< (max (en-abs dx) (en-abs dy)) en-eps-rf)
                    (en-div (en-sub (cons 1.0 0.0) (en-scal 0.1 e2)) (en-sqrt a))
                    (loop x1 y1 (+ n 1)))))))))
; обёртка для сверки: R_F от чисел/пар
(define (elliptic-rf-num x y z) (en-rf (en-num x) (en-num y) (en-num z)))

; ELL.3.4: шаги дублирования сходятся геометрически с отношением 4 (δ → δ/4), а разложение остатка —
; ряд по δ. Берём три последних частичных значения (каждое = сумма + 4^{-k}·A^{-3/2}) и экстраполируем
; дважды Ричардсоном с r = 4: первый шаг убирает O(δ), второй — O(δ²), остаётся O(δ³) ~ 1e-12 уже при
; ε ≤ 1e-3. Если экстраполяция не сошлась (вырожденные аргументы), доходим обычным циклом до ε < 1e-12.
(define (en-rj x y z p)
  (if (< (en-abs p) 1e-300)
      #f
      (let loop ((x x) (y y) (z z) (p p) (sum (cons 0.0 0.0)) (fac 1.0) (n 0) (v1 #f) (v2 #f))
        (if (> n 100)
            #f
            (let* ((sx (en-sqrt x)) (sy (en-sqrt y)) (sz (en-sqrt z))
                   (l (en-add (en-mul sx (en-add sy sz)) (en-mul sy sz)))
                   (num (en-add (en-mul p (en-add sx (en-add sy sz))) (en-mul (en-mul sx sy) sz)))
                   (al (en-square num))
                   (be (en-mul p (en-square (en-add p l))))
                   (rc (en-rc al be)))
              (if (not rc)
                  #f
                  (let* ((x1 (en-scal 0.25 (en-add x l)))
                         (y1 (en-scal 0.25 (en-add y l)))
                         (z1 (en-scal 0.25 (en-add z l)))
                         (p1 (en-scal 0.25 (en-add p l)))
                         (a (en-scal 0.2 (en-add (en-add (en-add x1 y1) z1) (en-scal 2.0 p1)))))
                    (if (< (en-abs a) 1e-300)
                        #f
                        (let* ((dx (en-div (en-sub a x1) a))
                               (dy (en-div (en-sub a y1) a))
                               (dz (en-div (en-sub a z1) a))
                               (dp (en-div (en-sub a p1) a))
                               (e (max (en-abs dx) (max (en-abs dy) (max (en-abs dz) (en-abs dp)))))
                               ; дублирование R_J: R_J = (1/4)·R_J′ + 3·R_C(α², β)
                               (sum1 (en-add sum (en-scal (* 3.0 fac) rc)))
                               (v (en-add sum1 (en-scal fac (en-div (cons 1.0 0.0)
                                                                   (en-sqrt (en-mul a (en-mul a a))))))))
                          (cond
                           ((and v1 v2 (< e 0.001))
                            (let* ((w (en-scal (/ 1.0 3.0) (en-sub (en-scal 4.0 v) v1)))
                                   (w-pre (en-scal (/ 1.0 3.0) (en-sub (en-scal 4.0 v1) v2))))
                              (if (< (en-abs (en-sub w w-pre)) (* 1e-13 (+ 1.0 (en-abs w))))
                                  w
                                  (loop x1 y1 z1 p1 sum1 (* fac 0.25) (+ n 1) v v1))))
                           ((and (< e 1e-12) (> n 2)) v)
                           (else (loop x1 y1 z1 p1 sum1 (* fac 0.25) (+ n 1) v v1))))))))))))

; ---------- F, E, K, E(k), Π через R_* (DLMF 19.25(i)); соглашение наших голов — модуль k ----------
; φ приводится к |Re φ| ≤ π/2 сдвигом на π: F(φ+π) = F(φ) + 2K, E(φ+π) = E(φ) + 2E(k),
; Π(φ+π) = Π(φ) + 2Π(π/2) — квазипериодичность аналитического продолжения.
(define en-pi-const 3.141592653589793)
(define (en-rf-pair phi k)
  (let* ((s (en-sin phi)) (c (en-cos phi)) (s2 (en-square s)) (K (en-num k))
         (y (en-sub (cons 1.0 0.0) (en-mul (en-square K) s2)))
         (x (en-square c)))
    (let ((rf (en-rf x y (cons 1.0 0.0))))
      (if rf (cons s rf) #f))))   ; (s, R_F)
(define (en-rd x y z) (en-rj x y z z))
(define (en-s3 s) (en-mul s (en-square s)))

(define (elliptic-f-num phi k)
  (let ((p (en-rf-pair (en-num phi) k)))
    (and p (en-mul (car p) (cdr p)))))

(define (elliptic-e-num phi k)
  (let* ((P (en-num phi)) (K (en-num k)) (p (en-rf-pair P K)))
    (if (not p)
        #f
        (let* ((s (en-sin P)) (c (en-cos P)) (s2 (en-square s))
               (y (en-sub (cons 1.0 0.0) (en-mul (en-square K) s2)))
               (rd (en-rd (en-square c) y (cons 1.0 0.0))))
          (and rd (en-sub (en-mul (car p) (cdr p))
                          (en-scal (/ 1.0 3.0) (en-mul (en-square K) (en-mul (en-s3 s) rd)))))))))

(define (elliptic-k-num k)
  (let* ((K (en-num k))
         (rf (en-rf (cons 0.0 0.0) (en-sub (cons 1.0 0.0) (en-square K)) (cons 1.0 0.0))))
    rf))
(define (elliptic-ec-num k)
  (let* ((K (en-num k)) (y (en-sub (cons 1.0 0.0) (en-square K)))
         (rf (en-rf (cons 0.0 0.0) y (cons 1.0 0.0)))
         (rd (en-rd (cons 0.0 0.0) y (cons 1.0 0.0))))
    (and rf rd (en-sub rf (en-scal (/ 1.0 3.0) (en-mul (en-square K) rd))))))

; Π(n; φ, k) = s·R_F(c², 1−k²s², 1) + (n s³/3)·R_J(c², 1−k²s², 1, 1−n s²), φ → φ0 + mπ.
; Сдвиг на π: Π(φ+π) = Π(φ) + 2Π(π/2), Π(n; π/2; k) = K + (n/3)·R_J(0, 1−k², 1, 1−n).
(define (en-pi-half N K)
  (let* ((y (en-sub (cons 1.0 0.0) (en-square K)))
         (rf (en-rf (cons 0.0 0.0) y (cons 1.0 0.0)))
         (rj (en-rj (cons 0.0 0.0) y (cons 1.0 0.0) (en-sub (cons 1.0 0.0) N))))
    (and rf rj (en-add rf (en-scal (/ 1.0 3.0) (en-mul N rj))))))

(define (en-ell-pi-rj n phi k)
  (let* ((N (en-num n)) (P (en-num phi)) (K (en-num k))
         (pi en-pi-const)
         (m (floor (+ (/ (car P) pi) 0.5)))
         (p0 (cons (- (car P) (* m pi)) (cdr P)))
         (s (en-sin p0)) (c (en-cos p0))
         (s2 (en-square s))
         (y (en-sub (cons 1.0 0.0) (en-mul (en-square K) s2)))
         (x (en-square c)))
    (let ((rf (en-rf x y (cons 1.0 0.0)))
          (rj (en-rj x y (cons 1.0 0.0) (en-sub (cons 1.0 0.0) (en-mul N s2)))))
      (if (or (not rf) (not rj))
          #f
          (let ((v (en-add (en-mul s rf)
                           (en-scal (/ 1.0 3.0) (en-mul N (en-mul (en-s3 s) rj))))))
            (if (= m 0)
                v
                (let ((ph (en-pi-half N K)))
                  (and ph (en-add v (en-scal (* 2.0 m) ph))))))))))

(define (elliptic-pi-num n phi k)
  (let ((v (try (en-ell-pi-rj n phi k) (lambda (err) #f))))
    (if v v (elliptic-pi-quad n phi k))))


(define (elliptic-num-expr z)
  (let ((re (car z)) (im (cdr z)))
    (cond ((< (abs im) 1e-14) re)
          ((< (abs re) 1e-14) (list '* im '%i))
          (else (list '+ re (list '* im '%i))))))

; ELL.3.1: atan2 при комплексных аргументах eval-num не считает (возвращает форму), а в ответах главы 6
; он стоит внутри амплитуды E: atan2(±i·b, a) — постоянная по x. Главная ветвь, как ArcTan[x,y] в исходнике Rubi:
; atan2(y, x) = −i·log((x + i·y)/√(x² + y²)); при вещественных x, y совпадает с вещественным atan2.
(define (en-arg z)
  (let ((x (car z)) (y (cdr z)) (p 3.141592653589793))
    (cond ((> x 0.0) (atan (/ y x)))
          ((< x 0.0) (if (>= y 0.0) (+ (atan (/ y x)) p) (- (atan (/ y x)) p)))
          ((> y 0.0) (* 0.5 p))
          ((< y 0.0) (- (* 0.5 p)))
          (else 0.0))))
(define (elliptic-atan2-num y x)
  (let* ((Y (en-num y)) (X (en-num x))
         (num (en-add X (en-mul (cons 0.0 1.0) Y)))
         (den (en-sqrt (en-add (en-mul X X) (en-mul Y Y))))
         (w (en-div num den)))
    (if (< (en-abs w) 1e-300)
        #f
        (let ((arg (en-arg w))
              (ln (log (en-abs w))))
          (if (and (number? arg) (number? ln))
              (cons arg (- ln))
              #f)))))
