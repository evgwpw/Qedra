; green.lisp — функции Грина (шаг PDE.5)
; Соглашение: G — решение L G = δ, где L выбран так, что G положительна (или причинна): −Δ (Лаплас), −Δ − k² (Гельмгольц),
; ∂t − kΔ (тепло), ∂tt − c²∂xx (волна); для оператора Штурма — Лиувилля L u = −(p u′)′ + q u. Тогда решение L u = f равно ∫G f.
; 1) Каталог фундаментальных решений (green-fundamental): −log r/(2π), 1/(4πr), (i/4)H₀⁽¹⁾(kr), e^{ikr}/(4πr), ядро теплопроводности,
;    θ(ct − |x|)/(2c); сертификат (green-fundamental-check): L G = 0 при r ≠ 0 (точно, иначе в точках) и нормировка — поток через
;    сферу = 1 (точно/пределом), ∫G = 1 (тепло, квадратура).
; 2) Отражения (green-reflection): полупрямая (тепло, волна; Дирихле — нечётное, Нейман — чётное продолжение), полуплоскость
;    (Лаплас; ядро Пуассона), шар (инверсия Кельвина); сертификат — уравнение, условие на границе, регулярность G − G_свободное.
; 3) Грин Штурма — Лиувилля на отрезке (green-sl): G = −u₁(x<)·u₂(x>)/(p·W), u₁ — левое, u₂ — правое условие; сертификат:
;    уравнение вне диагонали, условия на концах, непрерывность и скачок G′ = −1/p на диагонали — точно; green-solve-sl — u = ∫G f.
; 4) Билинейный ряд (green-series): Σ φₙ(x)φₙ(ξ)/λₙ (отрезок) и двойной ряд (прямоугольник) по собственным функциям sl.lisp;
;    перекрёстная проверка с замкнутой формой (отрезок: green-sl; прямоугольник: ряд по x с замкнутым множителем по y) в 5 точках.
; Метод подключён к pdsolve через pde-hooks (green, green-bvp, half-integral-check).
(module pde
  (export green-fundamental green-fundamental-check green-reflection green-reflection-check
          green-sl green-sl-check green-solve-sl green-series green-series-check
          green-field green-kernel green-status green-certificate))

; ---------- объект результата ----------

(define (grn-obj kind domain kernel vars status check &rest extras)
  (append (list 'green :kind kind :domain domain :kernel kernel :vars vars :status status :check check) extras))

(define (grn-unknown kind domain comment)
  (grn-obj kind domain '() '() 'unknown 'none :comment comment))

(define (green-field g key) (pde-field g key))
(define (green-kernel g) (pde-field g :kernel))
(define (green-status g) (pde-field g :status))
(define (green-certificate g) (pde-field g :check))

; ---------- числа: комплексные значения, квадратура, вердикт ----------

; число или (+ a (* b %i)) → (re im); иначе #f
(define (grn-cparts v)
  (cond ((number? v) (list v 0))
        ((equal? v '%i) (list 0 1))
        ((and (pair? v) (equal? (car v) '*) (= (length v) 3) (number? (cadr v)) (equal? (caddr v) '%i)) (list 0 (cadr v)))
        ((and (pair? v) (equal? (car v) '+))
         (foldl (lambda (acc z)
                  (and acc (let ((p (grn-cparts z))) (and p (list (+ (car acc) (car p)) (+ (cadr acc) (cadr p)))))))
                (list 0 0) (cdr v)))
        (else #f)))

; |Re| + |Im| значения выражения при подстановке rules или #f
(define (grn-mag e rules)
  (let* ((v (try (eval-num (if (null? rules) e (subst rules e))) (lambda (er) #f)))
         (p (and v (grn-cparts v))))
    (and p (+ (abs (car p)) (abs (cadr p))))))

; значение (re im) или #f
(define (grn-val e rules)
  (let ((v (try (eval-num (if (null? rules) e (subst rules e))) (lambda (er) #f))))
    (and v (grn-cparts v))))

(define (grn-auto-rules syms j)
  (map2 (lambda (s i)
          (list s (cond ((equal? s 'r) (nth '(0.7 1.3 2.1) j))
                        ((equal? s 't) (nth '(0.6 1.1 0.35) j))
                        (else (+ 1.1 (* 0.37 i) (* 0.23 j))))))
        syms (range (length syms))))

(define (grn-sets e)
  (let ((syms (const-free-syms e)))
    (map (lambda (j) (grn-auto-rules syms j)) '(0 1 2))))

; остаток e → #t (нуль точно) | numeric (нуль во всех точках sets) | #f | unknown
(define (grn-verdict e sets)
  (let ((z (try (simplify (together e)) (lambda (er) #f))))
    (cond ((and z (try (pde-zero-exact? z) (lambda (er) #f))) #t)
          ((and z (number? z) (not (pde-zero? z))) #f)
          (else
           (let loop ((rs sets) (zeros 0))
             (if (null? rs)
                 (if (> zeros 0) 'numeric 'unknown)
                 (let ((m (grn-mag e (car rs))))
                   (cond ((not m) (loop (cdr rs) zeros))
                         ((> m 1e-7) #f)
                         (else (loop (cdr rs) (+ zeros 1)))))))))))

(define (grn-pi2) 1.5707963267948966)

(define (grn-panels h lo hi n)
  (let ((w (/ (- hi lo) n)))
    (let loop ((i 0) (acc 0.0))
      (if (= i n)
          acc
          (let* ((a (+ lo (* i w))) (b (+ a w)) (whole (pdt-gl h a b)))
            (loop (+ i 1) (+ acc (pdt-adapt h a b whole 1e-10 6))))))))

; ∫_a^b H dsv при значениях rules (a, b — числа или inf, -inf)
(define (grn-quad H sv a b rules)
  (let* ((H0 (subst rules H))
         (f (lambda (s) (let ((v (eval-num (subst (list (list sv s)) H0))))
                          (if (number? v) v (error "quad: не число"))))))
    (cond ((and (number? a) (number? b)) (grn-panels f a b 16))
          ((and (number? a) (equal? b 'inf))
           (grn-panels (lambda (phi) (let ((tn (tan phi))) (* (f (+ a tn)) (+ 1.0 (* tn tn))))) 0.0 (grn-pi2) 16))
          ((and (equal? a '-inf) (number? b))
           (grn-panels (lambda (phi) (let ((tn (tan phi))) (* (f (- b tn)) (+ 1.0 (* tn tn))))) 0.0 (grn-pi2) 16))
          (else
           (grn-panels (lambda (phi) (let ((tn (tan phi))) (* (f tn) (+ 1.0 (* tn tn))))) (- (grn-pi2)) (grn-pi2) 16)))))

(define (grn-rule-of rules s) (let ((p (assoc s rules))) (if p (cadr p) #f)))

(define (grn-param kind params)
  (if (null? params)
      (cond ((equal? kind 'wave) 'c) (else 'k))
      (car params)))

(define (grn-positive! p)
  (if (number? p)
      #t
      (record-condition (list 'green-positive p) "green: параметр считается положительным")))

; ---------- радиальные формулы ----------

(define (grn-fact m) (if (<= m 1) 1 (* m (grn-fact (- m 1)))))
(define (grn-dfact m) (if (<= m 1) 1 (* m (grn-dfact (- m 2)))))

; площадь единичной сферы в ℝⁿ: 2π^{n/2}/Γ(n/2)
(define (grn-omega n)
  (if (= (remainder n 2) 0)
      (/ (* 2 (^ 'pi (/ n 2))) (grn-fact (- (/ n 2) 1)))
      (/ (* (^ 2 (/ (+ n 1) 2)) (^ 'pi (/ (- n 1) 2))) (grn-dfact (- n 2)))))

(define (grn-area n) (simplify (* (grn-omega n) (^ 'r (- n 1)))))

; радиальный лапласиан в ℝⁿ: f″ + (n − 1)/r·f′
(define (grn-rad-lap f n)
  (let ((f1 (diff 'r f)))
    (+ (diff 'r f1) (* (/ (- n 1) 'r) f1))))

; (a·b·c)^q → a^q·b^q·c^q (параметры считаются положительными): упрощатель сводит остаток к нулю только в такой записи
(define (grn-split e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) '^) (pair? (cadr e)) (equal? (car (cadr e)) '*) (number? (caddr e)))
         (cons '* (map (lambda (z) (list '^ (grn-split z) (caddr e))) (cdr (cadr e)))))
        (else (map grn-split e))))

; ---------- 1. каталог фундаментальных решений ----------

(define (grn-fund-kernel kind n p)
  (cond
    ((equal? kind 'laplace)
     (cond ((= n 2) '(/ (* -1 (log r)) (* 2 pi)))
           ((>= n 3) (simplify (list '/ 1 (list '* (- n 2) (grn-omega n) (list '^ 'r (- n 2))))))
           (else #f)))
    ((equal? kind 'helmholtz)
     (cond ((= n 2) (list '* 1/4 '%i (list '+ (list 'bessel-j 0 (list '* p 'r))
                                           (list '* '%i (list 'bessel-y 0 (list '* p 'r))))))
           ((= n 3) (list '/ (list 'exp (list '* '%i p 'r)) (list '* 4 'pi 'r)))
           (else #f)))
    ((equal? kind 'heat)
     (list '* (list '^ (list '* 4 'pi p 't) (/ n -2))
           (list 'exp (list '/ (list '* -1 (list '^ 'r 2)) (list '* 4 p 't)))))
    ((equal? kind 'wave)
     (if (= n 1)
         (list '* (list '/ 1 (list '* 2 p)) (list 'heaviside (list '- (list '* p 't) (list 'abs 'r))))
         #f))
    (else #f)))

(define (grn-fund-text kind n)
  (cond ((equal? kind 'laplace) (string-append "−Δ G = δ в ℝ^" (to-string n)))
        ((equal? kind 'helmholtz) (string-append "(−Δ − k²) G = δ в ℝ^" (to-string n) ", излучение при r → ∞"))
        ((equal? kind 'heat) (string-append "(∂t − kΔ) G = δ(x)δ(t) в ℝ^" (to-string n) ", G = 0 при t < 0"))
        (else "(∂tt − c²∂xx) G = δ(x)δ(t), G = 0 при t < 0")))

; поток −S_n(r)·G′(r) → 1: точно (не зависит от r или предел r → 0) | numeric | #f | unknown
(define (grn-flux-verdict G n p)
  (let* ((fl (try (simplify (together (* -1 (grn-area n) (diff 'r G)))) (lambda (er) #f))))
    (cond ((not fl) 'unknown)
          ((equal? fl 1) #t)
          ((and (not (pde-has? fl 'r)) (number? fl)) #f)
          (else
           (let ((lm (try (limit fl 'r 0) (lambda (er) #f))))
             (cond ((and lm (equal? lm 1)) #t)
                   ((and lm (number? lm)) #f)
                   (else
                    (let* ((syms (filter (lambda (s) (not (equal? s 'r))) (const-free-syms fl)))
                           (rules (map2 (lambda (s i) (list s (+ 1.3 (* 0.4 i)))) syms (range (length syms))))
                           (v1 (grn-val fl (cons (list 'r 1e-4) rules)))
                           (v2 (grn-val fl (cons (list 'r 1e-6) rules))))
                      (cond ((not (and v1 v2)) 'unknown)
                            ((and (< (+ (abs (- (car v2) 1)) (abs (cadr v2))) 1e-3)
                                  (< (+ (abs (- (car v1) 1)) (abs (cadr v1))) 1e-2)) 'numeric)
                            ((> (+ (abs (- (car v2) 1)) (abs (cadr v2))) 1e-2) #f)
                            (else 'unknown))))))))))

; ∫ G·S_n dr по (0, ∞) = 1 в трёх наборах параметров: numeric | #f
(define (grn-heat-norm G n p)
  (let loop ((j 0) (ok 0))
    (if (= j 3)
        (if (> ok 0) 'numeric 'unknown)
        (let* ((H (* G (grn-area n)))
               (syms (filter (lambda (s) (not (member? s '(r)))) (const-free-syms H)))
               (rules (map2 (lambda (s i) (list s (cond ((equal? s 't) (nth '(0.6 1.1 0.35) j))
                                                         (else (+ 1.1 (* 0.37 i) (* 0.23 j))))))
                            syms (range (length syms))))
               (v (try (grn-quad H 'r 0.0 'inf rules) (lambda (er) #f))))
          (cond ((not v) (loop (+ j 1) ok))
                ((> (abs (- v 1)) 1e-5) #f)
                (else (loop (+ j 1) (+ ok 1))))))))

(define (grn-wave-check kernel p)
  (let* ((cs(if (symbol? p) (list (list p 1.7)) '()))
         (c (if (number? p) p 1.7))
         (pts (list (list 0.2 1.0 (/ 1.0 (* 2 c))) (list -0.5 1.0 (/ 1.0 (* 2 c))) (list 3.0 1.0 0.0) (list 0.4 0.1 0.0) (list -0.3 0.1 0.0)))
         (vals (map (lambda (q)
                      (let ((v (grn-val kernel (append (list (list 'r (car q)) (list 't (cadr q))) cs))))
                        (and v (< (+ (abs (- (car v) (caddr q))) (abs (cadr v))) 1e-9))))
                    pts)))
    (cond ((member? #f vals) #f)
          (else 'numeric))))

(define (grn-fund-check kind n kernel p)
  (cond
    ((or (equal? kind 'laplace) (equal? kind 'helmholtz))
     (let* ((lam (if (equal? kind 'helmholtz) (* p p) 0))
            (res (- (* -1 (grn-rad-lap kernel n)) (* lam kernel)))
            (v1 (grn-verdict res (grn-sets res)))
            (v2 (grn-flux-verdict kernel n p)))
       (pde-combine (list v1 v2))))
    ((equal? kind 'heat)
     (let* ((res (- (diff 't (grn-split kernel)) (* p (grn-rad-lap (grn-split kernel) n))))
            (v1 (grn-verdict res (grn-sets res)))
            (v2 (grn-heat-norm kernel n p)))
       (pde-combine (list v1 v2))))
    ((equal? kind 'wave) (if (= n 1) (grn-wave-check kernel p) 'unknown))
    (else 'unknown)))

; (green-fundamental-check kind n ядро [параметр]) → #t | numeric | #f | unknown
; kind: laplace | helmholtz | heat | wave; ядро — выражение по r (расстояние) и t; параметр — k или c
(define (green-fundamental-check kind n kernel &rest params)
  (try (grn-fund-check kind n kernel (grn-param kind params)) (lambda (er) 'unknown)))

; (green-fundamental kind n [параметр]) → (green …): :kernel по r (и t), :operator, :check
(define (green-fundamental kind n &rest params)
  (let* ((p (grn-param kind params)) (G (and (integer? n) (>= n 1) (grn-fund-kernel kind n p))))
    (if (not G)
        (grn-unknown kind (list 'free n) "каталог: laplace n ≥ 2, helmholtz n = 2, 3, heat n ≥ 1, wave n = 1")
        (let ((v (green-fundamental-check kind n G p)))
          (if (not (equal? kind 'laplace)) (grn-positive! p) #t)
          (if (equal? v #f)
              (grn-unknown kind (list 'free n) "ядро каталога не прошло сертификат")
              (begin
                (if (step-log-enabled?)
                    (record-step 'pde-green "Функция Грина"
                                 "фундаментальное решение: L G = 0 при r ≠ 0 и поток через малую сферу равен 1 (для тепла — ∫G = 1)"
                                 (list kind n) G 'main))
                (grn-obj kind (list 'free n) G (if (member? kind '(heat wave)) '(r t) '(r)) 'ok v
                         :operator (grn-fund-text kind n) :parameter (if (equal? kind 'laplace) '() p))))))))

; ---------- 2. отражения ----------

(define (grn-sign bc) (if (equal? bc 'dirichlet) -1 1))

(define (grn-image-sum K1 K2 bc) (list '+ K1 (list '* (grn-sign bc) K2)))

; полупрямая x > 0: K(x − ξ) ∓ K(x + ξ), K — свободное ядро n = 1 (по r → расстояние)
(define (grn-half-line-kernel kind bc p)
  (let ((K (grn-fund-kernel kind 1 p)))
    (grn-image-sum (pde-replace K 'r '(- x xi)) (pde-replace K 'r '(+ x xi)) bc)))

(define grn-d1 '(+ (^ (- x xi) 2) (^ (- y eta) 2)))
(define grn-d2 '(+ (^ (- x xi) 2) (^ (+ y eta) 2)))

; полуплоскость y > 0: −(1/4π)·log(d₁/d₂) (Дирихле), −(1/4π)·log(d₁·d₂) (Нейман)
(define (grn-half-plane-kernel bc)
  (if (equal? bc 'dirichlet)
      (list '* '(/ -1 (* 4 pi)) (list 'log (list '/ grn-d1 grn-d2)))
      (list '* '(/ -1 (* 4 pi)) (list 'log (list '* grn-d1 grn-d2)))))

; шар радиуса R, источник на расстоянии ρ < R от центра, γ — угол между x и ξ; ξ* = R²ξ/ρ² (инверсия Кельвина)
(define (grn-ball-kernel R)
  (let ((d1 '(sqrt (+ (^ r 2) (^ rho 2) (* -2 r rho (cos gamma)))))
        (d2 (list 'sqrt (list '+ '(^ r 2) (list '/ (list '^ R 4) '(^ rho 2))
                              (list '* -2 'r (list '/ (list '^ R 2) 'rho) '(cos gamma))))))
    (list '- (list '/ 1 (list '* 4 'pi d1))
          (list '/ R (list '* 4 'pi 'rho d2)))))

; регулярность reg при приближении к источнику: значения при ε = 1e-3 и 1e-6 конечны и близки
(define (grn-regular-verdict reg rules-at)
  (let ((a (grn-val reg (rules-at 1e-3))) (b (grn-val reg (rules-at 1e-6))))
    (cond ((not (and a b)) 'unknown)
          ((< (+ (abs (- (car a) (car b))) (abs (- (cadr a) (cadr b)))) (* 0.02 (+ 1 (abs (car b)))))
           'numeric)
          (else #f))))

; значения параметров (все символы кроме vars) — набор j
(define (grn-param-rules e vars j)
  (let ((syms (filter (lambda (s) (not (member? s vars))) (const-free-syms e))))
    (map2 (lambda (s i) (list s (+ 1.1 (* 0.37 i) (* 0.23 j)))) syms (range (length syms)))))

(define (grn-half-line-check kind bc kernel p)
  (let* ((sets (map (lambda (j) (append (list (list 'x (nth '(0.6 1.2 0.35) j)) (list 'xi (nth '(1.1 0.5 0.9) j))
                                              (list 't (nth '(0.6 1.1 0.35) j)))
                                        (grn-param-rules kernel '(x xi t) j)))
                    '(0 1 2)))
         (bcx (if (equal? bc 'dirichlet) (subst '((x 0)) kernel) (subst '((x 0)) (diff 'x kernel))))
         (vbc (grn-verdict bcx sets)))
    (cond
      ((equal? kind 'heat)
       (let* ((res (- (diff 't (grn-split kernel)) (* p (diff 'x (diff 'x (grn-split kernel))))))
              (veq (grn-verdict res sets))
              ; начальное данное: ∫₀^∞ G dx → 1 при t → 0 (источник ξ = 1 далеко от границы)
              (cs (append (list (list 'xi 1.0) (list 't 1e-3)) (grn-param-rules kernel '(x xi t) 1)))
              (nv (try (grn-quad kernel 'x 0.0 'inf cs) (lambda (er) #f)))
              (vn (cond ((not nv) 'unknown) ((< (abs (- nv 1)) 1e-6) 'numeric) (else #f))))
         (pde-combine (list veq vbc vn))))
      (else
       (let* ((c (if (number? p) p 1.7))
              (cs (if (symbol? p) (list (list p 1.7)) '()))
              ; (x ξ t, ожидаемое значение): первый конус, второй конус (отражённый), вне конусов
              (pts (list (list 1.0 1.0 0.4 (/ 1.0 (* 2 c)))
                         (list 0.2 0.3 1.0 (if (equal? bc 'dirichlet) 0.0 (/ 1.0 c)))
                         (list 3.0 1.0 0.4 0.0)
                         (list 0.9 0.5 0.1 0.0)))
              (oks (map (lambda (q)
                          (let ((v (grn-val kernel (append (list (list 'x (car q)) (list 'xi (cadr q)) (list 't (caddr q))) cs))))
                            (and v (< (+ (abs (- (car v) (cadddr q))) (abs (cadr v))) 1e-9))))
                        pts)))
         (if (member? #f oks) #f (pde-combine (list vbc 'numeric))))))))

(define (grn-half-plane-check bc G)
  (let* ((sets '(((x 0.3) (y 0.8) (xi -0.4) (eta 0.5)) ((x 1.1) (y 0.35) (xi 0.2) (eta 1.2)) ((x -0.7) (y 1.4) (xi 0.9) (eta 0.6))))
         (lap (+ (diff 'x (diff 'x G)) (diff 'y (diff 'y G))))
         (v1 (grn-verdict lap sets))
         (bcx (if (equal? bc 'dirichlet) (subst '((y 0)) G) (subst '((y 0)) (diff 'y G))))
         (v2 (grn-verdict bcx sets))
         (free (pde-replace (grn-fund-kernel 'laplace 2 #f) 'r (list 'sqrt grn-d1)))
         (reg (- G free))
         (v3 (grn-regular-verdict reg (lambda (eps) (list (list 'x (+ 0.4 eps)) (list 'y 0.9) (list 'xi 0.4) (list 'eta 0.9))))))
    (pde-combine (list v1 v2 v3))))

(define (grn-ball-check G R)
  (let* ((rho-sets (lambda (j) (append (list (list 'r (nth '(0.7 1.3 1.6) j)) (list 'rho (nth '(0.5 1.1 0.8) j))
                                             (list 'gamma (nth '(0.9 2.1 0.4) j)) (list 'R 2.0))
                                       (grn-param-rules (list '+ G R) '(r rho gamma R) j))))
         (sets (map rho-sets '(0 1 2)))
         (Gr (diff 'r G))
         (lap (+ (diff 'r Gr) (* (/ 2 'r) Gr)
                 (/ (diff 'gamma (* (sin 'gamma) (diff 'gamma G))) (* (^ 'r 2) (sin 'gamma)))))
         (v1 (grn-verdict lap sets))
         (v2 (grn-verdict (subst (list (list 'r R)) G) sets))
         (free (pde-replace (grn-fund-kernel 'laplace 3 #f) 'r '(sqrt (+ (^ r 2) (^ rho 2) (* -2 r rho (cos gamma))))))
         (reg (- G free))
         (rr (grn-param-rules (list '+ G R) '(r rho gamma R) 0))
         (v3 (grn-regular-verdict reg (lambda (eps) (append (list (list 'r (+ 0.5 eps)) (list 'rho 0.5) (list 'gamma 0.0) (list 'R 2.0)) rr)))))
    (pde-combine (list v1 v2 v3))))

(define (grn-reflection-check* kind domain bc kernel params)
  (cond ((equal? domain 'half-line) (grn-half-line-check kind bc kernel (grn-param kind params)))
        ((equal? domain 'half-plane) (grn-half-plane-check bc kernel))
        ((equal? domain 'ball) (grn-ball-check kernel (if (null? params) 'R (car params))))
        (else 'unknown)))

; (green-reflection-check kind область условие ядро [параметр]) → #t | numeric | #f | unknown
; области: half-line (тепло/волна, ядро по x, xi, t), half-plane (лаплас, x y xi eta), ball (лаплас, r rho gamma, параметр R)
(define (green-reflection-check kind domain bc kernel &rest params)
  (try (grn-reflection-check* kind domain bc kernel params) (lambda (er) 'unknown)))

(define (grn-reflect-text domain)
  (cond ((equal? domain 'ball)
         "отражение: G = G₀(x, ξ) − (R/ρ)·G₀(x, ξ*), ξ* = R²ξ/ρ² — инверсия Кельвина; на сфере |x| = R обе части равны")
        (else
         "отражение: G = G₀(x, ξ) ± G₀(x, ξ*), ξ* — зеркальное отражение источника в границе; знак (− Дирихле, + Нейман) — из условия на границе")))

; (green-reflection kind область условие [параметр]) → (green …)
(define (green-reflection kind domain bc &rest params)
  (let* ((p (grn-param kind params))
         (G (cond ((and (equal? domain 'half-line) (member? kind '(heat wave)) (member? bc '(dirichlet neumann)))
                   (grn-half-line-kernel kind bc p))
                  ((and (equal? domain 'half-plane) (equal? kind 'laplace) (member? bc '(dirichlet neumann)))
                   (grn-half-plane-kernel bc))
                  ((and (equal? domain 'ball) (equal? kind 'laplace) (equal? bc 'dirichlet))
                   (grn-ball-kernel (if (null? params) 'R (car params))))
                  (else #f))))
    (if (not G)
        (grn-unknown kind domain "отражения: тепло/волна на полупрямой (dirichlet, neumann), лаплас на полуплоскости (dirichlet, neumann), лаплас в шаре (dirichlet)")
        (let ((v (grn-reflection-check* kind domain bc G params)))
          (if (equal? v #f)
              (grn-unknown kind domain "ядро отражения не прошло сертификат")
              (let* ((poisson (if (and (equal? domain 'half-plane) (equal? bc 'dirichlet))
                                  (list '/ 'y (list '* 'pi (list '+ '(^ (- x xi) 2) '(^ y 2))))
                                  #f))
                     (pv (if poisson
                             (grn-verdict (- poisson (subst '((eta 0)) (diff 'eta G)))
                                          '(((x 0.3) (y 0.8) (xi -0.4)) ((x 1.1) (y 0.35) (xi 0.2))))
                             #t)))
                (if (equal? pv #f)
                    (grn-unknown kind domain "ядро Пуассона не совпало с −∂G/∂η")
                    (begin
                      (if (step-log-enabled?)
                          (record-step 'pde-green "Функция Грина" (grn-reflect-text domain) (list kind domain bc) G 'main))
                      (grn-obj kind domain G
                               (cond ((equal? domain 'half-line) (if (equal? kind 'wave) '(x xi t) '(x xi t)))
                                     ((equal? domain 'half-plane) '(x y xi eta))
                                     (else '(r rho gamma)))
                               'ok v :boundary bc :poisson-kernel poisson)))))))))

; ---------- 3. Грин Штурма — Лиувилля на отрезке ----------

; условие на конце: dirichlet (u = 0) | neumann (u′ = 0) | (robin α β) (α·u + β·u′ = 0) → (α β)
(define (grn-bc-pair bc)
  (cond ((equal? bc 'dirichlet) '(1 0))
        ((equal? bc 'neumann) '(0 1))
        ((and (pair? bc) (equal? (car bc) 'robin) (= (length bc) 3)) (cdr bc))
        (else #f)))

; α·y(pt) + β·y′(pt)
(define (grn-bc-at y x pt bp)
  (+ (* (car bp) (subst (list (list x pt)) y)) (* (cadr bp) (subst (list (list x pt)) (diff x y)))))

; √lam: точный корень числа, квадрат символа, иначе (sqrt lam)
(define (grn-root lam)
  (cond ((and (pair? lam) (equal? (car lam) '^) (equal? (caddr lam) 2)) (cadr lam))
        ((number? lam) (let ((v (simplify (list 'sqrt lam))))
                         (if (member? (type-of v) '(integer rational)) v (list 'sqrt lam))))
        (else (list 'sqrt lam))))

; два решения y″ = lam·y, привязанные к точке s: 1, x − s | cos, sin | cosh, sinh
(define (grn-const-basis lam x s)
  (let ((dx (simplify (list '- x s))))
    (cond ((pde-zero? lam) (list 1 dx))
          ((and (number? lam) (< lam 0))
           (let ((w (grn-root (- lam))))
             (list (simplify (list 'cos (list '* w dx))) (simplify (list 'sin (list '* w dx))))))
          (else
           (let ((k (grn-root lam)))
             (list (simplify (list 'cosh (list '* k dx))) (simplify (list 'sinh (list '* k dx)))))))))

; два решения −(p y′)′ + q y = 0 через dsolve: производные общего решения по константам
(define (grn-dsolve-basis p q x)
  (let* ((y (list 'y x)) (y1 (list 'diff y x)) (y2 (list 'diff y1 x))
         (eq (list '= (list '+ (list '* -1 p y2) (list '* -1 (diff x p) y1) (list '* q y)) 0))
         (r (try (dsolve eq (list 'y x)) (lambda (er) #f))))
    (and r (equal? (pde-field r :status) 'ok) (pair? (pde-field r :solutions))
         (let ((cs (pde-field r :constants)) (rhs (caddr (car (pde-field r :solutions)))))
           (and (= (length cs) 2)
                (list (simplify (diff (car cs) rhs)) (simplify (diff (cadr cs) rhs))))))))

; решение однородного уравнения, удовлетворяющее условию bp в точке pt: Bp(y₂)·y₁ − Bp(y₁)·y₂
(define (grn-combine basis x pt bp)
  (let ((y1 (car basis)) (y2 (cadr basis)))
    (simplify (- (* (grn-bc-at y2 x pt bp) y1) (* (grn-bc-at y1 x pt bp) y2)))))

(define (grn-opt opts key) (let ((o (pde-pos key opts))) (and o (nth opts (+ o 1)))))

; → (u1 u2 c): c = p·W (постоянная), берётся в левом конце; отказ — ch-fail
(define (grn-sl-build p q a b left right x opts)
  (let ((lb (grn-bc-pair left)) (rb (grn-bc-pair right)))
    (if (not (and lb rb))
        (ch-fail "условия на концах: dirichlet, neumann или (robin α β) — α·u + β·u′ = 0")
        (let* ((constc (and (not (pde-has? p x)) (not (pde-has? q x))))
               (user (grn-opt opts :solutions))
               (basis-a (cond (user user)
                              (constc (grn-const-basis (simplify (/ q p)) x a))
                              (else (grn-dsolve-basis p q x))))
               (basis-b (cond (user user) (constc (grn-const-basis (simplify (/ q p)) x b)) (else basis-a))))
          (if (not basis-a)
              (ch-fail "не удалось найти два решения однородного уравнения (dsolve): задайте :solutions (y₁ y₂)")
              (let* ((u1 (grn-combine basis-a x a lb))
                     (u2 (grn-combine basis-b x b rb))
                     (W (- (* u1 (diff x u2)) (* (diff x u1) u2)))
                     (c (simplify (together (subst (list (list x a)) (* p W))))))
                (cond ((pde-zero? c)
                       (ch-fail "резонанс: p·W = 0, у однородной задачи есть нетривиальное решение (нулевое собственное значение) — функции Грина нет; нужен обобщённый Грин"))
                      (else
                       (begin
                         (if (not (number? c)) (record-condition (list '!= c 0) "green: p·W ≠ 0 (нет нулевого собственного значения)") #t)
                         (list u1 u2 c))))))))))

(define (grn-sl-sets e a b x xi)
  (map (lambda (j)
         (let* ((pr (grn-param-rules (list '+ e a b) (list x xi) j))
                (lo (or (pde-num a pr) 0.0)) (hi (or (pde-num b pr) 1.0))
                (w (- hi lo)))
           (append pr (list (list x (+ lo (* w (nth '(0.31 0.57 0.77) j))))
                            (list xi (+ lo (* w (nth '(0.55 0.22 0.68) j))))))))
       '(0 1 2)))

(define (grn-sl-pieces-check GL GR p q a b left right x xi)
  (let* ((lb (grn-bc-pair left)) (rb (grn-bc-pair right)))
    (if (not (and lb rb))
        'unknown
        (let* ((L (lambda (G) (+ (* -1 (diff x (* p (diff x G)))) (* q G))))
               (sets (grn-sl-sets (list '+ GL GR p q) a b x xi))
               (at-xi (lambda (e) (subst (list (list x xi)) e)))
               (vs (list (grn-verdict (L GL) sets)
                         (grn-verdict (L GR) sets)
                         (grn-verdict (grn-bc-at GL x a lb) sets)
                         (grn-verdict (grn-bc-at GR x b rb) sets)
                         (grn-verdict (- (at-xi GL) (at-xi GR)) sets)
                         (grn-verdict (+ (at-xi (diff x GR)) (* -1 (at-xi (diff x GL))) (/ 1 (at-xi p))) sets))))
          (pde-combine vs)))))

; ядро (piecewise (((<= x xi) G₁) ((> x xi) G₂))) → (G₁ G₂) | #f
(define (grn-sl-pieces kernel x xi)
  (and (pair? kernel) (equal? (car kernel) 'piecewise) (= (length (cadr kernel)) 2)
       (let ((b1 (car (cadr kernel))) (b2 (cadr (cadr kernel))))
         (and (pair? (car b1)) (member? (car (car b1)) '(<= <)) (equal? (cdr (car b1)) (list x xi))
              (pair? (car b2)) (member? (car (car b2)) '(> >=)) (equal? (cdr (car b2)) (list x xi))
              (list (cadr b1) (cadr b2))))))

; (green-sl-check ядро p q (x a b) левое правое [:source xi]) → #t | numeric | #f | unknown
(define (green-sl-check kernel p q dom left right &rest opts)
  (let* ((x (car dom)) (a (cadr dom)) (b (caddr dom)) (xi (or (grn-opt opts :source) 'xi))
         (pcs (grn-sl-pieces kernel x xi)))
    (if (not pcs)
        'unknown
        (try (grn-sl-pieces-check (car pcs) (cadr pcs) p q a b left right x xi) (lambda (er) 'unknown)))))

(define (grn-sl-text) "Штурм — Лиувилль: u₁ — решение однородного уравнения с левым условием, u₂ — с правым, G = −u₁(x<)·u₂(x>)/(p·W), p·W = const")

; (green-sl p q (x a b) левое правое [:solutions (y₁ y₂)] [:source xi]) — L u = −(p u′)′ + q u на [a, b]
(define (green-sl p q dom left right &rest opts)
  (let* ((x (car dom)) (a (cadr dom)) (b (caddr dom)) (xi (or (grn-opt opts :source) 'xi))
         (r (ch-guard (lambda () (grn-sl-build p q a b left right x opts)))))
    (if (ch-failure? r)
        (grn-unknown 'sl (list 'interval a b) (cadr r))
        (let* ((u1 (car r)) (u2 (cadr r)) (c (caddr r))
               (u2xi (subst (list (list x xi)) u2)) (u1xi (subst (list (list x xi)) u1))
               (GL (simplify (* -1 u1 u2xi (/ 1 c))))
               (GR (simplify (* -1 u1xi u2 (/ 1 c))))
               (kernel (list 'piecewise (list (list (list '<= x xi) GL) (list (list '> x xi) GR))))
               (v (try (grn-sl-pieces-check GL GR p q a b left right x xi) (lambda (er) 'unknown))))
          (if (equal? v #f)
              (grn-unknown 'sl (list 'interval a b) "ядро не прошло сертификат")
              (begin
                (if (step-log-enabled?)
                    (record-step 'pde-green "Функция Грина" (grn-sl-text) (list p q left right) kernel 'main))
                (grn-obj 'sl (list 'interval a b) kernel (list x xi) 'ok v
                         :left GL :right GR :u1 u1 :u2 u2 :wronskian c)))))))

; ---------- решение краевой задачи: u = ∫ G f (+ член от краевых данных) ----------

; выражение с узлами (integrate H s lo hi) → число при значениях rules
(define (grn-ints->num e rules)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'integrate) (= (length e) 5))
         (let ((lo (pde-num (nth e 3) rules)) (hi (pde-num (nth e 4) rules)))
           (if (and lo hi)
               (grn-quad (nth e 1) (nth e 2) lo hi (filter (lambda (r) (not (equal? (car r) (nth e 2)))) rules))
               (error "integral: пределы не числа"))))
        (else (map (lambda (z) (grn-ints->num z rules)) e))))

(define (grn-num-at e rules)
  (let ((v (try (eval-num (subst rules (grn-ints->num e rules))) (lambda (er) #f))))
    (if (number? v) v #f)))

; численная проверка ответа-интеграла: L u = f в трёх точках (конечные разности h = 0.01) и условия на концах
(define (grn-bvp-numeric u p q f a b lb rb ga gb x)
  (let* ((sets (grn-sl-sets (list '+ u f p q ga gb) a b x 'xi-unused))
         (h 0.01) (h1 0.001)
         (res (map (lambda (rs)
                     (let* ((x0 (cadr (assoc x rs)))
                            (uf (lambda (z) (grn-num-at u (cons (list x z) (filter (lambda (r) (not (equal? (car r) x))) rs)))))
                            (u0 (uf x0)) (up (uf (+ x0 h))) (um (uf (- x0 h)))
                            (pv (pde-num p rs)) (p1 (pde-num (diff x p) rs)) (qv (pde-num q rs)) (fv (pde-num f rs)))
                       (if (and u0 up um pv p1 qv fv)
                           (let* ((u2 (/ (+ up (* -2 u0) um) (* h h))) (u1 (/ (- up um) (* 2 h)))
                                  (lu (+ (* -1 pv u2) (* -1 p1 u1) (* qv u0))))
                             (< (abs (- lu fv)) (* 1e-3 (+ 1 (abs fv)))))
                           'none)))
                   sets))
         (rs0 (car sets))
         (xa (pde-num a rs0)) (xb (pde-num b rs0))
         (ev (lambda (z) (grn-num-at u (cons (list x z) (filter (lambda (r) (not (equal? (car r) x))) rs0)))))
         (bca (and xa (let ((u0 (ev xa)) (u1 (ev (+ xa h1))) (u2 (ev (+ xa (* 2 h1)))) (g (pde-num ga rs0)))
                        (and u0 u1 u2 g
                             (< (abs (- (+ (* (car lb) u0) (* (cadr lb) (/ (+ (* -3 u0) (* 4 u1) (* -1 u2)) (* 2 h1)))) g)) 1e-3)))))
         (bcb (and xb (let ((u0 (ev xb)) (u1 (ev (- xb h1))) (u2 (ev (- xb (* 2 h1)))) (g (pde-num gb rs0)))
                        (and u0 u1 u2 g
                             (< (abs (- (+ (* (car rb) u0) (* (cadr rb) (/ (+ (* 3 u0) (* -4 u1) u2) (* 2 h1)))) g)) 1e-3))))))
    (cond ((member? #f res) #f)
          ((member? 'none res) 'unknown)
          ((or (not bca) (not bcb)) #f)
          (else 'numeric))))

; замкнутый ответ: L u − f и условия — точно или в точках
(define (grn-bvp-closed u p q f a b lb rb ga gb x)
  (let* ((sets (grn-sl-sets (list '+ u f p q ga gb) a b x 'xi-unused))
         (L (+ (* -1 (diff x (* p (diff x u)))) (* q u))))
    (pde-combine (list (grn-verdict (- L f) sets)
                       (grn-verdict (- (grn-bc-at u x a lb) ga) sets)
                       (grn-verdict (- (grn-bc-at u x b rb) gb) sets)))))

(define (grn-no-int? e) (not (pde-has? e 'integrate)))

; кратчайшая из записей: как есть, после expand, после together
(define (grn-tidy e)
  (let ((a (try (simplify (expand e)) (lambda (er) e))) (b (try (simplify (together e)) (lambda (er) e))))
    (foldl (lambda (best c) (if (< (pdt-size c) (pdt-size best)) c best)) e (list a b))))

(define (grn-solution-obj type ans status check comment)
  (pde-solution type (if ans (list ans) '()) '() '() '() '() '() status 'green check :comment comment))

; (green-solve-sl p q f (x a b) левое правое [:values (g_a g_b)] [:solutions (y₁ y₂)]) → pde-solution:
; (= (u x) …) — замкнуто, если интегралы берутся, иначе ответ-интеграл (type integral)
(define (green-solve-sl p q f dom left right &rest opts)
  (let* ((x (car dom)) (a (cadr dom)) (b (caddr dom))
         (g (apply green-sl (append (list p q dom left right) opts))))
    (if (not (equal? (green-status g) 'ok))
        (grn-solution-obj 'unknown #f 'unknown 'none (pde-field g :comment))
        (let* ((lb (grn-bc-pair left)) (rb (grn-bc-pair right))
               (vals (or (grn-opt opts :values) '(0 0))) (ga (car vals)) (gb (cadr vals))
               (u1 (pde-field g :u1)) (u2 (pde-field g :u2)) (c (pde-field g :wronskian))
               (xi 'xi)
               (u1xi (subst (list (list x xi)) u1)) (u2xi (subst (list (list x xi)) u2)) (fxi (subst (list (list x xi)) f))
               (H1 (* u1xi fxi)) (H2 (* u2xi fxi))
               ; однородная часть: A·u₁ + B·u₂ с B_a(u) = g_a, B_b(u) = g_b
               (ba2 (simplify (grn-bc-at u2 x a lb))) (bb1 (simplify (grn-bc-at u1 x b rb)))
               (uh (simplify (+ (* (/ gb bb1) u1) (* (/ ga ba2) u2))))
               (A1 (try (integrate H1 xi) (lambda (er) #f)))
               (A2 (try (integrate H2 xi) (lambda (er) #f)))
               (closed (and A1 A2 (grn-no-int? A1) (grn-no-int? A2) (not (pde-has? A1 'piecewise)) (not (pde-has? A2 'piecewise))
                            (let* ((I1 (- (subst (list (list xi x)) A1) (subst (list (list xi a)) A1)))
                                   (I2 (- (subst (list (list xi b)) A2) (subst (list (list xi x)) A2))))
                              (grn-tidy (simplify (+ uh (* (/ -1 c) (+ (* u2 I1) (* u1 I2)))))))))
               (vc (and closed (try (grn-bvp-closed closed p q f a b lb rb ga gb x) (lambda (er) 'unknown))))
               (integral-ans (simplify (+ uh (* (/ -1 c) (+ (* u2 (list 'integrate H1 xi a x)) (* u1 (list 'integrate H2 xi x b)))))))
               (ans (if (and closed (not (equal? vc #f)) (not (equal? vc 'unknown))) closed integral-ans))
               (ck (if (equal? ans closed)
                       vc
                       (try (grn-bvp-numeric integral-ans p q f a b lb rb ga gb x) (lambda (er) 'unknown)))))
          (if (or (equal? ck #f) (equal? ck 'unknown))
              (grn-solution-obj 'unknown #f 'unknown 'none "ответ построен, но самопроверка не прошла или не завершилась: ответ не выдаётся")
              (begin
                (if (step-log-enabled?)
                    (record-step 'pde-green "Функция Грина"
                                 "ответ: u(x) = ∫ G(x, ξ) f(ξ) dξ = −(u₂(x)∫ₐˣ u₁f dξ + u₁(x)∫ₓᵇ u₂f dξ)/(p·W) плюс решение однородного уравнения с краевыми данными"
                                 f ans 'main))
                (pde-solution (if (equal? ans closed) 'closed 'integral) (list (list '= (list 'u x) ans))
                              '() '() '() '() '() 'ok 'green ck :green g)))))))

; ---------- 4. билинейный ряд ----------

(define (grn-sl-cond bc x pt)
  (cond ((equal? bc 'dirichlet) (list '= (list 'X pt) 0))
        ((equal? bc 'neumann) (list '= (list 'at (list 'diff (list 'X x) x) (list '= x pt)) 0))
        (else #f)))

; члены ряда по семействам собственных функций: (sum φ(x)φ(ξ)/(λ‖φ‖²) n from inf)
(define (grn-series-from-sl sl x xi idx)
  (let ((fams (pde-field sl :families)))
    (if (or (not (equal? (pde-field sl :status) 'ok)) (null? fams))
        #f
        (let ((terms (map (lambda (fam)
                            (let* ((lam (pde-field fam :lambda)) (phi (pde-field fam :function)) (nm (pde-field fam :norm))
                                   (from (pde-field fam :from)))
                              (list 'sum (list '/ (list '* phi (pde-replace phi x xi)) (list '* lam nm)) idx from 'inf)))
                          fams)))
          (if (null? (cdr terms)) (car terms) (cons '+ terms))))))

(define (grn-sl-eig bc-l bc-r x len idx)
  (let ((cl (grn-sl-cond bc-l x 0)) (cr (grn-sl-cond bc-r x len)))
    (and cl cr
         (sturm-liouville (list '= (list '+ (list 'diff (list 'diff (list 'X x) x) x) (list '* 'lambda (list 'X x))) 0)
                          (list 'X x) cl cr (list x 0 len) :index idx))))

; Σ по узлам (sum t i lo inf) → числа (k = lo … nmax); остальное — eval-num при rules
(define (grn-sums->num e rules nmax)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'sum) (= (length e) 5) (equal? (nth e 4) 'inf))
         (let loop ((k (nth e 3)) (acc 0.0))
           (if (> k nmax)
               acc
               (let ((v (grn-num-at (grn-sums->num (subst (list (list (nth e 2) k)) (nth e 1)) rules nmax) rules)))
                 (if v (loop (+ k 1) (+ acc v)) (error "sum: не число"))))))
        (else (map (lambda (z) (grn-sums->num z rules nmax)) e))))

(define (grn-rect-semi a b x y xi eta nn)
  (let* ((pp 3.141592653589793) (d (abs (- y eta))) (s (+ y eta)))
    (let loop ((m 1) (acc 0.0))
      (if (> m nn)
          acc
          (let* ((mu (/ (* m pp) a))
                 (n1 (+ (exp (* -1 mu d)) (exp (* -1 mu (- (* 2 b) d)))))
                 (n2 (+ (exp (* -1 mu s)) (exp (* -1 mu (- (* 2 b) s)))))
                 (g (/ (- n1 n2) (* 2 mu (- 1 (exp (* -2 mu b)))))))
            (loop (+ m 1) (+ acc (* (/ 2 a) (sin (* mu x)) (sin (* mu xi)) g))))))))

(define grn-series-points '((0.2 0.7) (0.35 0.5) (0.6 0.3) (0.8 0.95) (0.45 0.1)))

; ряд против замкнутой формы в 5 точках: numeric | #f | unknown
(define (grn-series-check* kernel domain args)
  (cond
    ((equal? domain 'interval)
     (let* ((len (car args)) (left (cadr args)) (right (caddr args))
            (g (green-sl 1 0 (list 'x 0 len) left right))
            (L (if (symbol? len) 1.3 len)) (lrules (if (symbol? len) (list (list len 1.3)) '())))
       (if (not (equal? (green-status g) 'ok))
           'unknown
           (let ((oks (map (lambda (pt)
                             (let* ((xv (* L (car pt))) (xiv (* L (cadr pt)))
                                    (rules (append lrules (list (list 'x xv) (list 'xi xiv))))
                                    (s (try (grn-sums->num kernel rules 200) (lambda (er) #f)))
                                    (cf (grn-num-at (green-field g (if (<= xv xiv) :left :right)) rules)))
                               (cond ((not (and s cf)) 'none)
                                     (else (< (abs (- s cf)) (* 1e-3 (+ 1 (abs cf))))))))
                           grn-series-points)))
             (cond ((member? #f oks) #f) ((member? 'none oks) 'unknown) (else 'numeric))))))
    ((equal? domain 'rectangle)
     (let* ((a (car args)) (b (cadr args))
            (av (if (symbol? a) 1.3 a)) (bv (if (symbol? b) 0.9 b))
            (rules0 (append (if (symbol? a) (list (list a 1.3)) '()) (if (symbol? b) (list (list b 0.9)) '())))
            (oks (map (lambda (pt)
                        (let* ((xv (* av (car pt))) (xiv (* av (cadr pt)))
                               (yv (* bv (cadr pt))) (etav (* bv (car pt)))
                               (rules (append rules0 (list (list 'x xv) (list 'xi xiv) (list 'y yv) (list 'eta etav))))
                               (s (try (grn-sums->num kernel rules 40) (lambda (er) #f)))
                               (cf (grn-rect-semi av bv xv yv xiv etav 60)))
                          (cond ((not s) 'none)
                                (else (< (abs (- s cf)) (* 3e-3 (+ 1 (abs cf))))))))
                      grn-series-points)))
       (cond ((member? #f oks) #f) ((member? 'none oks) 'unknown) (else 'numeric))))
    (else 'unknown)))

; (green-series-check ядро 'interval L левое правое) | (green-series-check ядро 'rectangle a b): ряд (по x, xi; для прямоугольника
; ещё y, eta) против замкнутой формы в 5 точках → numeric | #f | unknown
(define (green-series-check kernel domain &rest args)
  (try (grn-series-check* kernel domain args) (lambda (er) 'unknown)))

(define (grn-series-text)
  "билинейный ряд: G = Σ φₙ(x)φₙ(ξ)/(λₙ‖φₙ‖²) по собственным функциям задачи Штурма — Лиувилля; проверка — замкнутая форма в 5 точках")

; (green-series 'interval L левое правое) — −u″ = δ на [0, L]; (green-series 'rectangle a b) — −Δu = δ на [0,a]×[0,b], Дирихле
(define (green-series domain &rest args)
  (cond
    ((equal? domain 'interval)
     (let* ((len (car args)) (left (cadr args)) (right (caddr args))
            (sl (try (grn-sl-eig left right 'x len 'n) (lambda (er) #f)))
            (fams (and sl (pde-field sl :families))))
       (cond ((not sl) (grn-unknown 'series domain "условия: dirichlet или neumann на каждом конце"))
             ((not (equal? (pde-field sl :status) 'ok)) (grn-unknown 'series domain "задача Штурма — Лиувилля не решена"))
             ((any? (lambda (f) (pde-has? (pde-field f :lambda) 'eigen-root)) fams)
              (grn-unknown 'series domain "ряд для условия Робена требует корней трансцендентного уравнения"))
             ((any? (lambda (f) (pde-zero? (simplify (subst (list (list 'n (pde-field f :from))) (pde-field f :lambda))))) fams)
              (grn-unknown 'series domain "резонанс: нулевое собственное значение — функции Грина нет"))
             (else
              (let* ((G (grn-series-from-sl sl 'x 'xi 'n))
                     (v (green-series-check G 'interval len left right)))
                (if (or (equal? v #f) (equal? v 'unknown))
                    (grn-unknown 'series domain "ряд не прошёл сверку с замкнутой формой")
                    (begin
                      (if (step-log-enabled?) (record-step 'pde-green "Функция Грина" (grn-series-text) (list domain len left right) G 'main))
                      (grn-obj 'series domain G '(x xi) 'ok v :families fams))))))))
    ((equal? domain 'rectangle)
     (let* ((a (car args)) (b (cadr args))
            (sx (grn-sl-eig 'dirichlet 'dirichlet 'x a 'm))
            (sy (grn-sl-eig 'dirichlet 'dirichlet 'y b 'n)))
       (if (not (and (equal? (pde-field sx :status) 'ok) (equal? (pde-field sy :status) 'ok)))
           (grn-unknown 'series domain "задача Штурма — Лиувилля не решена")
           (let* ((fx (car (pde-field sx :families))) (fy (car (pde-field sy :families)))
                  (lx (pde-field fx :lambda)) (ly (pde-field fy :lambda))
                  (px (pde-field fx :function)) (py (pde-field fy :function))
                  (G (list 'sum
                           (list 'sum
                                 (list '/ (list '* px (pde-replace px 'x 'xi) py (pde-replace py 'y 'eta))
                                       (list '* (+ lx ly) (pde-field fx :norm) (pde-field fy :norm)))
                                 'n 1 'inf)
                           'm 1 'inf))
                  (v (green-series-check G 'rectangle a b)))
             (if (or (equal? v #f) (equal? v 'unknown))
                 (grn-unknown 'series domain "ряд не прошёл сверку с замкнутой формой")
                 (begin
                   (if (step-log-enabled?) (record-step 'pde-green "Функция Грина" (grn-series-text) (list domain a b) G 'main))
                   (grn-obj 'series domain G '(x y xi eta) 'ok v)))))))
    (else (grn-unknown 'series domain "области: interval, rectangle"))))

; ---------- pdsolve: точечные источники (Пуассон в ℝ², ℝ³) ----------

; слагаемое rhs → (коэффициент (x₀ y₀ …)) | #f: константа × dirac(v − v₀) по каждой переменной ровно один раз
(define (grn-point-term term vars)
  (let* ((fs (pdt-factors term))
         (ds (filter (lambda (z) (and (pair? z) (equal? (car z) 'dirac))) fs))
         (cs (filter (lambda (z) (not (and (pair? z) (equal? (car z) 'dirac)))) fs)))
    (if (or (not (= (length ds) (length vars))) (any? (lambda (z) (any? (lambda (v) (pde-has? z v)) vars)) cs))
        #f
        (let ((pts (map (lambda (v)
                          (let* ((mine (filter (lambda (d) (pde-has? (cadr d) v)) ds))
                                 (p (and (= (length mine) 1) (pdt-poly (cadr (car mine)) v))))
                            (and p (= (length p) 2) (number? (cadr p)) (not (= (cadr p) 0))
                                 (not (any? (lambda (w) (and (not (equal? w v)) (pde-has? (cadr (car mine)) w))) vars))
                                 (list (simplify (/ (- (car p)) (cadr p))) (abs (cadr p))))))
                        vars)))
          (if (any? (lambda (z) (not z)) pts)
              #f
              (list (simplify (/ (pdt-prod cs) (apply * (map cadr pts)))) (map car pts)))))))

(define (grn-dist2 vars pt)
  (cons '+ (map2 (lambda (v p) (list '^ (list '- v p) 2)) vars pt)))

; Δu = rhs, rhs = Σ sᵢ·δ(x − xᵢ): u = −Σ sᵢ·G(|x − xᵢ|), G — фундаментальное решение −Δ
(define (grn-points eq uv cls pc dom opts conds)
  (let* ((vars (cdr uv)) (n (length vars))
         (rhs (pde-field (cons 'info (pde-field cls :pattern-info)) :rhs))
         (terms (pdt-terms rhs))
         (ps (map (lambda (z) (grn-point-term z vars)) terms)))
    (cond
      ((not (member? n '(2 3))) (ch-fail "точечные источники: ℝ² или ℝ³"))
      ((not (every? (lambda (c) (and c (equal? (car c) 'bounded))) pc))
       (ch-fail "точечные источники в ℝⁿ: из условий допускается только ограниченность (решение убывает на бесконечности)"))
      ((or (null? terms) (any? (lambda (z) (not z)) ps))
       (ch-fail "правая часть не сумма точечных источников c·δ(x − x₀)δ(y − y₀)…"))
      (else
       (let* ((g (green-fundamental 'laplace n))
              (G (green-kernel g))
              (answer (simplify
                       (cons '+ (map (lambda (p)
                                       (list '* (simplify (* -1 (car p)))
                                             (pde-replace G 'r (list 'sqrt (grn-dist2 vars (cadr p))))))
                                     ps))))
              (hom (filter (lambda (z) (not (pde-has? z 'dirac))) (pdt-terms (pde-normalize (pde-prep eq uv)))))
              (v0 (car (pde-check-parts (cons '+ hom) (list '= uv answer) uv '())))
              (vf (green-certificate g)))
         (cond ((or (equal? v0 #f) (equal? vf #f)) (ch-fail "ответ построен, но самопроверка не прошла: ответ не выдаётся"))
               ((not (and (member? v0 '(#t numeric)) (member? vf '(#t numeric))))
                (ch-fail "ответ построен, но проверить его не удалось: ответ не выдаётся"))
               (else
                (begin
                  (if (step-log-enabled?)
                      (record-step 'pde-green "Функция Грина"
                                   "суперпозиция точечных источников: Δu = −Σ qᵢδ(x − xᵢ) даёт u = Σ qᵢ·G(|x − xᵢ|), G — фундаментальное решение −ΔG = δ"
                                   eq answer 'main))
                  (pde-solution 'closed (list (list '= uv answer)) '() '() '() '() '() 'ok 'green
                                (if (and (equal? v0 #t) (equal? vf #t)) 'partial 'numeric)
                                :class cls :green g)))))))))

; pdsolve-check для Δu = Σ sᵢ·δ(x − xᵢ) (PDE.8): однородная часть (подстановка вне источников) множитель при источнике не видит —
; ответ c·G проходит её при любом c. Поток: разность ответа и ответа каталога −Σ sᵢ·G(|x − xᵢ|) ограничена у каждого источника
; (ε = 1e-3 и 1e-6); источники не в виде c·δ(x − x₀)… или не ℝ², ℝ³ — unknown.
(define (grn-point-flux eq rhs uv)
  (try
   (let* ((vars (cdr uv)) (n (length vars))
          (cls (pde-classify eq uv))
          (src (pde-field (cons 'info (pde-field cls :pattern-info)) :rhs))
          (terms (if (null? src) '() (pdt-terms src)))
          (ps (map (lambda (z) (grn-point-term z vars)) terms)))
     (if (or (not (member? n '(2 3))) (null? terms) (any? (lambda (z) (not z)) ps))
         'unknown
         (let* ((G (green-kernel (green-fundamental 'laplace n)))
                (canon (simplify (cons '+ (map (lambda (p)
                                                 (list '* (simplify (* -1 (car p)))
                                                       (pde-replace G 'r (list 'sqrt (grn-dist2 vars (cadr p))))))
                                               ps))))
                (d (list '- rhs canon))
                (prules (grn-param-rules (list '+ d) vars 0))
                (one (lambda (p)
                       (let ((pt (map (lambda (c) (pde-num c prules)) (cadr p))))
                         (if (any? (lambda (c) (not c)) pt)
                             'unknown
                             (grn-regular-verdict
                              d
                              (lambda (eps)
                                (append (map2 (lambda (v c) (list v (if (equal? v (car vars)) (+ c eps) c))) vars pt) prules))))))))
           (pde-combine (map one ps)))))
   (lambda (er) 'unknown)))

; ---------- pdsolve: тепло на полупрямой с нулевым краевым условием (отражение) ----------

(define (grn-cond-time? c uv neq)
  (and c (equal? (car c) 'eq) (equal? (cadr c) uv) (= (length (caddr c)) 1)
       (let ((v (car (car (caddr c)))))
         (and (pde-has? neq (list 'diff uv v)) (not (pde-has? neq (list 'diff (list 'diff uv v) v)))))))

(define (grn-heat-half eq uv cls pc dom opts conds)
  (let* ((info (pde-field cls :pattern-info)) (tv (nth info (+ 1 (pde-pos :time info))))
         (xv (if (equal? tv (cadr uv)) (caddr uv) (cadr uv)))
         (k (pde-field (cons 'info info) :coef))
         (ent (pdt-dom-entry dom xv))
         (ic (pdt-pick pc (lambda (c) (pdt-cond-at? c uv (list (list tv 0))))))
         (dir (pdt-pick pc (lambda (c) (pdt-cond-at? c uv (list (list xv 0))))))
         (neu (pdt-pick pc (lambda (c) (pdt-cond-at? c (list 'diff uv xv) (list (list xv 0))))))
         (bc (or dir neu)))
    (cond
      ((not (pde-field (cons 'info info) :homogeneous)) (ch-fail "функция Грина: тепло с источником не поддержано"))
      ((not ic) (ch-fail "нужно начальное условие u(x, 0) = f(x)"))
      ((not bc) (ch-fail "полупрямая: нужно краевое условие u(0, t) = 0 или u_x(0, t) = 0"))
      ((and neu (not (pde-zero? (cadddr bc)))) (ch-fail "отражение: данные Неймана u_x(0, t) = h(t) не поддержаны (нулевое h — отражение)"))
      ((and dir (pde-has? (cadddr bc) xv)) (ch-fail "полупрямая: краевое данное g(t) не зависит от x"))
      ((not (pdt-cond-ok? pc (list ic bc))) (ch-fail "условия: данные при t = 0 и одно краевое условие на x = 0 (плюс ограниченность)"))
      ((and ent (not (pdt-half? ent))) (ch-fail "область: полупрямая x ≥ 0"))
      (else
       (let* ((bt (if dir 'dirichlet 'neumann))
              (f (cadddr ic))
              (g (if dir (cadddr bc) 0))
              (Kf (green-kernel (green-reflection 'heat 'half-line bt k)))
              (kern (lambda (xe xi) (pde-replace (pde-replace (pde-replace Kf 'x xe) 'xi xi) 't tv)))
              (dm (if (null? dom) (list (list xv 0 'inf) (list tv 0 'inf)) dom))
              (delta (let ((cl (pdt-classify f xv))) (and cl (equal? (car cl) 'delta) (= (length (pdt-terms f)) 1) cl)))
              (ans0 (cond ((pde-zero? f) 0)
                          (delta (list '* (caddr delta) (kern xv (cadr delta))))
                          ((or (pde-has? f 'heaviside) (pde-has? f 'dirac)) #f)
                          (else (list 'integrate (list '* (pde-replace f xv 'xi) (simplify (kern xv 'xi))) 'xi 0 'inf))))
              ; краевое данное g(t): постоянная — erfc, иначе интеграл Дюамеля с ядром x/(2√(πk)(t − τ)^{3/2})·e^{−x²/(4k(t − τ))}
              (gpart (cond ((pde-zero? g) 0)
                           ((not (pde-has? g tv)) (list '* g (list 'erfc (list '/ xv (list '* 2 (list 'sqrt (list '* k tv)))))))
                           (else (list 'integrate
                                       (list '* (pde-replace g tv 'pdg_tau) xv (list '/ 1 (list '* 2 (list 'sqrt (list '* 'pi k))))
                                             (list '^ (list '- tv 'pdg_tau) -3/2)
                                             (list 'exp (list '* -1 (list '/ (list '^ xv 2) (list '* 4 k (list '- tv 'pdg_tau))))))
                                       'pdg_tau 0 tv))))
              (ans (and ans0 (cond ((pde-zero? gpart) ans0) ((pde-zero? ans0) gpart) (else (list '+ ans0 gpart)))))
              (ans-s (and ans (if (and delta (pde-zero? gpart)) (simplify ans) ans))))
         (pdt-pos! k "тепло")
         (cond
           ((not ans-s) (ch-fail "начальные данные: δ-функция или функция без ступенек и δ (иначе — ответ-интеграл не строится)"))
           (else
            (let* ((det(pde-quiet (lambda () (pde-check-parts eq (list '= uv ans-s) uv (append (filter (lambda (c) (not (and (pair? c) (equal? (car c) 'bounded)))) (if delta (list (nth conds (pde-pos bc pc))) conds)) (list :domain dm))))))
                   (v (car det))
                   (nv (if delta (green-reflection-check 'heat 'half-line bt (kern 'x 'xi) k) #t)))
              (cond ((or (equal? v #f) (equal? nv #f)) (ch-fail "ответ построен, но самопроверка не прошла: ответ не выдаётся"))
                    ((not (member? v '(#t numeric partial))) (ch-fail "ответ построен, но проверить его не удалось: ответ не выдаётся"))
                    (else
                     (begin
                       (if (step-log-enabled?)
                           (if (pde-zero? gpart)
                               (record-step 'pde-green "Функция Грина"
                                            "тепло на полупрямой: G = K(x − ξ) ∓ K(x + ξ) (нечётное/чётное продолжение), u = ∫₀^∞ G(x, ξ, t) f(ξ) dξ"
                                            eq ans-s 'main)
                               (record-step 'pde-green "Функция Грина"
                                            "тепло на полупрямой: G = K(x − ξ) ∓ K(x + ξ) (нечётное/чётное продолжение), u = ∫₀^∞ G(x, ξ, t) f(ξ) dξ; краевое данное g(t): интеграл Дюамеля ∫₀^t g(τ)·x/(2√(πk)(t − τ)^{3/2})·e^{−x²/(4k(t − τ))} dτ (особенность при τ → t подавлена экспонентой)"
                                            eq ans-s 'main)))
                       (pde-solution (if delta 'closed 'integral) (list (list '= uv ans-s)) '() '() '() '() '() 'ok 'green
                                     (if delta 'partial v) :class cls))))))))))))

(define (grn-run eq uv cls pc dom opts conds)
  (vset! ch-notes 0 '())
  (let ((pat (pde-field cls :pattern)))
    (cond ((and (equal? pat 'poisson) (equal? (pde-field cls :coords) 'cartesian)) (grn-points eq uv cls pc dom opts conds))
          ((and (equal? pat 'heat) (= (length (cdr uv)) 2)) (grn-heat-half eq uv cls pc dom opts conds))
          (else (ch-fail "функция Грина: поддержаны точечные источники Пуассона (ℝ², ℝ³) и тепло на полупрямой с нулевым краевым условием")))))

(pde-hooks 'put 'green (lambda (eq uv cls pc dom opts conds) (ch-guard (lambda () (grn-run eq uv cls pc dom opts conds)))))

; ---------- сертификат ответа-интеграла по полупрямой ∫₀^∞ H ds ----------

; начальное условие u(x, ε) → f(x) при ε → 0: |u(ε) − f| при ε = 0,05 и 0,005
(define (grn-cond-ic c H sv uv heads dom)
  (let* ((b (car (caddr c))) (v (car b)) (v0 (pde-num (cadr b) '())) (rhs (cadddr c)) (vars (cdr uv))
         (xvar (car (filter (lambda (z) (not (equal? z v))) vars))))
    (if (not v0)
        'unknown
        (let loop ((k 0) (zeros 0) (bad #f))
          (if (= k 2)
              (cond (bad #f) ((> zeros 0) 'numeric) (else 'unknown))
              (let* ((syms (pde-union (const-free-syms (list '+ H rhs)) (pde-dom-syms dom)))
                     (base (filter (lambda (r) (not (equal? (car r) sv))) (pde-sample-rules syms vars dom k)))
                     (rules-at (lambda (eps) (cons (list v (+ v0 (* eps (pde-approach-dir v v0 dom))))
                                                   (filter (lambda (r) (not (equal? (car r) v))) base))))
                     (Hr (pde-test-subst H heads k)) (fr (pde-test-subst rhs heads k))
                     (tg (pde-num fr (rules-at 0.0)))
                     (r-at (lambda (eps) (let ((u (try (grn-quad Hr sv 0.0 'inf (rules-at eps)) (lambda (er) #f))))
                                           (and u tg (abs (- u tg))))))
                     (r1 (r-at 0.05)) (r2 (r-at 0.005)))
                (cond ((not (and r1 r2)) (loop (+ k 1) zeros bad))
                      ((and (<= r2 (+ (* 0.3 r1) 1e-7)) (< r2 (* 0.05 (+ 1 (abs tg))))) (loop (+ k 1) (+ zeros 1) bad))
                      ((and (> r2 (* 0.02 (+ 1 (abs tg)))) (> r2 (* 0.5 r1))) (loop (+ k 1) zeros #t))
                      (else (loop (+ k 1) zeros bad)))))))))

; → (вердикт остаток ((условие вердикт) …)) для ответа (integrate H s 0 inf)
(define (grn-half-integral-parts eq rhs uv pc dom conds)
  (try
   (let* ((vars (cdr uv)) (H (nth rhs 1)) (sv (nth rhs 2))
          (neq (pde-normalize (pde-prep eq uv)))
          (heads (foldl (lambda (a z) (pde-heads z a uv)) '() (list neq H)))
          (nb (lambda (c) (not (and (pair? c) (equal? (car c) 'bounded)))))
          (pc1 (filter (lambda (c) (not (and c (equal? (car c) 'bounded)))) pc)))
     (pde-quiet
      (lambda ()
        (let* ((ev (pde-verdict (lambda (repl) (pde-subst (repl neq) uv (repl H))) heads vars dom))
               (rs (map (lambda (c)
                          (cond ((not c) 'unknown)
                                ((grn-cond-time? c uv neq) (grn-cond-ic c H sv uv heads dom))
                                (else (pde-check-condition c H uv heads dom))))
                        pc1)))
          (list (pdt-integral-combine ev rs) #f (map2 list (filter nb conds) rs))))))
   (lambda (er) (list 'unknown #f '()))))

(pde-hooks 'put 'half-integral-check grn-half-integral-parts)
(pde-hooks 'put 'point-flux grn-point-flux)

; ---------- сертификат: интеграл Дюамеля ∫₀^t g(τ)·K(x, t − τ) dτ (+ интеграл по ξ) на полупрямой ----------

; ∫_a^b H dsv, b — число: панели сгущаются к верхнему концу (ядро x/(t − τ)^{3/2}·e^{−x²/(4k(t − τ))} сосредоточено у τ = t); хвост 2^{-22} длины отброшен
(define (grn-quad-tail H sv a b rules)
  (let* ((H0 (subst rules H))
         (f (lambda (s) (let ((v (eval-num (subst (list (list sv s)) H0)))) (if (number? v) v (error "quad: не число")))))
         (w (- b a)) (L 22))
    (let loop ((j 0) (acc 0.0))
      (if (= j L)
          acc
          (let* ((lo (- b (/ w (^ 2 j)))) (hi (- b (/ w (^ 2 (+ j 1))))) (whole (pdt-gl f lo hi)))
            (loop (+ j 1) (+ acc (pdt-adapt f lo hi whole 1e-10 4))))))))

; частное решение: части (вид H s): вид f — ∫₀^∞ H ds, g — ∫₀^t H ds → u(x, t) в точке или #f
(define (grn-duh-u parts rules xv tv xval tval)
  (let ((rl (cons (list xv xval) (cons (list tv tval) (filter (lambda (r) (not (member? (car r) (list xv tv)))) rules)))))
    (foldl (lambda (acc p)
             (and acc
                  (let ((v (try (cond ((equal? (car p) 'f) (grn-quad (nth p 1) (nth p 2) 0.0 'inf rl))
                                      ((equal? (car p) 'c) (let ((z (eval-num (subst rl (nth p 1))))) (if (number? z) z (error "не число"))))
                                      (else (grn-quad-tail (nth p 1) (nth p 2) 0.0 tval rl)))
                                (lambda (e) #f))))
                    (and v (+ acc v)))))
           0.0 parts)))

; условие в точке x = 0 или t = 0: |u(ε) − данные| при ε = 0,05 и 0,005
(define (grn-duh-cond c parts uv heads dom)
  (let* ((b (car (caddr c))) (v (car b)) (v0 (pde-num (cadr b) '())) (rhs (cadddr c)) (vars (cdr uv)) (xv (car vars)) (tv (cadr vars)))
    (if (not v0)
        'unknown
        (let loop ((k 0) (zeros 0) (bad #f))
          (if (= k 2)
              (cond (bad #f) ((> zeros 0) 'numeric) (else 'unknown))
              (let* ((syms (pde-union (const-free-syms (cons '+ (cons rhs (map (lambda (p) (nth p 1)) parts)))) (pde-dom-syms dom)))
                     (base (filter (lambda (r) (not (member? (car r) (map (lambda (p) (nth p 2)) parts)))) (pde-sample-rules syms vars dom k)))
                     (pt (lambda (eps) (let ((val (+ v0 eps)))
                                         (list (if (equal? v xv) val (cadr (assoc xv base))) (if (equal? v tv) val (cadr (assoc tv base)))))))
                     (parts-k (map (lambda (p) (list (car p) (pde-test-subst (nth p 1) heads k) (nth p 2))) parts))
                     (fr (pde-test-subst rhs heads k))
                     (tg (pde-num fr (cons (list v v0) (filter (lambda (r) (not (equal? (car r) v))) base))))
                     (r-at (lambda (eps) (let* ((p (pt eps)) (u (grn-duh-u parts-k base xv tv (car p) (cadr p))))
                                           (and u tg (abs (- u tg))))))
                     (r1 (r-at 0.05)) (r2 (r-at 0.005)))
                (cond ((not (and r1 r2)) (loop (+ k 1) zeros bad))
                      ((and (<= r2 (+ (* 0.3 r1) 1e-7)) (< r2 (* 0.05 (+ 1 (abs tg))))) (loop (+ k 1) (+ zeros 1) bad))
                      ((and (> r2 (* 0.02 (+ 1 (abs tg)))) (> r2 (* 0.5 r1))) (loop (+ k 1) zeros #t))
                      (else (loop (+ k 1) zeros bad)))))))))

; → (вердикт остаток ((условие вердикт) …)) для ответа (+ (integrate H ξ 0 inf) (integrate H τ 0 t))
(define (grn-duhamel-parts eq rhs uv pc dom conds)
  (try
   (let* ((vars (cdr uv)) (xv (car vars)) (tv (cadr vars))
          (ss (if (and (pair? rhs) (equal? (car rhs) '+)) (cdr rhs) (list rhs)))
          (parts (map (lambda (s)
                        (if (and (pair? s) (equal? (car s) 'integrate))
                            (and (= (length s) 5) (equal? (nth s 3) 0)
                                 (cond ((equal? (pde-inf-sign (nth s 4)) 1) (list 'f (nth s 1) (nth s 2)))
                                       ((equal? (nth s 4) tv) (list 'g (nth s 1) (nth s 2)))
                                       (else #f)))
                            (and (not (pde-has? s 'integrate)) (list 'c s #f))))
                      ss))
          (neq (pde-normalize (pde-prep eq uv)))
          (pc1 (filter (lambda (c) (not (and c (equal? (car c) 'bounded)))) pc)))
     (if (member? #f parts)
         (list 'unknown #f '())
         (let ((heads (foldl (lambda (a z) (pde-heads z a uv)) '() (cons neq (map (lambda (p) (nth p 1)) parts)))))
           (pde-quiet
            (lambda ()
              (let* ((evs (map (lambda (p) (pde-verdict (lambda (repl) (pde-subst (repl neq) uv (repl (nth p 1)))) heads vars dom)) parts))
                     (rs (map (lambda (c)
                                (cond ((not c) 'unknown)
                                      ((and (equal? (car c) 'eq) (equal? (cadr c) uv) (= (length (caddr c)) 1)
                                            (member? (car (car (caddr c))) vars))
                                       (grn-duh-cond c parts uv heads dom))
                                      (else 'unknown)))
                              pc1)))
                (list (pdt-integral-combine (pde-combine evs) rs) #f (map2 list (filter (lambda (c) (not (and (pair? c) (equal? (car c) 'bounded)))) conds) rs))))))))
   (lambda (er) (list 'unknown #f '()))))

(pde-hooks 'put 'duhamel-check grn-duhamel-parts)

; ---------- pdsolve: краевая задача −(p u′)′ + q u = f на отрезке (одна переменная) ----------

; ex — линейная комбинация (u x) и (diff (u x) x): (c0 c1) | #f
(define (grn-lin-bc ex uv x)
  (let* ((nodes (pde-nodes ex (car uv) (cdr uv) '()))
         (syms (pde-fresh-syms (length nodes)))
         (exs (pde-sub-nodes ex nodes syms))
         (idx (map (lambda (nd) (pde-node-index nd (car uv) (cdr uv))) nodes)))
    (and (pair? nodes) (every? (lambda (i) (member? i '((0) (1)))) idx)
         (let ((cf (lambda (i)
                     (let ((p (pde-pos i idx))) (if p (simplify (diff (nth syms p) exs)) 0)))))
           (let ((c0 (cf '(0))) (c1 (cf '(1))))
             (and (not (pde-has? c0 (car uv))) (not (pde-has? c1 (car uv)))
                  (pde-zero? (simplify (- exs (+ (* c0 (if (pde-pos '(0) idx) (nth syms (pde-pos '(0) idx)) 0))
                                                  (* c1 (if (pde-pos '(1) idx) (nth syms (pde-pos '(1) idx)) 0))))))
                  (list c0 c1)))))))

(define (grn-bc-name pr)
  (cond ((and (equal? (car pr) 1) (equal? (cadr pr) 0)) 'dirichlet)
        ((and (equal? (car pr) 0) (equal? (cadr pr) 1)) 'neumann)
        (else (list 'robin (car pr) (cadr pr)))))

(define (grn-bvp eq uv args)
  (try
   (let* ((u (car uv)) (x (cadr uv)) (vars (cdr uv))
          (sp (pde-split-args args vars))
          (dom (cadr sp)) (conds (car sp))
          (pc (pde-parse-conds conds uv))
          (ent (if (null? dom) #f (car dom))))
     (cond
       ((not ent) (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'none 'none :comment "краевая задача: нужен отрезок [x, a, b]"))
       ((any? (lambda (c) (not c)) pc)
        (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'none 'none :comment "не распознанное условие (ожидается u(a) = g или u_x(b) = g, возможно, линейная комбинация)"))
       (else
        (let* ((a (cadr ent)) (b (caddr ent))
               (N (pde-normalize (pde-prep eq uv)))
               (nodes (pde-nodes N u vars '()))
               (syms (pde-fresh-syms (length nodes)))
               (Ns (pde-sub-nodes N nodes syms))
               (co (lambda (i) (let ((p (pde-pos i (map (lambda (nd) (pde-node-index nd u vars)) nodes))))
                                 (if p (simplify (diff (nth syms p) Ns)) 0))))
               (a2 (co '(2))) (a1 (co '(1))) (a0 (co '(0)))
               (bb (simplify (subst (map (lambda (s) (list s 0)) syms) Ns))))
          (cond
            ((or (any? (lambda (nd) (not (member? (pde-node-index nd u vars) '((0) (1) (2))))) nodes)
                 (any? (lambda (z) (pde-has? z (list u x))) (list a2 a1 a0 bb)))
             (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'none 'none :comment "краевая задача: линейное уравнение второго порядка по u, u′, u″"))
            ((pde-zero? a2) (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'none 'none :comment "краевая задача: нет второй производной"))
            ((not (pde-zero? (simplify (- a1 (diff x a2)))))
             (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'none 'none :comment "краевая задача: уравнение не в самосопряжённой форме −(p u′)′ + q u = f (коэффициент при u′ ≠ производная коэффициента при u″)"))
            (else
             (let* ((p (simplify (* -1 a2))) (q a0) (f (simplify (* -1 bb)))
                    (at-end (lambda (pt)
                              (filter (lambda (c) (and (equal? (car c) 'eq) (= (length (caddr c)) 1)
                                                       (pde-zero? (simplify (- (cadr (car (caddr c))) pt)))))
                                      pc)))
                    (la (at-end a)) (lb (at-end b)))
               (if (not (and (= (length la) 1) (= (length lb) 1) (equal? (length pc) 2)))
                   (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'none 'none :comment "краевая задача: ровно по одному условию на каждом конце отрезка")
                   (let* ((pa (grn-lin-bc (cadr (car la)) uv x)) (pb (grn-lin-bc (cadr (car lb)) uv x)))
                     (if (not (and pa pb))
                         (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'none 'none :comment "краевое условие: линейная комбинация u и u′ с постоянными коэффициентами")
                         (green-solve-sl p q f (list x a b) (grn-bc-name pa) (grn-bc-name pb)
                                         :values (list (cadddr (car la)) (cadddr (car lb))))))))))))))
   (lambda (er) (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'none 'none :comment (string-append "краевая задача: " (error-message er))))))

(pde-hooks 'put 'green-bvp grn-bvp)
