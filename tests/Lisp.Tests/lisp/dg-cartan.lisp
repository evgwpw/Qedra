; dg-cartan.lisp — тесты шагов DG.2.0 и DG.2.1: тензор Вейля (lib/curvature.lisp: weyl, weyl-square, weyl-check),
; ортонормированные реперы и структурные уравнения Картана (lib/cartan.lisp).
; Перекрёстные сертификаты: Вейль бесследов, равен нулю у конформно плоских метрик, у Шварцшильда C² = K, у Райсснера — Нордстрёма
; C² = 48(m r − q²)²/r⁸ (тип D); Картан: Ω в координатах = riemann покомпонентно, первое структурное уравнение, Бьянки.

(define dc-s2 '((1 0) (0 (^ (sin th) 2))))
(define dc-s2x '(th ph))
(define dc-s3 '((1 0 0) (0 (^ (sin chi) 2) 0) (0 0 (* (^ (sin chi) 2) (^ (sin th) 2)))))
(define dc-s3x '(chi th ph))
(define dc-s4 '((1 0 0 0) (0 (^ (sin a) 2) 0 0) (0 0 (* (^ (sin a) 2) (^ (sin b) 2)) 0)
                (0 0 0 (* (^ (sin a) 2) (^ (sin b) 2) (^ (sin c) 2)))))
(define dc-s4x '(a b c d))
(define dc-f '(+ 1 (* -2 m (^ r -1))))
(define dc-sch (list (list (list '* -1 dc-f) 0 0 0) (list 0 (list '^ dc-f -1) 0 0)
                     (list 0 0 '(^ r 2) 0) (list 0 0 0 '(* (^ r 2) (^ (sin th) 2)))))
(define dc-schx '(t r th ph))
(define dc-fq '(+ 1 (* -2 m (^ r -1)) (* q q (^ r -2))))
(define dc-rn (list (list (list '* -1 dc-fq) 0 0 0) (list 0 (list '^ dc-fq -1) 0 0)
                    (list 0 0 '(^ r 2) 0) (list 0 0 0 '(* (^ r 2) (^ (sin th) 2)))))
; FRW: −dt² + a(t)² dΣ², Σ — плоское пространство, S³ (k = 1)
(define dc-frw0 '((-1 0 0 0) (0 (^ (a t) 2) 0 0) (0 0 (^ (a t) 2) 0) (0 0 0 (^ (a t) 2))))
(define dc-frw1 '((-1 0 0 0) (0 (^ (a t) 2) 0 0) (0 0 (* (^ (a t) 2) (^ (sin chi) 2)) 0)
                  (0 0 0 (* (^ (a t) 2) (^ (sin chi) 2) (^ (sin th) 2)))))
(define dc-frw0x '(t x y z))
(define dc-frw1x '(t chi th ph))

(define (dc-zero? e) (equal? (curvature-normalize e) 0))
(define (dc-all-zero? t) (every? dc-zero? (vector->list (tensor-data t))))
(define (dc-msg thunk) (try (begin (thunk) "") (lambda (e) (error-message e))))
(define (dc-mat->exprs m) (map (lambda (r) (map form->expr r)) m))

; положительный (стандартный) корепер Шварцшильда: e^t = √f dt, e^r = dr/√f, e^θ = r dθ, e^φ = r sin θ dφ
(define dc-sch-rows (list (list '(^ (+ 1 (* -2 m (^ r -1))) 1/2) 0 0 0) (list 0 '(^ (+ 1 (* -2 m (^ r -1))) -1/2) 0 0)
                          (list 0 0 'r 0) (list 0 0 0 '(* r (sin th)))))

; ---------- DG.2.0: тензор Вейля ----------

(deftest "weyl: размерность 3 — тождественный ноль (S³ и вилка dχ² + sin²χ dθ² + e^x dφ²)"
  (assert-true (dc-all-zero? (weyl dc-s3 dc-s3x)))
  (assert-true (dc-all-zero? (weyl '((1 0 0) (0 (^ x 2) 0) (0 0 (exp y))) '(x y z))))
  (assert-true (weyl-check dc-s3 dc-s3x (weyl dc-s3 dc-s3x))))

(deftest "weyl: размерность 2 и 1 — ошибка (тензора Вейля нет)"
  (assert-true (string-contains? (dc-msg (lambda () (weyl dc-s2 dc-s2x))) "размерность ≥ 3")))

(deftest "weyl: FRW (k = 0 и k = 1, a(t) — неизвестная функция) — конформно плоские, C = 0"
  (assert-true (dc-all-zero? (weyl dc-frw0 dc-frw0x)))
  (assert-equal (dc-zero? (weyl-square dc-frw0 dc-frw0x)) #t))

(deftest "weyl: g = φ(x, y)·δ (n = 4) — C = 0, а Риччи ≠ 0"
  (let ((g (map (lambda (i) (map (lambda (j) (if (= i j) '(+ 1 (^ x 2) (^ y 2)) 0)) (range 4))) (range 4))))
    (assert-true (dc-all-zero? (weyl g '(x y z w))))
    (assert-true (not (dc-all-zero? (ricci g '(x y z w)))))))

(deftest "weyl: Шварцшильд — C = R_{abcd} (Риччи-плоское), C² = K = 48m²/r⁶, бесследов"
  (let ((w (weyl dc-sch dc-schx)) (r (riemann-lower dc-sch dc-schx)))
    (assert-true (every? dc-zero? (map2 (lambda (a b) (list '+ a (list '* -1 b)))
                                        (vector->list (tensor-data w)) (vector->list (tensor-data r)))))
    (assert-true (dc-zero? (list '+ (weyl-square dc-sch dc-schx) (list '* -48 '(^ m 2) '(^ r -6)))))
    (assert-true (dc-zero? (list '+ (weyl-square dc-sch dc-schx) (list '* -1 (kretschmann dc-sch dc-schx)))))
    (assert-true (weyl-check dc-sch dc-schx w))))

(deftest "weyl: Райсснер — Нордстрём (Риччи ≠ 0, C ≠ 0): C² = 48(m r − q²)²/r⁸, K ≠ C²"
  (let ((sq (weyl-square dc-rn dc-schx)))
    (assert-true (dc-zero? (list '+ sq (list '* -48 '(^ (+ (* m r) (* -1 q q)) 2) '(^ r -8)))))
    (assert-true (not (dc-all-zero? (ricci dc-rn dc-schx))))
    (assert-true (not (dc-all-zero? (weyl dc-rn dc-schx))))
    (assert-true (not (dc-zero? (list '+ sq (list '* -1 (kretschmann dc-rn dc-schx))))))
    (assert-true (weyl-check dc-rn dc-schx (weyl dc-rn dc-schx)))))

(deftest "weyl-check: подделки → #f (Риман вместо Вейля, изменённая компонента)"
  (let* ((w (weyl dc-rn dc-schx)) (flat (vector->list (tensor-data w))))
    ; Риман не бесследов, когда Риччи ≠ 0
    (assert-equal (weyl-check dc-rn dc-schx (riemann-lower dc-rn dc-schx)) #f)
    ; одна компонента C_{0101} + 1/r⁴
    (assert-equal (weyl-check dc-rn dc-schx
                              (append (take flat 5) (list (list '+ (nth flat 5) '(^ r -4))) (drop flat 6)))
                  #f)))

(deftest "weyl-check: Вейль без члена с R (S⁴, R = 12) → #f; настоящий — #t"
  (let* ((n 4) (gl dc-s4) (rl (riemann-lower dc-s4 dc-s4x)) (ric (ricci dc-s4 dc-s4x))
         (fake (map (lambda (a)
                      (map (lambda (b)
                             (map (lambda (c)
                                    (map (lambda (d)
                                           ; C' = R − (g_ac R_bd − g_ad R_bc − g_bc R_ad + g_bd R_ac)/(n−2): без члена с R
                                           (curvature-normalize
                                            (list '+ (tref rl a b c d)
                                                  (list '* -1/2
                                                        (list '+
                                                              (list '* (nth (nth gl a) c) (tref ric b d))
                                                              (list '* -1 (nth (nth gl a) d) (tref ric b c))
                                                              (list '* -1 (nth (nth gl b) c) (tref ric a d))
                                                              (list '* (nth (nth gl b) d) (tref ric a c)))))))
                                         (range n)))
                                  (range n)))
                           (range n)))
                    (range n))))
    (assert-equal (weyl-check dc-s4 dc-s4x fake) #f)
    (assert-true (weyl-check dc-s4 dc-s4x (weyl dc-s4 dc-s4x)))
    (assert-true (dc-all-zero? (weyl dc-s4 dc-s4x)))))

; ---------- DG.2.1: репер и структурные уравнения Картана ----------

(deftest "корепер: S² — e^θ = dθ, e^φ = sin θ dφ, η = (1 1); неортонормированный и вырожденный корепер — ошибка"
  (let ((cf (coframe-diagonal dc-s2 dc-s2x)))
    (assert-equal (coframe-signature cf) '(1 1))
    (assert-equal (map form->expr (coframe-forms cf)) '(dth (* (sin th) dph)))
    (assert-true (string-contains? (dc-msg (lambda () (make-coframe dc-s2 dc-s2x '((1 0) (0 1))))) "не ортонормирован"))
    (assert-error (make-coframe dc-s2 dc-s2x '((1 0) (0 0))))
    (assert-true (string-contains? (dc-msg (lambda () (coframe-diagonal '((1 x) (x 1)) '(x y)))) "не диагональна"))))

(deftest "корепер: лоренцева сигнатура η = (−1 1 1 1) у Шварцшильда, плоского FRW"
  (assert-equal (coframe-signature (coframe-diagonal dc-sch dc-schx '(-1 1 1 1))) '(-1 1 1 1))
  (assert-equal (coframe-signature (make-coframe dc-sch dc-schx dc-sch-rows)) '(-1 1 1 1))
  (assert-equal (coframe-signature (coframe-diagonal dc-frw0 dc-frw0x '(-1 1 1 1))) '(-1 1 1 1)))

(deftest "Картан: S² — ω^θ_φ = −cos θ dφ, Ω^θ_φ = sin θ dθ∧dφ = e^θ∧e^φ, R^θ_{φθφ} = 1"
  (let* ((cf (coframe-diagonal dc-s2 dc-s2x)) (om (cartan-connection cf)) (Om (cartan-curvature cf)))
    (assert-equal (dc-mat->exprs om) '((0 (* -1 (cos th) dph)) ((* (cos th) dph) 0)))
    (assert-equal (dc-mat->exprs Om) '((0 (* (sin th) (wedge dth dph))) ((* -1 (sin th) (wedge dth dph)) 0)))
    (assert-equal (tensor->list (riemann-frame cf)) '((((0 0) (0 0)) ((0 1) (-1 0))) (((0 -1) (1 0)) ((0 0) (0 0)))))
    (assert-true (cartan-check cf))
    (assert-equal (curvature-check dc-s2 dc-s2x 'riemann (riemann-from-cartan cf)) 'verified)))

(deftest "Картан: S³ — R^a_{bcd} = δ^a_c δ_{bd} − δ^a_d δ_{bc} в репере, ω антисимметрична, Бьянки"
  (let* ((cf (coframe-diagonal dc-s3 dc-s3x)) (rf (riemann-frame cf)))
    (assert-true (every? (lambda (a) (every? (lambda (b) (every? (lambda (c) (every? (lambda (d)
                                       (= (tref rf a b c d)
                                          (- (if (= a c) (if (= b d) 1 0) 0) (if (= a d) (if (= b c) 1 0) 0))))
                                     (range 3))) (range 3))) (range 3))) (range 3)))
    (assert-true (cartan-check cf))
    (assert-equal (curvature-check dc-s3 dc-s3x 'riemann (riemann-from-cartan cf)) 'verified)))

(deftest "Картан: плоскость в полярных координатах и ℝ³ в сферических — ω ≠ 0, Ω = 0"
  (let* ((cf (coframe-diagonal '((1 0) (0 (^ r 2))) '(r ph))) (om (cartan-connection cf)))
    (assert-equal (dc-mat->exprs om) '((0 (* -1 dph)) (dph 0)))
    (assert-equal (dc-mat->exprs (cartan-curvature cf)) '((0 0) (0 0)))
    (assert-true (cartan-check cf)))
  (let* ((cf (coframe-diagonal '((1 0 0) (0 (^ r 2) 0) (0 0 (* (^ r 2) (^ (sin th) 2)))) '(r th ph))))
    (assert-true (not (every? (lambda (r) (every? form-zero? r)) (cartan-connection cf))))
    (assert-true (every? (lambda (r) (every? form-zero? r)) (cartan-curvature cf)))
    (assert-true (cartan-check cf))))

(deftest "Картан: Шварцшильд, стандартный корепер — R^t_{rtr} = 2m/r³, R^θ_{φθφ} = 2m/r³, R^r_{θrθ} = −m/r³, совпадает с riemann"
  (let* ((cf (make-coframe dc-sch dc-schx dc-sch-rows)) (rf (riemann-frame cf)))
    (assert-true (dc-zero? (list '+ (tref rf 0 1 0 1) (list '* -2 'm '(^ r -3)))))
    (assert-true (dc-zero? (list '+ (tref rf 2 3 2 3) (list '* -2 'm '(^ r -3)))))
    (assert-true (dc-zero? (list '+ (tref rf 1 2 1 2) (list '* 1 'm '(^ r -3)))))
    (assert-true (cartan-check cf))
    (assert-equal (curvature-check dc-sch dc-schx 'riemann (riemann-from-cartan cf)) 'verified)))

(deftest "Картан: Шварцшильд, автоматический корепер coframe-diagonal (знаки заданы) — все проверки"
  (let ((cf (coframe-diagonal dc-sch dc-schx '(-1 1 1 1))))
    (assert-true (cartan-check cf))
    (assert-equal (curvature-check dc-sch dc-schx 'riemann (riemann-from-cartan cf)) 'verified)))

(deftest "Картан: Райсснер — Нордстрём — все проверки, Ω в координатах = riemann"
  (let ((cf (coframe-diagonal dc-rn dc-schx '(-1 1 1 1))))
    (assert-true (cartan-check cf))
    (assert-equal (curvature-check dc-rn dc-schx 'riemann (riemann-from-cartan cf)) 'verified)))

(deftest "Картан: FRW (k = 0 и k = 1), a(t) неизвестна — все проверки; R^x_{yxy} = ȧ²/a² (k = 0)"
  (let ((cf0 (coframe-diagonal dc-frw0 dc-frw0x '(-1 1 1 1))) (cf1 (coframe-diagonal dc-frw1 dc-frw1x '(-1 1 1 1))))
    (assert-true (cartan-check cf0))
    (assert-equal (curvature-check dc-frw0 dc-frw0x 'riemann (riemann-from-cartan cf0)) 'verified)
    (assert-true (cartan-check cf1))
    (assert-equal (curvature-check dc-frw1 dc-frw1x 'riemann (riemann-from-cartan cf1)) 'verified)))

(deftest "Картан: FRW, a(t) = t² — компоненты в репере: R^x_{yxy} = ȧ²/a² = 4/t², R^x_{txt} = ä/a = 2/t²"
  (let* ((g '((-1 0 0 0) (0 (^ t 4) 0 0) (0 0 (^ t 4) 0) (0 0 0 (^ t 4))))
         (cf (coframe-diagonal g '(t x y z))) (rf (riemann-frame cf)))
    (assert-true (dc-zero? (list '+ (tref rf 1 2 1 2) (list '* -4 '(^ t -2)))))
    (assert-true (dc-zero? (list '+ (tref rf 1 0 1 0) (list '* 2 '(^ t -2)))))
    (assert-true (cartan-check cf))))

(deftest "Картан: повёрнутый репер (угол φ) на S² — неортогональная E, R^θ_{φθφ} = 1 тот же, ω сдвинута на dφ"
  (let* ((rows (list (form '(+ (* (cos ph) dth) (* (sin ph) (sin th) dph)) dc-s2x)
                     (form '(+ (* -1 (sin ph) dth) (* (cos ph) (sin th) dph)) dc-s2x)))
         (cf (make-coframe dc-s2 dc-s2x rows)) (om (cartan-connection cf)))
    (assert-equal (coframe-signature cf) '(1 1))
    (assert-true (dc-zero? (list '+ (tref (riemann-frame cf) 0 1 0 1) -1)))
    (assert-true (cartan-check cf))
    (assert-equal (curvature-check dc-s2 dc-s2x 'riemann (riemann-from-cartan cf)) 'verified)))

; ---------- подделки ----------

(deftest "подделки Картана: ω с обратным знаком, несимметричная ω, Ω без ω∧ω, Ω не из ω, Бьянки"
  (let* ((cf (coframe-diagonal dc-s3 dc-s3x)) (om (cartan-connection cf)) (Om (cartan-curvature cf))
         (n 3)
         (neg-om (map (lambda (r) (map form-neg r)) om))
         ; ω^a_b без антисимметрии: ω^2_1 := ω^1_2
         (sym-om (map (lambda (a) (map (lambda (b) (if (and (= a 1) (= b 0)) (nth (nth om 0) 1) (nth (nth om a) b))) (range n))) (range n)))
         ; Ω = dω без ω∧ω
         (no-quad (map (lambda (r) (map form-d r)) om))
         ; Ω с переставленными строками
         (swapped (list (nth Om 1) (nth Om 0) (nth Om 2))))
    (assert-true (cartan-structure-check cf om))
    (assert-equal (cartan-structure-check cf neg-om) #f)
    (assert-equal (cartan-structure-check cf sym-om) #f)
    (assert-true (cartan-curvature-check cf om Om))
    (assert-equal (cartan-curvature-check cf om no-quad) #f)
    (assert-equal (cartan-curvature-check cf neg-om Om) #f)
    (assert-equal (cartan-curvature-check cf om swapped) #f)
    (assert-true (cartan-bianchi-check cf om Om))
    (assert-equal (cartan-bianchi-check cf om swapped) #f)
    (assert-equal (cartan-bianchi-check cf om no-quad) #f)))

(deftest "подделки Картана: Шварцшильд — ω с одним изменённым коэффициентом и Ω без ω∧ω"
  (let* ((cf (make-coframe dc-sch dc-schx dc-sch-rows)) (om (cartan-connection cf)) (Om (cartan-curvature cf))
         (no-quad (map (lambda (r) (map form-d r)) om))
         (bad-om (map (lambda (a)
                        (map (lambda (b)
                               (if (and (= a 2) (= b 3)) (form-scale 2 (nth (nth om 2) 3)) (nth (nth om a) b)))
                             (range 4)))
                      (range 4))))
    (assert-equal (cartan-structure-check cf bad-om) #f)
    (assert-equal (cartan-curvature-check cf om no-quad) #f)
    (assert-true (cartan-curvature-check cf om Om))))
