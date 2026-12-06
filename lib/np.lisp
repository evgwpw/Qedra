; np.lisp — Шаг DG.2.2: формализм Ньюмена — Пенроуза (изотропная тетрада, спиновые коэффициенты, Ψ, Φ, Λ, I, J, тип Петрова).
;
; Соглашения (одно, второго нет), согласованы с curvature.lisp (MTW / Wald; у сферы R > 0) и cartan.lisp:
;   сигнатура (−, +, +, +);  l·n = −1,  m·m̄ = +1,  остальные скалярные произведения 0;  m̄ — комплексное сопряжение m
;   (все символы координат и параметров считаются вещественными: сопряжение = подстановка %i → −%i);
;   тетрада — четыре вектора в координатах (контравариантные компоненты), индексы 0..3 = l, n, m, m̄.
;   D = l^μ∂_μ, Δ = n^μ∂_μ, δ = m^μ∂_μ, δ̄ = m̄^μ∂_μ.
; Спиновые коэффициенты — стандартные определения NP, записанные для метрики −g (там сигнатура (+,−,−,−), l·n = 1, m·m̄ = −1);
; через d(A,B;C) = g(Z_A, ∇_{Z_C} Z_B):
;   κ = −d(m,l;l), σ = −d(m,l;m), ρ = −d(m,l;m̄), τ = −d(m,l;n), ν = d(m̄,n;n), λ = d(m̄,n;m̄), μ = d(m̄,n;m), π = d(m̄,n;l),
;   ε = −½(d(n,l;l) − d(m̄,m;l)), γ = −½(d(n,l;n) − d(m̄,m;n)), α = −½(d(n,l;m̄) − d(m̄,m;m̄)), β = −½(d(n,l;m) − d(m̄,m;m)).
; Скаляры Вейля (по тензору Вейля, curvature::weyl, C_{abcd} — все индексы внизу):
;   Ψ0 = C(l,m,l,m), Ψ1 = C(l,n,l,m), Ψ2 = C(l,m,m̄,n), Ψ3 = C(l,n,m̄,n), Ψ4 = C(n,m̄,n,m̄).
; Скаляры Риччи: Φ00 = ½R(l,l), Φ01 = ½R(l,m), Φ02 = ½R(m,m), Φ10 = ½R(l,m̄), Φ11 = ¼(R(l,n) + R(m,m̄)), Φ12 = ½R(n,m),
;   Φ20 = ½R(m̄,m̄), Φ21 = ½R(n,m̄), Φ22 = ½R(n,n);  Λ = R/24 (R — скаляр Риччи в соглашении MTW).
; Две дороги к спиновым коэффициентам: основная — ковариантные производные векторов тетрады в координатах (Γ из curvature);
; вторая (np-spin-from-cartan) — связность Картана репера, из которого тетрада построена стандартной комбинацией.
; Ψ — третьей дорогой (np-psi-from-spin) — из уравнений Ньюмена — Пенроуза по спиновым коэффициентам; np-check сверяет все три.

(module np
  (export make-np-tetrad np-tetrad-from-coframe np-tetrad? np-tetrad-vectors np-tetrad-check np-conj
          np-spin-coefficients np-spin-from-cartan np-spin np-spin-check
          np-weyl-scalars np-ricci-scalars np-lambda np-psi-from-spin np-psi-check
          np-invariants np-petrov-type np-petrov np-residuals np-check np-zero-status))

; ---------- нормализация и сопряжение ----------

(define (np-norm e) (if (pair? e) (cartan::crt-norm e) e))

; комплексное сопряжение при вещественных символах
(define (np-conj e)
  (cond ((number? e) e)
        ((equal? e '%i) (list '* -1 '%i))
        ((not (pair? e)) e)
        (else (np-norm (subst '(%i (* -1 %i)) e)))))

(define (np-sum ts)
  (let ((xs (filter (lambda (t) (not (equal? t 0))) ts)))
    (cond ((null? xs) 0) ((null? (cdr xs)) (car xs)) (else (cons '+ xs)))))
(define (np-mul a b) (if (or (equal? a 0) (equal? b 0)) 0 (list '* a b)))
(define (np-neg e) (cond ((equal? e 0) 0) ((number? e) (- e)) (else (list '* -1 e))))
(define (np-nneg e) (np-norm (np-neg e)))
(define (np-at m i j) (nth (nth m i) j))
(define (np-list x) (if (tensor? x) (tensor->list x) x))

; ---------- тетрада ----------

; #(np-tetrad xs g gl l n m mb): g — метрика как дана, gl — вложенный список
(define (np-tetrad? x) (and (vector? x) (= (vlength x) 8) (equal? (vref x 0) 'np-tetrad)))
(define (np-xs t) (vref t 1))
(define (np-g t) (vref t 2))
(define (np-gl t) (vref t 3))
(define (np-tetrad-vectors t) (list (vref t 4) (vref t 5) (vref t 6) (vref t 7)))
(define (np-vec t i) (vref t (+ 4 i)))

(define (np-dot gl u v)
  (let ((n (length u)))
    (np-norm (np-sum (append-map (lambda (i)
                                   (if (equal? (nth u i) 0) '()
                                       (map (lambda (j) (np-mul (np-at gl i j) (np-mul (nth u i) (nth v j)))) (range n))))
                                 (range n))))))

; ожидаемая таблица скалярных произведений: l·n = −1, m·m̄ = 1, остальные 0
(define (np-expected a b)
  (cond ((or (and (= a 0) (= b 1)) (and (= a 1) (= b 0))) -1)
        ((or (and (= a 2) (= b 3)) (and (= a 3) (= b 2))) 1)
        (else 0)))

(define (np-vectors-ok? gl vs)
  (every? (lambda (a)
            (every? (lambda (b) (equal? (np-dot gl (nth vs a) (nth vs b)) (np-expected a b))) (range 4)))
          (range 4)))

(define (np-prep-input g xs l n m)
  (let* ((xs (np-list xs)) (nn (length xs)) (gl (map (lambda (r) (map np-norm r)) (np-list g)))
         (vs (map (lambda (v) (map np-norm (np-list v))) (list l n m))))
    (cond ((not (and (list? xs) (= nn 4) (every? symbol? xs)))
           (error "np: координаты — список из четырёх символов (лоренцева метрика, n = 4)"))
          ((not (and (= (length gl) nn) (every? (lambda (r) (= (length r) nn)) gl)))
           (error "np: метрика — матрица 4×4"))
          ((not (every? (lambda (v) (= (length v) nn)) vs))
           (error "np: векторы тетрады — по четыре компоненты")))
    (list xs gl vs)))

; (np-tetrad-check g xs l n m) → #t, только если l, n, m, m̄ = сопр. m имеют скалярные произведения l·n = −1, m·m̄ = 1, остальные 0
(define (np-tetrad-check g xs l n m)
  (let* ((p (np-prep-input g xs l n m)) (vs (nth p 2)) (mb (map np-conj (nth vs 2))))
    (np-vectors-ok? (nth p 1) (list (car vs) (cadr vs) (caddr vs) mb))))

; (make-np-tetrad g xs l n m): m̄ вычисляется сопряжением; ненормированная тетрада — ошибка
(define (make-np-tetrad g xs l n m)
  (let* ((p (np-prep-input g xs l n m)) (gl (nth p 1)) (vs (nth p 2)) (mb (map np-conj (nth vs 2)))
         (all (list (car vs) (cadr vs) (caddr vs) mb)))
    (if (not (np-vectors-ok? gl all))
        (error "make-np-tetrad: тетрада не нормирована (нужно l·n = −1, m·m̄ = 1, остальные скалярные произведения 0)")
        (vector 'np-tetrad (car p) g gl (car all) (cadr all) (caddr all) (cadddr all)))))

; стандартная тетрада из ортонормированного репера лоренцевой сигнатуры (η = diag(−1, 1, 1, 1)):
; l = (e0 + e1)/√2, n = (e0 − e1)/√2, m = (e2 + i e3)/√2
(define (np-frame-vec cf a)
  (map (lambda (mu) (np-at (coframe-inverse cf) mu a)) (range 4)))
(define (np-comb cf coefs)
  (map (lambda (mu)
         (np-norm (np-sum (map (lambda (a) (np-mul (nth coefs a) (nth (np-frame-vec cf a) mu))) (range 4)))))
       (range 4)))
(define np-s (list '^ 2 -1/2))
(define (np-coframe-coefs)
  (list (list np-s np-s 0 0) (list np-s (np-neg np-s) 0 0)
        (list 0 0 np-s (list '* '%i np-s)) (list 0 0 np-s (list '* -1 '%i np-s))))

(define (np-tetrad-from-coframe cf)
  (let ((xs (coframe-xs-of cf)))
    (unless (and (= (length xs) 4) (equal? (coframe-signature cf) '(-1 1 1 1)))
      (error "np-tetrad-from-coframe: нужен репер размерности 4 сигнатуры (−, +, +, +) (e0 — времениподобный)"))
    (let* ((cs (np-coframe-coefs)) (vs (map (lambda (c) (np-comb cf c)) cs)))
      (make-np-tetrad (coframe-metric cf) xs (car vs) (cadr vs) (caddr vs)))))

(define (coframe-xs-of cf) (vref cf 1))
(define (coframe-metric cf) (vref cf 2))

; ---------- спиновые коэффициенты ----------

; ∇_ν Z_B^α, таблица [B][α][ν]
(define (np-dz t)
  (let* ((xs (np-xs t)) (gm (christoffel (np-g t) xs)))
    (map (lambda (b)
           (let ((z (np-vec t b)))
             (map (lambda (al)
                    (map (lambda (nu)
                           (np-norm (np-sum (cons (diff (nth xs nu) (nth z al))
                                                  (map (lambda (be) (np-mul (tref gm al nu be) (nth z be))) (range 4))))))
                         (range 4)))
                  (range 4))))
         (range 4))))

; d(A,B;C) = g(Z_A, ∇_{Z_C} Z_B) — функция по индексам тетрады (с кэшем)
(define (np-dir-fn t)
  (let* ((dz (np-dz t)) (gl (np-gl t)) (h (make-hash))
         (low (map (lambda (a) (map (lambda (al) (np-norm (np-sum (map (lambda (mu) (np-mul (np-at gl al mu) (nth (np-vec t a) mu))) (range 4)))))
                                    (range 4)))
                   (range 4))))
    (lambda (a b c)
      (let ((key (list a b c)))
        (if (hash-has? h key)
            (hash-ref h key)
            (let ((v (np-norm (np-sum (append-map
                                       (lambda (al)
                                         (map (lambda (nu)
                                                (np-mul (nth (nth low a) al)
                                                        (np-mul (nth (np-vec t c) nu) (np-at (nth dz b) al nu))))
                                              (range 4)))
                                       (range 4))))))
              (hash-set! h key v)
              v))))))

(define (np-half-diff x y) (np-norm (list '* -1/2 (list '+ x (np-neg y)))))

; индексы: 0 = l, 1 = n, 2 = m, 3 = m̄
(define (np-spin-from-dir d)
  (list (cons 'kappa (np-nneg (d 2 0 0))) (cons 'sigma (np-nneg (d 2 0 2))) (cons 'rho (np-nneg (d 2 0 3))) (cons 'tau (np-nneg (d 2 0 1)))
        (cons 'nu (d 3 1 1)) (cons 'lambda (d 3 1 3)) (cons 'mu (d 3 1 2)) (cons 'pi (d 3 1 0))
        (cons 'epsilon (np-half-diff (d 1 0 0) (d 3 2 0))) (cons 'gamma (np-half-diff (d 1 0 1) (d 3 2 1)))
        (cons 'alpha (np-half-diff (d 1 0 3) (d 3 2 3))) (cons 'beta (np-half-diff (d 1 0 2) (d 3 2 2)))))

; 12 спиновых коэффициентов: список пар (имя . значение), имена kappa sigma rho tau nu lambda mu pi epsilon gamma alpha beta
(define (np-spin-coefficients t) (np-spin-from-dir (np-dir-fn t)))

(define (np-spin al name)
  (let ((p (assoc name al)))
    (if p (cdr p) (error "np-spin: нет такого коэффициента" name))))

; вторая дорога: связность Картана репера cf; ∇_{e_c} e_b = ω^a_b(e_c) e_a, Z_A = Σ M_A^a e_a
(define (np-spin-from-cartan cf)
  (let* ((cs (np-coframe-coefs)) (eta (coframe-signature cf)) (w (cartan::crt-conn-comps cf)) (ei (coframe-inverse cf))
         (om (map (lambda (a)
                    (map (lambda (b)
                           (map (lambda (c)
                                  (np-norm (np-sum (map (lambda (mu) (np-mul (nth (nth (nth w a) b) mu) (np-at ei mu c))) (range 4)))))
                                (range 4)))
                         (range 4)))
                  (range 4)))
         (d (lambda (a b c)
              (np-norm (np-sum (append-map
                                (lambda (i)
                                  (append-map
                                   (lambda (j)
                                     (map (lambda (k)
                                            (np-mul (np-mul (np-mul (nth (nth cs a) i) (nth eta i)) (nth (nth cs b) j))
                                                    (np-mul (nth (nth cs c) k) (nth (nth (nth om i) j) k))))
                                          (range 4)))
                                   (range 4)))
                                (range 4)))))))
    (np-spin-from-dir d)))

; ---------- нулевой тест ----------

; zero — тождественно ноль (символьно); numeric — символьно не сводится, но ноль в трёх пробных точках; nonzero; unknown
; результат eval-num — число или комплексное выражение (+ a (* b %i)): → (re im) или #f
(define (np-cnum v)
  (cond ((number? v) (list v 0))
        ((equal? v '%i) (list 0 1))
        ((and (pair? v) (equal? (car v) '+))
         (let ((ps (map np-cnum (cdr v))))
           (and (every? (lambda (p) p) ps)
                (list (foldl (lambda (a p) (+ a (car p))) 0 ps) (foldl (lambda (a p) (+ a (cadr p))) 0 ps)))))
        ((and (pair? v) (equal? (car v) '*))
         (let ((ps (map np-cnum (cdr v))))
           (and (every? (lambda (p) p) ps)
                (foldl (lambda (a p) (list (- (* (car a) (car p)) (* (cadr a) (cadr p)))
                                           (+ (* (car a) (cadr p)) (* (cadr a) (car p)))))
                       (list 1 0) ps))))
        (else #f)))

(define (np-abs x) (if (< x 0) (- x) x))

; nonzero | zero | unknown в пробной точке со сдвигом shift (символы — как в curvature; функции от символов — unknown)
(define (np-numeric-status e shift)
  (let* ((syms (const-free-syms e))
         (v (try (eval-num (subst (curvature::cv-sample-rules syms shift) e)) (lambda (er) 'none)))
         (c (np-cnum v)))
    (cond ((not c) 'unknown)
          ((> (+ (np-abs (car c)) (np-abs (cadr c))) 1e-9) 'nonzero)
          (else 'zero))))

(define (np-zero-status e)
  (let ((r (np-norm e)))
    (if (equal? r 0) 'zero
        (let ((rs (map (lambda (s) (np-numeric-status r s)) '(0 0.21 0.53))))
          (cond ((member? 'nonzero rs) 'nonzero)
                ((every? (lambda (v) (equal? v 'zero)) rs) 'numeric)
                (else 'unknown))))))
(define (np-eq? a b) (let ((s (np-zero-status (list '+ a (np-neg b))))) (or (equal? s 'zero) (equal? s 'numeric))))

; (np-spin-check t claimed) → #t, если заявленные коэффициенты (список пар) совпадают с вычисленными (все 12)
(define (np-spin-check t claimed)
  (let ((al (np-spin-coefficients t)))
    (and (list? claimed)
         (every? (lambda (p) (let ((c (assoc (car p) claimed))) (and c (np-eq? (cdr c) (cdr p))))) al))))

; ---------- Ψ, Φ, Λ ----------

; C(u,v,w,x) = C_{abcd} u^a v^b w^c x^d, пропуская нулевые компоненты векторов
(define (np-contract4 c u v w x)
  (let ((nz (lambda (z) (filter (lambda (i) (not (equal? (nth z i) 0))) (range 4)))))
    (np-norm (np-sum (append-map
                      (lambda (a)
                        (append-map
                         (lambda (b)
                           (append-map
                            (lambda (cc)
                              (map (lambda (d) (np-mul (tref c a b cc d)
                                                       (np-mul (np-mul (nth u a) (nth v b)) (np-mul (nth w cc) (nth x d)))))
                                   (nz x)))
                            (nz w)))
                         (nz v)))
                      (nz u))))))

(define (np-contract2 r u v)
  (np-norm (np-sum (append-map (lambda (a)
                                 (map (lambda (b) (np-mul (tref r a b) (np-mul (nth u a) (nth v b)))) (range 4)))
                               (range 4)))))

; Ψ0 … Ψ4
(define (np-weyl-scalars t)
  (let ((c (weyl (np-g t) (np-xs t))) (l (np-vec t 0)) (n (np-vec t 1)) (m (np-vec t 2)) (mb (np-vec t 3)))
    (list (np-contract4 c l m l m) (np-contract4 c l n l m) (np-contract4 c l m mb n)
          (np-contract4 c l n mb n) (np-contract4 c n mb n mb))))

; Φ_ij (i, j = 0..2) — вложенный список 3×3
(define (np-ricci-scalars t)
  (let ((r (ricci (np-g t) (np-xs t))) (l (np-vec t 0)) (n (np-vec t 1)) (m (np-vec t 2)) (mb (np-vec t 3)))
    (let ((rr (lambda (u v) (np-contract2 r u v))))
      (list (list (np-norm (list '* 1/2 (rr l l))) (np-norm (list '* 1/2 (rr l m))) (np-norm (list '* 1/2 (rr m m))))
            (list (np-norm (list '* 1/2 (rr l mb)))
                  (np-norm (list '* 1/4 (list '+ (rr l n) (rr m mb))))
                  (np-norm (list '* 1/2 (rr n m))))
            (list (np-norm (list '* 1/2 (rr mb mb))) (np-norm (list '* 1/2 (rr n mb))) (np-norm (list '* 1/2 (rr n n))))))))

(define (np-lambda t) (np-norm (list '* 1/24 (ricci-scalar (np-g t) (np-xs t)))))

; ---------- уравнения Ньюмена — Пенроуза ----------

; производные вдоль векторов тетрады: 0 → D, 1 → Δ, 2 → δ, 3 → δ̄
(define (np-dd t i f)
  (let ((z (np-vec t i)) (xs (np-xs t)))
    (np-norm (np-sum (map (lambda (mu) (np-mul (nth z mu) (diff (nth xs mu) f))) (range 4))))))

; связанные 15 величин: 12 коэффициентов и сопряжённые — делаются функцией (sp 'имя) и (spb 'имя)
; Идентификаторы Риччи (NP, Chandrasekhar гл. 1 §8, ур. 310): для каждого пары (имя, остаток) — Ψ или Φ выражены из спин. коэффициентов.
; Возвращает список (имя . значение Ψ/Φ/… из левой и правой частей); остаток — разность с вычисленным значением (см. np-residuals).
(define (np-identities t)
  (let* ((al (np-spin-coefficients t))
         (sp (lambda (nm) (np-spin al nm))) (spb (lambda (nm) (np-conj (np-spin al nm))))
         (k (sp 'kappa)) (s (sp 'sigma)) (r (sp 'rho)) (ta (sp 'tau)) (nu (sp 'nu)) (la (sp 'lambda)) (mu (sp 'mu)) (p (sp 'pi))
         (e (sp 'epsilon)) (g (sp 'gamma)) (a (sp 'alpha)) (b (sp 'beta))
         (kb (spb 'kappa)) (sb (spb 'sigma)) (rb (spb 'rho)) (tb (spb 'tau)) (nub (spb 'nu)) (lb (spb 'lambda)) (mub (spb 'mu))
         (pb (spb 'pi)) (eb (spb 'epsilon)) (gb (spb 'gamma)) (ab (spb 'alpha)) (bb (spb 'beta))
         (D (lambda (f) (np-dd t 0 f))) (Dl (lambda (f) (np-dd t 1 f))) (de (lambda (f) (np-dd t 2 f))) (deb (lambda (f) (np-dd t 3 f)))
         (phi (np-ricci-scalars t)) (lam (np-lambda t)) (ph (lambda (i j) (np-at phi i j)))
         (psi (np-weyl-scalars t)))
    (list
     ; Dρ − δ̄κ = ρ² + σσ̄ + (ε+ε̄)ρ − κ̄τ − κ(3α+β̄−π) + Φ00
     (list 'phi00 (ph 0 0)
           (np-norm (- (- (D r) (deb k))
                       (+ (* r r) (* s sb) (* (+ e eb) r) (* -1 kb ta) (* -1 k (+ (* 3 a) bb (* -1 p)))))))
     ; Dσ − δκ = (ρ+ρ̄)σ + (3ε−ε̄)σ − (τ−π̄+ᾱ+3β)κ + Ψ0
     (list 'psi0 (nth psi 0)
           (np-norm (- (- (D s) (de k))
                       (+ (* (+ r rb) s) (* (- (* 3 e) eb) s) (* -1 (+ ta (* -1 pb) ab (* 3 b)) k)))))
     ; Dτ − Δκ = (τ+π̄)ρ + (τ̄+π)σ + (ε−ε̄)τ − (3γ+γ̄)κ + Ψ1 + Φ01
     (list 'psi1phi01 (np-norm (+ (nth psi 1) (ph 0 1)))
           (np-norm (- (- (D ta) (Dl k))
                       (+ (* (+ ta pb) r) (* (+ tb p) s) (* (- e eb) ta) (* -1 (+ (* 3 g) gb) k)))))
     ; Dβ − δε = (α+π)σ + (ρ̄−ε̄)β − (μ+γ)κ − (ᾱ−π̄)ε + Ψ1
     (list 'psi1 (nth psi 1)
           (np-norm (- (- (D b) (de e))
                       (+ (* (+ a p) s) (* (- rb eb) b) (* -1 (+ mu g) k) (* -1 (- ab pb) e)))))
     ; Dμ − δπ = ρ̄μ + σλ + ππ̄ − (ε+ε̄)μ − π(ᾱ−β) − νκ + Ψ2 + 2Λ
     (list 'psi2lam (np-norm (+ (nth psi 2) (* 2 lam)))
           (np-norm (- (- (D mu) (de p))
                       (+ (* rb mu) (* s la) (* p pb) (* -1 (+ e eb) mu) (* -1 p (- ab b)) (* -1 nu k)))))
     ; Dγ − Δε = (τ+π̄)α + (τ̄+π)β − (ε+ε̄)γ − (γ+γ̄)ε + τπ − νκ + Ψ2 − Λ + Φ11
     (list 'psi2phi11a (np-norm (+ (nth psi 2) (* -1 lam) (ph 1 1)))
           (np-norm (- (- (D g) (Dl e))
                       (+ (* (+ ta pb) a) (* (+ tb p) b) (* -1 (+ e eb) g) (* -1 (+ g gb) e) (* ta p) (* -1 nu k)))))
     ; δα − δ̄β = μρ − λσ + αᾱ + ββ̄ − 2αβ + γ(ρ−ρ̄) + ε(μ−μ̄) − Ψ2 + Λ + Φ11
     (list 'psi2phi11b (np-norm (+ (* -1 (nth psi 2)) lam (ph 1 1)))
           (np-norm (- (- (de a) (deb b))
                       (+ (* mu r) (* -1 la s) (* a ab) (* b bb) (* -2 a b) (* g (- r rb)) (* e (- mu mub))))))
     ; Dν − Δπ = (π+τ̄)μ + (π̄+τ)λ + (γ−γ̄)π − (3ε−ε̄)ν + Ψ3 + Φ21
     (list 'psi3phi21 (np-norm (+ (nth psi 3) (ph 2 1)))
           (np-norm (- (- (D nu) (Dl p))
                       (+ (* (+ p tb) mu) (* (+ pb ta) la) (* (- g gb) p) (* -1 (- (* 3 e) eb) nu)))))
     ; Δλ − δ̄ν = −(μ+μ̄)λ − (3γ−γ̄)λ + (3α+β̄+π−τ̄)ν − Ψ4
     (list 'psi4 (nth psi 4)
           (np-norm (- (+ (* -1 (+ mu mub) la) (* -1 (- (* 3 g) gb) la) (* (+ (* 3 a) bb p (* -1 tb)) nu))
                       (- (Dl la) (deb nu)))))
     ; Dλ − δ̄π = ρλ + σ̄μ + π² + (α−β̄)π − νκ̄ − (3ε−ε̄)λ + Φ20
     (list 'phi20 (ph 2 0)
           (np-norm (- (- (D la) (deb p))
                       (+ (* r la) (* sb mu) (* p p) (* (- a bb) p) (* -1 nu kb) (* -1 (- (* 3 e) eb) la)))))
     ; δρ − δ̄σ = ρ(ᾱ+β) − σ(3α−β̄) + (ρ−ρ̄)τ + (μ−μ̄)κ − Ψ1 + Φ01
     (list 'psi1phi01b (np-norm (+ (* -1 (nth psi 1)) (ph 0 1)))
           (np-norm (- (- (de r) (deb s))
                       (+ (* r (+ ab b)) (* -1 s (- (* 3 a) bb)) (* (- r rb) ta) (* (- mu mub) k)))))
     ; δν − Δμ = μ² + λλ̄ + (γ+γ̄)μ − ν̄π + (τ−3β−ᾱ)ν + Φ22
     (list 'phi22 (ph 2 2)
           (np-norm (- (+ (* -1 (+ (* mu mu) (* la lb))) (* -1 (+ g gb) mu) (* nub p) (* -1 (+ ta (* -3 b) (* -1 ab)) nu))
                       (- (Dl mu) (de nu))))))))

; список (имя . остаток), остаток = значение из спин. коэффициентов минус вычисленное по Вейлю/Риччи (каждый должен быть нулём)
(define (np-residuals t)
  (map (lambda (row) (cons (car row) (np-norm (list '+ (nth row 2) (np-neg (nth row 1)))))) (np-identities t)))

; Ψ0, Ψ1, Ψ2, Ψ3, Ψ4 из уравнений NP по спиновым коэффициентам (с Φ, Λ из Риччи)
(define (np-psi-from-spin t)
  (let* ((rows (np-identities t)) (phi (np-ricci-scalars t)) (lam (np-lambda t))
         (get (lambda (nm) (nth (assoc nm rows) 2))))
    (list (get 'psi0)
          (get 'psi1)
          (np-norm (list '+ (get 'psi2lam) (np-neg (list '* 2 lam))))
          (np-norm (list '+ (get 'psi3phi21) (np-neg (np-at phi 2 1))))
          (get 'psi4))))

; все сертификаты NP: тетрада нормирована, все уравнения выполнены (остатки ноль или численный ноль)
(define (np-check t)
  (and (np-tetrad? t)
       (np-vectors-ok? (np-gl t) (np-tetrad-vectors t))
       (every? (lambda (p) (let ((s (np-zero-status (cdr p)))) (or (equal? s 'zero) (equal? s 'numeric))))
               (np-residuals t))))

; (np-psi-check t claimed): заявленный список из пяти Ψ совпадает со свёрткой Вейля
(define (np-psi-check t claimed)
  (let ((psi (np-weyl-scalars t)))
    (and (list? claimed) (= (length claimed) 5) (every? (lambda (p) (np-eq? (car p) (cdr p))) (map2 cons claimed psi)))))

; ---------- инварианты и тип Петрова ----------

; (I J) = (Ψ0Ψ4 − 4Ψ1Ψ3 + 3Ψ2², Ψ0Ψ2Ψ4 + 2Ψ1Ψ2Ψ3 − Ψ2³ − Ψ0Ψ3² − Ψ1²Ψ4)
(define (np-invariants psi)
  (let ((p0 (nth psi 0)) (p1 (nth psi 1)) (p2 (nth psi 2)) (p3 (nth psi 3)) (p4 (nth psi 4)))
    (list (np-norm (+ (* p0 p4) (* -4 p1 p3) (* 3 p2 p2)))
          (np-norm (+ (* p0 p2 p4) (* 2 p1 p2 p3) (* -1 p2 p2 p2) (* -1 p0 p3 p3) (* -1 p1 p1 p4))))))

; Гессиан бинарной формы f(z) = Ψ0 + 4Ψ1 z + 6Ψ2 z² + 4Ψ3 z³ + Ψ4 z⁴ (коэффициенты при z⁰..z⁴); не зависит от тетрады с точностью до
; множителя: у f с двукратными корнями (D) он пропорционален f, у четырёхкратного корня (N) равен 0
(define (np-hessian psi)
  (let ((a0 (nth psi 0)) (a1 (nth psi 1)) (a2 (nth psi 2)) (a3 (nth psi 3)) (a4 (nth psi 4)))
    (map np-norm (list (- (* a0 a2) (* a1 a1))
                       (* 2 (- (* a0 a3) (* a1 a2)))
                       (- (+ (* a0 a4) (* 2 a1 a3)) (* 3 a2 a2))
                       (* 2 (- (* a1 a4) (* a2 a3)))
                       (- (* a2 a4) (* a3 a3))))))

; тип Петрова по пяти Ψ (в произвольной тетраде): I, II, III, D, N, O.
; Δ = I³ − 27J² ≠ 0 → I. Δ = 0, (I, J) ≠ 0 → D, если гессиан пропорционален f (два двукратных корня), иначе II;
; I = J = 0 → O (все Ψ = 0), N (гессиан = 0: четырёхкратный корень), иначе III (трёхкратный).
; (Инварианты K, L, N из справочников годятся только в тетраде с Ψ0 = Ψ1 = 0: у (0, 1, 1, 0, 0) они нулевые, а тип II.)
; Нуль — np-zero-status (symbolic или numeric)
(define (np-petrov-type psi)
  (let* ((z? (lambda (e) (let ((s (np-zero-status e))) (or (equal? s 'zero) (equal? s 'numeric)))))
         (ij (np-invariants psi)) (ii (car ij)) (jj (cadr ij))
         (disc (np-norm (- (* ii ii ii) (* 27 jj jj))))
         (f (list (nth psi 0) (* 4 (nth psi 1)) (* 6 (nth psi 2)) (* 4 (nth psi 3)) (nth psi 4)))
         (h (np-hessian psi))
         (prop? (every? (lambda (i)
                          (every? (lambda (j) (z? (- (* (nth h i) (nth f j)) (* (nth h j) (nth f i))))) (range 5)))
                        (range 5))))
    (cond ((not (z? disc)) 'I)
          ((not (and (z? ii) (z? jj))) (if prop? 'D 'II))
          ((every? z? psi) 'O)
          ((every? z? h) 'N)
          (else 'III))))

(define (np-petrov t) (np-petrov-type (np-weyl-scalars t)))
