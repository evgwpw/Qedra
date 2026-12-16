; integrate/hurwitz.lisp — ∫ Σ cᵢ·x^mᵢ·ζ(σᵢ, a+bx) dx: интегрирование по частям по сумме целиком (шаг ZETA.HURWITZ)
;
; Правила Rubi 8.7 (#4, #5) разбирают слагаемые по одному: сумма b·s·ζ(s+1, u)/x + ζ(s, u)/x² даёт два «неберущихся»
; ∫ζ/x, которые взаимно уничтожаются (ответ −ζ(s, u)/x). Здесь слагаемые приводятся к виду c·x^m·ζ(σ, u) (c без x, m целое,
; u = a + b·x одно для всех; ψ^(n)(u) — через ζ(n+1, u)) и редуцируются по частям, пока не останутся только m = −1:
;   m ≤ −2:  ∫x^m ζ(σ, u) = x^(m+1)·ζ(σ, u)/(m+1) + (b·σ/(m+1))·∫x^(m+1)·ζ(σ+1, u)
;   m ≥ 0, σ ≠ 2:  ∫x^m ζ(σ, u) = −x^m·ζ(σ−1, u)/(b(σ−1)) + (m/(b(σ−1)))·∫x^(m−1)·ζ(σ−1, u)
;   σ = 2 (ζ(2, u) = ψ'(u), ζ(1, ·) нет):  m = 0 → ψ(u)/b;  m = 1 → x·ψ(u)/b − log Γ(u)/b²; m ≥ 2 — отказ (нужна ψ^(−2))
; (производная d/du ζ(σ, u) = −σ·ζ(σ+1, u)). Остаток с m = −1 должен сократиться полностью (иначе первообразной в этом классе
; нет — ∫ζ(s, u)/x не берётся), ответ принимается только после int-check. Внутренние имена: ihz-.
(module integrate
  (export))

(define (ihz-find-u e x)         ; первый аргумент u двуарной (zeta σ u) с x
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) 'zeta) (= (length e) 3) (not (x-free? (caddr e) x))) (simplify (caddr e)))
        (else (let loop ((l (cdr e)))
                (if (null? l)
                    #f
                    (or (ihz-find-u (car l) x) (loop (cdr l))))))))

; слагаемое → (c m σ) | #f
(define (ihz-term t x u)
  (let ((fs (if (and (pair? t) (equal? (car t) '*)) (cdr t) (list t))))
    (let loop ((fs fs) (c 1) (m 0) (s #f))
      (cond ((null? fs) (and s (list c m s)))
            ((x-free? (car fs) x) (loop (cdr fs) (* c (car fs)) m s))
            ((equal? (car fs) x) (loop (cdr fs) c (+ m 1) s))
            ((and (pair? (car fs)) (equal? (car (car fs)) '^) (equal? (cadr (car fs)) x) (integer? (caddr (car fs))))
             (loop (cdr fs) c (+ m (caddr (car fs))) s))
            ((and (pair? (car fs)) (equal? (car (car fs)) 'zeta) (= (length (car fs)) 3) (not s)
                  (x-free? (cadr (car fs)) x) (equal? (simplify (caddr (car fs))) u))
             (loop (cdr fs) c m (cadr (car fs))))
            (else #f)))))

(define (ihz-z s u) (list 'zeta s u))
(define (ihz-xm x m) (if (= m 0) 1 (list '^ x m)))

; один шаг по слагаемому (c m σ): (граница . новые-слагаемые) | #f (отказ); m = −1 здесь не бывает
(define (ihz-step term x u b)
  (let ((c (car term)) (m (cadr term)) (s (caddr term)))
    (cond ((<= m -2)
           (cons (/ (* c (ihz-xm x (+ m 1)) (ihz-z s u)) (+ m 1))
                 (list (list (/ (* c b s) (+ m 1)) (+ m 1) (+ s 1)))))
          ((equal? s 1) #f)
          ((equal? s 2)
           (cond ((= m 0) (cons (/ (* c (list 'psi u)) b) '()))
                 ((= m 1) (cons (- (/ (* c x (list 'psi u)) b) (/ (* c (list 'log (list 'gamma u))) (* b b))) '()))
                 (else #f)))
          (else (cons (- (/ (* c (ihz-xm x m) (ihz-z (- s 1) u)) (* b (- s 1))))
                      (if (= m 0) '() (list (list (/ (* c m) (* b (- s 1))) (- m 1) (- s 1)))))))))

; → первообразная | #f
(define (ihz-run f x)
  (let* ((f1 (expand (hz-psi->zeta f))) (u (ihz-find-u f1 x)))
    (and u (polynomial? u x) (= (degree u x) 1)
         (let* ((b (coeff u x 1))
                (ts (map (lambda (t) (ihz-term t x u)) (if (and (pair? f1) (equal? (car f1) '+)) (cdr f1) (list f1)))))
           (and (every? (lambda (t) t) ts)
                (let loop ((work ts) (bound '()) (rest '()) (steps 0))
                  (cond ((> steps 200) #f)
                        ((null? work) (ihz-finish bound rest f x))
                        ((= (cadr (car work)) -1) (loop (cdr work) bound (cons (car work) rest) steps))
                        (else (let ((r (ihz-step (car work) x u b)))
                                (and r (loop (append (cdr r) (cdr work)) (cons (car r) bound) rest (+ steps 1))))))))))))

; остаток m = −1 по σ: все коэффициенты сокращаются
(define (ihz-finish bound rest f x)
  (let ((groups (foldl (lambda (acc t)
                         (let ((hit (assoc (caddr t) acc)))
                           (if hit
                               (map (lambda (g) (if (equal? (car g) (caddr t)) (cons (car g) (+ (cdr g) (car t))) g)) acc)
                               (cons (cons (caddr t) (car t)) acc))))
                       '() rest)))
    (and (every? (lambda (g) (equal? (simplify (cdr g)) 0)) groups)
         (let ((F (simplify (apply + bound))))
           (and (not (equal? F 0)) F)))))

(define (int-hz-fallback f x)
  (and (or (contains-sym? f 'zeta) (contains-sym? f 'psi) (contains-sym? f 'poly_gamma))
       (let ((F (int-guard (lambda () (ihz-run f x)))))
         (and F (not (int-has-integrate? F))
              (int-guard (lambda () (int-check F f x)))
              F))))

; ---------- шаг POLYGAMMA.LEMMA: f = Σ Aⱼ(x)·yⱼ, yⱼ = ψ⁽ʲ⁾(a+bx), Aⱼ рациональны по x ----------
; Записка research/risch/polygamma-lemma.md (Теоремы 1–2): Bₘ = Aₘ, Bⱼ₋₁ = Aⱼ₋₁ − B′ⱼ/b;
;   ∫f = Σ_{j>j₀} (Bⱼ/b)·yⱼ₋₁ + ∫B_{j₀}·y_{j₀};  ∫f выражается через элементарные и полигаммы ψ⁽ʲ⁾(a+bx), j ∈ ℤ ⇔ B_{j₀} ∈ ℂ[x].
; Многочленная часть P — формула Espinosa–Moll (Теорема 4.2): ∫xⁿyⱼ = n!·Σᵢ (−1)ⁱ xⁿ⁻ⁱ yⱼ₋ᵢ₋₁/(bⁱ⁺¹(n−i)!); в ядре есть порядки ≥ −1
; (y₋₁ = log Γ), поэтому ответ только при deg P ≤ j₀. Правильная часть R ≠ 0 — сертификат (условие risch-nonelementary со своим
; текстом), если R ≠ 0 и полюс сохраняются при всех значениях параметров (ipg-nz?: числа и множитель b). ζ(s, ·) с нецелым/символьным s
; сюда не попадает (опоры нет — «не знаю»). Внутренние имена: ipg-.

(define (ipg-fact n) (let loop ((i 2) (acc 1)) (if (> i n) acc (loop (+ i 1) (* acc i)))))
(define (ipg-y j) (string->symbol (string-append "ipg%y" (to-string j))))

; голова полигаммы → (u c j): e = c·ψ⁽ʲ⁾(u); иначе #f
(define (ipg-head e)
  (and (pair? e) (symbol? (car e))
       (let ((h (car e)) (n (length e)))
         (cond ((and (equal? h 'psi) (= n 2)) (list (cadr e) 1 0))            ; см. ipg-psi1-ok?
               ((and (equal? h 'psi) (= n 3) (integer? (caddr e)) (>= (caddr e) 0)) (list (cadr e) 1 (caddr e)))
               ((and (member? h '(poly_gamma polygamma)) (= n 3) (integer? (cadr e)) (>= (cadr e) 0))
                (list (caddr e) 1 (cadr e)))
               ((and (equal? h 'log) (= n 2) (pair? (cadr e)) (equal? (car (cadr e)) 'gamma) (= (length (cadr e)) 2))
                (list (cadr (cadr e)) 1 -1))                                     ; y₋₁ = log Γ(u)
               ((and (equal? h 'log_gamma) (= n 2)) (list (cadr e) 1 -1))
               ((and (equal? h 'zeta) (= n 3) (integer? (cadr e)) (>= (cadr e) 2))
                (list (caddr e) (/ (if (even? (cadr e)) 1 -1) (ipg-fact (- (cadr e) 1))) (- (cadr e) 1)))
               (else #f)))))

; рациональная функция x (параметры — любые выражения без x)
(define (ipg-rational? e x)
  (cond ((x-free? e x) #t)
        ((not (pair? e)) (equal? e x))
        ((member? (car e) '(+ - * /)) (every? (lambda (a) (ipg-rational? a x)) (cdr e)))
        ((equal? (car e) '^) (and (= (length e) 3) (integer? (caddr e)) (ipg-rational? (cadr e) x)))
        (else #f)))

; одноарная (psi u): ядро считает её дигаммой (diff log Γ(u) = u′·ψ(u)), но во входном языке ψ — и имя произвольной функции
; (УрЧП: u_t(x, 0) = ψ(x), tests/…/pde-char.lisp). Поэтому дигаммой она считается, только если в f есть однозначная голова:
; (psi u n), poly_gamma/polygamma, zeta(k, u) с целым k ≥ 2, log Γ(u), log_gamma; иначе ступень не применяется («не знаю»).
(define (ipg-explicit? e)
  (and (pair? e)
       (or (and (ipg-head e) (not (and (equal? (car e) 'psi) (= (length e) 2))))
           (any? ipg-explicit? (cdr e)))))

; f → (u b ((j . Aⱼ) ...)) | #f
(define (ipg-split f x)
  (let* ((u0 #f) (bad (and (contains-sym? f 'psi) (not (ipg-explicit? f)))) (js '())
         (g (let walk ((e f))
              (cond ((not (pair? e)) e)
                    ((ipg-head e)
                     (let* ((h (ipg-head e)) (u (simplify (car h))))
                       (cond ((x-free? u x) e)
                             ((and u0 (not (equal? u u0))) (set! bad #t) e)
                             (else (set! u0 u)
                                   (if (not (member? (caddr h) js)) (set! js (cons (caddr h) js)))
                                   (list '* (cadr h) (ipg-y (caddr h)))))))
                    (else (cons (car e) (map walk (cdr e))))))))
    (and (not bad) u0 (pair? js) (polynomial? u0 x) (= (degree u0 x) 1)
         (let* ((ys (map ipg-y js))
                (as (map (lambda (j) (cons j (simplify (diff (ipg-y j) g)))) js)))
           (and (every? (lambda (a) (and (every? (lambda (y) (x-free? (cdr a) y)) ys) (ipg-rational? (cdr a) x))) as)
                (equal? (simplify (together (simplify (list '- g (cons '+ (map (lambda (a) (list '* (cdr a) (ipg-y (car a)))) as))))))
                        0)
                (list u0 (simplify (coeff u0 x 1)) as))))))

; yⱼ в головах ядра
(define (ipg-out u j)
  (cond ((>= j 0) (list 'psi u j)) ((= j -1) (list 'log (list 'gamma u))) (else #f)))

; c ≠ 0 при всех значениях параметров (b ≠ 0 — условие задачи): ненулевое число, b, их произведения и целые степени
(define (ipg-nz? c b)
  (let ((c (simplify c)))
    (cond ((number? c) (not (= c 0)))
          ((equal? c b) #t)
          ((and (pair? c) (equal? (car c) '*)) (every? (lambda (a) (ipg-nz? a b)) (cdr c)))
          ((and (pair? c) (equal? (car c) '^) (integer? (caddr c))) (ipg-nz? (cadr c) b))
          (else #f))))

; → (W R0 P j₀) : ∫f = W + ∫B·y_{j₀}, B = P + R0 (P многочлен, R0 правильная)
(define (ipg-reduce sp x)
  (let* ((u (car sp)) (b (cadr sp)) (as (caddr sp))
         (js (map car as)) (m (apply max js)) (j0 (apply min js))
         (A (lambda (j) (let ((p (assoc j as))) (if p (cdr p) 0)))))
    (let loop ((j m) (B (A m)) (W 0))
      (if (= j j0)
          (let* ((Bt (together (simplify B))) (N (numer Bt)) (D (denom Bt)))
            (list (simplify W) (simplify (list '/ (poly-remainder N D x) D)) (simplify (poly-quotient N D x)) j0 D))
          (let ((Bn (together (simplify (list '- (A (- j 1)) (list '/ (diff x B) b))))))
            (loop (- j 1) Bn (list '+ W (list '* (list '/ B b) (ipg-out u (- j 1))))))))))

; ∫xⁿ·yⱼ (Espinosa–Moll, Теорема 4.2) → выражение | #f (нужен yₖ, k < −1)
(define (ipg-em n j u b x)
  (and (>= (- j n 1) -1)
       (cons '+ (map (lambda (i)
                       (list '* (/ (* (if (even? i) 1 -1) (ipg-fact n)) (ipg-fact (- n i)))
                             (list '^ b (- (+ i 1))) (list '^ x (- n i)) (ipg-out u (- j i 1))))
                     (range (+ n 1))))))

(define (ipg-poly P j u b x)
  (let ((P (simplify P)))
    (if (equal? P 0)
        0
        (let ((n (degree P x)))
          (let loop ((k 0) (acc '()))
            (if (> k n)
                (cons '+ acc)
                (let ((c (simplify (coeff P x k))))
                  (if (equal? c 0)
                      (loop (+ k 1) acc)
                      (let ((t (ipg-em k j u b x)))
                        (and t (loop (+ k 1) (cons (list '* c t) acc))))))))))))

(define ipg-ne-note
  "интеграл не выражается через элементарные функции и полигаммы ψ⁽ʲ⁾(a+bx), j ∈ ℤ (b ≠ 0): после интегрирования по частям остаётся ∫R·ψ⁽ʲ⁾(a+bx) с правильной дробью R ≠ 0, а такой интеграл выражается только при многочленном R (теорема Гёльдера и теорема Лиувилля в форме Розенлихта; доказательство — research/risch/polygamma-lemma.md)")

; → ответ | (integrate f x) с сертификатом | #f
(define (ipg-run f x)
  (let ((sp (ipg-split f x)))
    (and sp
         (let* ((u (car sp)) (b (cadr sp)) (red (ipg-reduce sp x))
                (W (car red)) (R (cadr red)) (P (caddr red)) (j0 (nth red 3)) (D (nth red 4))
                (PF (ipg-poly P j0 u b x)))
           (cond ((equal? R 0)
                  (and PF
                       (let ((F (simplify (list '+ W PF))))
                         (and (not (equal? F 0)) (int-check F f x) F))))
                 ((not (and (ipg-nz? (coeff D x (degree D x)) b)
                            (let ((Rn (numer (together R))))
                              (any? (lambda (k) (ipg-nz? (coeff Rn x k) b)) (range (+ (degree Rn x) 1))))))
                  #f)
                 (else
                  (let* ((rem (simplify (list '* R (ipg-out u j0))))
                         (F (and PF (simplify (list '+ W PF)))))
                    (if (and F (not (equal? F 0)) (int-check F (simplify (list '- f rem)) x))
                        (let ((I (list 'integrate rem x)))
                          (record-condition (list 'risch-nonelementary I) ipg-ne-note)
                          (simplify (list '+ F I)))
                        (let ((I (int-unevaluated f x '())) (In (int-unevaluated (int-norm f) x '())))
                          (record-condition (list 'risch-nonelementary I) ipg-ne-note)
                          (if (not (equal? In I)) (record-condition (list 'risch-nonelementary In) ipg-ne-note))
                          I)))))))))

(define (int-pg-fallback f x)
  (and (or (contains-sym? f 'zeta) (contains-sym? f 'psi) (contains-sym? f 'poly_gamma) (contains-sym? f 'polygamma))
       (int-guard (lambda () (ipg-run f x)))))
