; integrate/nested.lisp — ступень каскада «вложенный радикал от линейного» (шаг INT.SUBST.1)
;
; f = R(x, N), где N = (a + b·(c+d·x)^(1/m))^(1/n), a, b, c, d — числа или параметры (без x), R рациональна; все радикалы f — степени
; N и L = (c+d·x)^(1/m) (L может стоять и вне N), остальное рационально по x. Замена t = N: L = w = (tⁿ − a)/b, x = (wᵐ − c)/d,
; f·dx/dt — рациональная функция t; ∫ по t — обычный каскад (рациональный интегратор), обратная подстановка t = N, int-check по
; ИСХОДНОМУ f и численная проверка самой F. Распознавание точное и дешёвое (обход дерева): иная форма — отказ без перебора.
; Место в каскаде: после скрытой подстановки (int-subst-fallback), до приёма по структуре и анзаца; бюджет int-nested-time-limit.
; BH.CLASSES: иная форма — общая башня над кривой рода 0 (nb-tower, ниже): внутренний радикал параметризуется рационально
; (линейное/дробно-линейное основание, √ квадратичного с рациональной точкой), внешние — любые радикалы от R(x, L).
; Внутренние имена: nb-.
(module integrate
  (export int-nested-subst int-nested-stats))

(define int-nested-time-limit 8)
(define nb-t 'nb-t)
(define nb-depth 0)
(define nb-why #f)
(define (int-nested-stats) nb-why)

; радикал: (^ B r), r рациональное нецелое, или (sqrt B), B содержит x → (B . r), иначе #f
(define (nb-rad e x)
  (cond ((not (op-expr? e)) #f)
        ((and (equal? (car e) 'sqrt) (= (length e) 2) (contains-sym? (cadr e) x)) (cons (cadr e) 1/2))
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e)) (equal? (type-of (caddr e)) 'rational)
              (not (integer? (caddr e))) (contains-sym? (cadr e) x))
         (cons (cadr e) (caddr e)))
        (else #f)))

(define nb-heads '(+ - * / ^ sqrt neg))

; все радикалы на любой глубине (в том числе внутри оснований): список (B . r); 'bad — в f есть что-то кроме + − · / ^ sqrt от x
(define (nb-collect e x)
  (cond ((not (op-expr? e)) '())
        ((not (contains-sym? e x)) '())
        ((not (member? (car e) nb-heads)) 'bad)
        (else
         (let* ((r (nb-rad e x))
                (sub (if r (cadr e) #f))
                (kids (let loop ((l (cdr e)) (acc '()))
                        (cond ((null? l) acc)
                              (else (let ((c (nb-collect (car l) x)))
                                      (if (equal? c 'bad) 'bad (loop (cdr l) (append acc c)))))))))
           (cond ((equal? kids 'bad) 'bad)
                 ((and (equal? (car e) '^) (= (length e) 3) (not (nb-rad e x)) (contains-sym? (caddr e) x)) 'bad)
                 (r (cons r kids))
                 (else kids))))))

(define (nb-den r)   ; знаменатель рационального r > 0 (наименьшее n с n·r целым)
  (let loop ((n 1)) (if (integer? (* n r)) n (loop (+ n 1)))))
(define (nb-den-all rs) (foldl (lambda (acc r) (lcm acc (nb-den r))) 1 rs))

; многочлен первой степени c + d·x: (c d) или #f
(define (nb-linear B x)
  (let* ((c (try (simplify (subst (list '= x 0) B)) (lambda (e) #f)))
         (d (and c (try (simplify (list '- (subst (list '= x 1) B) c)) (lambda (e) #f)))))
    (and c d (not (contains-sym? c x)) (not (contains-sym? d x)) (not (equal? d 0))
         (equal? (try (simplify (list '- B c (list '* d x))) (lambda (e) 'err)) 0)
         (list c d))))

; замена радикалов: N-ветвь — t^(n·r), L-ветвь — w^(m·r), x — xt; прочее радикалы — отказ (#f через 'nb-fail)
(define (nb-rewrite e x Bo n L0 m tv wt xt)
  (cond ((equal? e x) xt)
        ((not (op-expr? e)) e)
        ((not (contains-sym? e x)) e)
        (else
         (let ((r (nb-rad e x)))
           (cond ((and r (equal? (car r) Bo)) (list '^ tv (* n (cdr r))))
                 ((and r (equal? (car r) L0)) (list '^ wt (* m (cdr r))))
                 (r 'nb-fail)
                 (else
                  (let ((kids (map (lambda (a) (nb-rewrite a x Bo n L0 m tv wt xt)) (cdr e))))
                    (if (member? 'nb-fail kids) 'nb-fail (cons (car e) kids)))))))))

; разбор формы: (Bo n L0 m a b c d) или #f
(define (nb-analyze f x)
  (let ((rs (nb-collect f x)))
    (and (pair? rs) (not (equal? rs 'bad))
         (let* ((outer (filter (lambda (r) (pair? (let ((c (nb-collect (car r) x))) (if (equal? c 'bad) '(bad) c)))) rs))
                (obases (su-dedup (map car outer))))
           (and (= (length obases) 1)
                (let* ((Bo (car obases))
                       (inner (nb-collect Bo x))
                       (ibases (su-dedup (map car inner))))
                  (and (not (equal? inner 'bad)) (= (length ibases) 1)
                       (let* ((L0 (car ibases))
                              (lin (nb-linear L0 x))
                              (exps (map cdr inner))
                              (m (nb-den (car exps))))
                         (and lin
                              (equal? (car exps) (/ 1 m))
                              (every? (lambda (r) (equal? r (car exps))) exps)
                              (let* ((w 'nb-w)
                                     (Bw (nb-rewrite Bo x 'nb-none 1 L0 m 'nb-none w x))
                                     ; w — просто w^1: L0^(1/m) → w^(m·1/m)
                                     (a (and (not (equal? Bw 'nb-fail)) (try (simplify (subst (list '= w 0) Bw)) (lambda (e) #f))))
                                     (b (and a (try (simplify (list '- (subst (list '= w 1) Bw) a)) (lambda (e) #f)))))
                                (and a b (not (contains-sym? Bw x)) (not (equal? b 0))
                                     (not (contains-sym? a x)) (not (contains-sym? b x))
                                     (equal? (try (simplify (list '- Bw a (list '* b w))) (lambda (e) 'err)) 0)
                                     (let* ((others (filter (lambda (r) (not (member? r outer))) rs))
                                            (n (nb-den-all (map cdr outer)))
                                            (mm (nb-den-all (append (map cdr others) exps))))
                                       (and (every? (lambda (r) (or (equal? (car r) L0) (equal? (car r) Bo))) rs)
                                            (equal? mm m)
                                            (list Bo n L0 m a b (car lin) (cadr lin)))))))))))))))

(define (nb-applicable? f x)
  (and (= nb-depth 0) (= su-depth 0) (= he-depth 0)
       (let ((rs (nb-collect f x)))
         (and (pair? rs) (not (equal? rs 'bad))
              (any? (lambda (r) (pair? (let ((c (nb-collect (car r) x))) (if (equal? c 'bad) '() c)))) rs)))))

(define (nb-run f x)
  (let ((an (nb-analyze f x)))
    (if (not an)
        (begin (set! nb-why 'form) #f)
        (let* ((Bo (nth an 0)) (n (nth an 1)) (L0 (nth an 2)) (m (nth an 3)) (a (nth an 4)) (b (nth an 5))
               (c (nth an 6)) (d (nth an 7)) (tv nb-t)
               (wt (list '/ (list '- (list '^ tv n) a) b))
               (xt (list '/ (list '- (list '^ wt m) c) d))
               (fr (nb-rewrite f x Bo n L0 m tv wt xt))
               (dx (and (not (equal? fr 'nb-fail)) (try (diff tv xt) (lambda (e) #f))))
               (g (and dx (try (together (simplify (list '* fr dx))) (lambda (e) #f)))))
          (cond ((not g) (set! nb-why 'rewrite) #f)
                ((contains-sym? g x) (set! nb-why 'not-rational) #f)
                (else
                 (set! nb-depth (+ nb-depth 1))
                 (let ((G (unwind-protect
                            (try (integrate g tv) (lambda (e) #f))
                            (set! nb-depth (- nb-depth 1)))))
                   (cond ((or (not G) (equal? G 'unknown) (int-has-integrate? G)) (set! nb-why 'integral-fails) #f)
                         (else
                          (let* ((F0 (replace-expr G tv (list '^ Bo (/ 1 n))))
                                 (F (try (simplify F0) (lambda (e) F0))))
                            (cond ((and (not (contains-sym? F tv)) (not (he-piecewise-new? F f))
                                        (int-check F f x) (su-num-ok? F f x))
                                   (set! nb-why #f) F)
                                  (else (set! nb-why 'check-fails) #f))))))))))))

; ---------- BH.CLASSES: башня радикалов над кривой рода 0 — параметризация внутреннего радикала ----------
; Внутренний радикал L = Q^(1/m) (основание Q без радикалов, одно на всю башню) задаёт кривую рода 0, если Q линейна или
; дробно-линейна (любое m: w = L, x = (wᵐ − c)/d или обратная дробно-линейная) или m = 2 и Q квадратична с рациональной точкой над полем коэффициентов (подстановки Эйлера:
; старший коэффициент — квадрат A²: w = A·x + √Q; свободный — квадрат C²: w = (√Q − C)/x; рациональный корень r: w = √Q/(x − r)).
; Тогда x = X(w) и √Q = ρ(w) рациональны по w — это тождества (w задано через главное значение √Q), и каждый внешний радикал
; B(x, L)^(p/q) становится радикалом от рациональной функции R(w): ∫ f dx = ∫ g(w) dw — интеграл с одним уровнем радикалов меньше
; (классическое сведение башни: внутреннее поле ℚ(x, L) = ℚ(w) чисто трансцендентно). ∫ по w — обычный каскад; ответ G(W(x)),
; принимается только после int-check по исходному f и численной сверки (ветви радикалов R(w) не предполагаются).

; основания радикалов без радикалов внутри, вложенные в основание другого радикала: список (Q . показатели)
(define (nb-inner-bases rs x)
  (let* ((inner (filter (lambda (r) (null? (nb-collect (car r) x))) rs))
         (qs (su-dedup (map car inner))))
    (map (lambda (q) (cons q (map cdr (filter (lambda (r) (equal? (car r) q)) inner)))) qs)))

; c без x: c = s², s — выражение без радикалов (число или произведение множителей чётной степени) → s, иначе #f
(define (nb-num-sqrt n)
  (and (number? n) (>= n 0)
       (let ((s (try (simplify (list '^ n 1/2)) (lambda (e) #f))))
         (and s (number? s) (or (integer? s) (equal? (type-of s) 'rational)) s))))
(define (nb-poly-sqrt p)
  (let ((fl (try (factor-list (expand p)) (lambda (e) #f))))
    (and fl (number? (car fl))
         (every? (lambda (pe) (even? (cadr pe))) (cdr fl))
         (let ((c (nb-num-sqrt (car fl))))
           (and c (simplify (cons '* (cons c (map (lambda (pe) (list '^ (car pe) (quotient (cadr pe) 2))) (cdr fl))))))))))
(define (nb-const-sqrt c)
  (let* ((tg (try (together c) (lambda (e) #f)))
         (sn (and tg (nb-poly-sqrt (numer tg))))
         (sd (and sn (nb-poly-sqrt (denom tg)))))
    (and sn sd (try (simplify (list '/ sn sd)) (lambda (e) #f)))))

(define (nb-at Q x v) (try (simplify (subst (list '= x v) Q)) (lambda (e) #f)))
; Q = α·x² + β·x + γ (α ≠ 0, α, β, γ без x) → (α β γ) или #f
(define (nb-quadratic Q x)
  (let* ((g (nb-at Q x 0)) (p (nb-at Q x 1)) (m (nb-at Q x -1))
         (a (and g p m (try (simplify (list '/ (list '+ p m (list '* -2 g)) 2)) (lambda (e) #f))))
         (b (and a (try (simplify (list '/ (list '- p m) 2)) (lambda (e) #f)))))
    (and a b (not (contains-sym? (list a b g) x)) (not (equal? a 0))
         (equal? (try (simplify (expand (list '- Q (list '+ (list '* a (list '^ x 2)) (list '* b x) g)))) (lambda (e) 'err)) 0)
         (list a b g))))

; параметризации: список (X ρ W) — x = X(w), Q^(1/m) = ρ(w), w = W(x, Q^(1/m))
(define (nb-params Q m x w)
  (let ((L (list '^ Q (/ 1 m))))
    (cond ((nb-linear Q x)
           (let ((c (car (nb-linear Q x))) (d (cadr (nb-linear Q x))))
             (list (list (list '/ (list '- (list '^ w m) c) d) w L))))
          ((nb-moebius Q x)
           ; Q = (n₀ + n₁x)/(d₀ + d₁x): wᵐ = Q ⇔ x = (n₀ − d₀wᵐ)/(d₁wᵐ − n₁)
           (let* ((nd (nb-moebius Q x)) (n0 (nth nd 0)) (n1 (nth nd 1)) (d0 (nth nd 2)) (d1 (nth nd 3)) (wm (list '^ w m)))
             (list (list (list '/ (list '- n0 (list '* d0 wm)) (list '- (list '* d1 wm) n1)) w L))))
          ((not (= m 2)) '())
          (else
           (let ((abg (nb-quadratic Q x)))
             (if (not abg) '()
                 (let* ((al (car abg)) (be (cadr abg)) (ga (caddr abg))
                        (A (nb-const-sqrt al)) (C (and (not (equal? ga 0)) (nb-const-sqrt ga)))
                        (roots (nb-rational-roots Q x)))
                   (append
                    ; √Q = w − A·x: x = (w² − γ)/(β + 2A·w)
                    (if A (let ((X (list '/ (list '- (list '^ w 2) ga) (list '+ be (list '* 2 A w)))))
                            (list (list X (list '- w (list '* A X)) (list '+ (list '* A x) L))))
                        '())
                    ; √Q = x·w + C: x = (2C·w − β)/(α − w²)
                    (if C (let ((X (list '/ (list '- (list '* 2 C w) be) (list '- al (list '^ w 2)))))
                            (list (list X (list '+ (list '* X w) C) (list '/ (list '- L C) x))))
                        '())
                    ; √Q = w·(x − r), Q = α(x − r)(x − s): x = (r·w² − α·s)/(w² − α)
                    (if (and (pair? roots) (not A))
                        (let* ((r (car roots)) (s (nb-other-root al be r))
                               (X (list '/ (list '- (list '* r (list '^ w 2)) (list '* al s)) (list '- (list '^ w 2) al))))
                          (list (list X (list '* w (list '- X r)) (list '/ L (list '- x r)))))
                        '())))))))))

; дробно-линейное Q = (n₀ + n₁x)/(d₀ + d₁x), d₁ ≠ 0, n₁d₀ − n₀d₁ ≠ 0 → (n₀ n₁ d₀ d₁) или #f
(define (nb-moebius Q x)
  (let* ((tg (try (together Q) (lambda (e) #f)))
         (N (and tg (numer tg))) (D (and tg (denom tg)))
         (ln (and N (if (contains-sym? N x) (nb-linear N x) (list N 0))))
         (ld (and D (contains-sym? D x) (nb-linear D x))))
    (and ln ld
         (not (equal? (try (simplify (expand (list '- (list '* (cadr ln) (car ld)) (list '* (car ln) (cadr ld))))) (lambda (e) 0)) 0))
         (list (car ln) (cadr ln) (car ld) (cadr ld)))))

(define (nb-other-root al be r) (simplify (list '- (list '/ (list '* -1 be) al) r)))
; рациональные (над полем коэффициентов) корни квадратичного Q: линейные множители factor-list
(define (nb-rational-roots Q x)
  (let ((fl (try (factor-list (expand Q)) (lambda (e) #f))))
    (if (not fl) '()
        (filter (lambda (r) r)
                (map (lambda (pe) (let ((lin (nb-linear (car pe) x)))
                                    (and lin (try (simplify (list '/ (list '* -1 (car lin)) (cadr lin))) (lambda (e) #f)))))
                     (cdr fl))))))

; Q^r → ρ^(m·r) на любой глубине (в том числе в основаниях других радикалов); прочее без изменений
(define (nb-tower-rw e x Q m rho)
  (cond ((not (op-expr? e)) e)
        ((not (contains-sym? e x)) e)
        (else
         (let ((r (nb-rad e x)))
           (if (and r (equal? (car r) Q))
               (list '^ rho (* m (cdr r)))
               (cons (car e) (map (lambda (a) (nb-tower-rw a x Q m rho)) (cdr e))))))))

; переменная параметра своего уровня башни (на уровне ниже — другая: подстановка x → X(w) не должна совпасть с w)
(define (nb-tower-var) (string->symbol (string-append "nb-t" (to-string nb-depth))))

; есть радикал, в основании которого стоит радикал (форма башни; как в nb-applicable?, без проверки глубины)
(define (nb-tower-shape? f x)
  (let ((rs (nb-collect f x)))
    (and (pair? rs) (not (equal? rs 'bad))
         (any? (lambda (r) (pair? (let ((c (nb-collect (car r) x))) (if (equal? c 'bad) '() c)))) rs))))

(define (nb-tower-one f x Q m par)
  (let* ((w (nb-tower-var)) (X (car par)) (rho (cadr par)) (W (caddr par))
         (f1 (nb-tower-rw f x Q m rho))
         (f2 (replace-expr f1 x X))
         (dX (try (diff w X) (lambda (e) #f)))
         (g (and dX (try (simplify (list '* f2 dX)) (lambda (e) #f)))))
    (cond ((or (not g) (contains-sym? g x)) (set! nb-why 'tower-rewrite) #f)
          (else
           (set! nb-depth (+ nb-depth 1))
           ; башня глубже двух уровней: g — снова башня (на уровень ниже) — сразу тот же приём по w, затем общий каскад
           (let ((G (unwind-protect (try (or (and (nb-tower-shape? g w) (nb-tower g w)) (integrate g w)) (lambda (e) #f))
                                    (set! nb-depth (- nb-depth 1)))))
             (cond ((or (not G) (equal? G 'unknown) (int-has-integrate? G)) (set! nb-why 'tower-integral-fails) #f)
                   (else
                    (let* ((F0 (replace-expr G w W))
                           (F (try (simplify F0) (lambda (e) F0))))
                      (cond ((and (not (contains-sym? F w)) (not (he-piecewise-new? F f))
                                  (int-check F f x) (su-num-ok? F f x))
                             (set! nb-why #f) F)
                            (else (set! nb-why 'tower-check-fails) #f))))))))))

(define (nb-tower f x)
  (let* ((rs (nb-collect f x))
         (ib (and (pair? rs) (not (equal? rs 'bad)) (nb-inner-bases rs x))))
    (if (not (and ib (= (length ib) 1)))
        (begin (set! nb-why 'tower-form) #f)
        (let* ((Q (car (car ib))) (m (nb-den-all (cdr (car ib))))
               (ps (nb-params Q m x (nb-tower-var))))
          (if (null? ps)
              (nb-a2 f x)
              (let loop ((ps ps))
                (cond ((null? ps) #f)
                      (else (or (nb-tower-one f x Q m (car ps)) (loop (cdr ps)))))))))))

; ---------- BLAKE.A2: башня с внутренним квартиком — псевдоэллиптика √(a·x² + √(a²x⁴ + b)) ----------
; f = R(x, s, N): s = √P, P = a²x⁴ + b (b > 0), N = √Q, Q = a·x² + s. Положим n = N, v = n² = Q: s − a·x² = b/v, поэтому
;   x² = (v² − b)/(2a·v) =: X2(v), s = (v² + b)/(2v), а y = x·n подчиняется конике y² = x²·v = (v² − b)/(2a).
; Кривая рода 1 (x и n связаны n⁴ − 2a·x²·n² − b = 0), но у неё автоморфизмы x → −x при неподвижном n (ρ) и (x, n) → (−x, −n) (σ).
; Разложим f по чётности x: f = fe(x², n) + x·φ(x², n).
;  · x·φ dx = ½·φ dX2 — ρ-инвариантная часть, рациональная по n: подстановка t = n (внешний радикал √Q), x² = X2(n²).
;  · fe dx, fe нечётна по n, fe = n·ρ(v): n dx = v·X2′(v)/(2y) dv — σ-инвариантная часть, сводится к конике y² = (v² − b)/(2a)
;    с рациональной точкой (v, y) = (β, 0), β = √b: v = β(1 + 2a·k²)/(1 − 2a·k²), y = 2β·k/(1 − 2a·k²), k = y/(v + β) = x·N/(Q + β) —
;    рациональная функция от k, интеграл по k — обычный каскад; обратная подстановка k = x·N/(Q + β) однозначна по знаку x.
; Ответ F = G_A(k(x)) + G_B(N) принимается только после int-check по исходному f и численной проверки F. Нечётная по n часть fe
; (интеграл на кривой рода 1) не берётся — отказ. Источник идеи — разложение по автоморфизмам (BLAKE.md, «Кто в мире это решает»).

(define nb-a2-n 'nb-a2n)
(define nb-a2-v 'nb-a2v)
(define nb-a2-k 'nb-a2k)

(define (nb-a2-same? a b)
  (or (equal? a b) (equal? (try (simplify (expand (list '- a b))) (lambda (e) 'err)) 0)))

; замена радикалов: √Q → n, √P → S(n); любой иной радикал — 'nb-fail
(define (nb-a2-rw e x P Q n S)
  (cond ((not (op-expr? e)) e)
        ((not (contains-sym? e x)) e)
        (else
         (let ((r (nb-rad e x)))
           (cond ((and r (nb-a2-same? (car r) Q)) (list '^ n (* 2 (cdr r))))
                 ((and r (nb-a2-same? (car r) P)) (list '^ S (* 2 (cdr r))))
                 (r 'nb-fail)
                 (else (let ((kids (map (lambda (a) (nb-a2-rw a x P Q n S)) (cdr e))))
                         (if (member? 'nb-fail kids) 'nb-fail (cons (car e) kids)))))))))

; коэффициенты (c0 c1 …) многочлена p по y: список или #f
(define (nb-a2-cf p y)
  (let ((cs (try (coefficients p y) (lambda (e) #f))))
    (and cs (list? cs) cs)))
(define (nb-a2-horner cs rep)
  (cons '+ (let loop ((l cs) (j 0) (acc '()))
             (if (null? l) (reverse acc)
                 (loop (cdr l) (+ j 1) (cons (list '* (car l) (list '^ rep j)) acc))))))
; чётность списка коэффициентов: 'zero, 'even, 'odd или 'mixed
(define (nb-a2-parity cs)
  (let* ((ev (let loop ((l cs) (i 0) (acc '())) (if (null? l) (reverse acc) (loop (cdr l) (+ i 1) (if (even? i) (cons (car l) acc) acc)))))
         (od (let loop ((l cs) (i 0) (acc '())) (if (null? l) (reverse acc) (loop (cdr l) (+ i 1) (if (odd? i) (cons (car l) acc) acc)))))
         (z? (lambda (l) (every? (lambda (c) (equal? c 0)) l))))
    (cond ((and (z? ev) (z? od)) 'zero) ((z? od) 'even) ((z? ev) 'odd) (else 'mixed))))
(define (nb-a2-half cs odd?)   ; коэффициенты при y^(2j) (или y^(2j+1)) по порядку j
  (let loop ((l cs) (i 0) (acc '()))
    (if (null? l) (reverse acc)
        (loop (cdr l) (+ i 1) (if (equal? (even? i) (not odd?)) (cons (car l) acc) acc)))))

; e — рациональная функция от y; если она чётна по y, то выражение через rep = y² (0, если e ≡ 0), иначе #f
(define (nb-a2-evenify e y rep)
  (let* ((tg (try (together e) (lambda (z) #f)))
         (N (and tg (try (expand (numer tg)) (lambda (z) #f))))
         (D (and tg (try (expand (denom tg)) (lambda (z) #f))))
         (cn (and N (nb-a2-cf N y)))
         (cd (and D (nb-a2-cf D y))))
    (and cn cd
         (let ((pn (nb-a2-parity cn)) (pd (nb-a2-parity cd)))
           (cond ((equal? pn 'zero) 0)
                 ((or (equal? pn 'mixed) (equal? pd 'mixed) (equal? pd 'zero)) #f)
                 ((not (equal? pn pd)) #f)
                 (else (let ((o (equal? pn 'odd)))
                         (list '/ (nb-a2-horner (nb-a2-half cn o) rep) (nb-a2-horner (nb-a2-half cd o) rep)))))))))

; Q = a·x² + √P, P − (a·x²)² = b без x, b ≠ 0 → (a b) или #f
(define (nb-a2-shape P Q x)
  (let* ((s (list '^ P 1/2))
         (U (try (simplify (list '- Q s)) (lambda (e) #f)))
         (a (and U (null? (nb-collect U x)) (try (simplify (list '/ U (list '^ x 2))) (lambda (e) #f))))
         (b (and a (not (contains-sym? a x)) (not (equal? a 0))
                 (try (simplify (expand (list '- P (list '^ U 2)))) (lambda (e) #f)))))
    (and b (not (contains-sym? b x)) (not (equal? b 0))
         (or (not (number? b)) (> b 0))
         (list a b))))

(define (nb-a2 f x)
  (set! nb-why 'tower-no-param)
  (let* ((rs (nb-collect f x))
         (ib (and (pair? rs) (not (equal? rs 'bad)) (nb-inner-bases rs x)))
         (outer (and ib (filter (lambda (r) (pair? (nb-collect (car r) x))) rs))))
    (if (not (and ib (= (length ib) 1) (pair? outer)))
        #f
        (let* ((P (car (car ib))) (Q (car (car outer)))
               (deg (try (degree (expand P) x) (lambda (e) #f)))
               (ab (and (equal? deg 4) (nb-a2-shape P Q x))))
          (if (not ab) #f
              (begin (set! nb-why 'a2-rewrite) (nb-a2-run f x P Q (car ab) (cadr ab))))))))

(define (nb-a2-int g y)
  (if (equal? g 0) 0
      (begin (set! nb-depth (+ nb-depth 1))
             (unwind-protect (try (integrate g y) (lambda (e) #f))
                             (set! nb-depth (- nb-depth 1))))))

(define (nb-a2-run f x P Q a b)
  (let* ((n nb-a2-n) (v nb-a2-v) (k nb-a2-k)
         (beta (try (simplify (list '^ b 1/2)) (lambda (e) #f)))
         (S (list '/ (list '+ (list '^ n 4) b) (list '* 2 (list '^ n 2))))
         (f1 (nb-a2-rw f x P Q n S))
         (X2n (list '/ (list '- (list '^ n 4) b) (list '* 2 a (list '^ n 2))))
         (X2v (list '/ (list '- (list '^ v 2) b) (list '* 2 a v))))
    (if (or (not beta) (equal? f1 'nb-fail) (contains-sym? f1 k)) #f
        (let* ((fm (try (subst (list '= x (list '- x)) f1) (lambda (e) #f)))
               (fe (and fm (try (simplify (list '/ (list '+ f1 fm) 2)) (lambda (e) #f))))
               (fo (and fm (try (simplify (list '/ (list '- f1 fm) (list '* 2 x))) (lambda (e) #f))))
               (phi (and fo (nb-a2-evenify fo x X2n)))
               (fen (and fe (nb-a2-evenify fe x X2n)))
               (rho (and fen (nb-a2-evenify (list '/ fen n) n v))))
          (cond ((not (and phi rho)) (set! nb-why 'a2-parity) #f)
                (else
                 (let* ((N0 (list '^ Q 1/2))
                        (gB (try (simplify (list '* 1/2 phi (diff n X2n))) (lambda (e) #f)))
                        (den (list '- 1 (list '* 2 a (list '^ k 2))))
                        (V (list '* beta (list '/ (list '+ 1 (list '* 2 a (list '^ k 2))) den)))
                        (Y (list '/ (list '* 2 beta k) den))
                        (gA (try (together (simplify (list '* (subst (list '= v V) (list '* rho v (diff v X2v)))
                                                           (list '/ (diff k V) (list '* 2 Y)))))
                                 (lambda (e) #f)))
                        (GB (and gB (nb-a2-int gB n)))
                        (GA (and GB (not (int-has-integrate? GB)) (not (equal? GB 'unknown)) gA (nb-a2-int gA k))))
                   (cond ((or (not GB) (not GA) (equal? GA 'unknown) (equal? GB 'unknown)
                              (int-has-integrate? GA) (int-has-integrate? GB))
                          (set! nb-why 'a2-integral-fails) #f)
                         (else
                          (let* ((K (list '/ (list '* x N0) (list '+ Q beta)))
                                 (F0 (list '+ (replace-expr GA k K) (replace-expr GB n N0)))
                                 (F (try (simplify F0) (lambda (e) F0))))
                            (cond ((and (not (contains-sym? F k)) (not (contains-sym? F n)) (not (he-piecewise-new? F f))
                                        (int-check F f x) (su-num-ok? F f x))
                                   (set! nb-why #f) F)
                                  (else (set! nb-why 'a2-check-fails) #f))))))))))))

; (int-nested-subst f x) → F (F′ = f, int-check + численная проверка F) или #f; причина — (int-nested-stats)
(define (int-nested-subst f x)
  (set! nb-why 'form)
  (let ((r (int-call-with-budget int-nested-time-limit
                                 (lambda () (try (or (nb-run f x) (nb-tower f x)) (lambda (e) (set! nb-why 'error) #f))))))
    (cond ((and (pair? r) (equal? (car r) 'ok)) (cadr r))
          (else (set! nb-why 'timeout) #f))))
