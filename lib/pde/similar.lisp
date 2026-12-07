; similar.lisp — автомодельные решения и бигармоническое уравнение (шаг PDE.7)
; 1) Масштабная симметрия x → λ^a x, t → λ^b t, u → λ^c u: показатели (a b c) — ядро линейной системы (как dimension-matrix в units):
;    строки — равенство весов слагаемых уравнения и согласие с данными (u(x,0) = f(x) однородна степени s: c = a·s; u(0,t) = g(t):
;    c = b·q; u(∞,t) = u∞ ≠ 0: c = 0; δ-данные: степень −1). Ядро размерности 1 — группа определена; 0 или ≥ 2 — отказ с причиной.
; 2) Переменная ξ = x/t^β, β = a/b, анзац u = t^γ·f(ξ), γ = c/b. Подстановка → ОДУ: производные анзаца считаются по правилу цепочки
;    над символами F₀, F₁, … (при t = 1, x = ξ ОДУ получается без остатка по t, так как уравнение однородно по весу).
; 3) ОДУ решает dsolve (если ответ — степенной ряд, он не принимается); линейное ОДУ второго порядка в виде полной производной
;    A f″ + B f′ + C f = (A f′ + D f)′ сводится к первому порядку с константой потока K. Константы — из условий на ξ = 0 и ξ → ±∞
;    (предел; при неизвестном пределе — численный рост на ξ = 10, 20); δ-данные добавляют условие массы ∫ f dξ = M.
; 4) Сертификат: pdsolve-check ответа (уравнение и условия). ОДУ без замкнутого решения (Блазиус) — ответ «анзац + ОДУ + условия»,
;    статус partial, проверка — сведение (подстановка пробных функций в уравнение и в ОДУ, совпадение с точностью до t^q).
; 5) Колеблющаяся граница u(0,t) = a cos ωt + b sin ωt (тепло, Стокс): комплексная амплитуда u = Re((a − ib)e^{iωt}F(y)), k F″ = iωF.
; 6) Бигармоническое Δ²u = 0: многочлены (ядро линейной системы по коэффициентам), радиальные 1, r², r^{2−n}, r^{4−n} (с логарифмом
;    при совпадении показателей), функция Эри φ: σ_xx = φ_yy, σ_yy = φ_xx, σ_xy = −φ_xy; проверка Δ²φ = 0 и равновесия.
(module pde
  (export pde-scaling pde-similarity pde-biharmonic-polynomials pde-biharmonic-radial pde-airy-stress pde-airy-check))

; ---------- векторы весов (a b c) ----------

(define (pss-vadd a b) (map2 + a b))
(define (pss-vscale a k) (map (lambda (z) (* k z)) a))
(define (pss-vsub a b) (pss-vadd a (pss-vscale b -1)))
(define (pss-dot a b) (apply + (map2 * a b)))
(define (pss-unit i) (nth '((1 0 0) (0 1 0) (0 0 1)) i))
; вес узла-производной (i j) = c − i·a − j·b
(define (pss-node-w idx) (list (- 0 (car idx)) (- 0 (cadr idx)) 1))

; вес множителя слагаемого или 'bad
(define (pss-factor-w g syms idxs vars)
  (cond ((and (symbol? g) (pde-pos g syms)) (pss-node-w (nth idxs (pde-pos g syms))))
        ((and (pair? g) (equal? (car g) '^) (symbol? (cadr g)) (pde-pos (cadr g) syms) (number? (caddr g)))
         (pss-vscale (pss-node-w (nth idxs (pde-pos (cadr g) syms))) (caddr g)))
        ((pde-free-of? g (append syms vars)) '(0 0 0))
        ((and (symbol? g) (pde-pos g vars)) (pss-unit (pde-pos g vars)))
        ((and (pair? g) (equal? (car g) '^) (symbol? (cadr g)) (pde-pos (cadr g) vars) (number? (caddr g)))
         (pss-vscale (pss-unit (pde-pos (cadr g) vars)) (caddr g)))
        (else 'bad)))

(define (pss-term-w term syms idxs vars)
  (let loop ((fs (pdt-factors term)) (w '(0 0 0)))
    (cond ((null? fs) w)
          (else (let ((fw (pss-factor-w (car fs) syms idxs vars)))
                  (if (equal? fw 'bad) 'bad (loop (cdr fs) (pss-vadd w fw))))))))

; ---------- однородность данных ----------

; степень однородности r по w: r(λw) = λ^s r(w); #f — не однородна
(define (pss-degree r w)
  (cond ((not (pde-has? r w)) 0)
        ((equal? r w) 1)
        ((and (pair? r) (equal? (car r) '^) (number? (caddr r)))
         (let ((d (pss-degree (cadr r) w))) (and d (* d (caddr r)))))
        ((and (pair? r) (equal? (car r) '*))
         (let loop ((fs (cdr r)) (s 0))
           (if (null? fs) s
               (let ((d (pss-degree (car fs) w))) (and d (loop (cdr fs) (+ s d)))))))
        ((and (pair? r) (equal? (car r) '+))
         (let ((ds (map (lambda (z) (pss-degree z w)) (cdr r))))
           (and (every? (lambda (d) d) ds) (pde-all-equal? ds) (car ds))))
        ((and (pair? r) (equal? (car r) 'dirac) (= (length r) 2) (equal? (cadr r) w)) -1)
        ((and (pair? r) (member? (car r) '(heaviside sign)) (= (length r) 2) (equal? (cadr r) w)) 0)
        ((and (pair? r) (equal? (car r) 'abs) (= (length r) 2) (equal? (cadr r) w)) 1)
        (else #f)))

; ---------- показатели ----------

; узлы уравнения: (N nodes syms idxs Ns) — N нормализовано с вычисленными diff (нелинейные (u²)_xx раскрыты)
(define (pss-eq-parts eq uv)
  (pde-quiet (lambda () (pss-eq-parts-1 eq uv))))

(define (pss-eq-parts-1 eq uv)
  (let* ((u (car uv)) (vars (cdr uv))
         (N (pde-normalize (pde-eval-diffs (pde-prep eq uv))))
         (nodes (pde-nodes N u vars '()))
         (syms (pde-fresh-syms (length nodes)))
         (idxs (map (lambda (nd) (pde-node-index nd u vars)) nodes))
         (Ns (pde-sub-nodes N nodes syms)))
    (list N nodes syms idxs Ns)))

; строки линейной системы: уравнение (веса слагаемых равны) и данные; 'bad-… — причина отказа (строка)
(define (pss-eq-rows Ns syms idxs vars)
  (let* ((terms (pdt-terms Ns))
         (ws (map (lambda (tm) (pss-term-w tm syms idxs vars)) terms)))
    (cond ((any? (lambda (w) (equal? w 'bad)) ws)
           "слагаемое не степенное по неизвестной и производным (или коэффициент зависит от x, t не степенью)")
          (else (map (lambda (w) (pss-vsub w (car ws))) (cdr ws))))))

(define (pss-cond-row c uv)
  ; → () | (строка) | строка-причина
  (cond ((equal? (car c) 'bounded) '())
        (else
         (let* ((u (car uv)) (vars (cdr uv))
                (idx (pde-node-index (cadr c) u vars))
                (bs (caddr c)) (rhs (cadddr c)))
           (cond ((not idx) "условие не на неизвестную и её производную")
                 ((not (= (length bs) 1)) "условие в точке (обе переменные фиксированы) не инвариантно")
                 (else
                  (let* ((v (car (car bs))) (val (cadr (car bs))) (vi (pde-pos v vars))
                         (w (nth vars (- 1 vi))))
                    (cond ((not (or (pde-zero? val) (pde-inf-sign val)))
                           "условие на конечной точке, отличной от 0, масштабно не инвариантно")
                          ((pde-zero? rhs) '())
                          ((pde-has? rhs v) "данные зависят от переменной условия")
                          (else
                           (let ((d (pss-degree rhs w)))
                             (if d
                                 (list (pss-vsub (pss-node-w idx) (pss-vscale (pss-unit (- 1 vi)) d)))
                                 "данные условия не однородны по степени")))))))))))

; ядро (e1 e2 c) или строка-причина; результат — (вектор . число-строк)
(define (pss-exponents rows)
  (let ((ns (if (null? rows) (list '(1 0 0) '(0 1 0) '(0 0 1)) (units::un-nullspace rows 3))))
    (cond ((null? ns) "масштабной симметрии нет: показатели уравнения и данных несовместны (линейная система имеет только нулевое решение)")
          ((not (null? (cdr ns)))
           (string-append "семейство групп (размерность ядра " (to-string (length ns))
                          "): данные не фиксируют показатели — выбор неоднозначен"))
          (else (car ns)))))

; ---------- роли переменных ----------

(define (pss-var-orders idxs n)
  (map (lambda (i) (foldl (lambda (a ix) (max a (nth ix i))) 0 idxs)) (range n)))

; переменная «времени»: из образца (тепло, волна), иначе — с меньшим порядком производных (u_t против u_xx; Блазиус: x против y), иначе последняя
(define (pss-pick-time cls vars idxs)
  (let* ((info (pde-field cls :pattern-info))
         (p (and (list? info) (pde-pos :time info)))
         (tp (and p (nth info (+ 1 p))))
         (o (pss-var-orders idxs 2)))
    (cond ((and tp (pde-pos tp vars)) tp)
          ((< (car o) (cadr o)) (car vars))
          ((< (cadr o) (car o)) (cadr vars))
          (else (cadr vars)))))

; ---------- показатели, переменная и анзац ----------

; → (:time t :space x :beta β :gamma γ :exps (a b c) :parts … :q q) или (ch-fail …)
(define (pss-scaling-core eq uv cls pc)
  (let* ((parts (pss-eq-parts eq uv)) (nodes (cadr parts)) (syms (caddr parts)) (idxs (nth parts 3)) (Ns (nth parts 4))
         (vars (cdr uv)))
    (if (null? nodes) (ch-fail "уравнение не содержит неизвестной"))
    (let ((eqrows (pss-eq-rows Ns syms idxs vars)))
      (if (string? eqrows) (ch-fail eqrows))
      (let ((crows (map (lambda (c) (pss-cond-row c uv)) pc)))
        (if (any? string? crows) (ch-fail (car (filter string? crows))))
        (let ((ex (pss-exponents (append eqrows (apply append crows)))))
          (if (string? ex) (ch-fail ex))
          (let* ((tv (pss-pick-time cls vars idxs)) (ti (pde-pos tv vars)) (sv (nth vars (- 1 ti)))
                 (et (nth ex ti)) (es (nth ex (- 1 ti)))
                 (w0 (pss-term-w (car (pdt-terms Ns)) syms idxs vars)))
            (cond ((pde-zero? et) (ch-fail "показатель переменной времени равен нулю: автомодельной переменной нет"))
                  ((pde-zero? es) (ch-fail "показатель пространственной переменной равен нулю: автомодельной переменной нет"))
                  (else
                   (list :time tv :space sv :beta (/ es et) :gamma (/ (nth ex 2) et) :exps (pss-vscale ex (/ 1 et))
                         :parts parts :q (/ (pss-dot w0 ex) et))))))))))

(define (pss-xi-symbol eq)
  (cond ((not (pde-has? eq 'xi)) 'xi) ((not (pde-has? eq 'zeta)) 'zeta) (else 'eta)))

; ---------- сведение к ОДУ ----------

(define (pss-F m) (string->symbol (string-append "pssF" (to-string m))))

; полная производная анзаца по v: F_m — независимые символы, ξ = s·t^{−β}
(define (pss-apply-D e v sv tv beta nmax)
  (let loop ((m 0) (acc (simplify (diff v e))))
    (if (> m nmax)
        acc
        (let ((dF (simplify (diff (pss-F m) e))))
          (loop (+ m 1)
                (if (pde-zero? dF)
                    acc
                    (simplify (+ acc (* dF (pss-F (+ m 1))
                                        (if (equal? v sv) (^ tv (- 0 beta)) (* -1 beta sv (^ tv (- (- 0 beta) 1)))))))))))))

; выражение узла (i j) от F_m и (s, t); значение при t = 1, s = ξ
(define (pss-node-expr idx vars sv tv beta gamma nmax xi)
  (let* ((U (* (^ tv gamma) (pss-F 0)))
         (ds (append (map (lambda (k) (car vars)) (range (car idx))) (map (lambda (k) (cadr vars)) (range (cadr idx)))))
         (E (foldl (lambda (e v) (pss-apply-D e v sv tv beta nmax)) U ds)))
    (simplify (subst (list (list tv 1) (list sv xi)) E))))

(define (pss-chain m ff xi)
  (let loop ((k m) (e (list ff xi)))
    (if (= k 0) e (loop (- k 1) (list 'diff e xi)))))

; ОДУ от F_m (левая часть = 0)
(define (pss-ode-F sc uv xi)
  (let* ((parts (pde-field (cons 'x sc) :parts))
         (vars (cdr uv)) (tv (pde-field (cons 'x sc) :time)) (sv (pde-field (cons 'x sc) :space))
         (beta (pde-field (cons 'x sc) :beta)) (gamma (pde-field (cons 'x sc) :gamma))
         (syms (caddr parts)) (idxs (nth parts 3)) (Ns (nth parts 4))
         (nmax (foldl (lambda (a ix) (max a (apply + ix))) 0 idxs))
         (exprs (map (lambda (ix) (pss-node-expr ix vars sv tv beta gamma nmax xi)) idxs)))
    (simplify (expand (subst (map2 list syms exprs) Ns)))))

; ---------- пределы на бесконечности ----------

(define pss-consts '(pi %i e inf -inf infinity oo +inf pinf ninf))

; параметры выражения: символы-аргументы, кроме s, констант и голов
(define (pss-syms e s acc)
  (cond ((symbol? e) (if (or (equal? e s) (member? e pss-consts) (member? e acc)) acc (append acc (list e))))
        ((pair? e) (foldl (lambda (a z) (pss-syms z s a)) acc (cdr e)))
        (else acc)))

(define (pss-inf? x) (member? x '(pinf ninf)))
(define (pss-bad? l) (or (not l) (and (pair? l) (equal? (car l) 'numeric)) (equal? l 'diverge)))

; значения δ, θ, sign в числовой точке (упрощатель их не вычисляет): δ(c ≠ 0) = 0, θ(c) = 0 | 1
(define (pss-sing e)
  (cond ((not (pair? e)) e)
        ((and (member? (car e) '(dirac heaviside sign)) (= (length e) 2) (number? (cadr e)) (not (= (cadr e) 0)))
         (cond ((equal? (car e) 'dirac) 0)
               ((equal? (car e) 'heaviside) (if (> (cadr e) 0) 1 0))
               (else (if (> (cadr e) 0) 1 -1))))
        (else (map pss-sing e))))
(define (pss-sign-of z)
  (cond ((number? z) (cond ((> z 0) 1) ((< z 0) -1) (else 0)))
        ((true? (positive? z)) 1)
        ((true? (positive? (- 0 z))) -1)
        (else #f)))

; численный рост: 0 (быстро убывает) | (numeric v) (конечный ненулевой) | diverge | #f
(define (pss-lim-num e s dir)
  (let* ((ps (pss-syms e s '()))
         (rules (map2 (lambda (p j) (list p (+ 1.3 (* 0.41 j)))) ps (range (length ps))))
         (val (lambda (x) (try (let ((v (eval-num (subst (cons (list s (* dir x)) rules) e)))) (if (number? v) v #f))
                               (lambda (er) #f))))
         (v1 (val 10.0)) (v2 (val 20.0)))
    (cond ((or (not v1) (not v2)) #f)
          ((and (< (abs v2) 1e-6) (< (abs v1) 1e-3)) 0)
          ((and (> (abs v2) 1.0) (> (abs v2) (* 3 (abs v1)))) 'diverge)
          ((and (> (abs v2) 1e-3) (< (abs (- v1 v2)) (* 0.1 (abs v2)))) (list 'numeric v2))
          (else #f))))

; предел e при s → ±∞ (dir = ±1): конечное выражение | pinf | ninf | diverge | (numeric v) | #f; параметры положительны
(define (pss-lim-core e s dir)
  (let ((inf (if (> dir 0) 'pinf 'ninf)))
    (cond ((not (pde-has? e s)) e)
          ((equal? e s) inf)
          ((not (pair? e)) #f)
          ((equal? (car e) '+)
           (let ((ls (map (lambda (z) (pss-lim-core z s dir)) (cdr e))))
             (cond ((any? (lambda (l) (pss-bad? l)) ls) #f)
                   ((every? (lambda (l) (not (pss-inf? l))) ls) (simplify (cons '+ ls)))
                   ((every? (lambda (l) (or (equal? l 'pinf) (not (pss-inf? l)))) ls) 'pinf)
                   ((every? (lambda (l) (or (equal? l 'ninf) (not (pss-inf? l)))) ls) 'ninf)
                   (else #f))))
          ((equal? (car e) '*)
           (let ((ls (map (lambda (z) (pss-lim-core z s dir)) (cdr e))))
             (cond ((any? (lambda (l) (pss-bad? l)) ls) #f)
                   ((every? (lambda (l) (not (pss-inf? l))) ls) (simplify (cons '* ls)))
                   ((any? (lambda (l) (and (not (pss-inf? l)) (pde-zero? l))) ls) #f)
                   (else
                    (let loop ((xs ls) (sg 1))
                      (cond ((null? xs) (if (> sg 0) 'pinf 'ninf))
                            ((equal? (car xs) 'pinf) (loop (cdr xs) sg))
                            ((equal? (car xs) 'ninf) (loop (cdr xs) (- 0 sg)))
                            (else (let ((z (pss-sign-of (car xs))))
                                    (if (and z (not (= z 0))) (loop (cdr xs) (* sg z)) #f)))))))))
          ((and (equal? (car e) '^) (number? (caddr e)))
           (let ((l (pss-lim-core (cadr e) s dir)) (n (caddr e)))
             (cond ((pss-bad? l) #f)
                   ((not (pss-inf? l)) (if (and (pde-zero? l) (< n 0)) #f (simplify (^ l n))))
                   ((> n 0) (if (equal? l 'pinf) 'pinf (if (integer? n) (if (= (remainder n 2) 0) 'pinf 'ninf) #f)))
                   (else 0))))
          ((and (equal? (car e) 'exp) (= (length e) 2))
           (let ((l (pss-lim-core (cadr e) s dir)))
             (cond ((pss-bad? l) #f)
                   ((equal? l 'pinf) 'pinf) ((equal? l 'ninf) 0)
                   (else (simplify (exp l))))))
          ((and (member? (car e) '(erf erfc atan)) (= (length e) 2))
           (let ((l (pss-lim-core (cadr e) s dir)))
             (cond ((pss-bad? l) #f)
                   ((equal? (car e) 'erf) (cond ((equal? l 'pinf) 1) ((equal? l 'ninf) -1) (else (simplify (list 'erf l)))))
                   ((equal? (car e) 'erfc) (cond ((equal? l 'pinf) 0) ((equal? l 'ninf) 2) (else (simplify (list 'erfc l)))))
                   (else (cond ((equal? l 'pinf) (/ 'pi 2)) ((equal? l 'ninf) (- 0 (/ 'pi 2))) (else (simplify (list 'atan l))))))))
          (else #f))))

(define (pss-lim e s dir)
  (let* ((ps (pss-syms e s '()))
         (specs (map (lambda (p) (list p positive)) ps))
         (r (assuming-call specs (lambda () (pss-lim-core e s dir)))))
    (cond (r r)
          (else
           (let ((l (assuming-call specs
                                   (lambda () (try (limit e s (if (> dir 0) 'inf '-inf)) (lambda (er) #f))))))
             (cond ((and l (not (pde-has? l 'limit)) (not (pde-has? l 'diff)))
                    (cond ((equal? l 'inf) 'pinf) ((equal? l '-inf) 'ninf) ((pss-inf? l) l) (else l)))
                   (else (pss-lim-num e s dir))))))))

; ---------- решение ОДУ ----------

(define (pss-calls Fe ff xi)
  (foldl (lambda (acc m) (pde-replace acc (pss-F m) (pss-chain m ff xi))) Fe (reverse (range 7))))

; (решение константы) или #f; принимаются только замкнутые ответы (степенной ряд — нет)
(define (pss-try-dsolve ode ff xi)
  (let ((r (ch-try (lambda () (pde-quiet (lambda () (dsolve ode (list ff xi))))))))
    (if (and r (pair? r) (equal? (car r) 'ode-solution) (equal? (ode-status r) 'ok)
             (not (equal? (ode::ode-field r :type) 'series))
             (pair? (ode-solutions r)) (null? (cdr (ode-solutions r)))
             (pair? (car (ode-solutions r))) (equal? (car (car (ode-solutions r))) '=)
             (not (pde-has? (ode-solutions r) 'root-of)))
        (list (caddr (car (ode-solutions r))) (ode::ode-field r :constants))
        #f)))

; линейное A F₂ + B F₁ + C F₀ = (A F₁ + D F₀)′ при D = B − A′, C = D′ → A F₁ + D F₀ = Kflux
(define (pss-exact-reduce Fe xi)
  (let* ((A (simplify (diff (pss-F 2) Fe))) (B (simplify (diff (pss-F 1) Fe))) (C (simplify (diff (pss-F 0) Fe))))
    (cond ((pde-has? Fe (pss-F 3)) #f)
          ((not (pde-zero? (simplify (- Fe (+ (* A (pss-F 2)) (* B (pss-F 1)) (* C (pss-F 0))))))) #f)
          ((or (pde-has? A (pss-F 0)) (pde-has? B (pss-F 1)) (pde-has? C (pss-F 2))) #f)
          (else
           (let ((D (simplify (- B (diff xi A)))))
             (if (pde-zero? (simplify (- C (diff xi D))))
                 (simplify (+ (* A (pss-F 1)) (* D (pss-F 0)) (* -1 'Kflux)))
                 #f))))))

; → (решение константы) или #f
(define (pss-ode-solve Fe ff xi)
  (let ((r1 (pss-try-dsolve (pss-calls Fe ff xi) ff xi)))
    (cond (r1 r1)
          (else
           (let ((red (pss-exact-reduce Fe xi)))
             (if red
                 (let ((r2 (pss-try-dsolve (pss-calls red ff xi) ff xi)))
                   (if r2 (list (car r2) (append (cadr r2) (list 'Kflux))) #f))
                 #f))))))

; ---------- условия на f ----------

(define (pss-derivs fsol xi)
  (let loop ((k 0) (e fsol) (acc '()))
    (if (> k 6) (reverse acc) (loop (+ k 1) (simplify (diff xi e)) (cons e acc)))))

(define (pss-subst-F E ds)
  (foldl (lambda (acc m) (pde-replace acc (pss-F m) (nth ds m))) E (range 7)))

; значение выражения r в точке s = val (δ, θ — по знаку точки)
(define (pss-eval-at r s val)
  (simplify (pss-sing (simplify (subst (list (list s val)) r)))))

; r = M·δ(s): M | #f
(define (pss-dirac-coef r s)
  (let ((d (list 'dirac s)))
    (cond ((equal? r d) 1)
          ((and (pair? r) (equal? (car r) '*) (= (length (filter (lambda (z) (equal? z d)) (cdr r))) 1))
           (let ((rest (filter (lambda (z) (not (equal? z d))) (cdr r))))
             (if (every? (lambda (z) (not (pde-has? z s))) rest) (simplify (cons '* rest)) #f)))
          (else #f))))

; спецификации условий на f: (zero E rhs) | (inf dir E d rhs) | (mass M); E — выражение от F_m (в ξ)
(define (pss-cond-specs pc uv sc xi line?)
  (let* ((vars (cdr uv))
         (tv (pde-field (cons 'x sc) :time)) (sv (pde-field (cons 'x sc) :space))
         (beta (pde-field (cons 'x sc) :beta)) (gamma (pde-field (cons 'x sc) :gamma))
         (ex (pde-field (cons 'x sc) :exps)) (parts (pde-field (cons 'x sc) :parts))
         (nmax (foldl (lambda (a ix) (max a (apply + ix))) 0 (nth parts 3))))
    (apply append
           (map (lambda (c)
                  (if (equal? (car c) 'bounded)
                      '()
                      (let* ((idx (pde-node-index (cadr c) (car uv) vars))
                             (b (car (caddr c))) (v (car b)) (val (cadr b)) (rhs (cadddr c))
                             (E (pss-node-expr idx vars sv tv beta gamma nmax xi))
                             (rho (pss-dot (pss-node-w idx) ex)))
                        (cond
                          ((and (equal? v sv) (pde-zero? val))
                           (list (list 'zero E (simplify (subst (list (list tv 1)) rhs)))))
                          ((and (equal? v sv) (pde-inf-sign val))
                           (list (list 'inf (pde-inf-sign val) E 0 (simplify (subst (list (list tv 1)) rhs)))))
                          ((and (equal? v tv) (pde-zero? val))
                           (let* ((d (/ rho beta))
                                  (rp (pss-eval-at rhs sv 1))
                                  (rm (if (and line? (not (integer? d)))
                                          (ch-fail "данные на всей прямой: показатель однородности не целый, знак ξ < 0 неоднозначен")
                                          (if line? (simplify (/ (pss-eval-at rhs sv -1) (^ -1 d))) 0)))
                                  (dc (if (pde-has? rhs 'dirac) (pss-dirac-coef rhs sv) 0)))
                             (if (not dc) (ch-fail "δ-данные в сложной форме: ожидается M·δ(x)"))
                             (append (list (list 'inf 1 E d rp))
                                     (if line? (list (list 'inf -1 E d rm)) '())
                                     (if (and (pde-has? rhs 'dirac) (equal? idx '(0 0))) (list (list 'mass dc)) '()))))
                          (else (ch-fail "условие при конечном значении переменной или при t → ∞ не поддержано"))))))
                pc))))

; решение с константами → значение f или (ch-fail …); cs — константы
(define (pss-impose fsol cs specs xi)
  (let* ((ds (pss-derivs fsol xi))
         (eqs '()) (zeros '()) (mass #f)
         (rules0 (map (lambda (c) (list c 0)) cs)))
    (for-each
     (lambda (sp)
       (cond
         ((equal? (car sp) 'zero)
          (set! eqs (cons (simplify (- (simplify (subst (list (list xi 0)) (pss-subst-F (cadr sp) ds))) (caddr sp))) eqs)))
         ((equal? (car sp) 'mass) (set! mass (cadr sp)))
         (else
          (let* ((dir (cadr sp)) (E (caddr sp)) (d (cadddr sp)) (rhs (car (cddddr sp)))
                 (expr (simplify (* (pss-subst-F E ds) (^ xi (- 0 d)))))
                 (e0 (simplify (subst rules0 expr)))
                 (L0 (pss-lim e0 xi dir)))
            (if (or (pss-bad? L0) (pss-inf? L0)) (ch-fail "предел частного решения на бесконечности не вычислен"))
            (let ((contrib '()))
              (for-each
               (lambda (c)
                 (let ((b (simplify (diff c expr))))
                   (if (any? (lambda (c2) (pde-has? b c2)) cs) (ch-fail "условие нелинейно по константам решения"))
                   (let ((L (pss-lim b xi dir)))
                     (cond ((or (equal? L 'diverge) (pss-inf? L)) (set! zeros (cons c zeros)))
                           ((and (pair? L) (equal? (car L) 'numeric))
                            (if (pde-zero? (simplify (- rhs L0)))
                                (set! zeros (cons c zeros))
                                (ch-fail "предел базисного решения известен лишь численно, а данные ненулевые")))
                           ((not L) (ch-fail "предел базисного решения на бесконечности не вычислен"))
                           (else (set! contrib (cons (* c L) contrib)))))))
               cs)
              (set! eqs (cons (simplify (+ L0 (* -1 rhs) (apply + contrib))) eqs)))))))
     specs)
    (let* ((f1 (simplify (subst (map (lambda (c) (list c 0)) zeros) fsol)))
           (meq (if mass
                    (let ((I (assuming-call (map (lambda (p) (list p positive)) (pss-syms f1 xi cs))
                                            (lambda () (try (integrate f1 xi '-inf 'inf) (lambda (er) #f))))))
                      (if (or (not I) (pde-has? I 'integrate)) (ch-fail "интеграл массы ∫ f dξ не вычислен"))
                      (list (simplify (- I mass))))
                    '()))
           (nz (filter (lambda (e) (not (pde-zero? e))) (append eqs meq)))
           (all (map (lambda (e) (list '= e 0)) nz))
           (need (filter (lambda (c) (pde-has? f1 c)) cs)))
      (if (null? need)
          (if (null? nz) f1 (ch-fail "условия несовместны"))
          (let* ((sl (try (set->list (solve all need)) (lambda (er) '()))))
            (cond ((or (null? sl) (not (null? (cdr sl)))) (ch-fail "условия не определяют константы (или несовместны)"))
                  ((not (= (length (car sl)) (length need))) (ch-fail "условия не определяют все константы решения"))
                  (else (simplify (subst (map (lambda (e) (list (cadr e) (caddr e))) (car sl)) f1)))))))))

; ---------- проверка сведения (для ответа без замкнутого решения ОДУ) ----------

; подстановка пробных f в уравнение и в ОДУ: P(x, t) = t^q · ODE(ξ) в двух точках
(define (pss-reduction-check eq uv sc Fe xi)
  (let* ((parts (pde-field (cons 'x sc) :parts)) (N (car parts))
         (tv (pde-field (cons 'x sc) :time)) (sv (pde-field (cons 'x sc) :space))
         (beta (pde-field (cons 'x sc) :beta)) (gamma (pde-field (cons 'x sc) :gamma)) (q (pde-field (cons 'x sc) :q))
         (params (filter (lambda (p) (not (member? p (cdr uv)))) (pss-syms N 'pss-none '())))
         (prules (map2 (lambda (p j) (list p (+ 1.3 (* 0.41 j)))) params (range (length params))))
         (tests (list (list 'exp (* 1/3 xi)) (+ (^ xi 3) (* 2 xi))))
         (pts '((0.7 1.3) (1.1 0.8))))
    (every?
     (lambda (g)
       (let* ((ans (* (^ tv gamma) (subst (list (list xi (* sv (^ tv (- 0 beta))))) g)))
              (P (pde-subst N uv ans))
              (Fg (pss-subst-F Fe (pss-derivs g xi))))
         (every?
          (lambda (pt)
            (let* ((x0 (car pt)) (t0 (cadr pt))
                   (left (eval-num (subst (append prules (list (list sv x0) (list tv t0))) P)))
                   (xin (eval-num (list '* x0 (list '^ t0 (- 0 beta)))))
                   (right (* (eval-num (list '^ t0 q)) (eval-num (subst (append prules (list (list xi xin))) Fg)))))
              (and (number? left) (number? right) (< (abs (- left right)) (* 1e-7 (+ 1 (abs left)))))))
          pts)))
     tests)))

; ---------- ответ ----------

(define (pss-record phrase eq ans)
  (cond ((equal? phrase 'scaling)
         (record-step 'pde-similarity "Автомодельное решение"
                      "масштабная симметрия x → λᵃx, t → λᵇt, u → λᶜu оставляет уравнение и данные инвариантными (показатели — ядро линейной системы); автомодельная переменная ξ = x/t^β, анзац u = t^γ·f(ξ)"
                      eq ans 'main))
        ((equal? phrase 'ode)
         (record-step 'pde-similarity "Автомодельное решение"
                      "подстановка анзаца сводит уравнение к обыкновенному для f(ξ); условия при x = 0 и при t = 0, x → ∞ переходят в условия при ξ = 0 и ξ → ∞"
                      eq ans 'main))
        ((equal? phrase 'solve)
         (record-step 'pde-similarity "Автомодельное решение"
                      "ОДУ решено, константы найдены из условий (предел на бесконечности, при δ-данных — сохранение массы); ответ u = t^γ·f(x/t^β)"
                      eq ans 'main))
        ((equal? phrase 'partial)
         (record-step 'pde-similarity "Автомодельное решение"
                      "ОДУ для f(ξ) в замкнутой форме не решается: ответ — анзац, ОДУ и условия на ξ (статус partial, сведение проверено подстановкой)"
                      eq ans 'main))
        ((equal? phrase 'polynomial)
         (record-step 'pde-similarity "Автомодельное решение"
                      "бигармоническое Δ²u = 0: многочлен заданной степени с неопределёнными коэффициентами; Δ² даёт линейную систему по коэффициентам, её ядро — базис решений"
                      eq ans 'main))
        (else
         (record-step 'pde-similarity "Автомодельное решение"
                      "комплексная амплитуда: u = Re(A·e^{iωt}·F(y)), k·F″ = iω·F; ограниченное решение F = e^{−(1+i)κy}, κ = √(ω/(2k)); вещественная часть — затухающая бегущая волна"
                      eq ans 'main))))

(define (pss-spec->eq sp xi)
  (cond ((equal? (car sp) 'zero)
         (list '= (list 'at (pss-calls (cadr sp) 'f xi) (list '= xi 0)) (caddr sp)))
        ((equal? (car sp) 'mass) (list '= (list 'integrate (list 'f xi) xi '-inf 'inf) (cadr sp)))
        (else (list '= (list 'limit (simplify (* (pss-calls (caddr sp) 'f xi) (^ xi (- 0 (cadddr sp))))) xi (if (> (cadr sp) 0) 'inf '-inf))
                    (car (cddddr sp))))))

(define (pss-note-params eq uv)
  (for-each (lambda (p) (ch-note! (list 'pde-positive p) "pde: параметр считается положительным"))
            (filter (lambda (p) (not (member? p (cdr uv)))) (pss-syms eq 'pss-none '()))))

(define (pss-ansatz uv sc xi f)
  (let ((tv (pde-field (cons 'x sc) :time)) (sv (pde-field (cons 'x sc) :space))
        (beta (pde-field (cons 'x sc) :beta)) (gamma (pde-field (cons 'x sc) :gamma)))
    (simplify (* (^ tv gamma) (subst (list (list xi (* sv (^ tv (- 0 beta))))) f)))))

(define (pss-heads e h acc)
  (cond ((and (pair? e) (equal? (car e) h) (= (length e) 2)) (if (member? e acc) acc (append acc (list e))))
        ((pair? e) (foldl (lambda (a z) (pss-heads z h a)) acc e))
        (else acc)))

; кратчайшая запись: как есть или a + b·erf z = (a + b) − b·erfc z (один и тот же аргумент erf)
(define (pss-tidy raw sv tv)
  (let* ((a0 (pdt-tidy raw sv tv 1))
         (es (pss-heads a0 'erf '())))
    (if (not (= (length es) 1))
        a0
        (let* ((E (car es)) (lin (simplify (expand (pde-replace a0 E 'pssE))))
               (b (simplify (diff 'pssE lin))) (a (simplify (subst '((pssE 0)) lin))))
          (if (or (pde-has? b 'pssE) (pde-has? a 'pssE))
              a0
              (let ((alt (simplify (+ (+ a b) (* -1 b (list 'erfc (cadr E)))))))
                (if (< (pdt-size alt) (pdt-size a0)) alt a0)))))))

(define (pss-main eq uv cls pc dom conds sc)
  (let* ((vars (cdr uv))
         (tv (pde-field (cons 'x sc) :time)) (sv (pde-field (cons 'x sc) :space))
         (beta (pde-field (cons 'x sc) :beta)) (gamma (pde-field (cons 'x sc) :gamma))
         (xi (pss-xi-symbol eq))
         (ent (pdt-dom-entry dom sv))
         (zero-cond? (any? (lambda (c) (and (equal? (car c) 'eq) (equal? (car (car (caddr c))) sv) (pde-zero? (cadr (car (caddr c)))))) pc))
         (line? (cond ((and ent (pdt-line? ent)) #t) ((and ent (pdt-half? ent)) #f) (zero-cond? #f) (else #t)))
         (Fe (pss-ode-F sc uv xi))
         (specs (pss-cond-specs pc uv sc xi line?))
         (ode (pss-ode-solve Fe 'f xi))
         (sol (if ode (ch-guard (lambda () (pss-impose (car ode) (cadr ode) specs xi))) #f))
         (ode-eq (list '= (simplify (pss-calls Fe 'f xi)) 0)))
    (vset! ch-notes 0 '())
    (pss-note-params eq uv)
    (cond
      ((and sol (not (ch-failure? sol)))
       (let* ((raw (pss-ansatz uv sc xi sol))
              (tidy (pss-tidy raw sv tv))
              (ans (list '= uv tidy))
              (d0? (every? (lambda (sp) (or (not (equal? (car sp) 'inf)) (pde-zero? (cadddr sp)))) specs))
              (dom2 (if (null? dom)
                        (list (list sv (if line? '-inf 0) 'inf) (list tv 0 'inf))
                        dom))
              (extra (if d0?
                         (if line? (list (pdt-bounded-cond uv sv 1) (pdt-bounded-cond uv sv -1)) (list (pdt-bounded-cond uv sv 1)))
                         '()))
              (args (append conds extra (list :domain dom2)))
              (det (pde-quiet (lambda () (pde-check-parts eq ans uv args))))
              (v (car det)))
         (cond ((equal? v #f) (ch-fail "ответ построен, но самопроверка не прошла: ответ не выдаётся"))
               ((not (member? v '(#t numeric partial))) (ch-fail "ответ построен, но проверить его подстановкой не удалось: ответ не выдаётся"))
               (else
                (begin
                  (if (step-log-enabled?)
                      (begin (pss-record 'scaling eq (pss-ansatz uv sc xi (list 'f xi)))
                             (pss-record 'ode eq ode-eq)
                             (pss-record 'solve eq ans)))
                  (pde-solution 'similarity (list ans) '() '() '() '() '() 'ok 'similarity v :class cls
                                :conditions (vref ch-notes 0) :exponents (pde-field (cons 'x sc) :exps)
                                :variable (list '= xi (* sv (^ tv (- 0 beta)))) :ode ode-eq))))))
      (else
       (let ((why (if sol (cadr sol) "ОДУ не решается dsolve (нет замкнутой формы)")))
         (if (not (pss-reduction-check eq uv sc Fe xi))
             (ch-fail "сведение к ОДУ не прошло проверку подстановкой: ответ не выдаётся"))
         (let ((ans (list '= uv (list '* (list '^ tv gamma) (list 'f (* sv (^ tv (- 0 beta))))))))
           (begin
             (if (step-log-enabled?)
                 (begin (pss-record 'scaling eq (pss-ansatz uv sc xi (list 'f xi)))
                        (pss-record 'ode eq ode-eq)
                        (pss-record 'partial eq ode-eq)))
             (pde-solution 'similarity (list ans) '() '() '() '() '() 'partial 'similarity 'partial :class cls
                           :conditions (vref ch-notes 0) :exponents (pde-field (cons 'x sc) :exps)
                           :variable (list '= xi (* sv (^ tv (- 0 beta)))) :ode ode-eq
                           :ode-conditions (map (lambda (sp) (pss-spec->eq sp xi)) specs)
                           :comment (string-append "ОДУ в замкнутой форме не решено: " why)))))))))

; ---------- колеблющаяся граница: комплексная амплитуда ----------

; rhs = a·cos(ωt) + b·sin(ωt) → (a b ω) | #f
(define (pss-split-trig rhs tv)
  (let loop ((ts (pdt-terms rhs)) (a 0) (b 0) (w #f))
    (if (null? ts)
        (and w (list a b w))
        (let* ((fs (pdt-factors (car ts)))
               (trs (filter (lambda (z) (and (pair? z) (member? (car z) '(cos sin)) (= (length z) 2) (pde-has? z tv))) fs))
               (rest (filter (lambda (z) (not (member? z trs))) fs)))
          (if (or (not (= (length trs) 1)) (any? (lambda (z) (pde-has? z tv)) rest))
              #f
              (let* ((z (car trs)) (om (simplify (/ (cadr z) tv)))
                     (co (simplify (cons '* rest))))
                (if (or (pde-has? om tv) (pde-zero? om) (and w (not (pde-zero? (simplify (- om w))))))
                    #f
                    (loop (cdr ts) (if (equal? (car z) 'cos) (+ a co) a) (if (equal? (car z) 'sin) (+ b co) b) om))))))))

; тепло u_t = k·u_ss, u(s = 0, t) = a cos ωt + b sin ωt, ограниченное при s → ∞: u = e^{−κs}(a cos(ωt − κs) + b sin(ωt − κs)), κ = √(ω/2k)
(define (pss-harmonic eq uv cls pc dom conds)
  (let* ((info (pde-field cls :pattern-info)))
    (if (not (and (equal? (pde-field cls :pattern) 'heat) (pde-field cls :homogeneous) (pde-pos :time info)))
        (ch-fail "комплексная амплитуда: нужно однородное уравнение теплопроводности"))
    (let* ((tv (nth info (+ 1 (pde-pos :time info))))
           (sv (if (equal? tv (cadr uv)) (caddr uv) (cadr uv)))
           (k (pde-field (cons 'info info) :coef))
           (bcs (filter (lambda (c) (and (equal? (car c) 'eq) (equal? (cadr c) uv) (equal? (caddr c) (list (list sv 0))))) pc)))
      (if (or (not (= (length bcs) 1))
              (not (every? (lambda (c) (or (equal? (car c) 'bounded) (member? c bcs))) pc)))
          (ch-fail "комплексная амплитуда: ровно одно условие u(0, t) = a cos ωt + b sin ωt (и ограниченность)"))
      (let ((tr (pss-split-trig (cadddr (car bcs)) tv)))
        (if (not tr) (ch-fail "краевое данное не вида a·cos ωt + b·sin ωt"))
        (begin
          (pdt-pos! k "тепло")
          (ch-note! (list 'pde-positive (caddr tr)) "pde: частота считается положительной")
          (let* ((a (car tr)) (b (cadr tr)) (w (caddr tr))
                 (kap (simplify (^ (/ w (* 2 k)) 1/2)))
                 (ph (- (* w tv) (* kap sv)))
                 (ans (list '= uv (simplify (* (exp (* -1 kap sv)) (+ (* a (cos ph)) (* b (sin ph)))))))
                 (dom2 (if (null? dom) (list (list sv 0 'inf) (list tv 0 'inf)) dom))
                 (args (append conds (list (pdt-bounded-cond uv sv 1)) (list :domain dom2)))
                 (det (pde-quiet (lambda () (pde-check-parts eq ans uv args))))
                 (v (car det)))
            (cond ((equal? v #f) (ch-fail "ответ построен, но самопроверка не прошла: ответ не выдаётся"))
                  ((not (member? v '(#t numeric partial))) (ch-fail "ответ построен, но проверить его подстановкой не удалось: ответ не выдаётся"))
                  (else
                   (begin
                     (if (step-log-enabled?) (pss-record 'harmonic eq ans))
                     (pde-solution 'closed (list ans) '() '() '() '() '() 'ok 'similarity v :class cls
                                   :conditions (vref ch-notes 0) :wavenumber kap))))))))))

; ---------- вход ----------

(define (pss-run eq uv cls pc dom opts conds)
  (vset! ch-notes 0 '())
  (cond ((not (= (length (cdr uv)) 2)) (ch-fail "автомодельность: две независимые переменные"))
        ((any? (lambda (c) (not c)) pc) (ch-fail "не распознанное условие"))
        (else
         (let ((sc (ch-guard (lambda () (pss-scaling-core eq uv cls pc)))))
           (if (ch-failure? sc)
               (let ((h (ch-guard (lambda () (pss-harmonic eq uv cls pc dom conds)))))
                 (if (ch-failure? h) sc h))
               (pss-main eq uv cls pc dom conds sc))))))

; (pde-similarity eq (u x t) [условия] [:domain …]) — автомодельность и комплексная амплитуда без диспетчера
(define (pde-similarity eq uv &rest args)
  (let* ((p (ch-prepare eq uv args))
         (r (ch-guard (lambda () (pss-run eq uv (car p) (cadr p) (caddr p) (nth p 3) (nth p 4))))))
    (if (ch-failure? r)
        (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'similarity 'none :comment (cadr r))
        r)))

; (pde-scaling eq (u x t) [условия]) — показатели масштабной группы, автомодельная переменная и анзац
(define (pde-scaling eq uv &rest args)
  (let* ((p (ch-prepare eq uv args))
         (sc (ch-guard (lambda ()
                         (if (any? (lambda (c) (not c)) (cadr p)) (ch-fail "не распознанное условие"))
                         (pss-scaling-core eq uv (car p) (cadr p))))))
    (if (ch-failure? sc)
        (list 'scaling :status 'unknown :comment (cadr sc))
        (let* ((xi (pss-xi-symbol eq))
               (tv (pde-field (cons 'x sc) :time)) (sv (pde-field (cons 'x sc) :space))
               (beta (pde-field (cons 'x sc) :beta)) (gamma (pde-field (cons 'x sc) :gamma)))
          (list 'scaling :status 'ok :exponents (pde-field (cons 'x sc) :exps) :time tv :space sv :beta beta :gamma gamma
                :variable (list '= xi (* sv (^ tv (- 0 beta))))
                :ansatz (list '= uv (list '* (^ tv gamma) (list 'f xi))))))))

(pde-hooks 'put 'similarity (lambda (eq uv cls pc dom opts conds) (ch-guard (lambda () (pss-run eq uv cls pc dom opts conds)))))

; ---------- бигармоническое Δ²u = 0 ----------

; наборы показателей длины n с суммой ≤ deg, по возрастанию степени
(define (pss-exps n deg)
  (let* ((all (let gen ((k n) (left deg))
                (if (= k 0)
                    (list '())
                    (append-map (lambda (e) (map (lambda (rest) (cons e rest)) (gen (- k 1) (- left e)))) (range (+ left 1))))))
         (key (lambda (a) (+ (* (apply + a) (^ 100 n)) (foldl (lambda (acc e) (+ (* acc 100) (- 99 e))) 0 a)))))
    (sort all (lambda (a b) (< (key a) (key b))))))

(define (pss-fall a k) (let loop ((i 0) (r 1)) (if (= i k) r (loop (+ i 1) (* r (- a i))))))

(define (pss-set-nth l i v) (map2 (lambda (x j) (if (= j i) v x)) l (range (length l))))

; Δ² x^e = Σ_{i,j} ∂ᵢ²∂ⱼ² x^e → список (показатели . коэффициент)
(define (pss-bilap-exps e)
  (let ((n (length e)))
    (filter (lambda (p) (not (= (cdr p) 0)))
            (apply append
                   (map (lambda (i)
                          (map (lambda (j)
                                 (if (= i j)
                                     (cons (pss-set-nth e i (- (nth e i) 4)) (pss-fall (nth e i) 4))
                                     (cons (pss-set-nth (pss-set-nth e i (- (nth e i) 2)) j (- (nth e j) 2))
                                           (* (pss-fall (nth e i) 2) (pss-fall (nth e j) 2)))))
                               (range n)))
                        (range n))))))

(define (pss-bilap e vars)
  (let ((lap (lambda (z) (simplify (apply + (map (lambda (v) (diff v (diff v z))) vars))))))
    (lap (lap e))))

; (pde-biharmonic-polynomials (x y) 4) — базис многочленов степени ≤ 4 с Δ²p = 0 (ядро линейной системы по коэффициентам)
(define (pde-biharmonic-polynomials vars deg)
  (let* ((n (length vars))
         (es (pss-exps n deg))
         (imgs (map pss-bilap-exps es))
         (targets (let loop ((ps (apply append imgs)) (acc '()))
                    (cond ((null? ps) (reverse acc))
                          ((member? (car (car ps)) acc) (loop (cdr ps) acc))
                          (else (loop (cdr ps) (cons (car (car ps)) acc))))))
         (rows (map (lambda (tg)
                      (map (lambda (img) (apply + (map cdr (filter (lambda (p) (equal? (car p) tg)) img)))) imgs))
                    targets))
         (ns (if (null? rows) (map (lambda (i) (map (lambda (j) (if (= i j) 1 0)) (range (length es)))) (range (length es)))
                 (map units::un-int-normalize (units::un-nullspace rows (length es)))))
         (poly (lambda (v) (simplify (apply + (map2 (lambda (c e) (* c (simplify (cons '* (map2 (lambda (x k) (^ x k)) vars e))))) v es))))))
    (map poly ns)))

; (pde-biharmonic-radial n) — радиальные решения в ℝⁿ по r: показатели 0, 2−n, 2, 4−n; совпавшие дают и log r
(define (pde-biharmonic-radial n)
  (let* ((ps (list 0 (- 2 n) 2 (- 4 n)))
         (uniq (let loop ((l ps) (acc '())) (cond ((null? l) (reverse acc)) ((member? (car l) acc) (loop (cdr l) acc)) (else (loop (cdr l) (cons (car l) acc))))))
         (mult (lambda (p) (length (filter (lambda (q) (= q p)) ps))))
         (basis (append-map (lambda (p)
                              (if (= (mult p) 2)
                                  (list (simplify (^ 'r p)) (simplify (* (^ 'r p) (list 'log 'r))))
                                  (list (simplify (^ 'r p)))))
                            uniq)))
    (if (every? (lambda (f) (pde-zero? (simplify (expand (grn-rad-lap (simplify (grn-rad-lap f n)) n))))) basis)
        basis
        (error "pde-biharmonic-radial: внутренняя проверка Δ²f = 0 не прошла"))))

; (pde-airy-stress φ (x y)) — напряжения по функции Эри: σ_xx = φ_yy, σ_yy = φ_xx, σ_xy = −φ_xy
(define (pde-airy-stress phi vars)
  (let ((x (car vars)) (y (cadr vars)))
    (list 'airy :sigma-xx (simplify (diff y (diff y phi))) :sigma-yy (simplify (diff x (diff x phi)))
          :sigma-xy (simplify (* -1 (diff x (diff y phi)))))))

; (pde-airy-check φ (x y)) → #t: равновесие выполнено тождественно и Δ²φ = 0 (совместность); #f: Δ²φ заведомо не нуль; unknown
(define (pde-airy-check phi vars)
  (let* ((x (car vars)) (y (cadr vars))
         (st (pde-airy-stress phi vars))
         (sxx (pde-field st :sigma-xx)) (syy (pde-field st :sigma-yy)) (sxy (pde-field st :sigma-xy))
         (eq1 (simplify (+ (diff x sxx) (diff y sxy))))
         (eq2 (simplify (+ (diff x sxy) (diff y syy))))
         (b (simplify (expand (pss-bilap phi vars)))))
    (cond ((not (and (pde-zero? eq1) (pde-zero? eq2))) 'unknown)
          ((pde-zero? b) #t)
          ((ode::ode-surely-nonzero? b) #f)
          (else
           ; ненулевой остаток: подставляем точки
           (let ((v (try (eval-num (subst (list (list x 0.37) (list y 0.61)) b)) (lambda (e) #f))))
             (if (and (number? v) (> (abs v) 1e-9)) #f 'unknown))))))

; ---------- бигармоническое в диспетчере: многочлены ----------

(define (pss-poly-run eq uv cls pc dom opts conds)
  (vset! ch-notes 0 '())
  (cond ((not (equal? (pde-field cls :pattern) 'biharmonic)) (ch-fail "полиномиальные решения: нужно бигармоническое уравнение"))
        ((not (pde-field cls :homogeneous)) (ch-fail "бигармоническое с правой частью: многочлен не строится"))
        ((not (null? pc)) (ch-fail "бигармоническое с условиями: подгонка многочлена под данные не делается, ответ проверяется через pdsolve-check"))
        (else
         (let* ((deg (pde-opt opts :degree 4))
                (basis (pde-biharmonic-polynomials (cdr uv) deg))
                (cs (map (lambda (i) (string->symbol (string-append "C" (to-string (+ i 1))))) (range (length basis))))
                (ans (list '= uv (simplify (apply + (map2 (lambda (c p) (* c p)) cs basis)))))
                (det (pde-quiet (lambda () (pde-check-parts eq ans uv '()))))
                (v (car det)))
           (if (not (member? v '(#t numeric)))
               (ch-fail "многочлен построен, но самопроверка не прошла: ответ не выдаётся")
               (begin
                 (if (step-log-enabled?) (pss-record 'polynomial eq ans))
                 (pde-solution 'polynomial (list ans) '() '() '() '() cs 'ok 'polynomial v :class cls :degree deg :basis basis)))))))

(pde-hooks 'put 'polynomial (lambda (eq uv cls pc dom opts conds) (ch-guard (lambda () (pss-poly-run eq uv cls pc dom opts conds)))))
