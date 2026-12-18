; Шаг DEF.PARAM: дифференцирование по параметру под знаком интеграла (приём Фейнмана) для определённых интегралов.
; Последняя ступень (integrate f x a b) (int-definite-param-stage в lib/integrate/api.lisp): только после отказа всего прежнего
; пути и без доказанной расходимости. (definite-param f x a b) → значение | #f.
;  1. Параметр p — свободный символ f (или концов). I(p) = ∫_a^b f dx; I'(p) ищется двумя путями:
;     A) J(p) = ∫_a^b ∂f/∂p dx берётся целиком (integrate с пределами) → I' = J;
;     B) телескопирование первого порядка: ∂f/∂p = c(p)·f + ∂G/∂x, G = R·Σ k_ij xʲ φᵢ (φ — exp·sin/cos из f,
;        j ≤ 2; линейная система на k и c), тогда I' = c·I + [G]_a^b.
;     Линейное ОДУ I' = c·I + B решает dsolve; постоянная — из значения при p0 ∈ {0, 1, другие параметры, ∞}:
;     f(x, p0) ≡ 0 или интеграл при p0 берётся.
;  2. Числовой интеграл без параметров: число (показатель x, коэффициент при x в аргументе exp/sin/cos/sinh/cosh)
;     заменяется параметром s > 0, решается параметрический интеграл и подставляется значение.
;  3. Проверка (обязательна, независима от вывода): квадратура двойной экспоненты (tanh-sinh / exp-sinh / sinh-sinh)
;     при 3 наборах значений параметров (и в s0 для числового), относительная погрешность ≤ 1e-8; расхождение
;     или несошедшаяся квадратура — отказ (#f).
;  Перестановка ∂/∂p и ∫ не доказывается: условие (differentiation-under-integral p) в канале условий,
;  параметры объявляются положительными на время вывода (условие (> p 0)).
(module definite-param
  (export definite-param definite-param-quad definite-param-info))

(define dp-active #f)          ; защита от рекурсии: внутренние integrate ступень не зовут
(define dp-last-info '())      ; журнал последнего вызова: (исход подробности)
(define dp-time-limit 20)      ; бюджет одного кандидата-параметра, с
(define dp-tol 1e-8)           ; относительная погрешность проверки

(define (definite-param-info) dp-last-info)
(define (dp-log! e) (set! dp-last-info (append dp-last-info (list e))))

(define (dp-head? e h) (and (pair? e) (equal? (car e) h)))
(define (dpar-inf? v) (or (equal? v 'inf) (equal? v '-inf)))
(define (dp-q? c) (or (integer? c) (equal? (type-of c) 'rational)))
(define (dp-num v) (let ((r (try (eval-num v) (lambda (e) #f)))) (if (and (number? r) (< (abs r) 1e300)) (* 1.0 r) #f)))
(define (dp-factors e) (if (dp-head? e '*) (cdr e) (list e)))
(define (dp-terms e) (if (dp-head? e '+) (cdr e) (list e)))
(define (dp-prod l) (if (null? l) 1 (if (null? (cdr l)) (car l) (cons '* l))))
(define dp-bad-heads '(integrate limit undefined nan complex-infinity unknown divergent dp-C))

(define (dp-closed? e x)
  (and e (not (contains-sym? e x))
       (not (any? (lambda (h) (contains-sym? e h)) dp-bad-heads))
       (not (dpar-inf? e))))

; символы выражения (не головы), кроме x и констант
(define (dp-syms e x)
  (cond ((symbol? e) (if (or (equal? e x) (member? e '(pi %i e euler-gamma inf -inf catalan))) '() (list e)))
        ((pair? e) (foldl (lambda (acc u) (let ((s (dp-syms u x))) (append acc (filter (lambda (v) (not (member? v acc))) s))))
                          '() (cdr e)))
        (else '())))

(define (dp-try thunk) (try (thunk) (lambda (e) #f)))

(define dp-point-time-limit 5) ; бюджет значения I(p0) для постоянной, с
(define (dp-limited sec thunk)
  (let ((r (call-with-time-limit sec thunk)))
    (and (dp-head? r 'ok) (cadr r))))

; нормализация J перед ОДУ (together, factor): −1/(−1−a) → 1/(1+a) (иначе ∫ даёт log(−1−a))
(define (dp-normal e)
  (and e (let ((r (dp-try (lambda () (simplify (factor (together e))))))) (or r e))))

; ---------- квадратура двойной экспоненты (double) ----------
; узлы уровня h: список (x вес δ), δ — расстояние до ближайшего конечного конца (для пропуска точки на конце)
(define (dp-nodes kind lo hi h)
  (let* ((hp (/ 3.141592653589793 2))
         (tr (cond ((equal? kind 'finite) 3.5) ((equal? kind 'line) 4.5) (else 4.0)))
         (tu (if (or (equal? kind 'up) (equal? kind 'down)) 4.5 tr))
         (n1 (ceiling (/ tr h))) (n2 (ceiling (/ tu h))))
    (let loop ((k (- 0 n1)) (out '()))
      (if (> k n2)
          out
          (let* ((t (* k h)) (st (sinh t)) (ct (cosh t)) (u (* hp st)))
            (loop (+ k 1)
                  (cons (cond ((equal? kind 'finite)
                               (let* ((d (/ (- hi lo) 2)) (cu (cosh u))
                                      (dl (/ (* 2 d) (+ 1 (exp (* 2 (abs u))))))
                                      (xv (if (> u 0) (- hi dl) (+ lo dl))))
                                 (list xv (/ (* d hp ct) (* cu cu)) dl)))
                              ((equal? kind 'up)
                               (let ((ev (exp u))) (list (+ lo ev) (* hp ct ev) ev)))
                              ((equal? kind 'down)
                               (let ((ev (exp u))) (list (- hi ev) (* hp ct ev) ev)))
                              (else (list (sinh u) (* hp ct (cosh u)) 1.0)))
                        out)))))))

; сумма уровня: (S . A) — ∫f и ∫|f|; #f — нечисловое значение не у самого конца
(define (dp-level fn kind lo hi h scale)
  (let loop ((ns (dp-nodes kind lo hi h)) (s 0.0) (a 0.0))
    (if (null? ns)
        (cons (* h s) (* h a))
        (let* ((nd (car ns)) (w (cadr nd)))
          (if (or (= w 0.0) (< (caddr nd) (* 1e-14 scale)))
              (loop (cdr ns) s a)
              (let ((v (fn (car nd))))
                (cond ((and v (< (abs (* w v)) 1e300)) (loop (cdr ns) (+ s (* w v)) (+ a (abs (* w v)))))
                      ((< (caddr nd) (* 1e-9 scale)) (loop (cdr ns) s a))
                      (else #f))))))))

(define (dp-quad-de fn kind lo hi scale)
  (let loop ((k 2) (prev #f))
    (if (> k 7)
        #f
        (let ((cur (dp-level fn kind lo hi (/ 1.0 (^ 2 k)) scale)))
          (cond ((not cur) #f)
                ((and prev (<= (abs (- (car cur) (car prev))) (* 1e-10 (max (abs (car cur)) (* 1e-2 (cdr cur)) 1e-300))))
                 (list (car cur) (cdr cur) (abs (- (car cur) (car prev)))))
                (else (loop (+ k 1) cur)))))))

; ---------- колебательный хвост на [lo, ∞): частичные интегралы по целым периодам + Ричардсон по 1/X ----------
; период T = 2π/ω, ω — НОД рациональных частот линейных аргументов sin/cos; на X = lo + kT колебательная часть
; хвоста гладка по 1/X (интегрирование по частям), неколебательная x^{−m} — тоже; ряд Ричардсона по X = 2^j·X₀.
(define (dp-freqs e x)
  (cond ((not (pair? e)) '())
        ((and (member? (car e) '(sin cos)) (= (length e) 2) (contains-sym? (cadr e) x))
         (let ((lin (transforms::tr-lin (cadr e) x)))
           (if (and lin (dp-q? (car lin)) (not (equal? (car lin) 0)))
               (list (if (< (car lin) 0) (- 0 (car lin)) (car lin)))
               (list #f))))
        (else (append-map (lambda (u) (dp-freqs u x)) (cdr e)))))

(define (dp-qgcd a b) (/ (gcd (numer a) (numer b)) (lcm (denom a) (denom b))))

(define (dp-gl fn lo hi)
  (let ((half (/ (- hi lo) 2)) (mid (/ (+ lo hi) 2)))
    (foldl (lambda (acc p)
             (if acc
                 (let ((v (fn (+ mid (* half (cdr p))))))
                   (and v (cons (+ (car acc) (* half (car p) v)) (+ (cdr acc) (* half (car p) (abs v))))))
                 #f))
           (cons 0.0 0.0) (map2 cons laplace::lt-gl-weights laplace::lt-gl-nodes))))

(define (dp-quad-osc f fn x lo)
  (let ((ws (dp-freqs f x)))
    (and (pair? ws) (every? (lambda (w) w) ws)
         (let* ((om (foldl dp-qgcd (car ws) (cdr ws)))
                (P (/ 3.141592653589793 om))            ; полупериод
                (first (dp-quad-finite fn lo (+ lo P) (+ 1.0 (abs lo)))))
           (and first
                (let loop ((j 0) (n 1) (S (car first)) (A (cadr first)) (rows '()))
                  ; S — интеграл по [lo, lo + n·P]; цель n = 8·2^j (4·2^j периодов)
                  (let ((target (* 8 (^ 2 j))))
                    (if (< n target)
                        (let* ((a0 (+ lo (* n P))) (q (dp-gl-panel fn a0 (+ a0 P))))
                          (and q (loop j (+ n 1) (+ S (car q)) (+ A (cdr q)) rows)))
                        (let* ((row (dp-rich-row S rows))
                               (rows2 (append rows (list row))))
                          (if (>= j 5)
                              ; оценка — два последних элемента строки R[J][J], R[J][J−1]
                              (let* ((last (car (reverse row))) (prev (cadr (reverse row)))
                                     (err (abs (- last prev))))
                                (and (<= err (* 1e-10 (max (abs last) (* 1e-2 A))))
                                     (list last A err)))
                              (loop (+ j 1) n S A rows2)))))))))))

; составной Гаусс–Лежандр (n панелей): узлы не подходят к концам ближе ≈ 0.05·h — нет потери точности от
; сокращения (1 − cos x)/x² и т. п. у конца; годится для гладкой (в т. ч. с устранимой особенностью) функции
(define (dp-gl-n fn lo hi n)
  (let ((h (/ (- hi lo) n)))
    (let loop ((i 0) (acc (cons 0.0 0.0)))
      (if (>= i n)
          acc
          (let ((q (dp-gl fn (+ lo (* i h)) (+ lo (* (+ i 1) h)))))
            (and q (loop (+ i 1) (cons (+ (car acc) (car q)) (+ (cdr acc) (cdr q))))))))))

(define (dp-quad-finite fn lo hi scale)
  (or (dp-quad-de fn 'finite lo hi scale)
      (let* ((q1 (dp-gl-n fn lo hi 32)) (q2 (and q1 (dp-gl-n fn lo hi 64))))
        (and q2 (<= (abs (- (car q1) (car q2))) (* 1e-11 (max (abs (car q2)) (* 1e-2 (cdr q2)) 1e-300)))
             (list (car q2) (cdr q2) (abs (- (car q1) (car q2))))))))

; панель полупериода — 4 подпанели Гаусса–Лежандра по 5 узлов
(define (dp-gl-panel fn a b)
  (let ((h (/ (- b a) 4)))
    (let loop ((i 0) (acc (cons 0.0 0.0)))
      (if (>= i 4)
          acc
          (let ((q (dp-gl fn (+ a (* i h)) (+ a (* (+ i 1) h)))))
            (and q (loop (+ i 1) (cons (+ (car acc) (car q)) (+ (cdr acc) (cdr q))))))))))

; новая строка таблицы Ричардсона: R[j][0] = S, R[j][m] = (2^m R[j][m−1] − R[j−1][m−1]) / (2^m − 1)
(define (dp-rich-row S rows)
  (if (null? rows)
      (list S)
      (let ((prev (car (reverse rows))))
        (let loop ((m 1) (row (list S)))
          (if (> m (length prev))
              row
              (let ((r (/ (- (* (^ 2 m) (nth row (- m 1))) (nth prev (- m 1))) (- (^ 2 m) 1))))
                (loop (+ m 1) (append row (list r)))))))))

; (definite-param-quad f x a b) → (значение ∫|f| оценка-погрешности) | #f; f — без параметров, концы — числа/inf
(define (definite-param-quad f x a b)
  (let* ((kind (cond ((and (equal? a '-inf) (equal? b 'inf)) 'line)
                     ((equal? b 'inf) 'up) ((equal? a '-inf) 'down) (else 'finite)))
         (lo (if (dpar-inf? a) 0.0 (dp-num a))) (hi (if (dpar-inf? b) 0.0 (dp-num b)))
         (fn (lambda (t) (dp-num (subst (list x t) f))))
         (scale (+ 1.0 (max (abs (or lo 0.0)) (abs (or hi 0.0))))))
    (and lo hi (or (not (equal? kind 'finite)) (< lo hi))
         (or (if (equal? kind 'finite) (dp-quad-finite fn lo hi scale) (dp-quad-de fn kind lo hi scale))
             (cond ((equal? kind 'up)
                    ; [lo, lo+1] отдельно (сокращение у конца), хвост — exp-sinh; иначе колебательный хвост
                    (or (let* ((q1 (dp-quad-finite fn lo (+ lo 1.0) scale))
                               (q2 (and q1 (dp-quad-de fn 'up (+ lo 1.0) 0.0 scale))))
                          (and q2 (list (+ (car q1) (car q2)) (+ (cadr q1) (cadr q2)) (+ (caddr q1) (caddr q2)))))
                        (dp-quad-osc f fn x lo)))
                   ((equal? kind 'down)
                    (let ((g (simplify (subst (list x (list '- hi x)) f))))
                      (dp-quad-osc g (lambda (t) (dp-num (subst (list x t) g))) x 0.0)))
                   ((equal? kind 'line)
                    (let* ((g (simplify (subst (list x (list '* -1 x)) f)))
                           (q1 (dp-quad-osc f fn x 0.0))
                           (q2 (and q1 (dp-quad-osc g (lambda (t) (dp-num (subst (list x t) g))) x 0.0))))
                      (and q2 (list (+ (car q1) (car q2)) (+ (cadr q1) (cadr q2)) (+ (caddr q1) (caddr q2))))))
                   (else #f))))))

; наборы значений параметров для проверки (положительные, «общего положения»)
; первый параметр пробегает 2/3 < 1 < 5/4 < 9/5: формула, верная лишь при p > 1 (или p < 1), не пройдёт
(define dp-trial-values '((2/3 3/2 5/2) (5/4 1/3 3/4) (9/5 7/3 4/3)))

; значение I в наборе ps → vals сверяется с квадратурой: ok | bad | skip
(define (dp-check1 f x a b I ps vals)
  (let* ((env (map2 list ps vals))
         (g (simplify (subst env f)))
         (an (if (dpar-inf? a) a (simplify (subst env a))))
         (bn (if (dpar-inf? b) b (simplify (subst env b))))
         (Iv (dp-num (subst env I)))
         (q (dp-try (lambda () (definite-param-quad g x an bn)))))
    (cond ((or (not q) (not Iv)) 'skip)
          ((<= (abs (- Iv (car q))) (* dp-tol (max (abs (car q)) (* 1e-2 (cadr q)) 1e-300))) 'ok)
          (else 'bad))))

; все три набора должны совпасть: расхождение — неверная формула; несошедшаяся квадратура (skip) тоже отказ —
; интеграл мог разойтись в этой точке, и формула «для p > 0» была бы ложной (∫₀¹ x^(a−2) dx = 1/(a−1) лишь при a > 1)
(define (dp-verify f x a b I ps)
  (every? (lambda (vals) (equal? (dp-check1 f x a b I ps (take vals (length ps))) 'ok))
          dp-trial-values))

; ---------- вспомогательные интегралы (без самой ступени) ----------
; 0^e при доказуемо положительном e → 0 (подстановка нижнего предела x = 0 в x^(a+1)/(a+1))
(define (dp-zero-pow e)
  (cond ((not (pair? e)) e)
        ((and (dp-head? e '^) (equal? (cadr e) 0) (true? (positive? (caddr e)))) 0)
        ((and (dp-head? e 'sign) (= (length e) 2) (true? (positive? (cadr e)))) 1)
        ((and (dp-head? e 'sign) (= (length e) 2) (true? (negative? (cadr e)))) -1)
        (else (map dp-zero-pow e))))

; чистка при объявленных параметрах: 0^(>0) → 0, sign(>0) → 1
(define (dp-clean e) (let ((r (dp-try (lambda () (simplify (dp-zero-pow e)))))) (or r e)))

; integrate с пределами; отказ — definite-integral (вложенная ступень заблокирована dp-active)
(define (dp-int e x a b)
  (let* ((r (dp-try (lambda () (call-quietly (lambda () (integrate e x a b))))))
         (r (if (dp-closed? r x) r (dp-try (lambda () (call-quietly (lambda () (definite-integral e x a b)))))))
         (r (and r (dp-clean r))))
    (and (dp-closed? r x) r)))

; значение выражения при p → p0 (подстановка, иначе предел; справа для конечного p0, параметр положителен)
(define (dp-at e p p0)
  (let ((v (and (not (dpar-inf? p0)) (dp-try (lambda () (simplify (subst (list p p0) e)))))))
    (if (and v (dp-closed? v 'dp-none) (or (dp-num v) (pair? (dp-syms v 'dp-none))))
        v
        (let ((l (dp-try (lambda () (call-quietly (lambda () (if (dpar-inf? p0) (limit e p p0) (limit e p p0 'plus))))))))
          (and (dp-closed? l 'dp-none) l)))))

; I(p0): f(x, p0) ≡ 0 → 0; иначе интеграл при p0 (для p0 = ∞ — только поточечный предел 0)
(define (dp-value-at f x a b p p0 mode)
  (if (dpar-inf? p0)
      ; поточечный предел f → 0 при p → ∞ в пробных точках промежутка (мажоранта не доказывается — условие
      ; differentiation-under-integral и численная проверка ответа)
      (let ((pts (cond ((and (dpar-inf? a) (dpar-inf? b)) '(-1 1/2 2))
                       ((dpar-inf? b) (map (lambda (t) (list '+ a t)) '(1/2 1 3)))
                       ((dpar-inf? a) (map (lambda (t) (list '- b t)) '(1/2 1 3)))
                       (else (map (lambda (t) (list '+ a (list '* t (list '- b a)))) '(1/3 1/2 2/3))))))
        (and (every? (lambda (t)
                       (let ((l (dp-try (lambda () (call-quietly (lambda () (limit (simplify (subst (list x t) f)) p 'inf)))))))
                         (equal? l 0)))
                     pts)
             0))
      (let ((g (dp-try (lambda () (simplify (subst (list p p0) f))))))
        (cond ((not g) #f)
              ((equal? g 0) 0)
              ((equal? mode 'zero) #f)
              ((not (contains-sym? g x)) #f)
              (else (dp-int g x (subst (list p p0) a) (subst (list p p0) b)))))))

; ---------- путь B: телескопирование ∂f/∂p = c·f + ∂G/∂x ----------
(define (dp-trans? u x)
  (and (pair? u) (contains-sym? u x) (member? (car u) '(exp sin cos sinh cosh))))

(define (dp-telescope f d x)
  (let* ((fs (dp-factors f))
         (ex (filter (lambda (u) (and (dp-head? u 'exp) (contains-sym? u x))) fs))
         (tr (filter (lambda (u) (and (or (dp-head? u 'sin) (dp-head? u 'cos)) (contains-sym? u x))) fs))
         (rest (filter (lambda (u) (not (or (member? u ex) (member? u tr)))) fs)))
    (and (pair? ex) (<= (length tr) 1)
         (not (any? (lambda (u) (dp-trans? u x)) rest))
         (let* ((E (dp-prod ex)) (R (dp-prod rest))
                (w (and (pair? tr) (cadr (car tr))))
                (phis (if w (list (list '* E (list 'sin w)) (list '* E (list 'cos w))) (list E)))
                (ks '()) (G 0))
           (for-each (lambda (j)
                       (for-each (lambda (i)
                                   (let ((k (string->symbol (string-append "dp-k" (number->string j) "-" (number->string i)))))
                                     (set! ks (cons k ks))
                                     (set! G (list '+ G (list '* k (list '^ x j) R (nth phis i))))))
                                 (range (length phis))))
                     (range 3))
           (let* ((G (simplify G))
                  (eq (simplify (list '+ (diff x G) (list '* -1 d) (list '* 'dp-c f))))
                  (h (simplify (expand (list '* eq (list '^ E -1)))))
                  (h2 (if w (replace-expr (replace-expr h (list 'sin w) 'dp-S) (list 'cos w) 'dp-C) h))
                  (num (numer (together h2))))
             (and (polynomial? num x) (polynomial? num 'dp-S) (polynomial? num 'dp-C)
                  (let* ((eqs (append-map (lambda (c1)
                                            (append-map (lambda (c2) (map (lambda (c3) (list '= c3 0)) (coefficients c2 'dp-C)))
                                                        (coefficients c1 'dp-S)))
                                          (coefficients (expand num) x)))
                         (eqs (filter (lambda (q) (not (equal? (cadr q) 0))) eqs))
                         (sol (dp-try (lambda () (set->list (solve eqs (cons 'dp-c ks)))))))
                    (and sol (pair? sol)
                         (let* ((s (car sol))
                                (val (lambda (v) (let ((r (filter (lambda (q) (equal? (cadr q) v)) s)))
                                                   (if (and (pair? r) (not (equal? (caddr (car r)) v))) (caddr (car r)) 0))))
                                (env (map (lambda (v) (list v (val v))) (cons 'dp-c ks)))
                                (env (map (lambda (pr) (list (car pr) (subst (map (lambda (k) (list k 0)) (cons 'dp-c ks)) (cadr pr)))) env))
                                (c (simplify (cadr (car env))))
                                (G1 (simplify (subst (cdr env) G))))
                           (and (not (contains-sym? c x))
                                (list c G1)))))))))))

; [G]_a^b пределами
(define (dp-boundary G x a b)
  (let* ((lim (lambda (pt side)
                (let ((r (dp-try (lambda () (call-quietly (lambda () (if side (limit G x pt side) (limit G x pt))))))))
                  (and (dp-closed? r x) r))))
         (gb (if (dpar-inf? b) (lim b #f) (lim b 'minus)))
         (ga (if (dpar-inf? a) (lim a #f) (lim a 'plus))))
    (and gb ga (simplify (list '+ gb (list '* -1 ga))))))

; ---------- ОДУ по параметру и постоянная ----------
(define (dp-ode c B p)
  (let* ((eq (list '= (list 'diff (list 'dp-y p) p) (list '+ (list '* c (list 'dp-y p)) B)))
         (r (dp-try (lambda () (call-quietly (lambda () (dsolve eq (list 'dp-y p)))))))
         (sols (and r (pair? r) (let ((m (member-tail :solutions r))) (and m (cadr m))))))
    (and sols (pair? sols) (dp-head? (car sols) '=) (contains-sym? (caddr (car sols)) 'C1)
         (caddr (car sols)))))

(define (member-tail k l) (cond ((null? l) #f) ((equal? (car l) k) l) (else (member-tail k (cdr l)))))

; попытки (p0 режим) для постоянной: сначала дешёвые f(x, p0) ≡ 0 при p0 ∈ {0, 1, другие параметры},
; затем p0 = ∞ (поточечный предел), затем интеграл при p0 ∈ {0, 1, другие параметры}
(define (dp-const-points p ps)
  (let ((fin (append (list 0 1) (filter (lambda (q) (not (equal? q p))) ps))))
    (append (map (lambda (q) (list q 'zero)) fin) (list (list 'inf 'zero)) (map (lambda (q) (list q 'int)) fin))))

(define (dp-fix-constant Ig f x a b p ps)
  (let* ((A (simplify (subst '(C1 0) Ig))) (H (simplify (diff 'C1 Ig))))
    (and (not (contains-sym? H 'C1))
         (let loop ((pts (dp-const-points p ps)))
           (if (null? pts)
               #f
               (let* ((p0 (car (car pts)))
                      (v0 (dp-limited dp-point-time-limit (lambda () (dp-value-at f x a b p p0 (cadr (car pts))))))
                      (A0 (and v0 (dp-at A p p0)))
                      (H0 (and A0 (dp-at H p p0))))
                 (if (and H0 (not (equal? (simplify H0) 0)) (or (not (dp-num H0)) (not (= (dp-num H0) 0.0))))
                     (list p0 (simplify (subst (list 'C1 (simplify (/ (- v0 A0) H0))) Ig)))
                     (loop (cdr pts)))))))))

; ---------- параметрический интеграл ----------
(define (dp-declare-positive ps thunk)
  (let ((mine (filter (lambda (s) (null? (declarations s))) ps)))
    (unwind-protect
     (begin (for-each (lambda (s) (declare s reals positive)) mine) (thunk))
     (for-each (lambda (s) (undeclare s)) mine))))

; I(p) с постоянной: (I метод p0) | #f; ps — все параметры (уже объявлены)
(define (dp-solve-param f x a b p ps)
  (let* ((d (simplify (diff p f)))
         (J (dp-normal (and (not (equal? d 0)) (dp-int d x a b))))
         (tel (and (not J) (dp-telescope f d x)))
         (cB (cond (J (list 0 J 'direct))
                   (tel (let ((B (dp-boundary (cadr tel) x a b))) (and B (list (car tel) B 'telescoping))))
                   (else #f))))
    (dp-log! (list 'param p 'J J 'telescope tel))
    (and cB
         (let ((Ig (dp-ode (car cB) (cadr cB) p)))
           (dp-log! (list 'ode Ig))
           (and Ig
                (let ((fx (dp-fix-constant Ig f x a b p ps)))
                  (dp-log! (list 'constant fx))
                  (and fx (list (dp-clean (cadr fx)) (caddr cB) (car fx)))))))))

(define (dp-with-budget thunk)
  (let ((r (call-with-time-limit dp-time-limit thunk)))
    (and (dp-head? r 'ok) (cadr r))))

; параметрический случай: первый параметр, по которому всё сошлось и прошло проверку
(define (dp-parametric f x a b ps)
  (let loop ((qs ps))
    (if (null? qs)
        #f
        (let* ((p (car qs))
               (r (dp-with-budget
                   (lambda ()
                     (dp-declare-positive
                      ps
                      (lambda ()
                        (let* ((s (dp-solve-param f x a b p ps))
                               (ok (and s (dp-verify f x a b (car s) ps))))
                          (if s (dp-log! (list 'verify ok)))
                          (and ok (list (dp-clean (car s)) (cadr s) (caddr s))))))))))
          (if r
              (begin (dp-log! (list 'ok p (cadr r) (caddr r))) (cons p r))
              (begin (dp-log! (list 'fail p)) (loop (cdr qs))))))))

; ---------- числовой интеграл: вставка параметра ----------
; кандидаты: (выражение-с-dp-s . значение s), s > 0
(define (dp-sgn-sub v) (if (< v 0) (list '* -1 'dp-s) 'dp-s))

(define (dp-arg-cands arg x)
  ; коэффициенты при слагаемых с x в аргументе: (новый-аргумент . |c|)
  (let ((ts (dp-terms arg)))
    (append-map
     (lambda (t)
       (if (not (contains-sym? t x))
           '()
           (let* ((fs (dp-factors t))
                  (c (foldl (lambda (acc u) (if (number? u) (* acc u) acc)) 1 fs))
                  (core (dp-prod (filter (lambda (u) (not (number? u))) fs))))
             (if (and (dp-q? c) (not (equal? c 0)))
                 (list (cons (cons '+ (map (lambda (u) (if (equal? u t) (list '* (dp-sgn-sub c) core) u)) ts))
                             (if (< c 0) (- 0 c) c)))
                 '()))))
     ts)))

; все кандидаты: обход дерева; каждый — (f-с-dp-s . значение)
(define (dp-candidates e x)
  (cond ((not (pair? e)) '())
        ((and (dp-head? e '^) (equal? (cadr e) x) (dp-q? (caddr e)) (not (equal? (caddr e) 0)))
         (let ((n (caddr e))) (list (cons (list '^ x (dp-sgn-sub n)) (if (< n 0) (- 0 n) n)))))
        ((and (member? (car e) '(exp sin cos sinh cosh)) (= (length e) 2) (contains-sym? (cadr e) x))
         (append (map (lambda (c) (cons (list (car e) (car c)) (cdr c))) (dp-arg-cands (cadr e) x))
                 (map (lambda (c) (cons (list (car e) (car c)) (cdr c))) (dp-candidates (cadr e) x))))
        (else
         (let loop ((i 1) (out '()))
           (if (>= i (length e))
               (reverse out)
               (loop (+ i 1)
                     (append (reverse (map (lambda (c)
                                             (cons (append (take e i) (list (car c)) (drop e (+ i 1))) (cdr c)))
                                           (dp-candidates (nth e i) x)))
                             out)))))))

(define (dp-numeric f x a b)
  (let loop ((cs (take-upto (dp-candidates f x) 6)))
    (if (null? cs)
        #f
        (let* ((fs (simplify (car (car cs)))) (s0 (cdr (car cs)))
               (r (and (contains-sym? fs 'dp-s) (not (equal? s0 1)) ; s = 1 — та же точка, что постоянная
                       (equal? (simplify (subst (list 'dp-s s0) fs)) f)
                       (dp-parametric fs x a b '(dp-s)))))
          ; r = (p I метод p0)
          (let ((v (and r (simplify (subst (list 'dp-s s0) (cadr r))))))
            (if (and v (dp-closed? v x) (not (contains-sym? v 'dp-s))
                     (equal? (dp-check1 f x a b v '() '()) 'ok))
                (begin (dp-log! (list 'ok-numeric s0 fs (caddr r) (cadddr r)))
                       (list v s0 fs))
                (loop (cdr cs))))))))

(define (take-upto l n) (if (or (null? l) (= n 0)) '() (cons (car l) (take-upto (cdr l) (- n 1)))))

; ---------- главная ----------
(define (definite-param f x a b)
  (if dp-active
      #f
      (begin
        (set! dp-last-info '())
        (let ((old dp-active))
          (set! dp-active #t)
          (unwind-protect
           (let* ((g (simplify f))
                  (ps (append (dp-syms g x) (filter (lambda (s) (not (member? s (dp-syms g x))))
                                                    (append (dp-syms a x) (dp-syms b x))))))
             (if (pair? ps)
                 (let ((cap (capture-conditions (lambda () (dp-parametric g x a b ps)))))
                   (and (car cap)
                        (let ((p (car (car cap))) (I (cadr (car cap))))
                          (for-each (lambda (q) (if (null? (declarations q))
                                                    (record-condition (list '> q 0) "параметр > 0 (дифференцирование по параметру)")
                                                    #t))
                                    ps)
                          (record-condition (list 'differentiation-under-integral p)
                                            "перестановка ∂/∂p и ∫ не доказана; ответ сверен с квадратурой при трёх значениях параметров")
                          I)))
                 (let ((cap (capture-conditions (lambda () (dp-numeric g x a b)))))
                   (and (car cap)
                        (let ((v (car (car cap))))
                          (record-condition (let ((s (if (equal? x 's) 't 's)))
                                              (replace-expr (list 'differentiation-under-integral (list 'integrate (caddr (car cap)) x a b) 'dp-s)
                                                            'dp-s s))
                                            (string-append "введён параметр s = " (to-string (cadr (car cap)))
                                                           ": перестановка ∂/∂s и ∫ не доказана; ответ сверен с квадратурой"))
                          v)))))
           (set! dp-active old))))))
