; sl.lisp — задача Штурма–Лиувилля и специальные собственные функции для УрЧП (шаг PDE.1)
; X″ + λX = 0 на [a, b]: Дирихле, Нейман, смешанные, периодические, Робен (αX + βX′ = 0 на концах) →
; объект (sl-solution :status … :kind … :families ((sl-family :from n0 :lambda λn :function φn :norm ‖φn‖² :mu μn …) …)).
; Общий член — по символу n (как в FS); λ = 0 (Нейман, периодические) входит в семейство при n = 0, норма — piecewise по n.
; Робен: μn — k-й положительный корень трансцендентного уравнения, символьная голова (eigen-root уравнение k);
; число — eigen-root-num (сканирование + бисекция, полюса tan отбрасываются), без F#. Нули Бесселя — (bessel-zero ν k),
; численно — define-numeric (eval-num), сканирование + бисекция. Собственные функции Бесселя J_ν(j_{ν,k} r/R) и Лежандра P_n(cos θ)
; — для PDE.6. Сертификат sturm-liouville-check: подстановка в уравнение и условия, точно (n целое, голова корня — по определению),
; иначе в пробных точках (numeric); подделки → #f.
(module pde
  (export sturm-liouville sturm-liouville-check sturm-liouville-orthogonality
          eigen-root eigen-root-num eigen-root-eval
          bessel-zero bessel-zero-num bessel-eigen bessel-eigen-check legendre-eigen legendre-eigen-check))

; ---------- числа и поиск корней ----------

(define (sl-try thunk) (try (thunk) (lambda (e) #f)))

(define (sl-pi) 3.141592653589793)

; конечное вещественное число
(define (sl-fin? v)
  (and (number? v) (not (equal? (type-of v) 'complex))
       (sl-try (lambda () (and (< v 1e300) (> v -1e300))))))

; целое значение (целое или float, равный целому)
(define (sl-int v)
  (cond ((integer? v) v)
        ((and (number? v) (equal? (type-of v) 'float) (< (abs (- v (floor (+ v 0.5)))) 1e-9)) (floor (+ v 0.5)))
        (else #f)))

(define (sl-opp? a b) (or (and (< a 0) (> b 0)) (and (> a 0) (< b 0))))

; бисекция на [lo, hi] со сменой знака: (x f(lo) f(hi)) итогового отрезка; #f — вычисление сорвалось
(define (sl-bisect fn lo hi flo fhi)
  (let loop ((lo lo) (hi hi) (flo flo) (fhi fhi) (i 0))
    (if (or (>= i 90) (<= (- hi lo) (* 2e-16 hi)))
        (list (/ (+ lo hi) 2) flo fhi)
        (let* ((mid (/ (+ lo hi) 2)) (fm (fn mid)))
          (cond ((not fm) #f)
                ((= fm 0) (list mid 0 0))
                ((sl-opp? flo fm) (loop lo mid flo fm (+ i 1)))
                (else (loop mid hi fm fhi (+ i 1))))))))

; k-й корень fn на (x0, xmax]: шаг h, смена знака → бисекция; полюс (после сужения |f| не падает) отбрасывается
(define (sl-find-root fn x0 h k xmax)
  (let ((f0 (fn x0)))
    (let loop ((x x0) (fx f0) (found 0))
      (if (> x xmax)
          #f
          (let* ((x2 (+ x h)) (f2 (fn x2)))
            (cond ((not f2) (loop x2 #f found))
                  ((not fx) (loop x2 f2 found))
                  ((or (= f2 0) (sl-opp? fx f2))
                   (let ((r (if (= f2 0) (list x2 0 0) (sl-bisect fn x x2 fx f2))))
                     (if (and r (or (= f2 0)
                                    (< (min (abs (cadr r)) (abs (caddr r))) (* 1e-3 (max (abs fx) (abs f2))))))
                         (if (= (+ found 1) k) (car r) (loop x2 f2 (+ found 1)))
                         (loop x2 f2 found))))
                  (else (loop x2 f2 found))))))))

; функция одной переменной из выражения (все остальные символы — числа)
(define (sl-eq-fn e var)
  (lambda (v)
    (let ((r (sl-try (lambda () (eval-num (subst (list (list var v)) e))))))
      (if (sl-fin? r) r #f))))

; неизвестная уравнения: mu или единственный свободный символ
(define (sl-eq-var e)
  (let ((fs (const-free-syms e)))
    (cond ((member? 'mu fs) 'mu)
          ((= (length fs) 1) (car fs))
          (else #f))))

; аргументы колеблющихся функций (sin cos tan cot, J, Y): по ним оценивается частота
(define (sl-trig-args e acc)
  (cond ((not (pair? e)) acc)
        ((and (member? (car e) '(sin cos tan cot)) (= (length e) 2))
         (sl-trig-args (cadr e) (cons (cadr e) acc)))
        ((and (member? (car e) '(bessel-j bessel-y)) (= (length e) 3))
         (sl-trig-args (caddr e) (cons (caddr e) acc)))
        (else (foldl (lambda (a z) (sl-trig-args z a)) acc (cdr e)))))

; наибольшая частота по var (1, если колебаний нет)
(define (sl-omega e var)
  (let* ((cs (filter (lambda (c) c)
                     (map (lambda (a)
                            (let ((v ((sl-eq-fn (sl-try (lambda () (simplify (diff var a)))) var) 1.0)))
                              (and v (abs v))))
                          (sl-trig-args e '()))))
         (m (foldl (lambda (acc c) (if (> c acc) c acc)) 0 cs)))
    (if (< m 1e-6) 1 m)))

; (eigen-root уравнение k): k-й положительный корень уравнения по mu — символьная голова
(define (eigen-root eq k) (list 'eigen-root eq k))

; число: k-й положительный корень; rules — необязательная подстановка параметров ((L 1) (h 2)); #f — не найден
(define (eigen-root-num eq k &rest opts)
  (let* ((rules (if (null? opts) '() (car opts)))
         (kk (sl-int k)))
    (if (not (and kk (>= kk 1)))
        #f
        (let* ((e0 (if (pde-eqn? eq) (list '+ (cadr eq) (list '* -1 (caddr eq))) eq))
               (e (if (null? rules) e0 (subst rules e0)))
               (var (sl-eq-var e)))
          (if (not var)
              #f
              (let* ((om (sl-omega e var)))
                (sl-find-root (sl-eq-fn e var) (/ 1e-7 om) (/ 0.5 om) kk (/ (* 20 (+ kk 5)) om))))))))

; головы eigen-root и bessel-zero с числовыми аргументами → числа (остальное не трогается)
(define (sl-heads-num e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'eigen-root) (= (length e) 3))
         (let* ((k (sl-try (lambda () (eval-num (sl-heads-num (caddr e))))))
                (v (and (number? k) (eigen-root-num (cadr e) k))))
           (if v v e)))
        ((and (equal? (car e) 'bessel-zero) (= (length e) 3))
         (let* ((nu (sl-try (lambda () (eval-num (sl-heads-num (cadr e))))))
                (k (sl-try (lambda () (eval-num (sl-heads-num (caddr e))))))
                (v (and (number? nu) (number? k) (bessel-zero-num nu k))))
           (if v v e)))
        (else (map sl-heads-num e))))

; (eigen-root-eval выражение [правила]): значение выражения с головами eigen-root / bessel-zero
(define (eigen-root-eval e &rest opts)
  (eval-num (sl-heads-num (if (null? opts) e (subst (car opts) e)))))

; ---------- нули Бесселя ----------

; (bessel-zero ν k): k-й положительный нуль J_ν; ν = ±1/2 — элементарно
(define (bessel-zero nu k)
  (cond ((and (number? nu) (equal? (type-of nu) 'float) (integer? k) (>= k 1) (bessel-zero-num nu k))
         (bessel-zero-num nu k))
        ((equal? nu 1/2) (simplify (list '* k 'pi)))
        ((equal? nu -1/2) (simplify (list '* (list '+ k -1/2) 'pi)))
        (else (list 'bessel-zero nu k))))

; число: нуль J_ν (ν ≥ 0 или −1/2): сканирование с шагом 1,5 (расстояние между нулями > 3) + бисекция
(define (bessel-zero-num nu k)
  (let ((kk (sl-int k)))
    (cond ((not (and kk (>= kk 1) (number? nu))) #f)
          ((= nu -1/2) (* (- kk 0.5) (sl-pi)))
          ((< nu 0) #f)
          (else
           (let ((fn (lambda (x)
                       (let ((r (sl-try (lambda () (eval-num (list 'bessel-j nu x))))))
                         (if (sl-fin? r) r #f)))))
             (sl-find-root fn (if (> nu 0.1) nu 0.1) 1.5 kk (+ (* 3.5 (+ kk nu)) 30)))))))

(define (sl-bessel-zero-hook nu k) (bessel-zero-num nu k))
(define sl-numeric-hooks (list (define-numeric 'bessel-zero sl-bessel-zero-hook)))

; ---------- общие мелочи ----------

(define (sl-num e rules)
  (let ((v (sl-try (lambda () (eval-num (sl-heads-num (subst rules e)))))))
    (if (and (number? v) (not (equal? (type-of v) 'complex))) v #f)))

(define (sl-trig-free? e)
  (cond ((not (pair? e)) #t)
        ((equal? (car e) 'eigen-root) #t)
        ((member? (car e) '(sin cos tan cot)) #f)
        (else (every? sl-trig-free? (cdr e)))))

; заменить все вхождения-головы eigen-root / bessel-zero в списке
(define (sl-collect-heads e head acc)
  (cond ((not (pair? e)) acc)
        ((equal? (car e) head) (if (member? e acc) acc (append acc (list e))))
        (else (foldl (lambda (a z) (sl-collect-heads z head a)) acc (cdr e)))))

; J_ν(j_{ν,k}) = 0 по определению нуля
(define (sl-defs e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'bessel-j) (= (length e) 3) (pair? (caddr e)) (equal? (car (caddr e)) 'bessel-zero)
              (equal? (cadr e) (cadr (caddr e))))
         0)
        (else (map sl-defs e))))

; левая часть уравнения головы (eigen-root EQ k) — выражение по связанной переменной
(define (sl-head-e0 head)
  (let ((eq (cadr head))) (if (pde-eqn? eq) (list '+ (cadr eq) (list '* -1 (caddr eq))) eq)))

; связанная переменная уравнения головы (mu): её нельзя подставлять числом
(define (sl-head-var head) (sl-eq-var (sl-head-e0 head)))

; левая часть уравнения головы при mu → сама голова: по определению равна 0
(define (sl-eq-at head)
  (let* ((e0 (sl-head-e0 head)) (var (sl-eq-var e0)))
    (and var (subst (list (list var head)) e0))))

; свободные символы выражения и области без связанных переменных голов eigen-root
(define (sl-syms z dl)
  (let ((bound (map sl-head-var (sl-collect-heads z 'eigen-root '()))))
    (filter (lambda (s) (not (member? s bound)))
            (pde-union (const-free-syms z) (pde-dom-syms dl)))))

; остаток s кратен определяющему соотношению корня: s = q·D(голова), q без тригонометрии
(define (sl-eigen-relation? s)
  (let ((hs (sl-collect-heads s 'eigen-root '())))
    (and (pair? hs)
         (any? (lambda (h)
                 (let ((d (sl-eq-at h)))
                   (and d (not (pde-zero? d))
                        (let ((q (simplify (together (list '/ s d)))))
                          (sl-trig-free? q)))))
               hs))))

; точный нуль: упрощение, целое n (sin nπ = 0, (−1)^n), определение корня
(define (sl-exact-zero? z idx)
  (let ((r (sl-try
            (lambda ()
              (let ((s (simplify (together (sl-defs (simplify z))))))
                (or (pde-zero? s)
                    (pde-zero? (assuming-call (list (list idx integers positive))
                                              (lambda () (fourier::fs-norm s idx))))
                    (sl-eigen-relation? s)))))))
    (and r #t)))

; численно: nonzero | zero | unknown; индекс idx — целые 1, 2, 3, остальные параметры — числа, x — внутри области
(define (sl-numeric-verdict z x dl idx)
  (let loop ((k 0) (zeros 0) (bad #f))
    (if (= k 3)
        (cond (bad 'nonzero) ((> zeros 0) 'zero) (else 'unknown))
        (let* ((syms (sl-syms z dl))
               (rules0 (pde-sample-rules syms (list x) dl k))
               (rules (cons (list idx (+ k 1)) (filter (lambda (r) (not (equal? (car r) idx))) rules0)))
               (v (sl-num z rules)))
          (cond ((not v) (loop (+ k 1) zeros bad))
                ((> (abs v) 1e-7) (loop (+ k 1) zeros #t))
                (else (loop (+ k 1) (+ zeros 1) bad)))))))

; остаток → #t | numeric | #f | unknown
(define (sl-verdict z x dl idx)
  (if (sl-exact-zero? z idx)
      #t
      (let ((nv (sl-numeric-verdict (sl-defs (simplify z)) x dl idx)))
        (cond ((equal? nv 'nonzero) #f)
              ((equal? nv 'zero) 'numeric)
              (else 'unknown)))))

; ---------- разбор аргументов ----------

; 'domain | 'cond | 'conds | 'other
(define (sl-arg-kind a x)
  (let ((l (pde-as-list a)))
    (cond ((not (pair? l)) 'other)
          ((equal? (car l) '=) 'cond)
          ((and (= (length l) 3) (equal? (car l) x)) 'domain)
          ((every? pde-eqn? l) 'conds)
          (else 'other))))

; → (условия область ключи); область — (x a b) или #f
(define (sl-split-args args x)
  (let loop ((as args) (conds '()) (dom #f) (opts '()))
    (cond ((null? as) (list (reverse conds) dom opts))
          ((and (symbol? (car as)) (member? (car as) '(:lambda :index :norm :weight :modes)) (pair? (cdr as)))
           (loop (cddr as) conds dom (append opts (list (car as) (cadr as)))))
          (else
           (let ((k (sl-arg-kind (car as) x)))
             (cond ((equal? k 'domain) (loop (cdr as) conds (pde-as-list (car as)) opts))
                   ((equal? k 'cond) (loop (cdr as) (cons (car as) conds) dom opts))
                   ((equal? k 'conds) (loop (cdr as) (append (reverse (pde-as-list (car as))) conds) dom opts))
                   (else (loop (cdr as) (cons (car as) conds) dom opts))))))))

(define (sl-pick-index forms)
  (let loop ((cs '(n m k j)))
    (cond ((null? cs) 'n_)
          ((pde-has? forms (car cs)) (loop (cdr cs)))
          (else (car cs)))))

(define (sl-pick-var forms)
  (let loop ((cs '(mu nu kappa)))
    (cond ((null? cs) 'mu_)
          ((pde-has? forms (car cs)) (loop (cdr cs)))
          (else (car cs)))))

; ---------- разбор уравнения a2·X″ + (w·λ + c)·X = 0 ----------

(define (sl-lam-symbol a0 opts)
  (let ((given (pde-opt opts :lambda #f)))
    (if given
        given
        (let loop ((cs '(lambda λ lam)))
          (cond ((null? cs) #f)
                ((contains-sym? a0 (car cs)) (car cs))
                (else (loop (cdr cs))))))))

(define (sl-coef table k)
  (let ((p (assoc k table))) (if p (cdr p) 0)))

; → (a2 w c lam) | строка-причина отказа
(define (sl-eq-parts eq X x opts)
  (pde-quiet (lambda () (sl-eq-parts-1 eq X x opts))))

(define (sl-eq-parts-1 eq X x opts)
  (let* ((uv (list X x))
         (N (pde-normalize (pde-prep eq uv)))
         (nodes (pde-nodes N X (list x) '()))
         (syms (pde-fresh-syms (length nodes)))
         (Ns (pde-sub-nodes N nodes syms))
         (table (map2 (lambda (nd s) (cons (car (pde-node-index nd X (list x))) (simplify (diff s Ns)))) nodes syms)))
    (cond ((null? nodes) "уравнение не содержит неизвестной функции")
          ((not (every? (lambda (p) (pde-free-of? (cdr p) syms)) table)) "уравнение нелинейно по X")
          ((not (pde-zero? (simplify (subst (map (lambda (s) (list s 0)) syms) Ns)))) "уравнение неоднородно по X")
          ((> (apply max (map car table)) 2) "порядок выше второго не поддержан")
          (else
           (let ((a2 (sl-coef table 2)) (a1 (sl-coef table 1)) (a0 (sl-coef table 0)))
             (cond ((pde-zero? a2) "в уравнении нет второй производной X″")
                   ((not (pde-zero? a1)) "член с X′ не поддержан (нужна форма a·X″ + (w·λ + c)·X = 0)")
                   (else
                    (let ((lam (sl-lam-symbol a0 opts)))
                      (if (not lam)
                          "не найден спектральный параметр (ожидается lambda, λ или :lambda имя)"
                          (let ((w (simplify (diff lam a0)))
                                (c (simplify (subst (list (list lam 0)) a0))))
                            (cond ((or (pde-zero? w) (contains-sym? w lam) (contains-sym? c lam))
                                   "уравнение нелинейно по λ")
                                  ((or (contains-sym? a2 x) (contains-sym? w x) (contains-sym? c x))
                                   "переменные коэффициенты не поддержаны")
                                  (else (list a2 w c lam)))))))))))))

; λ через μ²: a2·X″ + (w·λ + c)·X = 0 при X″ + μ²X = 0  ⇒  w·λ + c = a2·μ²
(define (sl-lam a2 w c m2) (simplify (list '/ (list '- (list '* a2 m2) c) w)))

; ---------- разбор краевых условий ----------

(define (sl-order e X x)
  (cond ((equal? e (list X x)) 0)
        ((and (pair? e) (equal? (car e) 'diff) (= (length e) 3) (equal? (caddr e) x))
         (let ((k (sl-order (cadr e) X x))) (and k (+ k 1))))
        (else #f)))

; (символ . узлы): узел — (символ исходное точка порядок)
(define (sl-add-node nodes e p k)
  (let ((hit (filter (lambda (nd) (equal? (cadr nd) e)) nodes)))
    (if (pair? hit)
        (cons (car (car hit)) nodes)
        (let ((s (string->symbol (string-append "slq" (to-string (length nodes))))))
          (cons s (append nodes (list (list s e p k))))))))

; (выражение . узлы): узлы (X p) и (at (diff (X x) x) (= x p)) заменены символами
(define (sl-lift e X x nodes)
  (cond ((and (pair? e) (equal? (car e) 'at) (= (length e) 3) (pde-eqn? (caddr e)) (equal? (cadr (caddr e)) x)
              (sl-order (cadr e) X x))
         (sl-add-node nodes e (caddr (caddr e)) (sl-order (cadr e) X x)))
        ((and (pair? e) (equal? (car e) X) (= (length e) 2) (not (equal? (cadr e) x)))
         (sl-add-node nodes e (cadr e) 0))
        ((pair? e)
         (let loop ((as e) (acc '()) (nds nodes))
           (if (null? as)
               (cons (reverse acc) nds)
               (let ((r (sl-lift (car as) X x nds)))
                 (loop (cdr as) (cons (car r) acc) (cdr r))))))
        (else (cons e nodes))))

; узлы и их коэффициенты → ((точка c0 c1) …): c0·X(p) + c1·X′(p)
(define (sl-group-points nodes cs)
  (let loop ((ns nodes) (cs cs) (acc '()))
    (if (null? ns)
        (reverse acc)
        (let* ((nd (car ns)) (p (simplify (caddr nd))) (k (cadddr nd)) (cf (car cs))
               (hit (filter (lambda (g) (pde-zero? (simplify (list '- (car g) p)))) acc)))
          (if (pair? hit)
              (loop (cdr ns) (cdr cs)
                    (map (lambda (g)
                           (if (equal? g (car hit))
                               (list (car g) (if (= k 0) cf (cadr g)) (if (= k 1) cf (caddr g)))
                               g))
                         acc))
              (loop (cdr ns) (cdr cs) (cons (list p (if (= k 0) cf 0) (if (= k 1) cf 0)) acc)))))))

; условие → ((точка c0 c1) …) | #f (не однородное линейное условие на X, X′ в точках)
(define (sl-parse-cond c X x)
  (if (not (pde-eqn? c))
      #f
      (let* ((lf (sl-lift (list '- (cadr c) (caddr c)) X x '()))
             (E (simplify (expand (car lf))))
             (nodes (cdr lf)))
        (if (or (null? nodes) (any? (lambda (nd) (> (cadddr nd) 1)) nodes))
            #f
            (let* ((syms (map car nodes))
                   (cs (map (lambda (s) (simplify (diff s E))) syms))
                   (rest (simplify (subst (map (lambda (s) (list s 0)) syms) E))))
              (if (or (not (pde-zero? rest))
                      (any? (lambda (cf) (any? (lambda (s) (contains-sym? cf s)) syms)) cs))
                  #f
                  (sl-group-points nodes cs)))))))

(define (sl-at? p a) (pde-zero? (simplify (list '- p a))))

; 'value | 'deriv | #f: условие периодичности X(a) = X(b) или X′(a) = X′(b)
(define (sl-periodic-kind c a b)
  (let ((ga (filter (lambda (g) (sl-at? (car g) a)) c))
        (gb (filter (lambda (g) (sl-at? (car g) b)) c)))
    (if (and (= (length ga) 1) (= (length gb) 1))
        (let ((a0 (cadr (car ga))) (a1 (caddr (car ga))) (b0 (cadr (car gb))) (b1 (caddr (car gb))))
          (cond ((and (pde-zero? a1) (pde-zero? b1) (not (pde-zero? a0)) (pde-zero? (simplify (list '+ a0 b0)))) 'value)
                ((and (pde-zero? a0) (pde-zero? b0) (not (pde-zero? a1)) (pde-zero? (simplify (list '+ a1 b1)))) 'deriv)
                (else #f)))
        #f)))

; → (separated (c0 c1 слева) (c0 c1 справа)) | (periodic) | #f
(define (sl-classify-bc cs a b)
  (cond ((not (= (length cs) 2)) #f)
        ((every? (lambda (c) (= (length c) 1)) cs)
         (let ((g1 (car (car cs))) (g2 (car (cadr cs))))
           (cond ((and (sl-at? (car g1) a) (sl-at? (car g2) b)) (list 'separated (cdr g1) (cdr g2)))
                 ((and (sl-at? (car g2) a) (sl-at? (car g1) b)) (list 'separated (cdr g2) (cdr g1)))
                 (else #f))))
        ((every? (lambda (c) (= (length c) 2)) cs)
         (let ((ks (map (lambda (c) (sl-periodic-kind c a b)) cs)))
           (if (and (member? 'value ks) (member? 'deriv ks)) (list 'periodic) #f)))
        (else #f)))

; D — значение (β = 0), N — производная (α = 0), R — смесь; bad — условие пустое
(define (sl-end-type c0 c1)
  (let ((z0 (pde-zero? c0)) (z1 (pde-zero? c1)))
    (cond ((and z0 z1) 'bad) (z1 'D) (z0 'N) (else 'R))))

; ---------- семейства собственных функций ----------

(define (sl-family from lam phi norm mu eqn label)
  (list 'sl-family :from from :lambda lam :function phi :norm norm :mu mu :equation eqn :label label))

(define (sl-pw0 n L)
  (list 'piecewise (list (list (list '= n 0) L) (list #t (simplify (list '/ L 2))))))

(define (sl-mu-int n L) (simplify (list '/ (list '* n 'pi) L)))
(define (sl-mu-half n L) (simplify (list '/ (list '* (list '+ n -1/2) 'pi) L)))
(define (sl-mu-per n L) (simplify (list '/ (list '* 2 n 'pi) L)))

; допустимый знак: want — nonneg | nonpos; #t | #f | unknown (тогда условие записывается)
(define (sl-sign-ok? v want)
  (let ((s (pde-sign v)))
    (cond ((equal? s 'zero) #t)
          ((equal? s 'positive) (equal? want 'nonneg))
          ((equal? s 'negative) (equal? want 'nonpos))
          (else 'unknown))))

; Робен: хотя бы один конец смешанного типа; → (kind . семейства) | строка-причина
(define (sl-robin a2 w c n L s lt rt left right forms)
  (let* ((rho1 (if (equal? lt 'D) 0 (simplify (list '/ (car left) (cadr left)))))
         (h2 (if (equal? rt 'D) 0 (simplify (list '/ (car right) (cadr right)))))
         (ok1 (if (equal? lt 'D) #t (sl-sign-ok? rho1 'nonpos)))
         (ok2 (if (equal? rt 'D) #t (sl-sign-ok? h2 'nonneg))))
    (cond ((or (not ok1) (not ok2))
           "знак коэффициента Робена допускает собственные значения λ ≤ 0 (не поддержано): нужны X′ + ρX = 0 при ρ ≤ 0 слева и X′ + hX = 0 при h ≥ 0 справа")
          (else
           (begin
             (if (equal? ok1 'unknown)
                 (record-condition (list 'sl-robin-sign rho1) "sturm-liouville: все λ > 0 при условии ρ ≤ 0 (левый конец X′ + ρX = 0)"))
             (if (equal? ok2 'unknown)
                 (record-condition (list 'sl-robin-sign h2) "sturm-liouville: все λ > 0 при условии h ≥ 0 (правый конец X′ + hX = 0)"))
             (let* ((mv (sl-pick-var forms))
                    (sL (list 'sin (list '* mv L))) (cL (list 'cos (list '* mv L)))
                    (rho-zero (pde-zero? rho1))
                    (delta (cond ((equal? lt 'D) (list '+ (list '* h2 sL) (list '* mv cL)))
                                 ((equal? rt 'D) (list '- (list '* mv cL) (list '* rho1 sL)))
                                 (rho-zero (list '- (list '* h2 cL) (list '* mv sL)))
                                 (else (list '- (list '* h2 (list '- (list '* mv cL) (list '* rho1 sL)))
                                             (list '* mv (list '+ (list '* mv sL) (list '* rho1 cL)))))))
                    (eqn (list '= (simplify delta) 0))
                    (arg (list '* mv s))
                    (phi (if (equal? lt 'D)
                             (list 'sin arg)
                             (list '- (list 'cos arg) (list '* (list '/ rho1 mv) (list 'sin arg)))))
                    (S (list '/ (list 'sin (list '* 2 mv L)) (list '* 4 mv)))
                    (norm (cond ((equal? lt 'D) (list '- (list '/ L 2) S))
                                (rho-zero (list '+ (list '/ L 2) S))
                                (else (let ((r (list '/ rho1 mv)))
                                        (list '- (list '+ (list '+ (list '/ L 2) S) (list '* (list '^ r 2) (list '- (list '/ L 2) S)))
                                              (list '/ (list '* r (list '^ sL 2)) mv))))))
                    (head (eigen-root eqn n))
                    (fam (sl-family 1
                                    (sl-lam a2 w c (list '^ head 2))
                                    (simplify (pde-replace phi mv head))
                                    (simplify (pde-replace norm mv head))
                                    head eqn "robin")))
               (cons 'robin (list fam))))))))

; → (kind . семейства) | строка-причина
(define (sl-solve-separated a2 w c n x a L s left right forms)
  (let ((lt (sl-end-type (car left) (cadr left))) (rt (sl-end-type (car right) (cadr right))))
    (cond ((or (equal? lt 'bad) (equal? rt 'bad)) "краевое условие не содержит ни X, ни X′")
          ((and (equal? lt 'D) (equal? rt 'D))
           (let ((mu (sl-mu-int n L)))
             (list 'dirichlet
                   (sl-family 1 (sl-lam a2 w c (simplify (list '^ mu 2))) (list 'sin (simplify (list '* mu s)))
                              (simplify (list '/ L 2)) mu #f "sin"))))
          ((and (equal? lt 'N) (equal? rt 'N))
           (let ((mu (sl-mu-int n L)))
             (list 'neumann
                   (sl-family 0 (sl-lam a2 w c (simplify (list '^ mu 2))) (list 'cos (simplify (list '* mu s)))
                              (sl-pw0 n L) mu #f "cos"))))
          ((and (equal? lt 'D) (equal? rt 'N))
           (let ((mu (sl-mu-half n L)))
             (list 'mixed
                   (sl-family 1 (sl-lam a2 w c (simplify (list '^ mu 2))) (list 'sin (simplify (list '* mu s)))
                              (simplify (list '/ L 2)) mu #f "sin"))))
          ((and (equal? lt 'N) (equal? rt 'D))
           (let ((mu (sl-mu-half n L)))
             (list 'mixed
                   (sl-family 1 (sl-lam a2 w c (simplify (list '^ mu 2))) (list 'cos (simplify (list '* mu s)))
                              (simplify (list '/ L 2)) mu #f "cos"))))
          (else (sl-robin a2 w c n L s lt rt left right forms)))))

(define (sl-solve-periodic a2 w c n x L)
  (let ((mu (sl-mu-per n L)))
    (list 'periodic
          (sl-family 0 (sl-lam a2 w c (simplify (list '^ mu 2))) (list 'cos (simplify (list '* mu x)))
                     (sl-pw0 n L) mu #f "cos")
          (sl-family 1 (sl-lam a2 w c (simplify (list '^ mu 2))) (list 'sin (simplify (list '* mu x)))
                     (simplify (list '/ L 2)) mu #f "sin"))))

; ---------- результат ----------

(define (sl-solution status kind x dom n lam fams conds comment)
  (list 'sl-solution :status status :kind kind :var x :domain dom :index n :lambda-symbol lam
        :families fams :conditions conds :comment comment))

(define (sl-unknown comment) (sl-solution 'unknown 'none #f #f #f #f '() '() comment))

(define (sl-kind-name k)
  (cond ((equal? k 'dirichlet) "Дирихле") ((equal? k 'neumann) "Нейман") ((equal? k 'mixed) "смешанные")
        ((equal? k 'periodic) "периодические") ((equal? k 'robin) "Робен") (else "")))

; в пояснении голова корня μ_n печатается символом μ (уравнение для μ приводится отдельно)
(define (sl-family-text f)
  (let ((mp (lambda (e) (ode::ode-mp (if (pde-field f :equation) (pde-replace e (pde-field f :mu) 'μ) e)))))
  (string-append "; собственные значения: λ = " (mp (pde-field f :lambda))
                 "; собственные функции: " (mp (pde-field f :function))
                 "; квадрат нормы: " (mp (pde-field f :norm))
                 (if (pde-field f :equation)
                     (string-append "; трансцендентное уравнение: " (ode::ode-mp (pde-field f :equation)))
                     ""))))

(define (sl-comment kind fams)
  (foldl (lambda (acc f) (string-append acc (sl-family-text f)))
         (string-append "тип условий: " (sl-kind-name kind))
         fams))

(define (sl-run eq X x conds dom opts)
  (cond ((not dom) (sl-unknown "не задана область [x, a, b]"))
        ((null? conds) (sl-unknown "не заданы краевые условия"))
        (else
         (let ((parts (sl-eq-parts eq X x opts)))
           (if (string? parts)
               (sl-unknown parts)
               (let* ((a2 (car parts)) (w (cadr parts)) (c (caddr parts)) (lam (cadddr parts))
                      (a (cadr dom)) (b (caddr dom))
                      (L (simplify (list '- b a))) (s (simplify (list '- x a)))
                      (cs (map (lambda (cd) (sl-parse-cond cd X x)) conds)))
                 (cond ((any? (lambda (z) (not z)) cs)
                        (sl-unknown "краевое условие не распознано (ожидается однородная линейная комбинация X, X′ в точке: X(0) = 0, X′(L) = 0, X′(L) + h*X(L) = 0)"))
                       ((or (pde-inf-sign a) (pde-inf-sign b)) (sl-unknown "область должна быть конечным отрезком"))
                       (else
                        (let* ((bc (sl-classify-bc cs a b))
                               (n (pde-opt opts :index (sl-pick-index (list eq a b conds)))))
                          (cond ((not bc) (sl-unknown "условия не сводятся к двум разделённым условиям на концах отрезка или к периодическим"))
                                (else
                                 (let ((r (if (equal? (car bc) 'periodic)
                                              (sl-solve-periodic a2 w c n x L)
                                              (sl-solve-separated a2 w c n x a L s (cadr bc) (caddr bc) (list eq a b conds)))))
                                   (if (string? r)
                                       (sl-unknown r)
                                       (sl-solution 'ok (car r) x (list a b) n lam (cdr r) conds
                                                    (sl-comment (car r) (cdr r))))))))))))))))

; (sturm-liouville уравнение (X x) условия… (x a b) [:lambda имя] [:index имя])
(define (sturm-liouville eq Xs &rest args)
  (if (not (and (pair? Xs) (= (length Xs) 2) (symbol? (car Xs)) (symbol? (cadr Xs))))
      (error "sturm-liouville: второй аргумент — (X x)")
      (let* ((X (car Xs)) (x (cadr Xs))
             (sp (sl-split-args args x))
             (res (pde-quiet (lambda () (sl-run eq X x (car sp) (cadr sp) (nth sp 2))))))
        (if (step-log-enabled?)
            (record-step 'pde-eigen "Собственные значения и функции"
                         (if (equal? (pde-status res) 'ok) (pde-field res :comment) (string-append "не решено: " (pde-field res :comment)))
                         eq (sl-step-output (pde-field res :families)) 'main))
        res)))

; результат шага: λ_n, φ_n, ‖φ_n‖² каждого семейства (голова корня печатается как μ)
(define (sl-step-output fams)
  (append-map (lambda (f)
                (let ((mp (lambda (e) (if (pde-field f :equation) (pde-replace e (pde-field f :mu) 'μ) e))))
                  (list (list '= 'lambda_n (mp (pde-field f :lambda)))
                        (list '= 'phi_n (mp (pde-field f :function)))
                        (list '= 'norm_n (mp (pde-field f :norm))))))
              fams))

; ---------- квадратура и ортогональность ----------

; Симпсон по значениям в 2m + 1 равноотстоящих узлах
(define (sl-simpson vals h)
  (let loop ((i 0) (acc 0.0))
    (cond ((= i (vlength vals)) (* acc (/ h 3)))
          (else
           (let ((wgt (cond ((or (= i 0) (= i (- (vlength vals) 1))) 1) ((= (modulo i 2) 1) 4) (else 2))))
             (loop (+ i 1) (+ acc (* wgt (vref vals i)))))))))

; значения выражения ex (по x) в узлах a + i·h
(define (sl-sample ex x a h m)
  (let ((v (make-vector (+ m 1) 0.0)) (f (sl-eq-fn ex x)))
    (let loop ((i 0))
      (if (> i m)
          v
          (let ((y (f (+ a (* i h)))))
            (if (not y)
                #f
                (begin (vset! v i y) (loop (+ i 1)))))))))

(define (sl-dot u v w h)
  (let ((p (make-vector (vlength u) 0.0)))
    (let loop ((i 0))
      (if (= i (vlength u))
          (sl-simpson p h)
          (begin (vset! p i (* (vref u i) (vref v i) (vref w i))) (loop (+ i 1)))))))

; число в piecewise по n при n = k
(define (sl-pw-at c n k) (fourier::fs-coef-at c n k))

; (sturm-liouville-orthogonality решение [:modes N]): ∫φiφj = 0 (i ≠ j) и ∫φi² = норма — Симпсон в пробных точках; numeric | #f | unknown
(define (sturm-liouville-orthogonality sol &rest opts)
  (if (not (equal? (pde-status sol) 'ok))
      'unknown
      (let* ((x (pde-field sol :var)) (dom (pde-field sol :domain)) (n (pde-field sol :index))
             (fams (pde-field sol :families)) (cnt (pde-opt opts :modes 4))
             (dl (list (list x (car dom) (cadr dom))))
             (syms (sl-syms (cons '+ (append dom (map (lambda (f) (pde-field f :function)) fams))) dl))
             (rules (filter (lambda (r) (not (equal? (car r) x))) (pde-sample-rules syms (list x) dl 0)))
             (a (sl-num (car dom) rules)) (b (sl-num (cadr dom) rules))
             (m 400))
        (if (not (and a b))
            'unknown
            (let* ((h (/ (- b a) m))
                   (ones (make-vector (+ m 1) 1.0))
                   (modes (append-map
                           (lambda (f)
                             (map (lambda (j)
                                    (let* ((from (pde-field f :from))
                                           (k (+ from j))
                                           (phi (subst (list (list n k)) (pde-field f :function)))
                                           (ex (sl-heads-num (subst rules phi)))
                                           (nr (sl-num (sl-pw-at (pde-field f :norm) n k) rules)))
                                      (list (sl-sample ex x a h m) nr)))
                                  (range cnt)))
                           fams)))
              (if (any? (lambda (md) (not (and (car md) (cadr md)))) modes)
                  'unknown
                  (let ((bad (any? (lambda (i)
                                     (any? (lambda (j)
                                             (let ((d (sl-dot (car (nth modes i)) (car (nth modes j)) ones h)))
                                               (if (= i j)
                                                   (> (abs (- d (cadr (nth modes i)))) (* 1e-6 (+ 1 (abs (cadr (nth modes i))))))
                                                   (> (abs d) 1e-6))))
                                           (range (length modes))))
                                   (range (length modes)))))
                    (if bad #f 'numeric))))))))

; ---------- сертификат ----------

; остаток краевого условия при подстановке функции phi: Σ c·(значение X или X′ в точке)
(define (sl-cond-residual c X x phi)
  (let* ((lf (sl-lift (list '- (cadr c) (caddr c)) X x '()))
         (nodes (cdr lf))
         (rules (map (lambda (nd)
                       (list (car nd)
                             (let ((p (caddr nd)) (k (cadddr nd)))
                               (simplify (subst (list (list x p)) (if (= k 0) phi (diff x phi)))))))
                     nodes)))
    (simplify (subst rules (car lf)))))

; ∫ w·φ² dx на (a, b) в пробной точке k: число или #f
(define (sl-norm-num phi w x dl idx k)
  (let* ((dom (car dl))
         (z (list '+ phi w (cadr dom) (caddr dom)))
         (syms (sl-syms z dl))
         (rules0 (pde-sample-rules syms (list x) dl k))
         (rules (cons (list idx (+ k 1)) (filter (lambda (r) (not (equal? (car r) idx))) rules0)))
         (rr (filter (lambda (r) (not (equal? (car r) x))) rules))
         (a (sl-num (cadr dom) rr)) (b (sl-num (caddr dom) rr)))
    (if (not (and a b))
        #f
        (let* ((m 400) (h (/ (- b a) m))
               (ex (sl-heads-num (subst rr (list '* w (list '^ phi 2)))))
               (v (sl-sample ex x a h m)))
          (and v (sl-simpson v h))))))

; норма: сравнение ∫wφ² с заявленной в 3 пробных точках: numeric | #f | unknown
(define (sl-norm-verdict phi norm w x dl idx)
  (let loop ((k 0) (ok 0))
    (if (= k 3)
        (if (> ok 0) 'numeric 'unknown)
        (let* ((dom (car dl))
               (z (list '+ phi norm w (cadr dom) (caddr dom)))
               (syms (sl-syms z dl))
               (rules0 (pde-sample-rules syms (list x) dl k))
               (rules (cons (list idx (+ k 1)) (filter (lambda (r) (not (equal? (car r) x))) (filter (lambda (r) (not (equal? (car r) idx))) rules0))))
               (want (sl-num norm rules))
               (got (sl-norm-num phi w x dl idx k)))
          (cond ((not (and want got)) (loop (+ k 1) ok))
                ((> (abs (- got want)) (* 1e-6 (+ 1 (abs want)))) #f)
                (else (loop (+ k 1) (+ ok 1))))))))

; φ не тождественный нуль: хотя бы в одной из 3 пробных точек |φ| > 1e-9
(define (sl-nontrivial? phi x dl idx)
  (let loop ((k 0))
    (if (= k 3)
        #f
        (let* ((syms (sl-syms phi dl))
               (rules0 (pde-sample-rules syms (list x) dl k))
               (rules (cons (list idx (+ k 1)) (filter (lambda (r) (not (equal? (car r) idx))) rules0)))
               (v (sl-num phi rules)))
          (if (and v (> (abs v) 1e-9)) #t (loop (+ k 1)))))))

; (sturm-liouville-check уравнение (X x) φ λ условия… (x a b) [:lambda имя] [:index имя] [:norm выражение] [:weight выражение])
; → #t | numeric | #f | unknown
(define (sturm-liouville-check eq Xs phi lam-val &rest args)
  (if (not (and (pair? Xs) (= (length Xs) 2) (symbol? (car Xs)) (symbol? (cadr Xs))))
      (error "sturm-liouville-check: второй аргумент — (X x)")
      (let* ((X (car Xs)) (x (cadr Xs)) (uv (list X x))
             (sp (sl-split-args args x)) (conds (car sp)) (dom (cadr sp)) (opts (nth sp 2))
             (dl (if dom (list dom) '()))
             (idx (pde-opt opts :index 'n))
             (lamsym (sl-lam-symbol (const-free-syms eq) opts)))
        (cond ((not lamsym) 'unknown)
              ((any? (lambda (cd) (not (sl-parse-cond cd X x))) conds) 'unknown)
              (else
               (pde-quiet
                (lambda ()
                  (let* ((E (pde-prep eq uv))
                         (lhs-rhs (if (pde-eqn? E) (list '- (cadr E) (caddr E)) E))
                         (res (pde-subst (pde-replace lhs-rhs lamsym lam-val) uv phi))
                         (v-ode (sl-verdict res x dl idx))
                         (v-bc (map (lambda (cd) (sl-verdict (sl-cond-residual cd X x phi) x dl idx)) conds))
                         (v-nt (if (sl-nontrivial? phi x dl idx) #t #f))
                         (nm (pde-opt opts :norm #f))
                         (v-norm (if (and nm dom) (sl-norm-verdict phi nm (pde-opt opts :weight 1) x dl idx) #t))
                         (r (pde-combine (append (list v-ode v-nt v-norm) v-bc))))
                    (if (step-log-enabled?)
                        (record-step 'pde-check "Проверка решения"
                                     (pde-check-comment r) phi r 'main))
                    r))))))))

; ---------- собственные функции Бесселя и Лежандра ----------

; (bessel-eigen ν n r R): J_ν(j_{ν,n} r/R) на [0, R] с условием J_ν(j) = 0 при r = R; вес r: ∫φ² r dr = R²/2·J_{ν+1}(j)²
(define (bessel-eigen nu n r R)
  (let* ((j (bessel-zero nu n))
         (kappa (simplify (list '/ j R))))
    (sl-family 1
               (simplify (list '^ kappa 2))
               (bessel-j nu (simplify (list '* kappa r)))
               (simplify (list '* 1/2 (list '^ R 2) (list '^ (bessel-j (simplify (list '+ nu 1)) j) 2)))
               kappa #f "bessel")))

; (bessel-eigen-check ν n r R λ φ [:norm N]): уравнение r²φ″ + rφ′ + (λr² − ν²)φ = 0, φ(R) = 0 (нуль — по определению), вес r
(define (bessel-eigen-check nu n r R lam phi &rest opts)
  (let* ((dl (list (list r 0 R)))
         (res (pde-subst (list '+ (list '* (list '^ r 2) (list 'diff (list 'diff (list 'F r) r) r))
                               (list '* r (list 'diff (list 'F r) r))
                               (list '* (list '- (list '* lam (list '^ r 2)) (list '^ nu 2)) (list 'F r)))
                         (list 'F r) phi))
         (v-ode (sl-verdict res r dl n))
         (v-bc (sl-verdict (simplify (subst (list (list r R)) phi)) r dl n))
         (nm (pde-opt opts :norm #f))
         (v-norm (if nm (sl-norm-verdict phi nm r r dl n) #t)))
    (pde-combine (list v-ode v-bc v-norm (if (sl-nontrivial? phi r dl n) #t #f)))))

; (legendre-eigen n θ): P_n(cos θ), λ = n(n + 1), вес sin θ, ∫₀^π P_n(cos θ)² sin θ dθ = 2/(2n + 1)
(define (legendre-eigen n th)
  (sl-family 0
             (simplify (list '* n (list '+ n 1)))
             (legendre-p n (list 'cos th))
             (simplify (list '/ 2 (list '+ (list '* 2 n) 1)))
             #f #f "legendre"))

; (legendre-eigen-check n θ λ φ [:norm N]): φ″ + cot θ·φ′ + λφ = 0; вес sin θ
(define (legendre-eigen-check n th lam phi &rest opts)
  (let* ((dl (list (list th 0 'pi)))
         (res (pde-subst (list '+ (list 'diff (list 'diff (list 'F th) th) th)
                               (list '* (list '/ (list 'cos th) (list 'sin th)) (list 'diff (list 'F th) th))
                               (list '* lam (list 'F th)))
                         (list 'F th) phi))
         (v-ode (sl-verdict res th dl 'nn_))
         (nm (pde-opt opts :norm #f))
         (v-norm (if nm (sl-norm-verdict phi nm (list 'sin th) th dl 'nn_) #t)))
    (pde-combine (list v-ode v-norm (if (sl-nontrivial? phi th dl 'nn_) #t #f)))))
