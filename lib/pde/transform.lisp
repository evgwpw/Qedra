; transform.lisp — интегральные преобразования для УрЧП на бесконечных областях (шаг PDE.4)
; 1) Тепло на полупрямой x > 0: Лаплас по t → k·U″ − sU = −u₀, ограниченное при x → ∞ решение U = u₀/s + C(s)·e^{−x√(s/k)},
;    C из краевого условия (Дирихле u(0,t) = g или поток u_x(0,t) = h, g и h — постоянные), обратное преобразование —
;    таблица laplace.lisp (e^{−a√s}·s^p ↔ iⁿerfc, Карслоу — Егер).
; 2) Тепло на прямой: Фурье по x → Û = F(w)·e^{−k w² t}; обратное — свёртка с ядром теплопроводности: замкнуто для постоянной,
;    δ, ступеньки (erf), гауссиана, косинуса/синуса; иначе ответ-интеграл ∫ f(s)·G(x−s, t) ds (сертификат partial).
; 3) Волна на полупрямой, u(0,t) = g(t), нулевые начальные данные: Лаплас по t → U = G(s)·e^{−xs/c}, запаздывание: u = g(t − x/c)·θ(t − x/c).
;    Лаплас в полуплоскости y > 0, u(x,0) = f(x): Фурье по x → Û = F(w)·e^{−|w|y}; ядро Пуассона: замкнуто для постоянной, δ, ступеньки
;    (atan), 1/(p(x−x₀)²+m), косинуса/синуса; иначе ответ-интеграл.
; Сертификат: pdsolve-check (замкнутый ответ — подстановка, условия — точно или пределом ε → 0 численно, ограниченность на ∞ — численно);
; ответ-интеграл — equation точно (ядро удовлетворяет уравнению при каждом s: дифференцирование под интегралом), условия —
; численной квадратурой при ε → 0, вердикт partial. Метод подключается через pde-hooks (transform, integral-check).
(module pde
  (export pde-transform))

; ---------- служебное ----------

(define (pdt-free? e x) (not (pde-has? e x)))
(define (pdt-factors e) (if (and (pair? e) (equal? (car e) '*)) (cdr e) (list e)))
(define (pdt-terms f) (let ((e (simplify (expand f)))) (if (and (pair? e) (equal? (car e) '+)) (cdr e) (list e))))
(define (pdt-prod l) (if (null? l) 1 (simplify (cons '* l))))
(define (pdt-poly u x) (let ((v (expand u))) (if (polynomial? v x) (coefficients v x) #f)))
(define (pdt-pick pc pred) (let ((l (filter pred pc))) (if (null? l) #f (car l))))
(define (pdt-cond-at? k expr bs) (and k (equal? (car k) 'eq) (equal? (cadr k) expr) (equal? (caddr k) bs)))
(define (pdt-step-sym) 'pds)

; параметр положителен: число > 0 или запись условия
(define (pdt-pos! p what)
  (cond ((number? p) (if (> p 0) #t (ch-fail (string-append what ": параметр должен быть положительным"))))
        (else (ch-note! (list 'pde-positive p) "pde: параметр считается положительным") #t)))

(define (pdt-dom-entry dom v)
  (let ((f (filter (lambda (d) (equal? (car d) v)) dom))) (if (null? f) #f (car f))))

; граница области по v: (lo . hi) знаками (±1) или числом 0 слева; #f — области нет
(define (pdt-half? ent) (and ent (number? (cadr ent)) (pde-zero? (cadr ent)) (equal? (pde-inf-sign (caddr ent)) 1)))
(define (pdt-line? ent) (and ent (equal? (pde-inf-sign (cadr ent)) -1) (equal? (pde-inf-sign (caddr ent)) 1)))

(define (pdt-bounded-cond uv v sg) (list 'bounded uv (list '= v (if (> sg 0) 'inf '-inf))))

; проверка ответа и выдача решения
(define (pdt-finish eq uv cls ans conds dom2 extra type phrase)
  (let* ((args (append conds extra (list :domain dom2)))
         (det (pde-quiet (lambda () (pde-check-parts eq ans uv args))))
         (v (car det)))
    (cond ((equal? v #f) (ch-fail "ответ построен, но самопроверка не прошла: ответ не выдаётся"))
          ((not (member? v '(#t numeric partial))) (ch-fail "ответ построен, но проверить его подстановкой не удалось: ответ не выдаётся"))
          (else
           (begin
             (if (step-log-enabled?) (pdt-record phrase eq ans))
             (pde-solution type (list ans) '() '() '() '() '() 'ok 'transform v :class cls :conditions (vref ch-notes 0)))))))

; литеральные record-step (сканер StepDict видит только их)
(define (pdt-record phrase eq ans)
  (cond ((equal? phrase 'heat-half)
         (record-step 'pde-transform "Интегральное преобразование"
                      "Лаплас по t: k·U″ − sU = −u₀; ограниченное при x → ∞ решение U = u₀/s + C(s)·e^{−x√(s/k)}, C — из краевого условия; обратное преобразование — по таблице (e^{−a√s}/s ↔ erfc(a/(2√t)))"
                      eq ans 'main))
        ((equal? phrase 'heat-line)
         (record-step 'pde-transform "Интегральное преобразование"
                      "Фурье по x: Û_t = −k w² Û, Û = F(w)·e^{−k w² t}; обратное преобразование — свёртка с ядром теплопроводности G = e^{−(x−s)²/(4kt)}/√(4πkt)"
                      eq ans 'main))
        ((equal? phrase 'wave-half)
         (record-step 'pde-transform "Интегральное преобразование"
                      "Лаплас по t: U″ = (s²/c²)U, U = G(s)·e^{−xs/c}; запаздывание: u = g(t − x/c)·θ(t − x/c) (волна бежит от границы x = 0)"
                      eq ans 'main))
        (else
         (record-step 'pde-transform "Интегральное преобразование"
                      "Фурье по x: Û_yy = w² Û, ограниченное решение Û = F(w)·e^{−|w|y}; обратное преобразование — свёртка с ядром Пуассона P = y/(π((x−s)²+y²))"
                      eq ans 'main))))

; ---------- разбор слагаемых начальных данных ----------

; слагаемое → (вид …) или #f
(define (pdt-classify term x)
  (let* ((fs (pdt-factors term))
         (cs (filter (lambda (z) (pdt-free? z x)) fs))
         (ds (filter (lambda (z) (not (pdt-free? z x))) fs))
         (c (pdt-prod cs)))
    (cond ((null? ds) (list 'const c))
          ((null? (cdr ds)) (pdt-classify1 c (car ds) x))
          (else #f))))

(define (pdt-classify1 c d x)
  (cond
    ((and (pair? d) (equal? (car d) 'dirac))
     (let ((p (pdt-poly (cadr d) x)))
       (and p (= (length p) 2) (number? (cadr p)) (not (= (cadr p) 0))
            (list 'delta (simplify (/ (- (car p)) (cadr p))) (simplify (/ c (abs (cadr p))))))))
    ((and (pair? d) (equal? (car d) 'heaviside))
     (let ((p (pdt-poly (cadr d) x)))
       (and p (= (length p) 2) (number? (cadr p)) (not (= (cadr p) 0))
            (list (if (> (cadr p) 0) 'step-r 'step-l) (simplify (/ (- (car p)) (cadr p))) c))))
    ((and (pair? d) (equal? (car d) 'exp))
     (let ((p (pdt-poly (cadr d) x)))
       (and p (= (length p) 3)
            (let ((p0 (car p)) (p1 (cadr p)) (p2 (caddr p)))
              (cond ((and (number? p2) (< p2 0))
                     (list 'gauss (simplify (list '* c (list 'exp (list '- p0 (list '/ (list '* p1 p1) (list '* 4 p2))))))
                           (- p2) (simplify (/ (- p1) (* 2 p2)))))
                    (else #f))))))
    ((and (pair? d) (member? (car d) '(cos sin)))
     (let ((p (pdt-poly (cadr d) x)))
       (and p (= (length p) 2) (not (pde-zero? (cadr p))) (list 'trig c d (cadr p)))))
    ((and (pair? d) (equal? (car d) '^) (equal? (caddr d) -1))
     (let ((p (pdt-poly (cadr d) x)))
       (and p (= (length p) 3) (number? (caddr p)) (> (caddr p) 0)
            (let* ((pp (caddr p)) (x0 (simplify (/ (- (cadr p)) (* 2 pp))))
                   (m (simplify (- (car p) (/ (* (cadr p) (cadr p)) (* 4 pp))))))
              (and (equal? (pde-sign m) 'positive)
                   (list 'lorentz c pp x0 (simplify (^ (/ m pp) 1/2))))))))
    (else #f)))

; ---------- замкнутые ядра ----------

(define (pdt-heat-term cl x tv k)
  (let ((kind (car cl)) (sq (list 'sqrt (list '* k tv))))
    (cond ((equal? kind 'const) (cadr cl))
          ((equal? kind 'delta)
           (list '* (caddr cl) (list '/ 1 (list '* 2 (list 'sqrt (list '* 'pi k tv))))
                 (list 'exp (list '* -1 (list '^ (list '- x (cadr cl)) 2) (list '/ 1 (list '* 4 k tv))))))
          ((equal? kind 'step-r)
           (list '* (list '/ (caddr cl) 2) (list '+ 1 (list 'erf (list '/ (list '- x (cadr cl)) (list '* 2 sq))))))
          ((equal? kind 'step-l)
           (list '* (list '/ (caddr cl) 2) (list '- 1 (list 'erf (list '/ (list '- x (cadr cl)) (list '* 2 sq))))))
          ((equal? kind 'gauss)
           (let ((den (list '+ 1 (list '* 4 k (caddr cl) tv))))
             (list '* (cadr cl) (list '^ den -1/2)
                   (list 'exp (list '* -1 (caddr cl) (list '^ (list '- x (nth cl 3)) 2) (list '/ 1 den))))))
          ((equal? kind 'trig)
           (list '* (cadr cl) (caddr cl) (list 'exp (list '* -1 k (list '^ (nth cl 3) 2) tv))))
          (else #f))))

(define (pdt-poisson-term cl x y)
  (let ((kind (car cl)))
    (cond ((equal? kind 'const) (cadr cl))
          ((equal? kind 'delta)
           (list '* (caddr cl) y (list '/ 1 (list '* 'pi (list '+ (list '^ (list '- x (cadr cl)) 2) (list '^ y 2))))))
          ((equal? kind 'step-r)
           (list '* (caddr cl) (list '+ 1/2 (list '/ (list 'atan (list '/ (list '- x (cadr cl)) y)) 'pi))))
          ((equal? kind 'step-l)
           (list '* (caddr cl) (list '- 1/2 (list '/ (list 'atan (list '/ (list '- x (cadr cl)) y)) 'pi))))
          ((equal? kind 'lorentz)
           ; c/(p((x−x₀)²+a²)) → c (y+a)/(p a ((x−x₀)²+(y+a)²))
           (let ((c (cadr cl)) (p (caddr cl)) (x0 (nth cl 3)) (a (nth cl 4)))
             (list '* c (list '+ y a) (list '/ 1 (list '* p a (list '+ (list '^ (list '- x x0) 2) (list '^ (list '+ y a) 2)))))))
          ((equal? kind 'trig)
           (let ((w (nth cl 3)))
             (if (number? w)
                 (list '* (cadr cl) (caddr cl) (list 'exp (list '* -1 (abs w) y)))
                 (begin (ch-note! (list '> w 0) "pde: частота w > 0 (затухание e^{−|w|y})")
                        (list '* (cadr cl) (caddr cl) (list 'exp (list '* -1 w y)))))))
          (else #f))))

; f → список замкнутых слагаемых или #f
(define (pdt-closed f x make)
  (let ((cls (map (lambda (t) (pdt-classify t x)) (pdt-terms f))))
    (if (any? (lambda (c) (not c)) cls)
        #f
        (let ((rs (map make cls)))
          (if (any? (lambda (r) (not r)) rs) #f rs)))))

; ответ-интеграл ∫ f(s)·K ds; данные со ступеньками и δ в интеграл не берутся
(define (pdt-integral-answer f x kernel)
  (if (or (pde-has? f 'heaviside) (pde-has? f 'dirac))
      #f
      (list 'integrate (list '* (pde-replace f x (pdt-step-sym)) kernel) (pdt-step-sym) '-inf 'inf)))

(define (pdt-heat-kernel x tv k)
  (list '* (list '/ 1 (list '* 2 (list 'sqrt (list '* 'pi k tv))))
        (list 'exp (list '* -1 (list '^ (list '- x (pdt-step-sym)) 2) (list '/ 1 (list '* 4 k tv))))))

(define (pdt-poisson-kernel x y)
  (list '/ y (list '* 'pi (list '+ (list '^ (list '- x (pdt-step-sym)) 2) (list '^ y 2)))))

; ---------- тепло ----------

(define (pdt-cond-ok? pc allowed)
  (every? (lambda (c) (or (and c (equal? (car c) 'bounded)) (member? c allowed))) pc))

(define (pdt-heat eq uv cls pc dom opts conds)
  (let* ((info (pde-field cls :pattern-info)) (tv (nth info (+ 1 (pde-pos :time info))))
         (xv (if (equal? tv (cadr uv)) (caddr uv) (cadr uv)))
         (k (pde-field (cons 'info info) :coef))
         (ent (pdt-dom-entry dom xv))
         (ic (pdt-pick pc (lambda (c) (pdt-cond-at? c uv (list (list tv 0))))))
         (dir (pdt-pick pc (lambda (c) (pdt-cond-at? c uv (list (list xv 0))))))
         (neu (pdt-pick pc (lambda (c) (pdt-cond-at? c (list 'diff uv xv) (list (list xv 0))))))
         (bc (or dir neu))
         (user-bounded (any? (lambda (c) (and c (equal? (car c) 'bounded))) pc)))
    (cond
      ((not (pde-field (cons 'info info) :homogeneous)) (ch-fail "преобразования: тепло с источником не поддержано"))
      ((not ic) (ch-fail "нужно начальное условие u(x, 0) = f(x)"))
      ((and ent (not (pdt-half? ent)) (not (pdt-line? ent))) (ch-fail "область: полупрямая x ≥ 0 или вся прямая (отрезок — разделение переменных)"))
      ((and (pdt-line? ent) bc) (ch-fail "условие на x = 0 внутри прямой: область — полупрямая x ≥ 0"))
      ((or bc (pdt-half? ent))
       ; ---- полупрямая: Лаплас по t ----
       (let ((u0 (cadddr ic)))
         (cond
           ((not bc) (ch-fail "полупрямая: нужно краевое условие на x = 0 (u = g или u_x = h)"))
           ((not (pdt-cond-ok? pc (list ic bc))) (ch-fail "условия: данные при t = 0 и одно краевое условие на x = 0 (плюс ограниченность)"))
           ((or (not (pdt-free? u0 xv)) (not (pdt-free? u0 tv))) (ch-fail "полупрямая: начальные данные — постоянная (общие — свёртка с ядром, PDE.5)"))
           ((or (not (pdt-free? (cadddr bc) xv)) (not (pdt-free? (cadddr bc) tv)))
            (ch-fail "краевое данное — постоянная (зависимость от t — интеграл Дюамеля, PDE.5)"))
           (else
            (begin
              (pdt-pos! k "тепло")
              (let* ((s (pdt-step-sym)) (a (simplify (/ xv (list 'sqrt k))))
                     (C (if dir
                            (simplify (* (- (cadddr bc) u0) (^ s -1)))
                            (simplify (* -1 (cadddr bc) (list 'sqrt k) (^ s -3/2)))))
                     (r (if (pde-zero? C) 0 (inverse-laplace (* C (exp (* -1 a (list 'sqrt s)))) s tv))))
                (if (and (pair? r) (equal? (car r) 'inverse-laplace))
                    (ch-fail "обратное преобразование Лапласа не взялось (нет в таблице)")
                    (let* ((raw (pdt-tidy (simplify (+ u0 r)) xv tv k))
                           (ans (list '= uv raw))
                           (dom2 (if (null? dom) (list (list xv 0 'inf) (list tv 0 'inf)) dom))
                           (extra (if user-bounded '() (list (pdt-bounded-cond uv xv 1)))))
                      (if user-bounded #f (ch-note! (list 'pde-bounded uv) "pde: решение ищется ограниченным при x → ∞"))
                      (pdt-finish eq uv cls ans conds dom2 extra 'closed 'heat-half)))))))))
      (else
       ; ---- прямая: Фурье по x, ядро теплопроводности ----
       (cond
         ((not (pdt-cond-ok? pc (list ic))) (ch-fail "условия: только начальное u(x, 0) = f(x) (плюс ограниченность)"))
         (else
          (begin
            (pdt-pos! k "тепло")
            (let* ((f (cadddr ic))
                   (rs (pdt-closed f xv (lambda (cl) (pdt-heat-term cl xv tv k))))
                   (ans-e (if rs
                              (pdt-tidy (simplify (cons '+ rs)) xv tv k)
                              (pdt-integral-answer f xv (pdt-heat-kernel xv tv k))))
                   (dom2 (if (null? dom) (list (list xv '-inf 'inf) (list tv 0 'inf)) dom)))
              (cond
                ((not ans-e) (ch-fail "начальные данные не разобраны: ни замкнутого ядра, ни интеграла (ступеньки и δ — только отдельными слагаемыми)"))
                (else
                 (let ((extra (if (or rs user-bounded) (if user-bounded '() (list (pdt-bounded-cond uv xv 1) (pdt-bounded-cond uv xv -1))) '())))
                   (if user-bounded #f (ch-note! (list 'pde-bounded uv) "pde: решение ищется ограниченным при x → ±∞"))
                   (pdt-finish eq uv cls (list '= uv ans-e) (if rs conds (filter (lambda (c) (not (and (pair? c) (equal? (car c) 'bounded)))) conds))
                              dom2 extra (if rs 'closed 'integral) 'heat-line))))))))))))

; ---------- волна ----------

(define (pdt-wave eq uv cls pc dom opts conds)
  (let* ((info (pde-field cls :pattern-info)) (tv (nth info (+ 1 (pde-pos :time info))))
         (xv (if (equal? tv (cadr uv)) (caddr uv) (cadr uv)))
         (ent (pdt-dom-entry dom xv))
         (ph (pdt-pick pc (lambda (c) (pdt-cond-at? c uv (list (list tv 0))))))
         (ps (pdt-pick pc (lambda (c) (pdt-cond-at? c (list 'diff uv tv) (list (list tv 0))))))
         (dir (pdt-pick pc (lambda (c) (pdt-cond-at? c uv (list (list xv 0)))))))
    (cond
      ((not (pde-field (cons 'info info) :homogeneous)) (ch-fail "преобразования: волна с источником не поддержана"))
      ((and ent (not (pdt-half? ent))) (ch-fail "область: полупрямая x ≥ 0"))
      ((not dir) (ch-fail "нужно краевое условие u(0, t) = g(t) (на прямой — Даламбер)"))
      ((not (and ph ps (pde-zero? (cadddr ph)) (pde-zero? (cadddr ps))))
       (ch-fail "поддержаны нулевые начальные данные u(x, 0) = 0, u_t(x, 0) = 0 (ненулевые — Даламбер, отражение)"))
      ((not (pdt-cond-ok? pc (list ph ps dir))) (ch-fail "условия: u(x,0), u_t(x,0) и u(0,t)"))
      ((not (pdt-free? (cadddr dir) xv)) (ch-fail "краевое данное g зависит от x"))
      (else
       (let* ((c (ch-sqrt (pde-field (cons 'info info) :speed2)))
              (g (cadddr dir))
              (ct (simplify (* c tv)))
              (shifted (simplify (pde-replace g tv (simplify (- tv (/ xv c))))))
              (ans (list '= uv (list 'piecewise (list (list (list '>= xv ct) 0) (list (list '< xv ct) shifted)))))
              (dom2 (if (null? dom) (list (list xv 0 'inf) (list tv 0 'inf)) dom)))
         (ch-compat! (simplify (pde-replace g tv 0)) "g(0) = 0 (согласование: u(0,0) = 0)")
         (pdt-finish eq uv cls ans conds dom2 '() 'piecewise 'wave-half))))))

; ---------- Пуассон в полуплоскости ----------

(define (pdt-poisson eq uv cls pc dom opts conds)
  (let* ((yv (let ((e (filter (lambda (d) (pdt-half? d)) dom)))
               (if (null? e) (caddr uv) (car (car e)))))
         (xv (if (equal? yv (cadr uv)) (caddr uv) (cadr uv)))
         (ent-y (pdt-dom-entry dom yv)) (ent-x (pdt-dom-entry dom xv))
         (ic (pdt-pick pc (lambda (c) (pdt-cond-at? c uv (list (list yv 0))))))
         (user-bounded (any? (lambda (c) (and c (equal? (car c) 'bounded))) pc)))
    (cond
      ((not ic) (ch-fail "нужно условие на границе u(x, 0) = f(x)"))
      ((and ent-y (not (pdt-half? ent-y))) (ch-fail "область: полуплоскость y > 0"))
      ((and ent-x (not (pdt-line? ent-x))) (ch-fail "область: x — вся прямая"))
      ((not (pdt-cond-ok? pc (list ic))) (ch-fail "условия: только u(x, 0) = f(x) (плюс ограниченность)"))
      (else
       (let* ((f (cadddr ic))
              (rs (pdt-closed f xv (lambda (cl) (pdt-poisson-term cl xv yv))))
              (ans-e (if rs (simplify (cons '+ rs)) (pdt-integral-answer f xv (pdt-poisson-kernel xv yv))))
              (dom2 (if (null? dom) (list (list xv '-inf 'inf) (list yv 0 'inf)) dom)))
         (if (not ans-e)
             (ch-fail "граничные данные не разобраны: ни замкнутого ядра, ни интеграла")
             (let ((extra (if (or (not rs) user-bounded) '()
                              (list (pdt-bounded-cond uv xv 1) (pdt-bounded-cond uv xv -1) (pdt-bounded-cond uv yv 1)))))
               (if user-bounded #f (ch-note! (list 'pde-bounded uv) "pde: решение ищется ограниченным (y → ∞, x → ±∞)"))
               (pdt-finish eq uv cls (list '= uv ans-e) (if rs conds (filter (lambda (c) (not (and (pair? c) (equal? (car c) 'bounded)))) conds))
                          dom2 extra (if rs 'closed 'integral) 'poisson))))))))

; ---------- вход ----------

(define (pdt-run eq uv cls pc dom opts conds)
  (vset! ch-notes 0 '())
  (let ((pat (pde-field cls :pattern)))
    (cond ((not (= (length (cdr uv)) 2)) (ch-fail "преобразования: две независимые переменные"))
          ((equal? pat 'heat) (pdt-heat eq uv cls pc dom opts conds))
          ((equal? pat 'wave) (pdt-wave eq uv cls pc dom opts conds))
          ((and (equal? pat 'laplace) (pde-field cls :homogeneous)) (pdt-poisson eq uv cls pc dom opts conds))
          (else (ch-fail "преобразования Лапласа/Фурье: поддержаны тепло, волна (полупрямая) и Лаплас (полуплоскость)")))))

; (pde-transform eq (u x t) [условия] [:domain …]) — преобразования без диспетчера
(define (pde-transform eq uv &rest args)
  (let* ((p (ch-prepare eq uv args))
         (r (ch-guard (lambda () (pdt-run eq uv (car p) (cadr p) (caddr p) (nth p 3) (nth p 4))))))
    (if (ch-failure? r)
        (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'transform 'none :comment (cadr r))
        r)))

(pde-hooks 'put 'transform (lambda (eq uv cls pc dom opts conds) (ch-guard (lambda () (pdt-run eq uv cls pc dom opts conds)))))

; ---------- причёсывание ответа ----------

; √ в степенях и под erfc → степени переменных (t > 0, k > 0 принято условиями)
(define (pdt-unsqrt e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) '^) (pair? (cadr e)) (equal? (car (cadr e)) 'sqrt) (number? (caddr e)))
         (list '^ (pdt-unsqrt (cadr (cadr e))) (/ (caddr e) 2)))
        ; (4t)^{1/2} → 2·t^{1/2}
        ((and (equal? (car e) '^) (number? (caddr e)) (pair? (cadr e)) (equal? (car (cadr e)) '*)
              (number? (cadr (cadr e))) (> (cadr (cadr e)) 0))
         (list '* (list '^ (cadr (cadr e)) (caddr e)) (list '^ (pdt-unsqrt (simplify (cons '* (cddr (cadr e))))) (caddr e))))
        (else (map pdt-unsqrt e))))

(define (pdt-erfc->erf e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'erfc) (pair? (cdr e))) (list '- 1 (list 'erf (pdt-erfc->erf (cadr e)))))
        (else (map pdt-erfc->erf e))))

; кратчайшая из форм: разворот скобок, erfc → 1 − erf (u₀ − u₀·erfc z = u₀·erf z)
(define (pdt-tidy e xv tv k)
  (let* ((a0 (simplify (pdt-unsqrt e)))
         (a1 (simplify (expand a0)))
         (a (if (<= (pdt-size a1) (pdt-size a0)) a1 a0))
         (b (simplify (expand (pdt-erfc->erf a)))))
    (if (< (pdt-size b) (pdt-size a)) b a)))

(define (pdt-size e) (if (pair? e) (foldl (lambda (a z) (+ a (pdt-size z))) 0 e) 1))

; ---------- численная квадратура и сертификат ответа-интеграла ----------

(define pdt-gl-nodes '(-0.9061798459386640 -0.5384693101056831 0.0 0.5384693101056831 0.9061798459386640))
(define pdt-gl-weights '(0.2369268850561891 0.4786286704993665 0.5688888888888889 0.4786286704993665 0.2369268850561891))

(define (pdt-gl h a b)
  (let ((m (* 0.5 (+ a b))) (r (* 0.5 (- b a))))
    (* r (foldl (lambda (acc p) (+ acc (* (cdr p) (h (+ m (* r (car p)))))))
                0.0 (map2 cons pdt-gl-nodes pdt-gl-weights)))))

(define (pdt-adapt h a b whole tol depth)
  (let* ((m (* 0.5 (+ a b))) (l (pdt-gl h a m)) (r (pdt-gl h m b)))
    (if (or (= depth 0) (< (abs (- (+ l r) whole)) tol))
        (+ l r)
        (+ (pdt-adapt h a m l (* 0.5 tol) (- depth 1)) (pdt-adapt h m b r (* 0.5 tol) (- depth 1))))))

; ∫_{−∞}^{∞} H ds при значениях параметров rules (без s): s = xc + tan φ
(define (pdt-quad H sv rules xc)
  (let* ((H0 (subst rules H))
         (h (lambda (phi)
              (let* ((tn (tan phi))
                     (v (eval-num (subst (list (list sv (+ xc tn))) H0))))
                (if (number? v) (* v (+ 1.0 (* tn tn))) (error "quad: не число")))))
         (lo -1.5707963267948966) (n 16) (w (/ 3.141592653589793 n)))
    (let loop ((i 0) (acc 0.0))
      (if (= i n)
          acc
          (let* ((a (+ lo (* i w))) (b (+ a w)) (whole (pdt-gl h a b)))
            (loop (+ i 1) (+ acc (pdt-adapt h a b whole 1e-10 6))))))))

; условие u(…) = f на границе: |u(ε) − f| при ε = 0,05 → 0,005
(define (pdt-cond-integral c H sv uv heads dom)
  (cond
    ((not c) 'unknown)
    ((not (and (equal? (car c) 'eq) (equal? (cadr c) uv) (= (length (caddr c)) 1))) 'unknown)
    (else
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
                        (xc (cadr (assoc xvar base)))
                        (tg (pde-num fr (rules-at 0.0)))
                        (r-at (lambda (eps) (let ((u (try (pdt-quad Hr sv (rules-at eps) xc) (lambda (er) #f))))
                                              (and u tg (abs (- u tg))))))
                        (r1 (r-at 0.05)) (r2 (r-at 0.005)))
                   (cond ((not (and r1 r2)) (loop (+ k 1) zeros bad))
                         ((and (<= r2 (+ (* 0.3 r1) 1e-7)) (< r2 (* 0.05 (+ 1 (abs tg))))) (loop (+ k 1) (+ zeros 1) bad))
                         ((and (> r2 (* 0.02 (+ 1 (abs tg)))) (> r2 (* 0.5 r1))) (loop (+ k 1) zeros #t))
                         (else (loop (+ k 1) zeros bad)))))))))))

(define (pdt-integral-combine ev rs)
  (cond ((or (equal? ev #f) (member? #f rs)) #f)
        ((or (equal? ev 'unknown) (member? 'unknown rs)) 'unknown)
        (else 'partial)))

; → (вердикт остаток ((условие вердикт) …)) для ответа (integrate H s −∞ ∞)
(define (pdt-integral-parts eq rhs uv pc dom conds)
  (try
   (let* ((vars (cdr uv)) (H (nth rhs 1)) (sv (nth rhs 2))
          (neq (pde-normalize (pde-prep eq uv)))
          (heads (foldl (lambda (a z) (pde-heads z a uv)) '() (list neq H)))
          (pc1 (filter (lambda (c) (not (and c (equal? (car c) 'bounded)))) pc)))
     (pde-quiet
      (lambda ()
        (let* ((ev (pde-verdict (lambda (repl) (pde-subst (repl neq) uv (repl H))) heads vars dom))
               (rs (map (lambda (c) (pdt-cond-integral c H sv uv heads dom)) pc1)))
          (list (pdt-integral-combine ev rs) #f (map2 list (filter (lambda (c) (not (and (pair? c) (equal? (car c) 'bounded)))) conds) rs))))))
   (lambda (er) (list 'unknown #f '()))))

(pde-hooks 'put 'integral-check pdt-integral-parts)
