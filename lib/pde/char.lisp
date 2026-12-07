; char.lisp — характеристики и формула Даламбера (шаг PDE.3)
; 1) Квазилинейное 1-го порядка a(x,y,u) u_x + b(x,y,u) u_y = c(x,y,u): система dx/a = dy/b = du/c, два независимых первых
;    интеграла (ОДУ решает dsolve), общее решение L = F(O) с произвольной F, данные Коши u|(v = v0) = d(s) — исключение
;    параметра s и явное решение (линейное по u) или неявное (Бюргерс u = f(x − u t)) с условием t < t* (опрокидывание).
; 2) Канонический вид 2-го порядка с постоянными коэффициентами (pde-canonical): характеристические переменные ξ, η.
; 3) Даламбер: волна u_tt = c² u_xx (+ f) на прямой, на полупрямой x ≥ 0 (u = 0 нечётное, u_x = 0 чётное продолжение; ответ piecewise
;    по x − ct), неоднородная — Дюамель по треугольнику зависимости.
; Сертификат: явный ответ — штатный pdsolve-check; неявный — неявное дифференцирование (a F_x + b F_y − n0 F_u = 0 на F = 0);
; piecewise — проверка кусков, условий и стыковки на x = ct. Методы подключаются через таблицу pde-hooks
; (characteristics, dalembert, implicit-check, piecewise-check).
(module pde
  (export pde-characteristics pde-canonical pde-dalembert))

; ---------- служебное ----------

(define (ch-fail msg) (raise (list 'ch-fail msg)))
(define (ch-try thunk) (try (thunk) (lambda (e) #f)))
(define (ch-failure? r) (and (pair? r) (equal? (car r) 'ch-fail)))

; thunk → результат или (ch-fail сообщение)
(define (ch-guard thunk)
  (try (thunk)
       (lambda (e)
         (let ((d (error-data e)))
           (if (and (pair? d) (equal? (car d) 'ch-fail))
               (list 'ch-fail (cadr d))
               (list 'ch-fail (string-append "внутренняя ошибка: " (error-message e))))))))

(define (ch-size e) (if (pair? e) (foldl (lambda (a z) (+ a (ch-size z))) 0 e) 1))

(define (ch-rename e pairs)
  (foldl (lambda (acc p) (pde-replace acc (car p) (cdr p))) e pairs))

; единственное решение уравнения относительно var
(define (ch-solve-unique expr var)
  (let ((r (ch-try (lambda () (set->list (solve expr var))))))
    (if (and r (pair? r) (null? (cdr r)) (not (pde-has? (car r) 'root-of)) (not (pde-has? (car r) 'solve)))
        (car r)
        #f)))

(define (ch-clean e) (simplify (expand e)))

(define (ch-sym-list sym n) (map (lambda (i) (string->symbol (string-append (symbol->string sym) (to-string i)))) (range n)))

; ---------- коэффициенты 1-го порядка ----------

; (a b c) для a u_v1 + b u_v2 = c; неизвестная u внутри коэффициентов — символ pdU; #f — не квазилинейное 1-го порядка
(define (ch-parts eq uv)
  (pde-quiet (lambda () (ch-parts-1 eq uv))))

(define (ch-parts-1 eq uv)
  (let* ((u (car uv)) (vars (cdr uv))
         (N (pde-normalize (pde-prep eq uv)))
         (nodes (pde-nodes N u vars '()))
         (syms (pde-fresh-syms (length nodes)))
         (Ns (pde-sub-nodes N nodes syms))
         (idx (map (lambda (nd) (pde-node-index nd u vars)) nodes))
         (n (length vars)))
    (if (or (not (= n 2)) (any? (lambda (k) (> (apply + k) 1)) idx))
        #f
        (let* ((sym-of (lambda (k) (let ((p (pde-pos k idx))) (and p (nth syms p)))))
               (sU (sym-of '(0 0))) (sP (sym-of '(1 0))) (sQ (sym-of '(0 1)))
               (zeros (append (if sP (list (list sP 0)) '()) (if sQ (list (list sQ 0)) '())))
               (a (if sP (simplify (diff sP Ns)) 0))
               (b (if sQ (simplify (diff sQ Ns)) 0))
               (n0 (simplify (subst zeros Ns)))
               (ren (lambda (e) (if sU (pde-replace e sU 'pdU) e)))
               (hs (append (if sP (list sP) '()) (if sQ (list sQ) '()))))
          (if (or (and (pde-zero? a) (pde-zero? b))
                  (not (pde-free-of? a hs)) (not (pde-free-of? b hs)) (not (pde-free-of? n0 hs)))
              #f
              (list (ren a) (ren b) (ren (simplify (list '* -1 n0)))))))))

; ---------- первые интегралы ----------

; первый интеграл ОДУ dq/dp = rq/rp; r — третья переменная (параметр) или #f; результат I(p, q, r) или #f
(define (ch-first-integral p q rp rq r)
  (let* ((rhs (simplify (list '/ rq rp)))
         (rhs1 (ch-rename rhs (append (list (cons p 'pdp) (cons q 'pdq)) (if r (list (cons r 'pdrr)) '()))))
         (rhs2 (pde-replace (pde-replace rhs1 'pdp 'x) 'pdq '(y x)))
         (sol (ch-try (lambda () (dsolve (list '= (list 'diff '(y x) 'x) rhs2) '(y x))))))
    (if (not (and sol (equal? (ode-status sol) 'ok)))
        #f
        (let* ((ss (ode-solutions sol)) (cs (ode::ode-field sol :constants)))
          (if (not (and (pair? ss) (null? (cdr ss)) (pair? cs) (null? (cdr cs))
                        (pde-eqn? (car ss)) (equal? (cadr (car ss)) '(y x))))
              #f
              (let* ((g (pde-replace (caddr (car ss)) 'x 'pdp))
                     (i (ch-solve-unique (list '- 'pdq g) (car cs))))
                (and i
                     (let ((i2 (ch-rename i (list (cons 'pdp p) (cons 'pdq q) (cons 'pdrr (or r 'pdrr))))))
                       (and (pde-has? i2 q) i2)))))))))

; X = (v1 v2 pdU), R = (a b c) — скорости вдоль характеристики; → (L O): L = F(O), L содержит pdU
(define (ch-integrals X R)
  (let* ((pairs
          ; A: скорость переменной r равна 0 — r постоянна, интеграл I_r = r, остальное — ОДУ с параметром r
          (let loopa ((i 2) (found #f))
            (cond (found found)
                  ((< i 0) #f)
                  ((pde-zero? (nth R i))
                   (let* ((others (filter (lambda (k) (not (= k i))) (range 3)))
                          (p (nth X (car others))) (q (nth X (cadr others)))
                          (i1 (ch-first-integral p q (nth R (car others)) (nth R (cadr others)) (nth X i)))
                          (i2 (ch-first-integral q p (nth R (cadr others)) (nth R (car others)) (nth X i)))
                          (ii (cond ((not i1) i2) ((not i2) i1) ((<= (ch-size i1) (ch-size i2)) i1) (else i2))))
                     (loopa (- i 1) (and ii (list (nth X i) ii)))))
                  (else (loopa (- i 1) #f)))))
         (res
          (or pairs
              ; B: пара (p, q) с скоростями без r: I1(p, q), затем ОДУ для r вдоль I1 = const
              (let loopb ((perms '((0 1 2) (1 0 2) (0 2 1) (2 0 1) (1 2 0) (2 1 0))))
                (if (null? perms)
                    #f
                    (let* ((pm (car perms)) (ip (car pm)) (iq (cadr pm)) (ir (caddr pm))
                           (p (nth X ip)) (q (nth X iq)) (r (nth X ir))
                           (rp (nth R ip)) (rq (nth R iq)) (rr (nth R ir)))
                      (if (or (pde-zero? rp) (pde-has? rp r) (pde-has? rq r))
                          (loopb (cdr perms))
                          (let ((i1 (ch-first-integral p q rp rq #f)))
                            (if (not i1)
                                (loopb (cdr perms))
                                (let* ((qq (ch-solve-unique (list '- i1 'pdk) q)))
                                  (if (not qq)
                                      (loopb (cdr perms))
                                      (let* ((rp2 (simplify (subst (list (list q qq)) rp)))
                                             (rr2 (simplify (subst (list (list q qq)) rr)))
                                             (i2c (ch-first-integral p r rp2 rr2 #f)))
                                        (if (and i2c (not (pde-zero? rp2)))
                                            (list i1 (ch-clean (subst (list (list 'pdk i1)) i2c)))
                                            (loopb (cdr perms)))))))))))))))
    (and res
         (let* ((a (car res)) (b (cadr res)) (ha (pde-has? a 'pdU)) (hb (pde-has? b 'pdU)))
           (cond ((and ha (not hb)) (list a b))
                 ((and hb (not ha)) (list b a))
                 ((and ha hb) (if (<= (ch-size a) (ch-size b)) (list a b) (list b a)))
                 (else #f))))))

; ---------- общее решение и данные Коши ----------

(define ch-notes (vector '()))
(define (ch-note! c text)
  (begin (record-condition c text)
         (vset! ch-notes 0 (append (vref ch-notes 0) (list c)))))

; rel линейно по sym: sym = −rel(0)/rel′; иначе #f
(define (ch-solve-linear rel sym)
  (let ((a1 (simplify (diff sym rel))))
    (if (or (pde-has? a1 sym) (pde-zero? a1) (pde-has? a1 'root-of))
        #f
        (let ((a0 (simplify (subst (list (list sym 0)) rel))))
          (begin (if (and (pair? a1) (equal? (car a1) '+))
                     (ch-note! (list '/= a1 0) "pde: коэффициент при u в неявной записи ≠ 0")
                     #t)
                 (ch-clean (list '* -1 a0 (list '^ a1 -1))))))))

; условие Коши: #f | (v val d) | bad
(define (ch-cauchy-data pc uv)
  (cond ((null? pc) #f)
        ((and (null? (cdr pc)) (car pc) (equal? (car (car pc)) 'eq) (equal? (cadr (car pc)) uv)
              (= (length (caddr (car pc))) 1))
         (list (car (car (caddr (car pc)))) (cadr (car (caddr (car pc)))) (cadddr (car pc))))
        (else 'bad)))

; L = G(O) по данным u|(v = val) = d(w): выражение G(O)
(define (ch-apply-cauchy L O data w)
  (let* ((v (car data)) (val (cadr data)) (d (caddr data))
         (ds (pde-replace d w 'pds))
         (red (lambda (e) (ch-clean (ch-rename e (list (cons 'pdU ds) (cons v val) (cons w 'pds))))))
         (oc (red O)) (lc (red L))
         (s (ch-solve-unique (list '- oc 'pdal) 'pds)))
    (if (not s)
        (ch-fail "не удалось исключить параметр кривой данных из первого интеграла")
        (ch-clean (ch-rename (ch-clean (ch-rename lc (list (cons 'pds s)))) (list (cons 'pdal O)))))))

; наименьшее значение wp(s) по s ∈ ℝ: число | выражение | #f (не удалось) | minf
(define (ch-min-slope wp s)
  (cond ((number? wp) wp)
        ((not (pde-has? wp s)) wp)
        (else
         (let* ((crit (ch-try (lambda () (set->list (solve (list '= (simplify (diff s wp)) 0) s)))))
                (lo (ch-try (lambda () (limit wp s '-inf))))
                (hi (ch-try (lambda () (limit wp s 'inf))))
                (cands (and crit lo hi
                            (append (map (lambda (r) (simplify (subst (list (list s r)) wp))) crit) (list lo hi))))
                (vals (and cands (map (lambda (c) (pde-num c '())) cands))))
           (cond ((not cands) #f)
                 ((any? (lambda (c) (equal? c '-inf)) cands) 'minf)
                 ((any? (lambda (v) (not v)) vals) #f)
                 (else
                  (let loop ((cs cands) (vs vals) (best (car cands)) (bv (car vals)))
                    (cond ((null? cs) best)
                          ((< (car vs) bv) (loop (cdr cs) (cdr vs) (car cs) (car vs)))
                          (else (loop (cdr cs) (cdr vs) best bv))))))))))

; опрокидывание: скорость V = r_w/r_v зависит только от u, c = 0; данные u|(v = val) = d(w) → t* = −1/min d/ds V(d(s))
(define (ch-shock-condition R vars data rel)
  (let* ((v (car data)) (val (cadr data))
         (iv (pde-pos v vars)) (iw (- 1 iv)) (w (nth vars iw))
         (rv (nth R iv)) (rw (nth R iw)) (rc (nth R 2))
         (V (simplify (list '/ rw rv)))
         (T (if (pde-zero? val) v (list '- v val))))
    (cond ((not (or (pde-has? rv 'pdU) (pde-has? rw 'pdU))) #t)
          ((and (pde-zero? rc) (pde-has? V 'pdU) (not (pde-has? V v)) (not (pde-has? V w)))
           (let* ((d (pde-replace (caddr data) w 'pds))
                  (W (ch-clean (pde-replace V 'pdU d)))
                  (wp (ch-clean (diff 'pds W)))
                  (m (ch-min-slope wp 'pds)))
             (cond ((equal? m 'minf) (ch-fail "опрокидывание сразу при t > 0 (min f′ = −∞): гладкого решения при t > 0 нет"))
                   ((and m (number? m))
                    (if (< m 0)
                        (ch-note! (list '< T (simplify (list '/ -1 m)))
                                  "pde: опрокидывание, решение гладкое при t < t* = −1/min f′")
                        #t))
                   (m (ch-note! (list '< T (simplify (list '/ -1 m)))
                                "pde: опрокидывание: гладко при t < t* = −1/min f′ (если min f′ < 0; иначе при всех t ≥ 0)"))
                   (else (ch-note! (list '< T (list '/ -1 (list 'pde-minimum (pde-replace wp 'pds w) w)))
                                   "pde: опрокидывание: гладко при t < t* = −1/min f′ (если min f′ < 0; иначе при всех t ≥ 0)")))))
          (else
           (ch-note! (list '/= (simplify (diff 'pdU rel)) 0)
                     "pde: неявное решение однозначно, пока ∂F/∂u ≠ 0 (возможное опрокидывание)")))))

(define (ch-u-back e uv) (pde-replace e 'pdU uv))

(define (ch-check-args conds dom) (append conds (if (null? dom) '() (list :domain dom))))

; решение первого порядка
(define (ch-first-order eq uv cls pc dom opts conds)
  (let* ((vars (cdr uv)) (X (list (car vars) (cadr vars) 'pdU))
         (R (ch-parts eq uv)))
    (vset! ch-notes 0 '())
    (cond
      ((not R) (ch-fail "не квазилинейное уравнение 1-го порядка a·u_x + b·u_y = c: метод характеристик применим к квазилинейным"))
      (else
       (let ((LO (ch-integrals X R)) (data (ch-cauchy-data pc uv)))
         (cond
           ((not LO) (ch-fail "не удалось найти два независимых первых интеграла системы характеристик"))
           ((equal? data 'bad)
            (ch-fail "условия: метод характеристик принимает одно условие Коши u(x, y0) = d(x) на прямой v = const"))
           (else
            (let* ((L (car LO)) (O (cadr LO))
                   (arb (if data '() '(F)))
                   (w (and data (nth vars (- 1 (pde-pos (car data) vars)))))
                   (G (if data
                          (let ((rv (nth R (pde-pos (car data) vars))))
                            (if (pde-zero? (ch-clean (ch-rename rv (list (cons 'pdU (caddr data)) (cons (car data) (cadr data))))))
                                (ch-fail "прямая данных является характеристикой: решение не определено однозначно")
                                (ch-apply-cauchy L O data w)))
                          (list 'F O)))
                   (rel (ch-clean (list '- L G)))
                   (expl (ch-solve-linear (list '- L G) 'pdU))
                   (ans (cond (expl (list '= uv (ch-u-back expl uv)))
                              ((equal? L 'pdU) (list '= uv (ch-u-back G uv)))
                              (else (list '= (ch-u-back L uv) (ch-u-back G uv)))))
                   (kind (if data (if expl 'closed 'implicit) (if expl 'characteristic 'implicit))))
              (begin
                (if data (ch-shock-condition R vars data rel) #t)
                (let ((v (pde-quiet (lambda () (car (pde-check-parts eq ans uv (ch-check-args conds dom)))))))
                  (cond
                    ((equal? v #f) (ch-fail "ответ не прошёл собственную проверку подстановкой"))
                    (else
                     (begin
                       (if (step-log-enabled?)
                           (record-step 'pde-characteristics "Метод характеристик"
                                        (string-append "система характеристик dx/a = dy/b = du/c; первые интегралы "
                                                       (to-string (ch-u-back L uv)) ", " (to-string (ch-u-back O uv))
                                                       (if data "; данные Коши на кривой, параметр исключён" ""))
                                        eq ans 'main))
                       (pde-solution kind (list ans) arb '() '() '() '() 'ok 'characteristics v
                                     :class cls :integrals (list (ch-u-back L uv) (ch-u-back O uv))
                                     :conditions (vref ch-notes 0)))))))))))))))

; ---------- публичные обёртки ----------

(define (ch-prepare eq uv args)
  (let* ((vars (cdr uv)) (sp (pde-split-args args vars))
         (conds (car sp)) (dom (cadr sp)) (opts (nth sp 2))
         (pc (pde-parse-conds conds uv))
         (cls (apply pde-classify (append (list eq uv) conds (if (null? dom) '() (list :domain dom))))))
    (list cls pc dom opts conds)))

(define (ch-result r)
  (if (ch-failure? r)
      (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'characteristics 'none :comment (cadr r))
      r))

; (pde-characteristics eq (u x y) [условие Коши] …): метод характеристик для квазилинейного уравнения 1-го порядка
(define (pde-characteristics eq uv &rest args)
  (let ((p (ch-prepare eq uv args)))
    (ch-result (ch-guard (lambda () (ch-first-order eq uv (car p) (cadr p) (caddr p) (nth p 3) (nth p 4)))))))

; ---------- сертификат неявного ответа ----------

; значение выражения e в точке rules и pdU = uval: число или #f
(define (ch-eval-at e rules uval)
  (let ((v (try (eval-num (subst (cons (list 'pdU uval) rules) e)) (lambda (er) #f))))
    (if (number? v) v #f)))

; корень F(x0, t0, u) = 0 методом Ньютона от нескольких стартов; число или #f
(define (ch-newton-root F rules)
  (let loop-s ((starts '(0.5 -0.5 1.5 -1.5 0.0 2.5)))
    (if (null? starts)
        #f
        (let ((root
               (let iter ((u (car starts)) (k 0))
                 (let ((g (ch-eval-at F rules u)))
                   (cond ((not g) #f)
                         ((< (abs g) 1e-11) u)
                         ((> k 60) #f)
                         (else
                          (let* ((h 1e-6)
                                 (g1 (ch-eval-at F rules (+ u h))) (g0 (ch-eval-at F rules (- u h))))
                            (if (and g1 g0 (> (abs (- g1 g0)) 1e-12))
                                (iter (- u (/ (* g 2 h) (- g1 g0))) (+ k 1))
                                #f))))))))
          (if root root (loop-s (cdr starts)))))))

; точка выборки: параметры и переменные; переменная времени — малая (до опрокидывания)
(define (ch-implicit-rules F vars dom k)
  (let* ((syms (pde-union (const-free-syms F) (pde-dom-syms dom)))
         (all (pde-sample-rules syms vars dom k))
         (tv (if (member? 't vars) 't (cadr vars)))
         (small (nth '(0.1 0.2 0.15 0.25) (modulo k 4))))
    (map (lambda (r) (if (equal? (car r) tv) (list tv small) r)) all)))

; численно: nonzero | zero | unknown; F — соотношение с pdU, rates (a b c): a F_x + b F_y + c F_u = 0 на F = 0
(define (ch-implicit-numeric F R vars heads dom)
  (let loop ((k 0) (zeros 0))
    (if (= k 3)
        (if (> zeros 0) 'zero 'unknown)
        (let* ((Fk (pde-test-subst F heads k))
               (Z (try (list '+ (list '* (nth R 0) (diff (car vars) Fk)) (list '* (nth R 1) (diff (cadr vars) Fk))
                             (list '* (nth R 2) (diff 'pdU Fk)))
                       (lambda (er) #f)))
               (rules (ch-implicit-rules Fk vars dom k))
               (root (and Z (ch-newton-root Fk rules)))
               (zv (and root (ch-eval-at Z rules root))))
          (cond ((not zv) (loop (+ k 1) zeros))
                ((> (abs zv) (* 1e-6 (+ 1 (abs root)))) 'nonzero)
                (else (loop (+ k 1) (+ zeros 1))))))))

; (вердикт остаток ((условие вердикт) …)) для соотношения rel(x, y, (u x y)) = 0
(define (ch-implicit-parts eq rel uv pc dom conds)
  (let* ((vars (cdr uv)) (R (ch-parts eq uv)))
    (if (not R)
        (list 'unknown #f '())
        (pde-quiet
         (lambda ()
           (let* ((F (pde-replace rel uv 'pdU))
                  (heads (pde-heads F '() uv))
                  (Z (try (simplify (together (list '+ (list '* (nth R 0) (diff (car vars) F))
                                                    (list '* (nth R 1) (diff (cadr vars) F))
                                                    (list '* (nth R 2) (diff 'pdU F)))))
                          (lambda (er) #f)))
                  (ev (cond ((not Z) 'unknown)
                            ((pde-zero-exact? Z) #t)
                            (else (let ((nv (ch-implicit-numeric F R vars heads dom)))
                                    (cond ((equal? nv 'nonzero) #f)
                                          ((equal? nv 'zero) 'numeric)
                                          (else 'unknown))))))
                  (rs (map (lambda (c)
                             (if (and c (equal? (car c) 'eq) (equal? (cadr c) uv))
                                 (pde-verdict (lambda (repl)
                                                (pde-at (pde-replace (repl F) 'pdU (repl (cadddr c))) (caddr c)))
                                              heads vars dom)
                                 'unknown))
                           pc)))
             (list (pde-combine (cons ev rs)) Z (map2 list conds rs))))))))

(pde-hooks 'put 'implicit-check ch-implicit-parts)

; ---------- канонический вид 2-го порядка ----------

; таблица коэффициентов: (N узлы символы Ns таблица)
(define (ch-table eq uv)
  (pde-quiet (lambda () (ch-table-1 eq uv))))   ; PDE.8: коэффициенты — `diff` по служебным символам, шагов дифференцирования в журнале нет

(define (ch-table-1 eq uv)
  (let* ((u (car uv)) (vars (cdr uv))
         (N (pde-normalize (pde-prep eq uv)))
         (nodes (pde-nodes N u vars '()))
         (syms (pde-fresh-syms (length nodes)))
         (Ns (pde-sub-nodes N nodes syms))
         (table (map2 (lambda (nd s) (cons (pde-node-index nd u vars) (simplify (diff s Ns)))) nodes syms)))
    (list N nodes syms Ns table)))

; корень из положительного выражения (квадраты → модуль с условием «параметр > 0»)
(define (ch-sqrt k)
  (cond ((number? k) (simplify (list '^ k 1/2)))
        ((and (pair? k) (equal? (car k) '^) (integer? (caddr k)) (= (remainder (caddr k) 2) 0))
         (begin (ch-note! (list 'pde-positive (cadr k)) "pde: параметр считается положительным")
                (simplify (list '^ (cadr k) (/ (caddr k) 2)))))
        ((and (pair? k) (equal? (car k) '*)) (simplify (cons '* (map ch-sqrt (cdr k)))))
        (else (simplify (list '^ k 1/2)))))

; (A B2 C D E F0 G): A u_xx + B2 u_xy + C u_yy + D u_x + E u_y + F0 u = G; постоянные коэффициенты, иначе (variable A B2 C)
(define (ch-second-coeffs eq uv)
  (let* ((T (ch-table eq uv)) (table (nth T 4)) (syms (nth T 2)) (Ns (nth T 3)) (vars (cdr uv)))
    (cond ((not (= (length vars) 2)) #f)
          ((any? (lambda (p) (> (apply + (car p)) 2)) table) #f)
          ((not (every? (lambda (p) (pde-free-of? (cdr p) syms)) table)) #f)
          (else
           (let* ((g (lambda (idx) (pde-coef-at table idx)))
                  (A (g '(2 0))) (B2 (g '(1 1))) (C (g '(0 2))) (D (g '(1 0))) (E (g '(0 1))) (F0 (g '(0 0)))
                  (b0 (simplify (subst (map (lambda (s) (list s 0)) syms) Ns)))
                  (G (simplify (list '* -1 b0))))
             (cond ((and (pde-zero? A) (pde-zero? B2) (pde-zero? C)) #f)
                   ((every? (lambda (z) (pde-free-of? z vars)) (list A B2 C D E F0))
                    (list A B2 C D E F0 G))
                   (else (list 'variable A B2 C))))))))

; ξ = α x + β y, η = γ x + δ y → ((α β) (γ δ)) для типа type
(define (ch-char-vars A B2 C Δ type)
  (cond ((and (pde-zero? A) (pde-zero? C)) (list '(1 0) '(0 1)))
        ((pde-zero? C)
         (if (equal? type 'hyperbolic)
             (list '(0 1) (list B2 (simplify (list '* -1 A))))
             (list '(0 1) '(1 0))))
        ((equal? type 'hyperbolic)
         (let ((s (ch-sqrt Δ)))
           (list (list 1 (ch-clean (list '/ (list '+ (list '* -1 B2) (list '* -1 s)) (list '* 2 C))))
                 (list 1 (ch-clean (list '/ (list '+ (list '* -1 B2) s) (list '* 2 C)))))))
        ((equal? type 'parabolic)
         (list (list 1 (ch-clean (list '/ (list '* -1 B2) (list '* 2 C)))) '(0 1)))
        (else
         (let* ((s (ch-sqrt (simplify (list '* -1 Δ))))
                (br (ch-clean (list '/ (list '* -1 B2) (list '* 2 C))))
                (bi (ch-clean (list '/ s (list '* 2 (if (equal? (pde-sign C) 'negative) (list '* -1 C) C))))))
           (list (list 1 br) (list 0 bi))))))

(define (ch-lin-form c x y) (ch-clean (list '+ (list '* (car c) x) (list '* (cadr c) y))))

(define (ch-canonical-solution eq uv)
  (let ((co (ch-second-coeffs eq uv)) (vars (cdr uv)))
    (vset! ch-notes 0 '())
    (cond
      ((not co) (ch-fail "нужны две независимые переменные, уравнение 2-го порядка с линейной левой частью"))
      ((equal? (car co) 'variable)
       (let* ((A (cadr co)) (B2 (caddr co)) (C (cadddr co))
              (D (simplify (list '- (list '^ B2 2) (list '* 4 A C))))
              (s (pde-sign D)))
         (list 'pde-canonical :status 'unknown
               :type (cond ((equal? s 'positive) 'hyperbolic) ((equal? s 'negative) 'elliptic) ((equal? s 'zero) 'parabolic) (else 'unknown))
               :discriminant D :xi #f :eta #f :equation #f :check 'none
               :comment "коэффициенты зависят от переменных: тип по знаку дискриминанта, замена переменных не строится")))
      (else
       (let* ((A (nth co 0)) (B2 (nth co 1)) (C (nth co 2)) (D (nth co 3)) (E (nth co 4)) (F0 (nth co 5)) (G (nth co 6))
              (Δ (ch-clean (list '- (list '^ B2 2) (list '* 4 A C))))
              (sg (pde-sign Δ)))
         (if (not (member? sg '(positive negative zero)))
             (ch-fail "тип уравнения зависит от знака дискриминанта B² − 4AC: параметры не позволяют его определить")
             (let* ((type (cond ((equal? sg 'positive) 'hyperbolic) ((equal? sg 'negative) 'elliptic) (else 'parabolic)))
                    (cv (ch-char-vars A B2 C Δ type))
                    (xc (car cv)) (ec (cadr cv))
                    (al (car xc)) (be (cadr xc)) (ga (car ec)) (de (cadr ec))
                    (Ap (ch-clean (list '+ (list '* A al al) (list '* B2 al be) (list '* C be be))))
                    (Bp (ch-clean (list '+ (list '* 2 A al ga) (list '* B2 (list '+ (list '* al de) (list '* be ga))) (list '* 2 C be de))))
                    (Cp (ch-clean (list '+ (list '* A ga ga) (list '* B2 ga de) (list '* C de de))))
                    (Dp (ch-clean (list '+ (list '* D al) (list '* E be))))
                    (Ep (ch-clean (list '+ (list '* D ga) (list '* E de))))
                    (det (ch-clean (list '- (list '* al de) (list '* be ga))))
                    (K (cond ((equal? type 'hyperbolic) Bp) ((equal? type 'parabolic) Cp) (else Ap)))
                    (xi-e (ch-lin-form xc (car vars) (cadr vars)))
                    (eta-e (ch-lin-form ec (car vars) (cadr vars)))
                    (W '(w xi eta))
                    (inv (list (list (car vars) (ch-clean (list '/ (list '+ (list '* de 'xi) (list '* -1 be 'eta)) det)))
                               (list (cadr vars) (ch-clean (list '/ (list '+ (list '* al 'eta) (list '* -1 ga 'xi)) det)))))
                    (G2 (ch-clean (list '/ (ch-rename G (map (lambda (p) (cons (car p) (cadr p))) inv)) K)))
                    (nxx (list 'diff (list 'diff W 'xi) 'xi)) (nxe (list 'diff (list 'diff W 'xi) 'eta))
                    (nee (list 'diff (list 'diff W 'eta) 'eta))
                    (main (cond ((equal? type 'hyperbolic) nxe) ((equal? type 'parabolic) nee) (else (list '+ nxx nee))))
                    (lhs (simplify (list '+ main
                                         (list '* (ch-clean (list '/ Dp K)) (list 'diff W 'xi))
                                         (list '* (ch-clean (list '/ Ep K)) (list 'diff W 'eta))
                                         (list '* (ch-clean (list '/ F0 K)) W))))
                    (ceq (list '= lhs G2)))
               (cond
                 ((or (pde-zero? K)
                      (and (equal? type 'hyperbolic) (not (and (pde-zero? Ap) (pde-zero? Cp))))
                      (and (equal? type 'parabolic) (not (and (pde-zero? Ap) (pde-zero? Bp))))
                      (and (equal? type 'elliptic) (not (and (pde-zero? Bp) (pde-zero? (ch-clean (list '- Ap Cp)))))))
                  (ch-fail "внутренняя ошибка: характеристические переменные не обнулили старшие члены"))
                 (else
                  (let* ((Wt '(+ (* (^ xi 2) (^ eta 3)) (exp (+ (* 2 xi) (* -1 eta))) (sin (+ xi (* 2 eta)))))
                         (back (lambda (e) (ch-rename e (list (cons 'xi xi-e) (cons 'eta eta-e)))))
                         (orig (pde-normalize (pde-prep eq uv)))
                         (canon (pde-normalize ceq))
                         (v (pde-quiet (lambda ()
                                         (pde-verdict (lambda (repl)
                                                        (list '- (pde-subst orig uv (back Wt))
                                                              (list '* K (back (pde-subst canon W Wt)))))
                                                      '() vars '())))))
                    (if (equal? v #f)
                        (ch-fail "преобразованное уравнение не совпало с исходным при подстановке пробной функции")
                        (list 'pde-canonical :status 'ok :type type :xi xi-e :eta eta-e :equation ceq
                              :factor K :discriminant Δ :check v :conditions (vref ch-notes 0)
                              :coefficients (list Ap Bp Cp Dp Ep)))))))))))))

; (pde-canonical eq (u x y)): замена ξ(x, y), η(x, y) и уравнение для w(ξ, η)
(define (pde-canonical eq uv)
  (let ((r (ch-guard (lambda () (ch-canonical-solution eq uv)))))
    (if (ch-failure? r)
        (list 'pde-canonical :status 'unknown :type 'unknown :xi #f :eta #f :equation #f :check 'none :comment (cadr r))
        (begin
          (if (and (step-log-enabled?) (equal? (pde-status r) 'ok))
              (record-step 'pde-canonical "Канонический вид"
                           (string-append "характеристическое уравнение A(dy)² − B(dx)(dy) + C(dx)² = 0; замена ξ = "
                                          (to-string (pde-field r :xi)) ", η = " (to-string (pde-field r :eta)))
                           eq (pde-field r :equation) 'main)
              #t)
          r))))

; ---------- Даламбер ----------

; значение φ в точке arg (φ — выражение от xv)
(define (ch-at e xv arg) (simplify (pde-replace e xv arg)))

; ∫_lo^hi ψ(ξ) dξ, ψ — выражение от xv
(define (ch-int psi xv lo hi)
  (if (pde-zero? psi)
      0
      (simplify (integrate (pde-replace psi xv 's) 's lo hi))))

(define (ch-half a b) (simplify (list '* 1/2 a)))

; режим по области и условиям: line | half | #f; bc — условие на x = 0: dirichlet | neumann | #f
(define (ch-wave-mode pc dom xv)
  (let* ((ent (let ((f (filter (lambda (d) (equal? (car d) xv)) dom))) (if (null? f) #f (car f))))
         (lo (and ent (pde-inf-sign (cadr ent)))) (hi (and ent (pde-inf-sign (caddr ent))))
         (half-dom (and ent (number? (cadr ent)) (pde-zero? (cadr ent)) (equal? hi 1)))
         (bcs (filter (lambda (c) (and c (member? (list xv 0) (caddr c)))) pc))
         (line-dom (or (not ent) (and (equal? lo -1) (equal? hi 1)))))
    (cond ((and ent (not half-dom) (not line-dom)) #f)
          ((and (null? bcs) line-dom) 'line)
          ((and (pair? bcs) (or half-dom (not ent))) 'half)
          (else #f))))

(define (ch-wave-run eq uv cls pc dom opts conds)
  (let* ((info (pde-field cls :pattern-info)) (tv (nth info (+ 1 (pde-pos :time info))))
         (xv (if (equal? tv (cadr uv)) (caddr uv) (cadr uv)))
         (vars (cdr uv)))
    (vset! ch-notes 0 '())
    (cond
      ((not (and (equal? (pde-field cls :pattern) 'wave) (= (length vars) 2)))
       (ch-fail "формула Даламбера применима к волновому уравнению u_tt = c² u_xx (+ f) с двумя переменными"))
      (else
       (let* ((mode (ch-wave-mode pc dom xv))
              (c2 (pde-field (cons 'info info) :speed2))
              (c (ch-sqrt c2))
              (T (ch-table eq uv))
              (table (nth T 4))
              (ti (pde-pos tv vars))
              (dt (pde-c2 table 2 ti ti))
              (b0 (simplify (subst (map (lambda (s) (list s 0)) (nth T 2)) (nth T 3))))
              (f (simplify (list '/ (list '* -1 b0) dt)))
              (pick1 (lambda (pred) (let ((l (filter pred pc))) (if (null? l) #f (car l)))))
              (ph (pick1 (lambda (k) (and k (equal? (car k) 'eq) (equal? (cadr k) uv) (equal? (caddr k) (list (list tv 0)))))))
              (ps (pick1 (lambda (k) (and k (equal? (car k) 'eq) (equal? (cadr k) (list 'diff uv tv)) (equal? (caddr k) (list (list tv 0)))))))
              (dir (pick1 (lambda (k) (and k (equal? (car k) 'eq) (equal? (cadr k) uv) (equal? (caddr k) (list (list xv 0))) (pde-zero? (cadddr k))))))
              (neu (pick1 (lambda (k) (and k (equal? (car k) 'eq) (equal? (cadr k) (list 'diff uv xv)) (equal? (caddr k) (list (list xv 0))) (pde-zero? (cadddr k))))))
              (nbc (length (filter (lambda (k) (and k (member? (list xv 0) (caddr k)))) pc))))
         (cond
           ((not mode) (ch-fail "область: Даламбер — вся прямая или полупрямая x ≥ 0 (отрезок — разделение переменных)"))
           ((not (and ph ps)) (ch-fail "нужны оба начальных условия u(x, 0) = φ(x) и u_t(x, 0) = ψ(x)"))
           ((not (= (length pc) (+ 2 nbc))) (ch-fail "условия: только данные Коши при t = 0 и однородное условие Дирихле/Неймана на x = 0"))
           ((and (equal? mode 'half) (not (or dir neu))) (ch-fail "на границе x = 0 поддержаны однородные условия u = 0 и u_x = 0 (неоднородные — преобразования, PDE.4)"))
           ((and (equal? mode 'half) (not (pde-zero? f))) (ch-fail "неоднородное уравнение на полупрямой не поддержано (Дюамель — только на всей прямой)"))
           (else
            (let* ((phi (cadddr ph)) (psi (cadddr ps))
                   (xm (simplify (list '- xv (list '* c tv)))) (xp (simplify (list '+ xv (list '* c tv))))
                   (phi-line (simplify (list '+ (list '* 1/2 (ch-at phi xv xm)) (list '* 1/2 (ch-at phi xv xp))
                                             (list '* (list '/ 1 (list '* 2 c)) (ch-int psi xv xm xp)))))
                   (duh (if (pde-zero? f)
                            0
                            (let* ((tau 'pdtau) (r (list '* c (list '+ tv (list '* -1 tau))))
                                   (inner (integrate (ch-rename f (list (cons xv 's) (cons tv tau))) 's
                                                     (list '+ xv (list '* -1 r)) (list '+ xv r))))
                              (simplify (list '* (list '/ 1 (list '* 2 c)) (integrate inner tau 0 tv))))))
                   (line-ans (simplify (list '+ phi-line duh)))
                   (ct (simplify (list '* c tv)))
                   (ans
                    (cond
                      ((equal? mode 'line) (list '= uv line-ans))
                      (else
                       (let* ((rf (simplify (list '- ct xv)))
                              (refl (if dir
                                        (simplify (list '+ (list '* 1/2 (ch-at phi xv xp)) (list '* -1/2 (ch-at phi xv rf))
                                                        (list '* (list '/ 1 (list '* 2 c)) (ch-int psi xv rf xp))))
                                        (simplify (list '+ (list '* 1/2 (ch-at phi xv xp)) (list '* 1/2 (ch-at phi xv rf))
                                                        (list '* (list '/ 1 (list '* 2 c))
                                                              (list '+ (ch-int psi xv 0 xp) (ch-int psi xv 0 rf))))))))
                         (begin
                           (if dir
                               (begin (ch-compat! (ch-at phi xv 0) "φ(0) = 0 (условие Дирихле: φ нечётно продолжается)")
                                      (ch-compat! (ch-at psi xv 0) "ψ(0) = 0 (условие Дирихле: ψ нечётно продолжается)"))
                               (let ((d1 (simplify (diff xv phi))))
                                 (if (pde-has? d1 'diff)
                                     (ch-note! (list '= (list 'at d1 (list '= xv 0)) 0) "pde: φ′(0) = 0 (условие Неймана: φ чётно продолжается)")
                                     (ch-compat! (ch-at d1 xv 0) "φ′(0) = 0 (условие Неймана: φ чётно продолжается)"))))
                           (list '= uv (list 'piecewise (list (list (list '>= xv ct) line-ans) (list (list '< xv ct) refl))))))))))
              (let ((v (pde-quiet (lambda () (car (pde-check-parts eq ans uv (ch-check-args conds dom)))))))
                (cond
                  ((equal? v #f) (ch-fail "ответ не прошёл собственную проверку подстановкой"))
                  (else
                   (begin
                     (if (step-log-enabled?)
                         (record-step 'pde-dalembert "Формула Даламбера"
                                      (string-append "формула Даламбера u = (φ(x − ct) + φ(x + ct))/2 + (1/2c)∫ψ"
                                                     (cond ((equal? mode 'line) "")
                                                           (dir "; отражение от границы x = 0: нечётное продолжение")
                                                           (else "; отражение от границы x = 0: чётное продолжение"))
                                                     (if (pde-zero? f) "" "; неоднородность: интеграл Дюамеля по треугольнику зависимости"))
                                      eq ans 'main))
                     (pde-solution (if (equal? mode 'line) 'closed 'piecewise) (list ans) '() '() '() '() '() 'ok 'dalembert v
                                   :class cls :conditions (vref ch-notes 0))))))))))))))

; условие согласования: ноль — ничего, ненулевое число — данные противоречат, иначе — запись условия
(define (ch-compat! e text)
  (cond ((pde-zero? e) #t)
        ((number? e) (ch-fail "данные не согласованы с условием на границе x = 0"))
        (else (ch-note! (list '= e 0) (string-append "pde: " text)))))

(define (pde-dalembert eq uv &rest args)
  (let ((p (ch-prepare eq uv args)))
    (ch-result (ch-guard (lambda () (ch-wave-run eq uv (car p) (cadr p) (caddr p) (nth p 3) (nth p 4)))))))

; ---------- сертификат кусочного ответа ----------

(define (ch-holds? c rules)
  (let ((d (pde-num (list '- (cadr c) (caddr c)) rules)))
    (and d (cond ((equal? (car c) '>=) (>= d 0)) ((equal? (car c) '>) (> d 0))
                 ((equal? (car c) '<) (< d 0)) ((equal? (car c) '<=) (<= d 0)) (else #f)))))

; ветвь, действующая в точке выборки на многообразии условия c; выражение или #f
(define (ch-pick-branch brs c vars dom allexpr)
  (let* ((syms (pde-union (const-free-syms allexpr) (pde-dom-syms dom)))
         (rules0 (pde-sample-rules syms vars dom 0))
         (rules (map (lambda (r)
                       (let ((b (assoc (car r) (caddr c))))
                         (if b (list (car r) (or (pde-num (cadr b) rules0) 0)) r)))
                     rules0)))
    (let loop ((bs brs))
      (cond ((null? bs) #f)
            ((ch-holds? (car (car bs)) rules) (cadr (car bs)))
            (else (loop (cdr bs)))))))

; стыковка на границе кусков: ветвь b1 при условии (>= a b) и ветвь b2; разность на a = b
(define (ch-junction brs xv uv heads)
  (let* ((c1 (car (car brs))) (e1 (cadr (car brs))) (e2 (cadr (cadr brs)))
         (x0 (ch-solve-unique (list '- (cadr c1) (caddr c1)) xv)))
    (if (not x0)
        'unknown
        (let* ((d (ch-clean (list '- (pde-zero-limits (simplify (pde-replace e1 xv x0)))
                                  (pde-zero-limits (simplify (pde-replace e2 xv x0)))))))
          (cond ((pde-zero? d) #t)
                (else
                 (let* ((d2 (ch-clean (foldl (lambda (acc h) (pde-replace acc (list h 0) 0)) d heads))))
                   (cond ((pde-zero? d2) #t)
                         ((null? heads) #f)
                         (else 'unknown)))))))))

(define (ch-piecewise-parts eq rhs uv pc dom conds)
  (let* ((vars (cdr uv)) (brs (cadr rhs)))
    (if (or (not (= (length brs) 2)) (not (every? (lambda (b) (and (pair? b) (pair? (car b)) (= (length b) 2))) brs)))
        (list 'unknown #f '())
        (pde-quiet
         (lambda ()
           (let* ((neq (pde-normalize (pde-prep eq uv)))
                  (heads (foldl (lambda (a z) (pde-heads z a uv)) '() (list neq rhs)))
                  (ev (map (lambda (b)
                             (pde-verdict (lambda (repl) (pde-subst (repl neq) uv (repl (cadr b)))) heads vars dom))
                           brs))
                  (rs (map (lambda (c)
                             (let ((e (and c (ch-pick-branch brs c vars dom rhs))))
                               (if e (pde-check-condition c e uv heads dom) 'unknown)))
                           pc))
                  (jv (ch-junction brs (car vars) uv heads)))
             (list (pde-combine (append ev rs (list jv))) #f (map2 list conds rs))))))))

(pde-hooks 'put 'piecewise-check ch-piecewise-parts)
(pde-hooks 'put 'characteristics (lambda (eq uv cls pc dom opts conds) (ch-guard (lambda () (ch-first-order eq uv cls pc dom opts conds)))))
(pde-hooks 'put 'dalembert (lambda (eq uv cls pc dom opts conds) (ch-guard (lambda () (ch-wave-run eq uv cls pc dom opts conds)))))
