; sep.lisp — разделение переменных в декартовых координатах (шаг PDE.2)
; Тепло u_t = k u_xx + f и волна u_tt = k u_xx + f на отрезке [a, b] (краевые условия — через sturm-liouville из PDE.1:
; Дирихле, Нейман, смешанные, периодические, Робен), Лаплас на прямоугольнике. Ответ — ряд
; (= (u x t) (+ часть (sum (* cn (φn x) (Tn t)) n 1 inf))): «часть» — стационарная v(x) (неоднородные края и источник
; без t) и члены n = 0; cn — коэффициенты разложения данных по φn: (∫ данные·φn dx)/‖φn‖², piecewise по n в особых n.
; Интегралы считаются в безразмерной переменной τ = (x − a)/L (иначе интегратор для sin(nπx/L) с символьным L уходит
; в полуугловые подстановки); у Робена голова корня заменяется символом. Сертификат ряда — pde-series-parts:
; (а) общий член удовлетворяет уравнению при целом n (точно), (б) краевые условия члена (точно), (в) данные — проекции
; на члены ряда (Симпсон, numeric), (г) частичная сумма N = 30 в точках (numeric). Итог partial = (а)+(б) точно, (в)+(г) численно.
(module pde
  (export pde-separate))

; ---------- служебное ----------

(define (sep-fail msg) (raise (list 'sep-fail msg)))
(define (sep-try thunk) (try (thunk) (lambda (e) #f)))
(define (sep-pw? c) (and (pair? c) (equal? (car c) 'piecewise)))
(define (sep-generic c) (if (sep-pw? c) (cadr (last (cadr c))) c))

; особые n piecewise-коэффициента: ветви (= n m)
(define (sep-sing c idx)
  (if (sep-pw? c)
      (map (lambda (br) (nth (car br) 2))
           (filter (lambda (br) (and (pair? (car br)) (equal? (car (car br)) '=) (equal? (nth (car br) 1) idx))) (cadr c)))
      '()))

(define (sep-sing-union cs idx)
  (let loop ((l (append-map (lambda (c) (sep-sing c idx)) cs)) (acc '()))
    (cond ((null? l) (sort acc <))
          ((member? (car l) acc) (loop (cdr l) acc))
          (else (loop (cdr l) (cons (car l) acc))))))

; значение piecewise-коэффициента при n = m (m = #f — общее)
(define (sep-at c idx m) (if m (fourier::fs-coef-at c idx m) (sep-generic c)))

; значения параметров для выбора ветвей и точек излома
(define (sep-params exprs vars dom)
  (let* ((syms (pde-union (const-free-syms (cons '+ exprs)) (pde-dom-syms dom)))
         (all (pde-sample-rules syms vars dom 0)))
    (filter (lambda (r) (not (member? (car r) vars))) all)))

(define (sep-sqrt k)
  (cond ((and (pair? k) (equal? (car k) '^) (equal? (caddr k) 2))
         (begin (record-condition (list 'pde-positive (cadr k)) "pde: скорость/коэффициент считается положительным")
                (cadr k)))
        ((number? k) (simplify (list '^ k 1/2)))
        (else (begin (record-condition (list 'pde-positive k) "pde: коэффициент считается положительным")
                     (simplify (list '^ k 1/2))))))

; ---------- куски данных ----------

; ветвь piecewise и знак abs — по числовым значениям параметров (rules) в середине куска
(define (sep-resolve f x mid rules)
  (cond ((not (pair? f)) f)
        ((equal? (car f) 'piecewise)
         (let loop ((brs (cadr f)))
           (cond ((null? brs) (sep-fail "данные: ни одна ветвь piecewise не подходит"))
                 ((fourier::fs-holds? (if (pair? (car (car brs))) (subst rules (car (car brs))) (car (car brs))) x mid)
                  (sep-resolve (cadr (car brs)) x mid rules))
                 (else (loop (cdr brs))))))
        ((equal? (car f) 'abs)
         (let* ((u (sep-resolve (cadr f) x mid rules))
                (v (fourier::fs-num (subst (list x mid) (subst rules u)))))
           (cond ((not v) (sep-fail "данные: abs не разобран"))
                 ((< v 0) (simplify (list '* -1 u)))
                 ((> v 0) u)
                 (else (sep-fail "данные: abs обращается в 0")))))
        (else (cons (car f) (map (lambda (a) (sep-resolve a x mid rules)) (cdr f))))))

(define (sep-uniq-roots rs rules)
  (let loop ((l (sort rs (lambda (p q) (< (pde-num p rules) (pde-num q rules))))) (acc '()))
    (cond ((null? l) (reverse acc))
          ((and (pair? acc) (< (abs (- (pde-num (car l) rules) (pde-num (car acc) rules))) 1e-12)) (loop (cdr l) acc))
          (else (loop (cdr l) (cons (car l) acc))))))

; куски (lo hi g) данных f(x) на [a, b]: точки излома символьные, порядок — по пробным значениям параметров
(define (sep-pieces f x a b rules)
  (let* ((na (pde-num a rules)) (nb (pde-num b rules)))
    (if (not (and na nb (< na nb)))
        (sep-fail "границы отрезка не числа при пробных значениях параметров")
        (let* ((rs0 (filter (lambda (r) (let ((v (pde-num r rules))) (and v (< (+ na 1e-12) v) (< v (- nb 1e-12)))))
                            (fourier::fs-collect f x)))
               (rs (sep-uniq-roots rs0 rules))
               (bounds (append (list a) rs (list b))))
          (for-each (lambda (r)
                      (if (not (number? r))
                          (record-condition (list 'pde-kink r) "pde: точка излома данных лежит внутри отрезка")))
                    rs)
          (let loop ((bs bounds) (acc '()))
            (if (null? (cdr bs))
                (reverse acc)
                (let* ((lo (car bs)) (hi (cadr bs))
                       (mid (/ (+ (pde-num lo rules) (pde-num hi rules)) 2))
                       (g (simplify (sep-resolve f x mid rules))))
                  (if (fourier::fs-pole? (subst rules g) x (pde-num lo rules) (pde-num hi rules))
                      (sep-fail "данные имеют особенность на отрезке")
                      (loop (cdr bs) (cons (list lo hi g) acc))))))))))

; ---------- коэффициенты разложения ----------

(define (sep-bad-int? v)
  (or (not v) (contains-sym? v 'integrate) (contains-sym? v 'unknown) (contains-sym? v 'limit) (fourier::fs-div0? v)))

; Σ по кускам ∫ g(a + Lτ) φ(τ) dτ (φ уже в τ)
(define (sep-scaled-int pieces x a L tau phit)
  (let loop ((ps pieces) (acc '()))
    (if (null? ps)
        (simplify (cons '+ acc))
        (let* ((p (car ps))
               (xs (simplify (list '+ a (list '* L tau))))
               (gt (simplify (subst (list (list x xs)) (nth p 2))))
               (glo (simplify (list '/ (list '- (nth p 0) a) L)))
               (ghi (simplify (list '/ (list '- (nth p 1) a) L)))
               (v (sep-try (lambda () (integrate (list '* gt phit) tau glo ghi)))))
          (if (sep-bad-int? v)
              (sep-fail "интеграл коэффициента не вычислен")
              (loop (cdr ps) (cons v acc)))))))

(define (sep-tau-form phi x a L tau)
  (simplify (subst (list (list x (simplify (list '+ a (list '* L tau))))) phi)))

; упрощение коэффициента: раскрыть, привести к общему знаменателю, разложить, свести (−1)^(…n…)
(define (sep-tidy e idx)
  (let ((r (sep-try (lambda () (fourier::fs-norm (factor (simplify (together (expand e)))) idx)))))
    (if r r e)))

; коэффициент данных по семейству (φ без головы корня): (∫ data φ)/‖φ‖², piecewise по n в особых n
(define (sep-coef-scaled data x a b L fam idx rules)
  (let* ((tau 'sepq)
         (pieces (sep-pieces data x a b rules))
         (phi (pde-field fam :function))
         (norm (sep-generic (pde-field fam :norm)))
         (ratio (simplify (list '/ L norm)))
         (phit (sep-tau-form phi x a L tau))
         (r (assuming-call (list (list idx integers positive))
              (lambda () (sep-scaled-int pieces x a L tau phit))))
         (gen (sep-tidy (fourier::fs-norm (list '* ratio r) idx) idx))
         (sing (fourier::fs-singulars r idx))
         (sp (map (lambda (m)
                    (sep-tidy (simplify (list '* ratio (sep-scaled-int pieces x a L tau
                                                                       (sep-tau-form (subst (list (list idx m)) phi) x a L tau))))
                              idx))
                  sing)))
    (fourier::fs-wrap idx sing sp gen)))

(define (sep-coef-direct data x a b fam rules)
  (let* ((head (pde-field fam :mu)) (sg 'sepm)
         (phi (pde-replace (pde-field fam :function) head sg))
         (norm (pde-replace (sep-generic (pde-field fam :norm)) head sg))
         (pieces (sep-pieces data x a b rules))
         (r (let loop ((ps pieces) (acc '()))
              (if (null? ps)
                  (simplify (cons '+ acc))
                  (let ((v (sep-try (lambda () (integrate (list '* (nth (car ps) 2) phi) x (nth (car ps) 0) (nth (car ps) 1))))))
                    (if (sep-bad-int? v)
                        (sep-fail "интеграл коэффициента (Робен) не вычислен")
                        (loop (cdr ps) (cons v acc))))))))
    (pde-replace (simplify (list '/ r norm)) sg head)))

(define (sep-coef data x a b L fam idx rules)
  (cond ((pde-zero? (simplify data)) 0)
        ((contains-sym? data idx) (sep-fail "данные содержат имя индекса ряда"))
        ((pde-field fam :equation) (sep-coef-direct data x a b fam rules))
        (else (sep-coef-scaled data x a b L fam idx rules))))

; член n = 0 семейства Неймана/периодических: φ0, λ0, коэффициент (1/‖φ0‖²)∫ data·φ0 dx
(define (sep-zero-coef data x a b L fam idx rules)
  (let* ((tau 'sepq)
         (phi0 (simplify (subst (list (list idx 0)) (pde-field fam :function))))
         (norm0 (fourier::fs-coef-at (pde-field fam :norm) idx 0)))
    (if (pde-zero? (simplify data))
        0
        (simplify (list '* (list '/ L norm0)
                        (sep-scaled-int (sep-pieces data x a b rules) x a L tau (sep-tau-form phi0 x a L tau)))))))

; ---------- условия ----------

(define (sep-ucall? e uv)
  (and (pair? e)
       (or (and (symbol? (car e)) (or (equal? (car e) (car uv)) (pde-index-symbol (car e) (car uv) (cdr uv))))
           (any? (lambda (z) (sep-ucall? z uv)) e))))

(define (sep-lift-rhs rhs uv)
  (let* ((st (vector 'none #f)) (e (pde-lift rhs uv st)))
    (if (equal? (vref st 0) 'none) #f (cons e (vref st 0)))))

; условие → (ic выражение t0 правая) | (bc выражение точка правая) | (per выражение p1 p2)
(define (sep-classify-cond c uv tv xv)
  (cond ((not c) (sep-fail "условие не распознано"))
        ((equal? (car c) 'bounded) (sep-fail "условие bounded не поддержано разделением переменных на отрезке"))
        (else
         (let* ((expr (cadr c)) (bs (caddr c)) (rhs (cadddr c)))
           (cond ((and (= (length bs) 1) (equal? (car (car bs)) tv))
                  (list 'ic expr (cadr (car bs)) rhs))
                 ((and (= (length bs) 1) (equal? (car (car bs)) xv))
                  (if (sep-ucall? rhs uv)
                      (let ((l (sep-lift-rhs rhs uv)))
                        (if (and l (equal? (map car (cdr l)) (list xv)) (equal? (car l) expr))
                            (list 'per expr (cadr (car bs)) (cadr (car (cdr l))))
                            (sep-fail "условие связывает значения неизвестной в разных точках неподдержанным образом")))
                      (list 'bc expr (cadr (car bs)) rhs)))
                 (else (sep-fail "условие в точке не поддержано")))))))

; индексы дифференцирования узла: все нулевые, кроме переменной sv (0 или 1) → порядок по sv, иначе #f
(define (sep-node-order nd u vars sv)
  (let ((k (pde-node-index nd u vars)) (si (pde-pos sv vars)))
    (and k
         (every? (lambda (j) (or (= j si) (= (nth k j) 0))) (range (length vars)))
         (<= (nth k si) 1)
         (nth k si))))

; краевое условие по переменной sv в точке p → условие Штурма–Лиувилля (= … 0) на (Xn sv)
(define (sep-bc->sl expr p u vars sv Xn)
  (let ((nodes (pde-nodes expr u vars '())))
    (if (null? nodes)
        (sep-fail "краевое условие не содержит неизвестной")
        (let ((e (foldl (lambda (acc nd)
                          (let ((o (sep-node-order nd u vars sv)))
                            (cond ((not o) (sep-fail "краевое условие содержит производную по другой переменной или порядок выше первого"))
                                  ((= o 0) (pde-replace acc nd (list Xn p)))
                                  (else (pde-replace acc nd (list 'at (list 'diff (list Xn sv) sv) (list '= sv p)))))))
                        expr nodes)))
          (list '= e 0)))))

(define (sep-sl-eq xv Xn) (list '= (list '+ (list 'diff (list 'diff (list Xn xv) xv) xv) (list '* 'lambda (list Xn xv))) 0))

; условия периодичности на [a, b]
(define (sep-periodic-sl a b xv Xn)
  (list (list '= (list Xn a) (list Xn b))
        (list '= (list 'at (list 'diff (list Xn xv) xv) (list '= xv a))
              (list 'at (list 'diff (list Xn xv) xv) (list '= xv b)))))

; решение задачи Штурма–Лиувилля по условиям: (sl-solution)
(define (sep-solve-sl xv a b bcs pers u vars)
  (let* ((Xn 'Xsep)
         (conds (cond ((and (null? bcs) (= (length pers) 2)) (sep-periodic-sl a b xv Xn))
                      ((and (= (length bcs) 2) (null? pers))
                       (map (lambda (c) (sep-bc->sl (nth c 1) (nth c 2) u vars xv Xn)) bcs))
                      (else (sep-fail "нужны ровно два краевых условия на концах отрезка (или пара условий периодичности)"))))
         (r (sturm-liouville (sep-sl-eq xv Xn) (list Xn xv) conds (list xv a b))))
    (if (equal? (pde-status r) 'ok)
        r
        (sep-fail (string-append "задача Штурма–Лиувилля: " (pde-field r :comment))))))

; ---------- стационарная часть ----------

; (c0 c1) краевого условия Штурма–Лиувилля: c0 X(p) + c1 X′(p) = 0
(define (sep-bc-coefs slcond xv Xn)
  (let ((g (sl-parse-cond slcond Xn xv)))
    (if (and g (= (length g) 1)) (cdr (car g)) (sep-fail "краевое условие не разобрано"))))

; v(x) с k v″ + f = 0 и краевыми условиями (Σ c0 v + c1 v′ = g на концах); #f — вырожденная система
; bcs: (slcond p g) для двух концов
(define (sep-stationary bcs f k xv Xn)
  (let* ((vp (if (pde-zero? f)
                 0
                 (simplify (list '* (list '/ -1 k) (integrate (integrate f xv) xv)))))
         (vp1 (simplify (diff xv vp)))
         (rows (map (lambda (b)
                      (let* ((cs (sep-bc-coefs (nth b 0) xv Xn)) (c0 (car cs)) (c1 (cadr cs)) (p (nth b 1))
                             (r (simplify (list '- (nth b 2)
                                                (list '+ (list '* c0 (subst (list (list xv p)) vp))
                                                      (list '* c1 (subst (list (list xv p)) vp1)))))))
                        (list c0 (simplify (list '+ (list '* c0 p) c1)) r)))
                    bcs))
         (r1 (car rows)) (r2 (cadr rows))
         (det (simplify (list '- (list '* (nth r1 0) (nth r2 1)) (list '* (nth r2 0) (nth r1 1))))))
    (if (pde-zero? det)
        #f
        (let ((A (simplify (list '/ (list '- (list '* (nth r1 2) (nth r2 1)) (list '* (nth r2 2) (nth r1 1))) det)))
              (B (simplify (list '/ (list '- (list '* (nth r1 0) (nth r2 2)) (list '* (nth r2 0) (nth r1 2))) det))))
          (simplify (list '+ vp A (list '* B xv)))))))

; ---------- время: T-часть члена ряда ----------

(define (sep-int-s e s t0 tv) (integrate (subst (list (list tv 'seps)) e) 'seps t0 tv))

; heat: T-часть при собственном значении lam: c·E + (источник), E = exp(−k λ τ)
(define (sep-t-heat k lam c q tv t0)
  (let* ((tau (simplify (list '- tv t0)))
         (E (if (pde-zero? lam) 1 (simplify (list 'exp (list '* -1 k lam tau)))))
         (D (cond ((not q) 0)
                  ((pde-zero? lam) (sep-int-s q 'seps t0 tv))
                  (else (let ((integrand (list '* (list 'exp (list '* -1 k lam (list '- tv 'seps)))
                                               (subst (list (list tv 'seps)) q))))
                          (integrate integrand 'seps t0 tv))))))
    (if (and (pair? D) (or (contains-sym? D 'integrate) (contains-sym? D 'limit)))
        (sep-fail "интеграл Дюамеля не вычислен")
        (simplify (list '+ (list '* c E) D)))))

; wave: ω = √k·μ; c cos ωτ + (d/ω) sin ωτ + (1/ω)∫ sin ω(t − s) q ds; ω = 0 — c + dτ + ∫ (t − s) q ds
(define (sep-t-wave sk mu lam c d q tv t0)
  (let* ((tau (simplify (list '- tv t0)))
         (zero (pde-zero? lam))
         (w (if zero 0 (simplify (list '* sk mu))))
         (hom (if zero
                  (simplify (list '+ c (list '* d tau)))
                  (simplify (list '+ (list '* c (list 'cos (list '* w tau)))
                                  (if (pde-zero? d) 0 (list '* (list '/ d w) (list 'sin (list '* w tau))))))))
         (D (cond ((not q) 0)
                  (zero (integrate (list '* (list '- tv 'seps) (subst (list (list tv 'seps)) q)) 'seps t0 tv))
                  (else (simplify (list '* (list '/ 1 w)
                                        (integrate (list '* (list 'sin (list '* w (list '- tv 'seps))) (subst (list (list tv 'seps)) q))
                                                   'seps t0 tv)))))))
    (if (and (pair? D) (or (contains-sym? D 'integrate) (contains-sym? D 'limit)))
        (sep-fail "интеграл Дюамеля не вычислен")
        (simplify (list '+ hom D)))))

; ---------- вычисление piecewise при n = k ----------

(define (sep-eval-pw e idx k)
  (cond ((not (pair? e)) e)
        ((equal? (car e) 'piecewise)
         (let loop ((brs (cadr e)))
           (cond ((null? brs) (sep-fail "piecewise: нет подходящей ветви"))
                 ((or (equal? (car (car brs)) #t) (equal? (car (car brs)) 'else)
                      (fourier::fs-holds? (car (car brs)) idx k))
                  (sep-eval-pw (cadr (car brs)) idx k))
                 (else (loop (cdr brs))))))
        (else (map (lambda (z) (sep-eval-pw z idx k)) e))))

; ---------- эволюционные уравнения ----------

; коэффициент при узле nd в линеаризованном уравнении N (узлы заменены символами)
(define (sep-source eq uv tnode)
  (let* ((u (car uv)) (vars (cdr uv))
         (N (pde-normalize (pde-prep eq uv)))
         (nodes (pde-nodes N u vars '()))
         (syms (pde-fresh-syms (length nodes)))
         (Ns (pde-sub-nodes N nodes syms))
         (b (simplify (subst (map (lambda (s) (list s 0)) syms) Ns)))
         (i (pde-pos tnode nodes)))
    (if (not i)
        (sep-fail "уравнение не содержит производной по времени")
        (simplify (list '/ (list '* -1 b) (simplify (diff (nth syms i) Ns)))))))

(define (sep-pair-fields fam) (list (pde-field fam :lambda) (pde-field fam :function)))

; ряд эволюционного уравнения; → (rhs eigen term coefficients)
(define (sep-evolution eq uv cls pc dom opts)
  (let* ((u (car uv)) (vars (cdr uv))
         (pat (pde-field cls :pattern)) (info (pde-field cls :pattern-info))
         (heat? (equal? pat 'heat))
         (tv (pde-opt info :time #f))
         (xv (if (equal? (car vars) tv) (cadr vars) (car vars)))
         (k (if heat? (pde-opt info :coef #f) (pde-opt info :speed2 #f)))
         (ks (pde-sign k))
         (ents (map (lambda (c) (sep-classify-cond c uv tv xv)) pc))
         (ics (filter (lambda (e) (equal? (car e) 'ic)) ents))
         (bcs (filter (lambda (e) (equal? (car e) 'bc)) ents))
         (pers (filter (lambda (e) (equal? (car e) 'per)) ents)))
    (if (not (member? ks '(positive unknown)))
        (sep-fail "коэффициент уравнения не положителен: разделение переменных не применяется"))
    (if (equal? ks 'unknown) (record-condition (list 'pde-positive k) "pde: коэффициент уравнения считается положительным"))
    (let* ((tnode (pde-diff-chain u vars (if heat? (list tv) (list tv tv))))
           (f (sep-source eq uv tnode))
           (xd (let ((d (filter (lambda (z) (equal? (car z) xv)) dom))) (if (null? d) #f (car d))))
           (xa (if (and xd (not (pde-inf-sign (cadr xd))) (not (pde-inf-sign (caddr xd)))) (cadr xd) #f))
           (xb (if xa (caddr xd) #f))
           (pts (append (map (lambda (e) (nth e 2)) bcs) (map (lambda (e) (nth e 2)) pers) (map (lambda (e) (nth e 3)) pers)))
           (rawab (if xa (list xa xb) (sep-ends-from-points pts)))
           (a (car rawab)) (b (cadr rawab))
           (L (simplify (list '- b a)))
           (Xn 'Xsep))
      (if (null? ics) (sep-fail "не задано начальное условие u(x, t0) = φ(x)"))
      (if (and (pair? bcs) (pair? pers)) (sep-fail "краевые условия и условия периодичности вместе не поддержаны"))
      (let* ((t0 (nth (car ics) 2))
             (unode (cons u vars))
             (vnode (pde-diff-chain u vars (list tv)))
             (find (lambda (nd) (let ((h (filter (lambda (e) (equal? (nth e 1) nd)) ics))) (if (null? h) #f (nth (car h) 3)))))
             (phi0 (find unode))
             (psi0 (let ((p (find vnode))) (or p 0)))
             (gs (map (lambda (e) (nth e 3)) bcs)))
        (if (not (every? (lambda (e) (pde-zero? (simplify (list '- (nth e 2) t0)))) ics))
            (sep-fail "начальные условия заданы в разные моменты"))
        (if (not (= (length ics) (length (filter (lambda (e) (or (equal? (nth e 1) unode) (equal? (nth e 1) vnode))) ics))))
            (sep-fail "начальное условие не вида u(x, t0) = φ(x) или u_t(x, t0) = ψ(x)"))
        (if (not phi0) (sep-fail "не задано начальное условие u(x, t0) = φ(x)"))
        (if (and heat? (find vnode)) (sep-fail "для уравнения теплопроводности задаётся одно начальное условие u(x, t0)"))
        (if (and (not heat?) (not (find vnode))) (record-condition (list 'pde-zero-velocity) "pde: начальная скорость не задана — считается нулевой"))
        (if (any? (lambda (g) (or (contains-sym? g tv) (contains-sym? g xv))) gs)
            (sep-fail "краевые данные зависят от времени или от x: не поддержано (нужны постоянные)"))
        (let* ((sl (sep-solve-sl xv a b bcs pers u vars))
               (fams (pde-field sl :families))
               (idx (pde-field sl :index)))
          (sep-record-steps eq xv tv heat? k
           (pde-quiet
           (lambda ()
             (let* ((rules (sep-params (append (list a b L f phi0 psi0 k t0) gs) vars dom))
                    (inhom? (any? (lambda (g) (not (pde-zero? (simplify g)))) gs))
                    (f-free? (not (contains-sym? f tv)))
                    (stat? (and (pair? bcs) (or inhom? (and f-free? (not (pde-zero? f))))))
                    (vres (and stat?
                               (sep-stationary (map (lambda (e) (list (sep-bc->sl (nth e 1) (nth e 2) u vars xv Xn) (nth e 2) (nth e 3))) bcs)
                                               (if f-free? f 0) k xv Xn)))
                    (v (or vres 0)))
               (if (and inhom? (not vres)) (sep-fail "стационарная часть для неоднородных краевых условий не найдена (вырожденная система)"))
               (let* ((absorbed? (and vres f-free? (not (pde-zero? f))))
                      (fw (if absorbed? 0 f))
                      (phiw (simplify (list '- phi0 v)))
                      (sk (if heat? #f (sep-sqrt k)))
                      (src? (not (pde-zero? fw)))
                      (ctx (list 'ctx :x xv :a a :b b :L L :idx idx :rules rules :tv tv :t0 t0 :heat heat? :k k :sk sk))
                      (members (map (lambda (fam) (sep-family-series fam ctx fw phiw psi0)) fams))
                      (res (sep-assemble members v idx)))
                 (list (append res (list sl)) phiw v)))))))))))

; шаги разделения (после тихого вычисления) → результат
(define (sep-record-steps eq xv tv heat? k out)
  (let ((res (car out)) (phiw (cadr out)) (v (caddr out)))
    (if (step-log-enabled?)
        (begin
          (record-step 'pde-separate "Разделение переменных"
                       (string-append "u = X(" (to-string xv) ")·T(" (to-string tv) "): X″ + λX = 0 с краевыми условиями; "
                                      (if heat? "T′ + kλT = 0" "T″ + kλT = 0") "; k = " (ode::ode-mp k)
                                      (if (pde-zero? v) "" (string-append "; стационарная часть v(" (to-string xv) ") = " (ode::ode-mp v))))
                       eq (car res) 'main)
          (record-step 'pde-fourier-coeffs "Коэффициенты Фурье"
                       "c_n = (∫ φ(x)·φ_n(x) dx)/‖φ_n‖² — разложение начальных данных по собственным функциям"
                       phiw (nth res 3) 'main)))
    res))

; ---------- члены ряда одного семейства ----------

(define (sep-zero-member fam idx)
  (if (= (pde-field fam :from) 0)
      (list (simplify (subst (list (list idx 0)) (pde-field fam :function)))
            (simplify (subst (list (list idx 0)) (pde-field fam :lambda)))
            (fourier::fs-coef-at (pde-field fam :norm) idx 0))
      #f))

; → (член-ряда член-n=0 собственные коэффициенты)
(define (sep-family-series fam ctx fw phiw psiw)
  (let* ((x (pde-field ctx :x)) (a (pde-field ctx :a)) (b (pde-field ctx :b)) (L (pde-field ctx :L))
         (idx (pde-field ctx :idx)) (rules (pde-field ctx :rules)) (tv (pde-field ctx :tv)) (t0 (pde-field ctx :t0))
         (heat? (pde-field ctx :heat)) (k (pde-field ctx :k)) (sk (pde-field ctx :sk))
         (zero (sep-zero-member fam idx))
         (lam (pde-field fam :lambda)) (mu (pde-field fam :mu)) (phi (pde-field fam :function))
         (c (sep-coef phiw x a b L fam idx rules))
         (d (if heat? 0 (sep-coef psiw x a b L fam idx rules)))
         (q (if (pde-zero? (simplify fw)) #f (sep-coef fw x a b L fam idx rules)))
         (tpart (lambda (m)
                  (let ((lm (if m (simplify (subst (list (list idx m)) lam)) lam))
                        (mm (if m (simplify (subst (list (list idx m)) mu)) mu)))
                    (if heat?
                        (sep-t-heat k lm (sep-at c idx m) (and q (sep-at q idx m)) tv t0)
                        (sep-t-wave sk mm lm (sep-at c idx m) (sep-at d idx m) (and q (sep-at q idx m)) tv t0)))))
         (term (cond ((and (pde-zero? c) (pde-zero? d) (not q)) 0)
                     (q (let* ((sing (sep-sing-union (list c d q) idx)) (gen (tpart #f)))
                          (list '* phi (if (null? sing)
                                           gen
                                           (list 'piecewise (append (map (lambda (m) (list (list '= idx m) (tpart m))) sing)
                                                                    (list (list #t gen))))))))
                     (heat? (simplify (list '* phi (sep-t-heat k lam c #f tv t0))))
                     (else (simplify (list '* phi (sep-t-wave sk mu lam c d #f tv t0))))))
         (rest0 (if zero
                    (let ((c0 (sep-zero-coef phiw x a b L fam idx rules))
                          (d0 (if heat? 0 (sep-zero-coef psiw x a b L fam idx rules)))
                          (q0 (and q (sep-zero-coef fw x a b L fam idx rules))))
                      (simplify (list '* (car zero)
                                      (if heat? (sep-t-heat k 0 c0 q0 tv t0) (sep-t-wave sk 0 0 c0 d0 q0 tv t0)))))
                    0)))
    (list term rest0
          (list (list 'lambda_n lam) (list 'phi_n phi))
          (append (list (list 'c_n c)) (if (pde-zero? d) '() (list (list 'd_n d)))))))

; частичная сумма Σ_{n=from}^{N} члена
(define (sep-partial term idx from n)
  (simplify (cons '+ (map (lambda (i) (simplify (subst (list (list idx (+ from i))) (sep-eval-pw term idx (+ from i)))))
                          (range (+ (- n from) 1))))))

; группы (члены индекс): ряды по своему индексу; v — несуммируемая часть → (rhs eigen term coefficients)
(define (sep-assemble-groups groups v)
  (let* ((members (append-map car groups))
         (terms (append-map (lambda (g) (filter (lambda (t) (not (pde-zero? t))) (map car (car g)))) groups))
         (rest (simplify (cons '+ (cons v (map cadr members)))))
         (series (append-map (lambda (g)
                               (map (lambda (t) (list 'sum t (cadr g) 1 'inf))
                                    (filter (lambda (t) (not (pde-zero? t))) (map car (car g)))))
                             groups))
         (rest-parts (cond ((pde-zero? rest) '()) ((and (pair? rest) (equal? (car rest) '+)) (cdr rest)) (else (list rest))))
         (parts (append rest-parts series))
         (rhs (cond ((null? parts) 0) ((null? (cdr parts)) (car parts)) (else (cons '+ parts)))))
    (list rhs
          (append-map (lambda (m) (nth m 2)) members)
          (cond ((null? terms) 0) ((null? (cdr terms)) (car terms)) (else (cons '+ terms)))
          (append-map (lambda (m) (nth m 3)) members))))

(define (sep-assemble members v idx) (sep-assemble-groups (list (list members idx)) v))

(define (sep-ends-from-points pts)
  (let ((u (pde-union '() pts)))
    (if (not (= (length u) 2))
        (sep-fail "не задана область по пространственной переменной, а концы отрезка по условиям не определяются"))
    (let* ((rules (sep-params u '() '())) (v0 (pde-num (car u) rules)) (v1 (pde-num (cadr u) rules)))
      (if (and v0 v1 (< v1 v0)) (list (cadr u) (car u)) u))))

; ---------- Лаплас на прямоугольнике ----------

; условие на стороне → (side переменная точка выражение правая)
(define (sep-classify-side c uv)
  (cond ((not c) (sep-fail "условие не распознано"))
        ((equal? (car c) 'bounded) (sep-fail "условие bounded не поддержано разделением переменных на прямоугольнике"))
        ((not (= (length (caddr c)) 1)) (sep-fail "условие должно быть задано на стороне прямоугольника"))
        ((sep-ucall? (cadddr c) uv) (sep-fail "условие периодичности на прямоугольнике не поддержано"))
        (else (list 'side (car (car (caddr c))) (cadr (car (caddr c))) (cadr c) (cadddr c)))))

; область по переменной v: [a, b] из :domain или по точкам сторон
(define (sep-range v dom sides)
  (let ((d (sep-dom-entry dom v)))
    (if (and d (not (pde-inf-sign (cadr d))) (not (pde-inf-sign (caddr d))))
        (list (cadr d) (caddr d))
        (sep-ends-from-points (map (lambda (s) (nth s 2)) (filter (lambda (s) (equal? (nth s 1) v)) sides))))))

; одна часть решения: собственные функции по ev (однородные условия на сторонах ev), данные Дирихле на сторонах ov
; → (члены-ряда члены-n=0 собственные коэффициенты) или #f, если данных нет
(define (sep-laplace-part uv ev ov evsides ovsides ea eb oa ob rules)
  (let* ((u (car uv)) (vars (cdr uv)) (unode (cons u vars)) (Xn 'Xsep)
         (g (lambda (p) (let ((h (filter (lambda (s) (sep-same-point? (nth s 2) p)) ovsides))) (nth (car h) 4)))))
    (if (every? (lambda (s) (pde-zero? (simplify (nth s 4)))) ovsides)
        #f
        (let* ((L (simplify (list '- eb ea))) (Lo (simplify (list '- ob oa)))
               (bcs (map (lambda (s) (list 'bc (nth s 3) (nth s 2) 0)) evsides))
               (sl (sep-solve-sl ev ea eb bcs '() u vars))
               (idx (pde-field sl :index))
               (g0 (g oa)) (g1 (g ob)))
          (if (not (every? (lambda (s) (equal? (nth s 3) unode)) ovsides))
              (sep-fail "на сторонах с данными поддержаны только условия Дирихле u = g")
              (let ((members (map (lambda (fam)
                                    (let* ((c0 (sep-coef g0 ev ea eb L fam idx rules)) (c1 (sep-coef g1 ev ea eb L fam idx rules))
                                           (mu (pde-field fam :mu)) (phi (pde-field fam :function))
                                           (Y (simplify (list '/ (list '+ (list '* c0 (list 'sinh (list '* mu (list '- ob ov))))
                                                                       (list '* c1 (list 'sinh (list '* mu (list '- ov oa)))))
                                                              (list 'sinh (list '* mu Lo)))))
                                           (zero (sep-zero-member fam idx))
                                           (rest0 (if zero
                                                      (let ((z0 (sep-zero-coef g0 ev ea eb L fam idx rules))
                                                            (z1 (sep-zero-coef g1 ev ea eb L fam idx rules)))
                                                        (simplify (list '* (car zero)
                                                                        (list '/ (list '+ (list '* z0 (list '- ob ov)) (list '* z1 (list '- ov oa))) Lo))))
                                                      0)))
                                      (list (if (and (pde-zero? c0) (pde-zero? c1)) 0 (simplify (list '* phi Y)))
                                            rest0
                                            (list (list 'lambda_n (pde-field fam :lambda)) (list 'phi_n phi))
                                            (append (if (pde-zero? c0) '() (list (list 'c0_n c0))) (if (pde-zero? c1) '() (list (list 'c1_n c1)))))))
                                  (pde-field sl :families))))
                (list members idx)))))))

(define (sep-same-point? p q) (pde-zero? (simplify (list '- p q))))

(define (sep-laplace eq uv cls pc dom opts)
  (let* ((u (car uv)) (vars (cdr uv)))
    (if (not (= (length vars) 2)) (sep-fail "разделение переменных для Лапласа реализовано на прямоугольнике (две переменные)"))
    (let* ((sides (map (lambda (c) (sep-classify-side c uv)) pc))
           (xv (car vars)) (yv (cadr vars))
           (xs (filter (lambda (s) (equal? (nth s 1) xv)) sides))
           (ys (filter (lambda (s) (equal? (nth s 1) yv)) sides)))
      (if (not (and (= (length xs) 2) (= (length ys) 2)))
          (sep-fail "нужны по два условия на каждой паре сторон прямоугольника"))
      (let* ((xr (sep-range xv dom sides)) (yr (sep-range yv dom sides))
             (xa (car xr)) (xb (cadr xr)) (ya (car yr)) (yb (cadr yr))
             (rules (sep-params (append (list xa xb ya yb) (map (lambda (s) (nth s 4)) sides)) vars dom)))
        (if (any? (lambda (s) (pde-has? (nth s 4) (if (equal? (nth s 1) xv) xv yv))) sides)
            (sep-fail "данные на стороне зависят от переменной, по которой задана сторона"))
        (let* ((pa (pde-quiet (lambda () (sep-laplace-part uv xv yv xs ys xa xb ya yb rules))))
               (pb (pde-quiet (lambda () (sep-laplace-part uv yv xv ys xs ya yb xa xb rules))))
               (parts (filter (lambda (p) p) (list pa pb)))
               (res (sep-assemble-groups parts 0)))
          (if (step-log-enabled?)
              (record-step 'pde-separate "Разделение переменных"
                           (string-append "u = X(" (to-string xv) ")·Y(" (to-string yv) "): суперпозиция задач с одной неоднородной стороной; "
                                          "X″ + λX = 0 с однородными условиями, Y″ − λY = 0 — через sinh")
                           eq (car res) 'main))
          (append res (list #f)))))))

; ---------- вход ----------

(define (sep-dispatch eq uv cls pc dom opts)
  (let ((pat (pde-field cls :pattern)))
    (cond ((or (equal? pat 'heat) (equal? pat 'wave)) (sep-evolution eq uv cls pc dom opts))
          ((equal? pat 'laplace) (sep-laplace eq uv cls pc dom opts))
          (else (sep-fail "образец уравнения не поддержан разделением переменных (тепло, волна, Лаплас)")))))

(define (sep-unknown cls msg)
  (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'none 'none :class cls :comment msg))

; (sep-run eq uv cls pc dom opts) → pde-solution
(define (sep-run eq uv cls pc dom opts)
  (let ((r (try (sep-dispatch eq uv cls pc dom opts)
                (lambda (e)
                  (let ((dd (error-data e)))
                    (if (and (pair? dd) (equal? (car dd) 'sep-fail))
                        (list 'sep-failed (cadr dd))
                        (list 'sep-failed (string-append "разделение переменных: " (error-message e)))))))))
    (if (equal? (car r) 'sep-failed)
        (sep-unknown cls (cadr r))
        (let* ((u (car uv))
               (rhs (car r)) (sol (list '= uv rhs)))
          (pde-solution 'series (list sol) '() (nth r 1) (nth r 2) (nth r 3) '() 'ok 'separation 'none
                        :class cls :comment "ряд по собственным функциям задачи Штурма–Лиувилля" :sl (nth r 4))))))

; ---------- сертификат ряда ----------

(define (sep-sum? e) (and (pair? e) (equal? (car e) 'sum) (= (length e) 5) (equal? (nth e 4) 'inf)))

; выражение → (части-без-ряда ряды), ряд — (член n от)
(define (sep-split-sums e)
  (cond ((sep-sum? e) (list '() (list (list (nth e 1) (nth e 2) (nth e 3)))))
        ((and (pair? e) (equal? (car e) '+))
         (foldl (lambda (acc z)
                  (let ((r (sep-split-sums z)))
                    (list (append (car acc) (car r)) (append (cadr acc) (cadr r)))))
                (list '() '()) (cdr e)))
        ((and (pair? e) (equal? (car e) '*) (any? sep-sum? (cdr e)))
         (let ((sums (filter sep-sum? (cdr e))) (others (filter (lambda (z) (not (sep-sum? z))) (cdr e))))
           (if (and (= (length sums) 1) (every? (lambda (z) (not (pde-has? z 'sum))) others))
               (let ((s (car sums)))
                 (list '() (list (list (simplify (cons '* (cons (nth s 1) others))) (nth s 2) (nth s 3)))))
               (sep-fail "ряд внутри сложного выражения"))))
        ((pde-has? e 'sum) (sep-fail "ряд внутри сложного выражения"))
        (else (list (list e) '()))))

; piecewise-коэффициенты, не зависящие от переменных задачи, → символы sepcN: (выражение . ((символ . piecewise) …))
(define (sep-abs-pw e vars)
  (let ((acc '()))
    (letrec ((walk (lambda (z)
                     (cond ((not (pair? z)) z)
                           ((and (equal? (car z) 'piecewise) (pde-free-of? z vars))
                            (let ((s (string->symbol (string-append "sepc" (to-string (length acc))))))
                              (set! acc (append acc (list (cons s z))))
                              s))
                           (else (map walk z))))))
      (let ((r (walk e))) (cons r acc)))))

; ---------- численные интегралы и значения ----------

(define (sep-simpson fn lo hi M)
  (let ((h (/ (- hi lo) M)))
    (let loop ((i 0) (s 0.0))
      (if (> i M)
          (* s (/ h 3))
          (let ((v (fn (+ lo (* i h)))))
            (if (not v)
                #f
                (loop (+ i 1) (+ s (* (cond ((or (= i 0) (= i M)) 1) ((= (modulo i 2) 1) 4) (else 2)) v)))))))))

; головы корней → числа (каждая голова считается один раз)
(define (sep-heads-num e)
  (let ((h (make-hash)))
    (letrec ((walk (lambda (z)
                     (cond ((not (pair? z)) z)
                           ((and (member? (car z) '(eigen-root bessel-zero)) (= (length z) 3))
                            (let ((c (hash-ref h z 'none)))
                              (if (equal? c 'none)
                                  (let ((v (sl-heads-num z))) (hash-set! h z v) v)
                                  c)))
                           (else (map walk z))))))
      (walk e))))

; функция z → число из выражения (числа вместо параметров, n = k, piecewise по n вычислен)
(define (sep-num-fn expr z rules idx k backs)
  (let ((e (sl-try (lambda ()
                     (sep-heads-num (subst (if idx (cons (list idx k) rules) rules)
                                          (let ((b (if (null? backs) expr (subst (map (lambda (p) (list (car p) (cdr p))) backs) expr))))
                                            (if idx (sep-eval-pw b idx k) b))))))))
    (and e (sl-eq-fn e z))))

; значение выражения в точке z0 (с выбором ветви piecewise по параметрам)
(define (sep-point-value expr z z0 rules)
  (let ((e (sl-try (lambda () (sep-resolve (subst rules expr) z z0 '())))))
    (and e (let ((v (sl-try (lambda () (eval-num (subst (list (list z z0)) e)))))) (and (sl-fin? v) v)))))

; Rs — список (λ (k) функция-или-#f); сумма их значений при данном k как функция z
(define (sep-sum-fn Rs k)
  (let ((fs (map (lambda (r) (r k)) Rs)))
    (if (any? (lambda (f) (not f)) fs)
        (lambda (v) #f)
        (lambda (v)
          (let loop ((l fs) (acc 0.0))
            (if (null? l)
                acc
                (let ((x ((car l) v))) (and x (loop (cdr l) (+ acc x))))))))))

; ⟨target, R_k⟩ = ⟨R_k, R_k⟩, k = k0 … k0 + K − 1: #t | #f
(define (sep-proj-check target Rs z lo hi rules k0 K)
  (let ((pieces (sep-pieces target z lo hi rules)))
    (let loop ((i 0))
      (if (= i K)
          (sep-complete-check target pieces Rs z lo hi rules k0)
          (let* ((k (+ k0 i))
                 (rf (sep-sum-fn Rs k))
                 (jk (sep-simpson (lambda (v) (let ((r (rf v))) (and r (* r r)))) (pde-num lo rules) (pde-num hi rules) 400))
                 (ik (let ploop ((ps pieces) (acc 0.0))
                       (if (null? ps)
                           acc
                           (let* ((g (nth (car ps) 2))
                                  (gf (sl-eq-fn (sl-try (lambda () (subst rules g))) z))
                                  (v (sep-simpson (lambda (w) (let ((a (gf w)) (b (rf w))) (and a b (* a b))))
                                                  (pde-num (nth (car ps) 0) rules) (pde-num (nth (car ps) 1) rules) 400)))
                             (and v (ploop (cdr ps) (+ acc v))))))))
            (cond ((not (and jk ik)) 'unknown)
                  ((> (abs (- ik jk)) (* 1e-6 (+ 1 (abs jk)))) #f)
                  (else (loop (+ i 1)))))))))

; полнота (аналог равенства Парсеваля): ‖target‖² − Σ_{k<24} ‖R_k‖² — хвост ряда (оценка 2·24·max J последних шести членов);
; заметно больше — в данных есть то, чего ряд не несёт (лишний член, пропущенная мода): #f; средне — unknown
(define (sep-complete-check target pieces Rs z lo hi rules k0)
  (let* ((Kc 24)
         (nlo (pde-num lo rules)) (nhi (pde-num hi rules))
         (t2 (let ploop ((ps pieces) (acc 0.0))
               (if (null? ps)
                   acc
                   (let* ((gf (sl-eq-fn (sl-try (lambda () (subst rules (nth (car ps) 2)))) z))
                          (v (sep-simpson (lambda (w) (let ((a (gf w))) (and a (* a a))))
                                          (pde-num (nth (car ps) 0) rules) (pde-num (nth (car ps) 1) rules) 200)))
                     (and v (ploop (cdr ps) (+ acc v)))))))
         (js (map (lambda (i)
                    (let ((rf (sep-sum-fn Rs (+ k0 i))))
                      (sep-simpson (lambda (v) (let ((r (rf v))) (and r (* r r)))) nlo nhi 200)))
                  (range Kc))))
    (if (or (not t2) (any? (lambda (j) (not j)) js))
        'unknown
        (let* ((s (apply + js))
               (d (- t2 s))
               (tail (* 2 Kc (apply max (map (lambda (i) (nth js i)) (drop (range Kc) 18)))))
               (eps (* 1e-6 (+ t2 1e-12))))
          (cond ((< d (- 0 (+ eps (* 1e-3 t2)))) #f)
                ((<= d (+ tail eps)) #t)
                ((> d (+ (* 10 tail) (* 1e-3 t2) eps)) #f)
                (else 'unknown))))))

; частичная сумма N членов в трёх точках против цели: #t | #f | unknown
(define (sep-partial-check target Rs z lo hi rules k0 N dom)
  (let ((table (map (lambda (i) (map (lambda (r) (r (+ k0 i))) Rs)) (range (+ (- N k0) 1)))))
    (let loop ((j 0))
      (if (= j 3)
          #t
          (let* ((z0 (pde-point z 0 dom rules (+ j 1)))
                 (tv (sep-point-value target z z0 rules))
                 (sv (let kloop ((l table) (acc 0.0))
                       (if (null? l)
                           acc
                           (let ((vs (map (lambda (f) (and f (f z0))) (car l))))
                             (if (any? (lambda (v) (not v)) vs) #f (kloop (cdr l) (+ acc (apply + vs)))))))))
            (cond ((not (and tv sv)) 'unknown)
                  ((> (abs (- sv tv)) (* 0.3 (+ 1 (abs tv)))) #f)
                  ((> (abs (- sv tv)) (* 0.08 (+ 1 (abs tv)))) 'unknown)
                  (else (loop (+ j 1)))))))))

; остаток общего члена → #t | numeric | #f | unknown: точно (целое n) или в пробных точках умеренного размера
; (параметры ≈ 1, переменные кроме x ≈ 0,03 — экспонента затухания не обнуляется), n = 1, 2, 3
(define (sep-verdict z x dom idx)
  (if (sl-exact-zero? z idx)
      #t
      (let ((z1 (sl-defs (simplify z))))
        (let loop ((k 0) (zeros 0) (bad #f))
          (if (= k 3)
              (cond (bad #f) ((> zeros 0) 'numeric) (else 'unknown))
              (let* ((syms (filter (lambda (s) (not (or (equal? s idx) (equal? s x))))
                                   (sl-syms z1 dom)))
                     (prules (map2 (lambda (s j)
                                     (list s (if (sep-dom-entry dom s) (* 0.03 (+ 1 k)) (+ 1.1 (* 0.37 j) (* 0.13 k)))))
                                   syms (range (length syms))))
                     (rules (cons (list x (pde-point x 0 dom prules (+ k 1))) prules))
                     (v (sl-num z1 (cons (list idx (+ k 1)) rules))))
                (cond ((not v) (loop (+ k 1) zeros bad))
                      ((> (abs v) 1e-9) (loop (+ k 1) zeros #t))
                      (else (loop (+ k 1) (+ zeros 1) bad)))))))))

; ---------- проверка условия на ряд ----------

; значение условия c для выражения e (однородная часть: правая часть не вычитается, у периодического — вычитается образ)
(define (sep-cond-hom c uv e)
  (let* ((rhs (cadddr c)) (lhs (pde-at (pde-subst (cadr c) uv e) (caddr c))))
    (if (sep-ucall? rhs uv)
        (let ((l (sep-lift-rhs rhs uv)))
          (simplify (list '- lhs (pde-at (pde-subst (car l) uv e) (cdr l)))))
        (simplify lhs))))

(define (sep-dom-entry dom z)
  (let ((d (filter (lambda (e) (equal? (car e) z)) dom))) (if (null? d) #f (car d))))

; → список (вид вердикт): exact — точные части, num — численные
(define (sep-cert-cond c uv dom sums rest rules)
  (let* ((vars (cdr uv)) (bs (caddr c)) (rhs (cadddr c))
         (rem (filter (lambda (v) (not (member? v (map car bs)))) vars))
         (per? (sep-ucall? rhs uv)))
    (if (not (= (length rem) 1))
        (list (list 'exact 'unknown))
        (let* ((z (car rem)) (de (sep-dom-entry dom z))
               (target (simplify (list '- (if per? 0 rhs) (sep-cond-hom c uv rest))))
               (rs (map (lambda (s)
                          (let* ((ab (sep-abs-pw (car s) vars)) (T1 (car ab)) (R (sep-cond-hom c uv T1)))
                            (list R (cdr ab) (cadr s) (caddr s) (sep-verdict R z dom (cadr s)))))
                        sums))
               (nz (filter (lambda (r) (not (member? (nth r 4) '(#t numeric)))) rs)))
          (if (null? nz)
              (list (list 'exact (let ((zv (if (every? (lambda (r) (equal? (nth r 4) #t)) rs) #t 'numeric))
                                       (tv (pde-verdict (lambda (repl) target) '() vars dom)))
                                   (cond ((equal? tv #f) #f)
                                         ((equal? tv 'unknown) 'unknown)
                                         ((and (equal? zv #t) (equal? tv #t)) #t)
                                         (else 'numeric)))))
              (let* ((lo (and de (cadr de))) (hi (and de (caddr de)))
                     (fin? (and de (number? (pde-bound lo rules)) (number? (pde-bound hi rules))))
                     (Rk (map (lambda (r)
                                (let ((ex (car r)) (backs (nth r 1)) (idx (nth r 2)))
                                  (lambda (k) (sep-num-fn ex z rules idx k backs))))
                              nz))
                     (k0 (nth (car nz) 3))
                     (pv (if fin? (sep-proj-check target Rk z lo hi rules k0 5) #t))
                     (sv (if de (sep-partial-check target Rk z lo hi rules k0 30 dom) 'unknown))
                     (multi? (> (length nz) 1)))
                (list (list 'num (cond ((equal? pv #t) 'numeric) ((and (equal? pv #f) (not multi?)) #f) (else 'unknown)))
                      (list 'num (cond ((equal? sv #t) 'numeric) (else sv))))))))))

; ---------- уравнение ----------

; уравнение с источником (E[0] ≠ 0): остаток по проекциям и точкам; без источника — точно по члену
(define (sep-cert-equation neq uv dom sums rest rules)
  (let* ((vars (cdr uv)) (b0 (pde-subst neq uv 0))
         (E (lambda (e) (pde-subst neq uv e))))
    (if (pde-zero? b0)
        (cons (list 'exact (pde-verdict (lambda (repl) (E rest)) '() vars dom))
              (map (lambda (s)
                     (let* ((T1 (car (sep-abs-pw (car s) vars)))
                            (z (let ((f (filter (lambda (v) (let ((d (sep-dom-entry dom v)))
                                                              (and d (number? (pde-bound (cadr d) rules)) (number? (pde-bound (caddr d) rules)))))
                                                vars)))
                                 (if (null? f) (car vars) (car f)))))
                       (list 'exact (sep-verdict (simplify (list '- (E T1) b0)) z dom (cadr s)))))
                   sums))
        (let* ((z (let ((f (filter (lambda (v) (let ((d (sep-dom-entry dom v)))
                                                  (and d (number? (pde-bound (cadr d) rules)) (number? (pde-bound (caddr d) rules)))))
                                    vars)))
                    (if (null? f) #f (car f))))
               (o (filter (lambda (v) (not (equal? v z))) vars)))
          (if (or (not z) (not (= (length o) 1)))
              (list (list 'exact 'unknown))
              (let* ((de (sep-dom-entry dom z))
                     (osample (pde-point (car o) 1 dom rules 1))
                     (rules2 (cons (list (car o) osample) rules))
                     (target (simplify (list '- (E rest))))
                     (ab (map (lambda (s) (sep-abs-pw (car s) vars)) sums))
                     (Rk (map2 (lambda (s a)
                                 (let ((ex (simplify (list '- (E (car a)) b0))) (backs (cdr a)) (idx (cadr s)))
                                   (lambda (k) (sep-num-fn ex z rules2 idx k backs))))
                               sums ab))
                     (tg2 (subst (list (list (car o) osample)) target))
                     (pv (sep-proj-check tg2 Rk z (cadr de) (caddr de) rules (nth (car sums) 2) 5))
                     (sv (sep-partial-check tg2 Rk z (cadr de) (caddr de) rules (nth (car sums) 2) 30 dom)))
                (list (list 'num (cond ((equal? pv #t) 'numeric) ((equal? pv #f) #f) (else 'unknown)))
                      (list 'num (cond ((equal? sv #t) 'numeric) (else sv))))))))))

; ---------- итог ----------

(define (sep-combine tags)
  (let ((vs (map cadr tags)))
    (cond ((member? #f vs) #f)
          ((member? 'unknown vs) 'unknown)
          ((every? (lambda (tg) (equal? (cadr tg) #t)) tags) #t)
          ((every? (lambda (tg) (or (equal? (car tg) 'num) (equal? (cadr tg) #t))) tags) 'partial)
          (else 'numeric))))

; → (вердикт остаток ((условие вердикт) …)) для ответа-ряда (sum …) в pdsolve-check
(define (sep-series-parts eq rhs uv pc dom conds)
  (let ((r (try
            (let* ((vars (cdr uv))
                   (sp (sep-split-sums rhs))
                   (rest (simplify (cons '+ (car sp))))
                   (sums (cadr sp))
                   (neq (pde-normalize (pde-prep eq uv)))
                   (bound (append (map cadr sums) (map sl-head-var (sl-collect-heads rhs 'eigen-root '()))))
                   (rules (let ((all (sep-params (append (list neq rhs) (filter (lambda (z) z) (map (lambda (c) (and c (cadddr c))) pc))) vars dom)))
                            (filter (lambda (r) (not (member? (car r) bound))) all))))
              (if (null? sums)
                  (sep-fail "в ответе нет ряда")
                  (pde-quiet
                   (lambda ()
                     (let* ((eqt (sep-cert-equation neq uv dom sums rest rules))
                            (ct (map (lambda (c) (sep-cert-cond c uv dom sums rest rules)) pc)))
                       (list (sep-combine (append eqt (append-map (lambda (z) z) ct)))
                             #f
                             (map2 list conds (map sep-combine ct))))))))
            (lambda (e) (list 'unknown #f '())))))
    r))

; ---------- результат с проверкой и частичной суммой ----------

(define (sep-with-check sep v sol)
  (pde-solution (pde-field sep :type) (list sol) '() (pde-field sep :eigen) (pde-field sep :term) (pde-field sep :coefficients)
                '() 'ok 'separation v :class (pde-field sep :class) :comment (pde-field sep :comment)
                :sl (pde-field sep :sl) :partial (pde-field sep :partial)))

; Σ_{n=1}^{N} вместо (sum …): частичная сумма
(define (sep-truncate rhs N)
  (let* ((sp (sep-split-sums rhs))
         (parts (append (car sp) (map (lambda (s) (sep-partial (car s) (cadr s) (caddr s) N)) (cadr sp)))))
    (simplify (cons '+ parts))))

; область для проверки: недостающие переменные — отрезок из задачи Штурма–Лиувилля, время — [0, ∞)
(define (sep-dom-complete dom uv sep)
  (let ((sl (pde-field sep :sl)))
    (append dom
            (if sl
                (append-map (lambda (v)
                              (cond ((sep-dom-entry dom v) '())
                                    ((equal? v (pde-field sl :var)) (list (list v (car (pde-field sl :domain)) (cadr (pde-field sl :domain)))))
                                    (else (list (list v 0 'inf)))))
                            (cdr uv))
                '()))))

(define (sep-certify sep eq uv conds dom0 opts)
  (let* ((dom (sep-dom-complete dom0 uv sep))
         (sol (car (pde-solutions sep)))
         (det (apply pdsolve-check-detail (append (list eq sol uv) conds (if (null? dom) '() (list :domain dom)))))
         (v (car det))
         (n (pde-opt opts :terms #f)))
    (cond ((equal? v #f)
           (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'none 'none :class (pde-field sep :class)
                         :comment "ряд построен, но самопроверка не прошла: ответ не выдаётся"))
          (else
           (sep-with-check sep v (if n (list '= uv (sep-truncate (caddr sol) n)) sol))))))

(pde-hooks 'put 'separation sep-run)
(pde-hooks 'put 'separation-certify sep-certify)
(pde-hooks 'put 'series-check sep-series-parts)

; (pde-separate уравнение (u x t) [условия] [:domain …] [:terms N]) — разделение переменных без диспетчера
(define (pde-separate eq uv &rest args)
  (let* ((vars (cdr uv)) (sp (pde-split-args args vars))
         (conds (car sp)) (dom (cadr sp)) (opts (nth sp 2))
         (cls (apply pde-classify (append (list eq uv) conds (if (null? dom) '() (list :domain dom))))))
    (sep-run eq uv cls (pde-parse-conds conds uv) dom opts)))
