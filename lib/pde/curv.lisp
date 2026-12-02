; curv.lisp — УрЧП в круге, шаре и цилиндре разделением переменных (шаг PDE.6)
; Уравнение сопоставляется с оператором Лапласа–Бельтрами (curvilinear.lisp): N = a·u_t + b·Δ_g u, Δ_g — для полярных (r φ),
; сферических (r θ φ, осесимметрично (r θ)) и цилиндрических (r z) координат, где u не зависит от «лишнего» азимута.
; 1) Лаплас в круге r < R и вне круга (ограниченное при r → ∞): данные u(R, φ) = f(φ) — многочлен Фурье: замкнуто
;    Σ cₙ (r/R)ⁿ cos/sin nφ; иначе интеграл Пуассона (ответ-интеграл, сертификат partial).
; 2) Лаплас в шаре и вне шара: данные — многочлен от cos θ (разложение по Лежандру) или сумма Y_l^m: u = Σ c (r/R)^l Y,
;    вне шара (R/r)^{l+1}; условие на бесконечности u − F → 0 (F — гармоническая «внешняя» часть, например −E r cos θ)
;    даёт u = F + (спадающая часть с данными f − F|_R).
; 3) Тепло в круге u_t = kΔu, u(R,t) = 0, u(r,0) = f(r): Σ cₙ J₀(jₙ r/R) e^{−k jₙ² t/R²}, jₙ = bessel-zero(0, n);
;    cₙ — проекция с весом r: замкнуто для многочлена по r² (рекуррентность ∫ x^{2k+1} J₀(jx) dx при J₀(j) = 0), иначе интеграл.
; 4) Лаплас в конечном цилиндре (осесимметрично): u(R,z) = 0, u(r,0) = f₀, u(r,H) = f_H: Σ J₀(jₙ r/R)·(aₙ sh(jₙ(H−z)/R) + bₙ sh(jₙ z/R))/sh(jₙH/R).
; Сертификат: pdsolve-check (замкнутый ответ — подстановка; ответ-интеграл и ряды Бесселя — partial: уравнение, условия на r = R,
; проекции данных и полнота). Метод подключается через pde-hooks (curvilinear, bessel-series-check, periodic-check, complex-split).
(module pde
  (export pde-curvilinear))

; ---------- геометрия и сопоставление уравнения ----------

(define (pdc-r? v) (member? v '(r rho)))

; список геометрий (вид метрика координаты-оператора) по переменным неизвестной
(define (pdc-geoms vars)
  (cond ((and (= (length vars) 2) (pdc-r? (car vars)))
         (let ((b (cadr vars)))
           (cond ((member? b '(theta θ th))
                  (list (list 'sphere-axi 'spherical (list (car vars) b 'pdc_ph))
                        (list 'disc 'polar vars)))
                 ((member? b '(phi φ ph)) (list (list 'disc 'polar vars)))
                 ((equal? b 't) (list (list 'disc-heat 'polar (list (car vars) 'pdc_ph))))
                 ((equal? b 'z) (list (list 'cyl-axi 'cylindrical (list (car vars) 'pdc_ph b))))
                 (else '()))))
        ((and (= (length vars) 3) (pdc-r? (car vars)) (member? (cadr vars) '(theta θ th)) (member? (caddr vars) '(phi φ ph)))
         (list (list 'sphere 'spherical vars)))
        (else '())))

; → (a b): N = b·Δu + a·u_t (тепло) / b·Δu, либо #f
(define (pdc-match eq uv g)
  (let* ((vars (cdr uv)) (n (length vars)) (kind (car g))
         (tn (ch-table eq uv))
         (tl (ch-table (list '= (laplace-beltrami uv (nth g 1) (nth g 2)) 0) uv))
         (N (car tn)) (L (car tl))
         (lrr (pde-c2 (nth tl 4) n 0 0)) (nrr (pde-c2 (nth tn 4) n 0 0)))
    (if (or (pde-zero? lrr) (pde-zero? nrr))
        #f
        (let* ((b (simplify (list '/ nrr lrr)))
               (heat? (equal? kind 'disc-heat))
               (a (if heat? (pde-c1 (nth tn 4) n 1) 0)))
          (if (and heat? (pde-zero? a))
              #f
              (let ((resid (simplify (expand (list '- N (list '+ (list '* b L)
                                                              (if heat? (list '* a (list 'diff uv (cadr vars))) 0)))))))
                (if (and (pde-zero? resid) (pde-free-of? (list a b) vars)) (list a b) #f)))))))

; ---------- условия ----------

; (dirichlet far at bounded) — по списку разобранных условий; rv — радиальная переменная
(define (pdc-split-conds pc uv rv)
  (let loop ((l pc) (dir '()) (far '()) (at '()) (bnd '()))
    (cond ((null? l) (list (reverse dir) (reverse far) (reverse at) (reverse bnd)))
          ((not (car l)) (loop (cdr l) dir far at bnd))
          ((equal? (car (car l)) 'bounded) (loop (cdr l) dir far at (cons (car l) bnd)))
          (else
           (let* ((c (car l)) (ex (cadr c)) (bs (caddr c)) (rhs (cadddr c)))
             (cond ((and (equal? ex uv) (= (length bs) 1) (equal? (car (car bs)) rv) (not (pde-inf-sign (cadr (car bs)))))
                    (loop (cdr l) (cons c dir) far at bnd))
                   ((and (= (length bs) 1) (equal? (car (car bs)) rv) (equal? (pde-inf-sign (cadr (car bs))) 1) (pde-has? ex uv))
                    (loop (cdr l) dir (cons c far) at bnd))
                   ((equal? ex uv) (loop (cdr l) dir far (cons c at) bnd))
                   (else (ch-fail "условие не разобрано: поддержаны u(R, …) = f, u → F при r → ∞ и ограниченность"))))))))

(define (pdc-region dom rv R)
  (let ((ent (pdt-dom-entry dom rv)))
    (cond ((not ent) #f)
          ((and (pde-zero? (cadr ent)) (pde-zero? (simplify (list '- (caddr ent) R)))) 'interior)
          ((and (equal? (pde-inf-sign (caddr ent)) 1) (pde-zero? (simplify (list '- (cadr ent) R)))) 'exterior)
          (else 'other))))

; far-условие: (= (at (+ (u …) G) (= r inf)) 0) → F = −G (u → F); иначе #f
(define (pdc-far-field c uv)
  (let* ((ex (cadr c)) (rhs (cadddr c)) (g (simplify (pde-replace ex uv 0)))
         (rest (simplify (list '- ex (list '+ uv g)))))
    (cond ((not (pde-zero? rhs)) (ch-fail "условие на бесконечности: u − F → 0 (правая часть 0)"))
          ((not (pde-zero? rest)) (ch-fail "условие на бесконечности: u + G → 0 с коэффициентом 1 при u"))
          (else (simplify (list '* -1 g))))))

(define (pdc-harmonic? F g)
  (pde-zero? (laplace-beltrami F (nth g 1) (nth g 2))))

; ---------- общий итог: проверка и выдача ----------

(define (pdc-finish eq uv cls ans conds dom2 extra opts type phrase)
  (let* ((args (append conds extra (list :domain dom2)))
         (det (pde-quiet (lambda () (pde-check-parts eq ans uv args))))
         (v (car det))
         (n (pde-opt opts :terms #f)))
    (cond ((equal? v #f) (ch-fail "ответ построен, но самопроверка не прошла: ответ не выдаётся"))
          ((not (member? v '(#t numeric partial))) (ch-fail "ответ построен, но проверить его подстановкой не удалось: ответ не выдаётся"))
          (else
           (begin
             (if (step-log-enabled?) (pdc-record phrase eq ans))
             (pde-solution type (list (if (and n (pair? (caddr ans)) (equal? (car (caddr ans)) 'sum))
                                          (list '= uv (sep-truncate (caddr ans) n))
                                          ans))
                           '() '() '() '() '() 'ok 'separation-curvilinear v :class cls :conditions (vref ch-notes 0)))))))

; литеральные record-step (сканер StepDict видит только их)
(define (pdc-record phrase eq ans)
  (cond ((equal? phrase 'disc)
         (record-step 'pde-curvilinear "Разделение переменных в криволинейных координатах"
                      "Круг: u = R(r)Φ(φ), Φ = cos nφ, sin nφ; r²R″ + rR′ − n²R = 0, R = rⁿ (внутри) или r⁻ⁿ (вне); коэффициенты — по данным на окружности"
                      eq ans 'main))
        ((equal? phrase 'poisson)
         (record-step 'pde-curvilinear "Разделение переменных в криволинейных координатах"
                      "Круг, общие данные: ряд Σ rⁿ(aₙ cos nφ + bₙ sin nφ) сворачивается в интеграл Пуассона u = (1/2π)∫ f(s)(R² − r²)/(R² − 2rR cos(φ − s) + r²) ds"
                      eq ans 'main))
        ((equal? phrase 'ball)
         (record-step 'pde-curvilinear "Разделение переменных в криволинейных координатах"
                      "Шар: u = R(r)Y(θ,φ), Y — Лежандр P_l(cos θ) или Y_l^m; r²R″ + 2rR′ − l(l+1)R = 0, R = r^l (внутри) или r^{−l−1} (вне); на бесконечности u → F"
                      eq ans 'main))
        ((equal? phrase 'heat)
         (record-step 'pde-curvilinear "Разделение переменных в криволинейных координатах"
                      "Тепло в круге: u = R(r)T(t), R″ + R′/r + λR = 0 с R(R₀) = 0 и ограниченностью: R = J₀(jₙ r/R₀), jₙ — нули J₀; T = e^{−k jₙ² t/R₀²}; коэффициенты — проекции начальных данных с весом r"
                      eq ans 'main))
        (else
         (record-step 'pde-curvilinear "Разделение переменных в криволинейных координатах"
                      "Цилиндр: u = J₀(jₙ r/R)·Z(z), Z″ = (jₙ/R)² Z, Z = sh(jₙ z/R), sh(jₙ(H − z)/R); коэффициенты — проекции данных на торцах с весом r"
                      eq ans 'main))))

; ---------- круг ----------

; (c kind n) по слагаемым многочлена Фурье по x; #f — не разобрано
(define (pdc-trig-term t x)
  (let* ((fs (pdt-factors t))
         (dep (filter (lambda (z) (pde-has? z x)) fs))
         (c (pdt-prod (filter (lambda (z) (not (pde-has? z x))) fs))))
    (cond ((null? dep) (list c 'cos 0))
          ((and (null? (cdr dep)) (pair? (car dep)) (= (length (car dep)) 2) (member? (car (car dep)) '(cos sin)))
           (let ((n (pdc-mult (cadr (car dep)) x)))
             (and n (list c (car (car dep)) n))))
          (else #f))))

(define (pdc-mult X x)
  (cond ((equal? X x) 1)
        ((and (pair? X) (equal? (car X) '*) (= (length X) 3) (integer? (cadr X)) (> (cadr X) 0) (equal? (caddr X) x)) (cadr X))
        (else #f)))

; sin² X → (1 − cos 2X)/2, cos² X → (1 + cos 2X)/2 (понижение степени перед разбором по гармоникам)
(define (pdc-power-reduce e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) '^) (equal? (caddr e) 2) (pair? (cadr e)) (= (length (cadr e)) 2) (member? (car (cadr e)) '(sin cos)))
         (list '* 1/2 (list (if (equal? (car (cadr e)) 'sin) '- '+) 1 (list 'cos (list '* 2 (cadr (cadr e)))))))
        (else (map pdc-power-reduce e))))

(define (pdc-trig-terms f0 x)
  (let loop ((l (pdt-terms (pdc-power-reduce f0))) (acc '()))
    (if (null? l)
        (reverse acc)
        (let ((p (pdc-trig-term (car l) x)))
          (and p (loop (cdr l) (cons p acc)))))))

(define (pdc-radial region rv R n)
  (cond ((= n 0) 1)
        ((equal? region 'interior) (list '^ (list '/ rv R) n))
        (else (list '^ (list '/ R rv) n))))

(define (pdc-disc-series terms region rv R tv)
  (simplify (cons '+ (map (lambda (t)
                            (let ((c (car t)) (k (cadr t)) (n (caddr t)))
                              (list '* c (pdc-radial region rv R n) (if (= n 0) 1 (list k (list '* n tv))))))
                          terms))))

(define (pdc-poisson-integral f region rv tv R)
  (let* ((s 'pdc_s)
         (fs (simplify (pde-replace f tv s)))
         (num (if (equal? region 'interior) (list '- (list '^ R 2) (list '^ rv 2)) (list '- (list '^ rv 2) (list '^ R 2))))
         (den (list '+ (list '^ R 2) (list '* -2 rv R (list 'cos (list '- tv s))) (list '^ rv 2))))
    (list 'integrate (list '* (list '/ 1 (list '* 2 'pi)) fs (list '/ num den)) s 0 (list '* 2 'pi))))

(define (pdc-disc eq uv cls pc dom opts conds g)
  (let* ((vars (cdr uv)) (rv (car vars)) (tv (cadr vars))
         (cs (pdc-split-conds pc uv rv)) (dir (car cs)) (far (cadr cs)) (at (caddr cs)) (bnd (cadddr cs)))
    (cond ((not (and (= (length dir) 1) (null? at))) (ch-fail "круг: нужно одно условие на окружности u(R, φ) = f(φ)"))
          ((> (length far) 1) (ch-fail "круг: одно условие на бесконечности"))
          (else
           (let* ((R (cadr (car (caddr (car dir))))) (f (cadddr (car dir)))
                  (region0 (pdc-region dom rv R))
                  (region (cond ((pair? far) 'exterior) (region0 region0) (else #f)))
                  (F (if (pair? far) (pdc-far-field (car far) uv) 0)))
             (cond ((not region) (ch-fail "круг: укажите область — (r 0 R) внутри или (r R inf) вне круга"))
                   ((equal? region 'other) (ch-fail "круг: область должна быть r < R или r > R"))
                   ((and (pair? far) (equal? region0 'interior)) (ch-fail "условие на бесконечности задано для внутренности круга"))
                   ((not (pdc-harmonic? F g)) (ch-fail "условие на бесконечности: F должно быть гармонической функцией"))
                   (else
                    (let* ((fr (simplify (list '- f (simplify (pde-replace F rv R)))))
                           (terms (pdc-trig-terms fr tv))
                           (dom2 (if (pdt-dom-entry dom rv) dom
                                     (cons (if (equal? region 'interior) (list rv 0 R) (list rv R 'inf)) dom)))
                           (extra (cond ((pair? far) (if (null? bnd) '() '()))
                                        ((equal? region 'interior) (if (null? bnd) (list (list 'bounded uv (list '= rv 0))) '()))
                                        (else '()))))
                      (if (equal? region 'exterior)
                          (if (null? far) (ch-note! (list 'pde-bounded uv) "pde: решение вне круга ищется ограниченным при r → ∞") #t)
                          #t)
                      (cond (terms
                             (pdc-finish eq uv cls (list '= uv (simplify (list '+ F (pdc-disc-series terms region rv R tv))))
                                         conds dom2 extra opts 'closed 'disc))
                            ((pde-zero? F)
                             (pdc-finish eq uv cls (list '= uv (pdc-poisson-integral fr region rv tv R))
                                         conds dom2 '() opts 'integral 'poisson))
                            (else (ch-fail "круг: данные не многочлен Фурье, а F ≠ 0 — интеграл Пуассона не строится")))))))))))

; ---------- шар ----------

; замена θ → x в многочлене от cos θ (sin² → 1 − x²); иначе ошибка
(define (pdc-cos-poly e th x)
  (cond ((equal? e th) (ch-fail "шар: данные не многочлен от cos θ"))
        ((not (pair? e)) e)
        ((and (equal? (car e) 'cos) (equal? (cadr e) th)) x)
        ((and (equal? (car e) 'sin) (equal? (cadr e) th)) (ch-fail "шар: данные не многочлен от cos θ"))
        ((and (equal? (car e) '^) (pair? (cadr e)) (equal? (car (cadr e)) 'sin) (equal? (cadr (cadr e)) th)
              (integer? (caddr e)) (> (caddr e) 0) (= (remainder (caddr e) 2) 0))
         (list '^ (list '- 1 (list '^ x 2)) (/ (caddr e) 2)))
        (else (map (lambda (z) (pdc-cos-poly z th x)) e))))

; (c l m) по слагаемому c·Y_l^m(θ, φ); #f — иначе
(define (pdc-y-term t th ph)
  (let* ((fs (pdt-factors t))
         (dep (filter (lambda (z) (or (pde-has? z th) (pde-has? z ph))) fs))
         (c (pdt-prod (filter (lambda (z) (not (or (pde-has? z th) (pde-has? z ph)))) fs))))
    (and (= (length dep) 1) (pair? (car dep)) (equal? (car (car dep)) 'spherical-y) (= (length (car dep)) 5)
         (integer? (nth (car dep) 1)) (integer? (nth (car dep) 2)) (>= (nth (car dep) 1) 0)
         (<= (abs (nth (car dep) 2)) (nth (car dep) 1))
         (equal? (nth (car dep) 3) th) (equal? (nth (car dep) 4) ph)
         (list c (nth (car dep) 1) (nth (car dep) 2)))))

(define (pdc-ball-radial region rv R l)
  (if (equal? region 'interior) (list '^ (list '/ rv R) l) (list '^ (list '/ R rv) (+ l 1))))

; ряд по Лежандру: данные g — выражение от θ без φ
(define (pdc-legendre-series g th rv R region)
  (let* ((x 'pdc_x)
         (gx (try (simplify (expand (pdc-cos-poly g th x))) (lambda (e) #f))))
    (cond ((not gx) #f)
          ((pde-zero? gx) 0)
          ((not (polynomial? gx x)) #f)
          (else
           (let ((deg (apply max (map car (pdc-poly-coefs gx x)))))
             (simplify
              (cons '+ (map (lambda (l)
                              (let* ((p (legendre-p l x))
                                     (c (simplify (list '* (/ (+ (* 2 l) 1) 2) (integrate (simplify (expand (list '* gx p))) x -1 1)))))
                                (list '* c (pdc-ball-radial region rv R l) (legendre-p l (list 'cos th)))))
                            (range (+ deg 1))))))))))

(define (pdc-y-series terms rv R region th ph)
  (simplify (cons '+ (map (lambda (t) (list '* (car t) (pdc-ball-radial region rv R (cadr t))
                                            (list 'spherical-y (cadr t) (caddr t) th ph)))
                          terms))))

(define (pdc-ball eq uv cls pc dom opts conds g)
  (let* ((vars (cdr uv)) (rv (car vars)) (th (cadr vars)) (ph (if (= (length vars) 3) (caddr vars) 'pdc_ph))
         (cs (pdc-split-conds pc uv rv)) (dir (car cs)) (far (cadr cs)) (at (caddr cs)) (bnd (cadddr cs)))
    (cond ((not (and (= (length dir) 1) (null? at))) (ch-fail "шар: нужно одно условие на сфере u(R, θ, φ) = f"))
          ((> (length far) 1) (ch-fail "шар: одно условие на бесконечности"))
          (else
           (let* ((R (cadr (car (caddr (car dir))))) (f (cadddr (car dir)))
                  (region0 (pdc-region dom rv R))
                  (region (cond ((pair? far) 'exterior) (region0 region0) (else #f)))
                  (F (if (pair? far) (pdc-far-field (car far) uv) 0)))
             (cond ((not region) (ch-fail "шар: укажите область — (r 0 R) внутри или (r R inf) вне шара"))
                   ((equal? region 'other) (ch-fail "шар: область должна быть r < R или r > R"))
                   ((and (pair? far) (equal? region0 'interior)) (ch-fail "условие на бесконечности задано для внутренности шара"))
                   ((not (pdc-harmonic? F g)) (ch-fail "условие на бесконечности: F должно быть гармонической функцией"))
                   (else
                    (let* ((fr (simplify (list '- f (simplify (pde-replace F rv R)))))
                           (yt (let loop ((l (pdt-terms fr)) (acc '()))
                                 (if (null? l) (reverse acc)
                                     (let ((p (pdc-y-term (car l) th ph))) (and p (loop (cdr l) (cons p acc)))))))
                           (axi (and (not (pde-has? fr ph)) (not yt)))
                           (ser (cond ((and yt (not (pde-zero? fr))) (pdc-y-series yt rv R region th ph))
                                      ((pde-zero? fr) 0)
                                      (axi (pdc-legendre-series fr th rv R region))
                                      (else #f)))
                           (dom2 (if (pdt-dom-entry dom rv) dom
                                     (cons (if (equal? region 'interior) (list rv 0 R) (list rv R 'inf)) dom)))
                           (extra (if (and (equal? region 'interior) (null? bnd)) (list (list 'bounded uv (list '= rv 0))) '())))
                      (if (and (equal? region 'exterior) (null? far))
                          (ch-note! (list 'pde-bounded uv) "pde: решение вне шара ищется ограниченным (спадающим) при r → ∞")
                          #t)
                      (if (not ser)
                          (ch-fail "шар: данные — многочлен от cos θ или сумма c·Y_l^m(θ, φ); иное не разобрано")
                          (pdc-finish eq uv cls (list '= uv (simplify (list '+ F ser))) conds dom2 extra opts 'closed 'ball))))))))))

; ---------- проверка с комплексными Y_l^m ----------

(define (pdc-expand-y e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'spherical-y) (= (length e) 5) (integer? (nth e 1)) (integer? (nth e 2)))
         (apply spherical-y (cdr e)))
        (else (map pdc-expand-y e))))

; exp(i·X) → cos X (re) или sin X (im)
(define (pdc-reim e part)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'exp) (= (length e) 2) (pde-has? (cadr e) '%i))
         (let ((x (simplify (list '/ (cadr e) '%i))))
           (if (pde-has? x '%i) e (list (if (equal? part 're) 'cos 'sin) x))))
        (else (map (lambda (z) (pdc-reim z part)) e))))

(define (pdc-map-eqs args f)
  (map (lambda (a) (if (and (pde-eqn? a) (not (pde-keyword? a)))
                       (list '= (cadr a) (f (caddr a)))
                       a))
       args))

; → (вердикт остаток ((условие вердикт) …)): ответ и данные разложены на вещественную и мнимую части
(define (pdc-complex-check eq sol uv args)
  (let* ((s1 (pdc-expand-y sol)) (a1 (pdc-map-eqs args pdc-expand-y)))
    (if (not (pde-has? s1 '%i))
        (pde-check-parts eq s1 uv a1)
        (let* ((re (pde-check-parts eq (pdc-reim s1 're) uv (pdc-map-eqs a1 (lambda (z) (pdc-reim z 're)))))
               (im (pde-check-parts eq (pdc-reim s1 'im) uv (pdc-map-eqs a1 (lambda (z) (pdc-reim z 'im))))))
          (list (pde-combine (list (car re) (car im))) (cadr re)
                (map2 (lambda (p q) (list (car p) (pde-combine (list (cadr p) (cadr q))))) (caddr re) (caddr im)))))))

; ---------- интеграл Пуассона: сертификат ----------

; ∫ H ds по периоду [x0 − π, x0 + π] при значениях rules; ядро заостряется вблизи s = x0
(define (pdc-quad H sv rules x0)
  (let* ((H0 (subst rules H))
         (h (lambda (s) (let ((v (eval-num (subst (list (list sv s)) H0)))) (if (number? v) v (error "quad: не число")))))
         (pv 3.141592653589793) (d 0.4)
         (pts (list (- x0 pv) (- x0 d) (+ x0 d) (+ x0 pv)))
         (pieces (list (cons (nth pts 0) (nth pts 1)) (cons (nth pts 1) (nth pts 2)) (cons (nth pts 2) (nth pts 3)))))
    (foldl (lambda (acc p)
             (let ((whole (pdt-gl h (car p) (cdr p))))
               (+ acc (pdt-adapt h (car p) (cdr p) whole 1e-10 9))))
           0.0 pieces)))

(define (pdc-cond-periodic c H sv uv heads dom)
  (cond
    ((not c) 'unknown)
    ((not (and (equal? (car c) 'eq) (equal? (cadr c) uv) (= (length (caddr c)) 1))) 'unknown)
    (else
     (let* ((b (car (caddr c))) (v (car b)) (rhs (cadddr c)) (vars (cdr uv))
            (ent (pdt-dom-entry dom v))
            ; граница области: сторона приближения к точке условия (символьное сравнение — радиус R — параметр)
            (dir (if (and ent (pde-zero? (simplify (list '- (caddr ent) (cadr b))))) -1 1))
            (tv (car (filter (lambda (z) (not (equal? z v))) vars))))
       (if #f
           'unknown
           (let loop ((k 0) (zeros 0) (bad #f))
             (if (= k 2)
                 (cond (bad #f) ((> zeros 0) 'numeric) (else 'unknown))
                 (let* ((syms (pde-union (const-free-syms (list '+ H rhs)) (pde-dom-syms dom)))
                        (base (filter (lambda (r) (not (equal? (car r) sv))) (pde-sample-rules syms vars dom k)))
                        (v0 (pde-num (cadr b) base))
                        (rules-at (lambda (eps) (cons (list v (+ v0 (* eps dir)))
                                                      (filter (lambda (r) (not (equal? (car r) v))) base))))
                        (Hr (pde-test-subst H heads k)) (fr (pde-test-subst rhs heads k))
                        (x0 (cadr (assoc tv base)))
                        (tg (pde-num fr (rules-at 0.0)))
                        (r-at (lambda (eps) (let ((u (try (pdc-quad Hr sv (rules-at eps) x0) (lambda (er) #f))))
                                              (and u tg (abs (- u tg))))))
                        (r1 (r-at 0.05)) (r2 (r-at 0.005)))
                   (cond ((not (and r1 r2)) (loop (+ k 1) zeros bad))
                         ((and (<= r2 (+ (* 0.3 r1) 1e-7)) (< r2 (* 0.05 (+ 1 (abs tg))))) (loop (+ k 1) (+ zeros 1) bad))
                         ((and (> r2 (* 0.02 (+ 1 (abs tg)))) (> r2 (* 0.5 r1))) (loop (+ k 1) zeros #t))
                         (else (loop (+ k 1) zeros bad)))))))))))

; → (вердикт остаток ((условие вердикт) …)) для (integrate H s 0 2π)
(define (pdc-periodic-parts eq rhs uv pc dom conds)
  (try
   (let* ((vars (cdr uv)) (H (nth rhs 1)) (sv (nth rhs 2))
          (neq (pde-normalize (pde-prep eq uv)))
          (heads (foldl (lambda (a z) (pde-heads z a uv)) '() (list neq H)))
          (pc1 (filter (lambda (c) (not (and c (equal? (car c) 'bounded)))) pc)))
     (pde-quiet
      (lambda ()
        (let* ((ev (pde-verdict (lambda (repl) (pde-subst (repl neq) uv (repl H))) heads vars dom))
               (rs (map (lambda (c) (pdc-cond-periodic c H sv uv heads dom)) pc1)))
          (list (pdt-integral-combine ev rs) #f
                (map2 list (filter (lambda (c) (not (and (pair? c) (equal? (car c) 'bounded)))) conds) rs))))))
   (lambda (er) (list 'unknown #f '()))))

; ---------- ряды по функциям Бесселя ----------

; коэффициенты многочлена по x: список (степень . коэффициент) или #f
(define (pdc-poly-coefs f x)
  (let loop ((ts (pdt-terms f)) (acc '()))
    (if (null? ts)
        acc
        (let* ((fs (pdt-factors (car ts)))
               (dep (filter (lambda (z) (pde-has? z x)) fs))
               (c (pdt-prod (filter (lambda (z) (not (pde-has? z x))) fs)))
               (p (cond ((null? dep) 0)
                        ((and (null? (cdr dep)) (equal? (car dep) x)) 1)
                        ((and (null? (cdr dep)) (pair? (car dep)) (equal? (car (car dep)) '^) (equal? (cadr (car dep)) x)
                              (integer? (caddr (car dep))) (> (caddr (car dep)) 0)) (caddr (car dep)))
                        (else #f))))
          (and p (loop (cdr ts) (let ((old (assoc p acc)))
                                  (if old
                                      (map (lambda (q) (if (equal? (car q) p) (cons p (simplify (list '+ (cdr q) c))) q)) acc)
                                      (cons (cons p c) acc)))))))))

; Q_m(j): ∫₀¹ x^m J₀(jx) dx = J₁(j)·Q_m(j) при J₀(j) = 0, m нечётное: Q₁ = 1/j, Q_m = 1/j − ((m−1)/j)² Q_{m−2}
(define (pdc-q m j)
  (if (= m 1)
      (list '^ j -1)
      (list '+ (list '^ j -1) (list '* -1 (list '^ (- m 1) 2) (list '^ j -2) (pdc-q (- m 2) j)))))

; c_n = (2/J₁(jₙ)²) ∫₀¹ x f(R x) J₀(jₙ x) dx, f — выражение от rv; замкнуто для многочлена по rv²
(define (pdc-bessel-coef f rv R n)
  (let* ((jn (list 'bessel-zero 0 n)) (j1 (list 'bessel-j 1 jn))
         (cs (and (not (pde-zero? f)) (pdc-poly-coefs (simplify (expand f)) rv))))
    (cond ((pde-zero? f) 0)
          ((and cs (every? (lambda (p) (= (remainder (car p) 2) 0)) cs))
           (simplify (list '* 2 (list '^ j1 -1)
                           (cons '+ (map (lambda (p) (list '* (cdr p) (list '^ R (car p)) (pdc-q (+ (car p) 1) jn))) cs)))))
          (else
           (let ((x 'pdc_x))
             (list '* 2 (list '^ j1 -2)
                   (list 'integrate (list '* x (pde-replace f rv (list '* R x)) (list 'bessel-j 0 (list '* jn x))) x 0 1)))))))

(define (pdc-j0 n rv R) (list 'bessel-j 0 (list '* (list 'bessel-zero 0 n) rv (list '^ R -1))))

(define (pdc-heat eq uv cls pc dom opts conds g ab)
  (let* ((vars (cdr uv)) (rv (car vars)) (tv (cadr vars))
         (cs (pdc-split-conds pc uv rv)) (dir (car cs)) (far (cadr cs)) (at (caddr cs))
         (a (car ab)) (b (cadr ab)) (k (simplify (list '/ (list '* -1 b) a))))
    (cond ((not (and (= (length dir) 1) (= (length at) 1) (null? far))) (ch-fail "тепло в круге: условия u(R, t) = 0 и u(r, 0) = f(r)"))
          ((not (pde-zero? (cadddr (car dir)))) (ch-fail "тепло в круге: поддержано однородное u(R, t) = 0"))
          ((not (and (= (length (caddr (car at))) 1) (equal? (car (car (caddr (car at)))) tv) (pde-zero? (cadr (car (caddr (car at)))))))
           (ch-fail "тепло в круге: начальное условие u(r, 0) = f(r)"))
          (else
           (let* ((R (cadr (car (caddr (car dir))))) (f (cadddr (car at)))
                  (ent (pdt-dom-entry dom rv)))
             (cond ((and ent (not (equal? (pdc-region dom rv R) 'interior))) (ch-fail "тепло в круге: область r ∈ [0, R]"))
                   ((pde-has? f tv) (ch-fail "начальные данные зависят от t"))
                   (else
                    (begin
                      (if (number? k) (if (> k 0) #t (ch-fail "коэффициент температуропроводности должен быть положительным"))
                          (ch-note! (list 'pde-positive k) "pde: коэффициент считается положительным"))
                      (ch-note! (list 'pde-bounded uv) "pde: решение ограничено при r → 0 (J₀)")
                      (let* ((n 'n) (jn (list 'bessel-zero 0 n))
                             (c (pdc-bessel-coef f rv R n))
                             (term (list '* c (pdc-j0 n rv R) (list 'exp (list '* -1 k (list '^ jn 2) tv (list '^ R -2)))))
                             (ans (list '= uv (if (pde-zero? c) 0 (list 'sum term n 1 'inf))))
                             (dom2 (append (if ent '() (list (list rv 0 R))) (if (pdt-dom-entry dom tv) '() (list (list tv 0 'inf))) dom))
                             (extra (list (list 'bounded uv (list '= rv 0)))))
                        (pdc-finish eq uv cls ans conds dom2 extra opts 'series 'heat))))))))))

(define (pdc-cyl eq uv cls pc dom opts conds g)
  (let* ((vars (cdr uv)) (rv (car vars)) (zv (cadr vars))
         (cs (pdc-split-conds pc uv rv)) (dir (car cs)) (far (cadr cs)) (at (caddr cs)))
    (cond ((not (and (= (length dir) 1) (null? far) (= (length at) 2)))
           (ch-fail "цилиндр: условия u(R, z) = 0 и данные на обоих торцах u(r, 0), u(r, H)"))
          ((not (pde-zero? (cadddr (car dir)))) (ch-fail "цилиндр: поддержано однородное u(R, z) = 0 на боковой поверхности"))
          (else
           (let* ((R (cadr (car (caddr (car dir)))))
                  (face (lambda (c) (and (= (length (caddr c)) 1) (equal? (car (car (caddr c))) zv) (cadr (car (caddr c))))))
                  (z1 (face (car at))) (z2 (face (cadr at))))
             (if (not (and z1 z2))
                 (ch-fail "цилиндр: данные заданы на торцах z = 0 и z = H")
                 (let* ((lo? (pde-zero? z1))
                        (c0 (if lo? (car at) (cadr at))) (cH (if lo? (cadr at) (car at)))
                        (H (if lo? z2 z1)))
                   (if (or (not (pde-zero? (cadr (car (caddr c0))))) (pde-zero? H))
                       (ch-fail "цилиндр: торцы z = 0 и z = H (H ≠ 0)")
                       (let* ((n 'n) (jn (list 'bessel-zero 0 n))
                              (a (pdc-bessel-coef (cadddr c0) rv R n)) (b (pdc-bessel-coef (cadddr cH) rv R n))
                              (num (simplify (list '+
                                                   (if (pde-zero? a) 0 (list '* a (list 'sinh (list '* jn (list '- H zv) (list '^ R -1)))))
                                                   (if (pde-zero? b) 0 (list '* b (list 'sinh (list '* jn zv (list '^ R -1))))))))
                              (term (list '* (pdc-j0 n rv R) num (list '^ (list 'sinh (list '* jn H (list '^ R -1))) -1)))
                              (ans (list '= uv (if (and (pde-zero? a) (pde-zero? b)) 0 (list 'sum term n 1 'inf))))
                              (dom2 (append (if (pdt-dom-entry dom rv) '() (list (list rv 0 R)))
                                            (if (pdt-dom-entry dom zv) '() (list (list zv 0 H))) dom))
                              (extra (list (list 'bounded uv (list '= rv 0)))))
                         (ch-note! (list 'pde-positive R) "pde: радиус и высота положительны")
                         (pdc-finish eq uv cls ans conds dom2 extra opts 'series 'cylinder))))))))))

; ---------- сертификат ряда по Бесселю ----------

(define (pdc-combine vs)
  (cond ((member? #f vs) #f)
        ((member? 'unknown vs) 'unknown)
        (else 'partial)))

(define (pdc-fn expr rv)
  (lambda (r) (let ((v (try (eval-num (subst (list (list rv r)) expr)) (lambda (e) #f)))) (and (number? v) v))))

; остаток уравнения для членов n = 1, 2, 3 в двух наборах точек: numeric | #f | unknown
(define (pdc-bessel-equation neq uv term nn dom)
  (let ((vars (cdr uv)))
    (let loop ((k 1) (j 0) (zeros 0))
      (if (> k 3)
          (if (> zeros 0) 'numeric 'unknown)
          (let* ((tk (subst (list (list nn k)) term))
                 (z (try (pde-subst neq uv tk) (lambda (e) #f))))
            (if (not z)
                (loop (+ k 1) j zeros)
                (let* ((syms (pde-union (const-free-syms (list '+ z tk)) (pde-dom-syms dom)))
                       (rules (pde-sample-rules syms vars dom (modulo (+ k j) 3)))
                       (v (try (eval-num (subst rules (sep-heads-num z))) (lambda (e) 'none)))
                       (tv (try (eval-num (subst rules (sep-heads-num tk))) (lambda (e) 'none))))
                  (cond ((not (and (number? v) (number? tv))) (loop (+ k 1) j zeros))
                        ((> (abs v) (* 1e-7 (+ 1 (abs tv)))) #f)
                        (else (loop (+ k 1) j (+ zeros 1)))))))))))

; условие u = 0 на r = R: точно (множитель J₀(j_n) в члене) или численно
(define (pdc-bessel-wall term nn rv Rv rhs uv dom)
  (if (not (pde-zero? rhs))
      'unknown
      (let* ((e (simplify (subst (list (list rv Rv)) term))))
        (if (pde-has? e (list 'bessel-j 0 (list 'bessel-zero 0 nn)))
            #t
            (let loop ((k 1) (zeros 0))
              (if (> k 4)
                  (if (> zeros 0) 'numeric 'unknown)
                  (let* ((tk (subst (list (list nn k)) e))
                         (syms (pde-union (const-free-syms tk) (pde-dom-syms dom)))
                         (rules (pde-sample-rules syms (cdr uv) dom k))
                         (v (try (eval-num (subst rules (sep-heads-num tk))) (lambda (x) 'none))))
                    (cond ((not (number? v)) (loop (+ k 1) zeros))
                          ((> (abs v) 1e-8) #f)
                          (else (loop (+ k 1) (+ zeros 1)))))))))))

; интегралы коэффициентов, не зависящие от переменных задачи, → один символ (для проверки уравнения и условия на стенке
; значение коэффициента не важно: он множитель)
(define (pdc-sym-integrals e vars)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'integrate) (not (any? (lambda (v) (pde-has? e v)) vars))) 'pdc_c)
        (else (map (lambda (z) (pdc-sym-integrals z vars)) e))))

; (integrate тело x a b) с числовыми границами → число (Симпсон, 400 шагов)
(define (pdc-num-integral e)
  (let ((lo (pde-num (nth e 3) '())) (hi (pde-num (nth e 4) '())))
    (and lo hi
         (sep-simpson (lambda (s) (let ((v (try (eval-num (subst (list (list (nth e 2) s)) (nth e 1))) (lambda (er) #f))))
                                    (and (number? v) v)))
                      lo hi 400))))

; интегралы коэффициентов (без r) заменяются числами — один раз на член, а не в каждой точке
(define (pdc-freeze e rv)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'integrate) (not (pde-has? e rv)))
         (let ((v (pdc-num-integral e))) (if (number? v) v e)))
        (else (map (lambda (z) (pdc-freeze z rv)) e))))

; проекция данных на J₀(jₖ r/R) с весом r и полнота: #t | #f | unknown
(define (pdc-bessel-proj term nn c uv dom)
  (let* ((vars (cdr uv)) (rv (car vars)) (b (car (caddr c))) (v (car b)) (data (cadddr c))
         (heads (pde-heads data '() uv)))
    (let vloop ((var 0))
      (if (= var (if (null? heads) 1 2))
          #t
          (let* ((dt (pde-test-subst data heads var))
                 (syms (pde-union (const-free-syms (list '+ term dt (cadr b))) (pde-dom-syms dom)))
                 (syms1 (filter (lambda (s) (and (not (equal? s nn)) (not (equal? s 'pdc_x)))) syms))
                 (rules (pde-sample-rules syms1 vars dom var))
                 (Rn (pde-num (let ((ent (pdt-dom-entry dom rv))) (caddr ent)) rules))
                 (val (pde-num (cadr b) rules)))
            (if (not (and Rn val))
                'unknown
                (let* ((Kc 10) (M 100) (h (/ (* 1.0 Rn) M))
                       (grid (map (lambda (i) (* i h)) (range (+ M 1))))
                       (vals (lambda (g) (let ((l (map g grid))) (and (every? (lambda (x) x) l) l))))
                       (simp (lambda (l) (pdc-simpson l h)))
                       (wr (lambda (l) (map2 (lambda (r x) (* r x)) grid l)))
                       (fv (vals (pdc-fn (subst (filter (lambda (r) (not (equal? (car r) rv))) rules) dt) rv)))
                       (s2 (and fv (simp (map2 (lambda (r x) (* r x x)) grid fv))))
                       ; член k: числа вместо голов bessel-zero (один раз), интегралы коэффициента — числа, значения на сетке
                       (tk (lambda (k) (vals (pdc-fn (pdc-freeze (sep-heads-num (subst (cons (list v val) (filter (lambda (r) (and (not (equal? (car r) rv)) (not (equal? (car r) v)))) rules))
                                                                                       (subst (list (list nn k)) (pde-test-subst term heads var))))
                                                                 rv)
                                                     rv))))
                       (jk (lambda (k) (let ((jz (eval-num (list 'bessel-zero 0 k))))
                                         (vals (pdc-fn (list 'bessel-j 0 (list '* jz rv (/ 1.0 Rn))) rv)))))
                       (res (if (not s2)
                                (list 'unknown 0)
                                (let kloop ((k 1) (sumn 0.0))
                                  (if (> k Kc)
                                      (list 'done sumn)
                                      (let* ((T (tk k)) (J (jk k)))
                                        (if (not (and T J))
                                            (list 'unknown 0)
                                            (let ((ip (simp (wr (map2 (lambda (a bb) (* a bb)) fv J))))
                                                  (it (simp (wr (map2 (lambda (a bb) (* a bb)) T J))))
                                                  (nt (simp (wr (map2 (lambda (a bb) (* a bb)) T T)))))
                                              (cond ((and (<= k 5) (> (abs (- ip it)) (* 1e-5 (+ 1 (abs ip))))) (list 'bad 0))
                                                    (else (kloop (+ k 1) (+ sumn nt))))))))))))
                  (cond ((equal? (car res) 'unknown) 'unknown)
                        ((equal? (car res) 'bad) #f)
                        (else
                         (let ((rem (- s2 (cadr res))))
                           (cond ((< rem (- 0 (* 1e-3 (+ s2 1e-12)))) #f)
                                 ((<= rem (+ (* 0.2 s2) 1e-9)) (vloop (+ var 1)))
                                 (else 'unknown))))))))))))

; Симпсон по значениям на равномерной сетке с шагом h (чётное число интервалов)
(define (pdc-simpson l h)
  (let ((n (- (length l) 1)))
    (* (/ h 3)
       (let loop ((xs l) (i 0) (s 0.0))
         (if (null? xs)
             s
             (loop (cdr xs) (+ i 1)
                   (+ s (* (cond ((or (= i 0) (= i n)) 1) ((= (modulo i 2) 1) 4) (else 2)) (car xs)))))))))

; ограниченность при r → 0: в члене нет Y_ν и отрицательных степеней r
(define (pdc-bessel-bounded term rv)
  (cond ((pde-has? term 'bessel-y) #f)
        ((pde-has? term (list '^ rv -1)) 'unknown)
        (else #t)))

; → (вердикт остаток ((условие вердикт) …)) для ответа (sum член n 1 inf)
(define (pdc-bessel-parts eq rhs uv pc dom conds)
  (try
   (let* ((vars (cdr uv)) (rv (car vars))
          (ok? (and (pair? rhs) (equal? (car rhs) 'sum) (= (length rhs) 5) (equal? (nth rhs 3) 1) (equal? (nth rhs 4) 'inf)))
          (term0 (and ok? (nth rhs 1))) (nn (and ok? (nth rhs 2)))
          (term (and ok? (pdc-sym-integrals term0 vars)))
          (neq (pde-normalize (pde-prep eq uv))))
     (if (not ok?)
         (list 'unknown #f '())
         (pde-quiet
          (lambda ()
            (let* ((ev (pdc-bessel-equation neq uv term nn dom))
                   (rs (map (lambda (c)
                              (cond ((not c) 'unknown)
                                    ((equal? (car c) 'bounded) (pdc-bessel-bounded term rv))
                                    ((not (equal? (cadr c) uv)) 'unknown)
                                    ((and (= (length (caddr c)) 1) (equal? (car (car (caddr c))) rv))
                                     (pdc-bessel-wall term nn rv (cadr (car (caddr c))) (cadddr c) uv dom))
                                    ((= (length (caddr c)) 1) (pdc-bessel-proj term0 nn c uv dom))
                                    (else 'unknown)))
                            pc)))
              (list (pdc-combine (cons ev rs)) #f (map2 list conds rs)))))))
   (lambda (er) (list 'unknown #f '()))))

; ---------- вход ----------

(define (pdc-run eq uv cls pc dom opts conds)
  (vset! ch-notes 0 '())
  (let* ((vars (cdr uv))
         (m (let loop ((gs (pdc-geoms vars)))
              (if (null? gs)
                  #f
                  (let ((r (try (pdc-match eq uv (car gs)) (lambda (e) #f))))
                    (if r (cons (car gs) r) (loop (cdr gs))))))))
    (if (not m)
        #f
        (let* ((g (car m)) (kind (car g)) (ab (cdr m)))
          (cond ((equal? kind 'disc) (pdc-disc eq uv cls pc dom opts conds g))
                ((member? kind '(sphere sphere-axi)) (pdc-ball eq uv cls pc dom opts conds g))
                ((equal? kind 'disc-heat) (pdc-heat eq uv cls pc dom opts conds g ab))
                (else (pdc-cyl eq uv cls pc dom opts conds g)))))))

; (pde-curvilinear eq (u r phi) [условия] [:domain …]) — без диспетчера
(define (pde-curvilinear eq uv &rest args)
  (let* ((p (ch-prepare eq uv args))
         (r (ch-guard (lambda () (pdc-run eq uv (car p) (cadr p) (caddr p) (nth p 3) (nth p 4))))))
    (cond ((not r) (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'separation-curvilinear 'none
                                 :comment "уравнение не сопоставлено с оператором Лапласа в круге, шаре или цилиндре"))
          ((ch-failure? r) (pde-solution 'unknown '() '() '() '() '() '() 'unknown 'separation-curvilinear 'none :comment (cadr r)))
          (else r))))

(pde-hooks 'put 'curvilinear (lambda (eq uv cls pc dom opts conds) (ch-guard (lambda () (pdc-run eq uv cls pc dom opts conds)))))
(pde-hooks 'put 'bessel-series-check pdc-bessel-parts)
(pde-hooks 'put 'periodic-check pdc-periodic-parts)
(pde-hooks 'put 'complex-split pdc-complex-check)
