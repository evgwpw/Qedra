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
                 ((equal? b 't) (list (list 'disc-heat 'polar (list (car vars) 'pdc_ph))
                                      (list 'ball-heat 'spherical (list (car vars) 'pdc_th 'pdc_ph))))
                 ((equal? b 'z) (list (list 'cyl-axi 'cylindrical (list (car vars) 'pdc_ph b))))
                 (else '()))))
        ((and (= (length vars) 3) (pdc-r? (car vars)) (member? (cadr vars) '(phi φ ph)) (equal? (caddr vars) 't))
         (list (list 'disc-heat-phi 'polar (list (car vars) (cadr vars)))))
        ((and (= (length vars) 3) (pdc-r? (car vars)) (member? (cadr vars) '(phi φ ph)) (equal? (caddr vars) 'z))
         (list (list 'cyl 'cylindrical vars)))
        ((and (= (length vars) 3) (pdc-r? (car vars)) (member? (cadr vars) '(theta θ th)) (member? (caddr vars) '(phi φ ph)))
         (list (list 'sphere 'spherical vars)))
        (else '())))

; → (a b): N = b·Δu + a·u_t (тепло) / b·Δu, либо #f
(define (pdc-match eq uv g)
  (let* ((vars (cdr uv)) (n (length vars)) (kind (car g))
         (tn (ch-table eq uv))
         (tl (ch-table (list '= (pde-quiet (lambda () (laplace-beltrami uv (nth g 1) (nth g 2)))) 0) uv))
         (N (car tn)) (L (car tl))
         (lrr (pde-c2 (nth tl 4) n 0 0)) (nrr (pde-c2 (nth tn 4) n 0 0)))
    (if (or (pde-zero? lrr) (pde-zero? nrr))
        #f
        (let* ((b (simplify (list '/ nrr lrr)))
               (heat? (member? kind '(disc-heat disc-heat-phi ball-heat)))
               (ti (if (equal? kind 'disc-heat-phi) 2 1))
               (a (if heat? (pde-c1 (nth tn 4) n ti) 0)))
          (if (and heat? (pde-zero? a))
              #f
              ; источник Пуассона: слагаемое уравнения, не содержащее неизвестной (b·Δu + s = 0 → Δu = −s/b); для тепла не допускается
              (let* ((s0 (if heat? 0 (simplify (subst (map (lambda (s) (list s 0)) (nth tn 2)) (nth tn 3)))))
                     (resid (simplify (expand (list '- N (list '+ (list '* b L) s0
                                                               (if heat? (list '* a (list 'diff uv (nth vars ti))) 0))))))
                     (src (if (pde-zero? s0) 0 (simplify (list '/ (list '* -1 s0) b)))))
                (if (and (pde-zero? resid) (pde-free-of? (list a b) vars)) (list a b src) #f)))))))

; ---------- условия ----------

; (dirichlet far at bounded) — по списку разобранных условий; rv — радиальная переменная
(define (pdc-split-conds pc uv rv)
  (let loop ((l pc) (dir '()) (far '()) (at '()) (bnd '()) (neu '()))
    (cond ((null? l) (list (reverse dir) (reverse far) (reverse at) (reverse bnd) (reverse neu)))
          ((not (car l)) (loop (cdr l) dir far at bnd neu))
          ((equal? (car (car l)) 'bounded) (loop (cdr l) dir far at (cons (car l) bnd) neu))
          (else
           (let* ((c (car l)) (ex (cadr c)) (bs (caddr c)) (rhs (cadddr c)))
             (cond ((and (equal? ex uv) (= (length bs) 1) (equal? (car (car bs)) rv) (not (pde-inf-sign (cadr (car bs)))))
                    (loop (cdr l) (cons c dir) far at bnd neu))
                   ; Нейман: u_r на r = R
                   ((and (equal? ex (list 'diff uv rv)) (= (length bs) 1) (equal? (car (car bs)) rv) (not (pde-inf-sign (cadr (car bs)))))
                    (loop (cdr l) dir far at bnd (cons c neu)))
                   ((and (= (length bs) 1) (equal? (car (car bs)) rv) (equal? (pde-inf-sign (cadr (car bs))) 1) (pde-has? ex uv))
                    (loop (cdr l) dir (cons c far) at bnd neu))
                   ((equal? ex uv) (loop (cdr l) dir far (cons c at) bnd neu))
                   (else (ch-fail "условие не разобрано: поддержаны u(R, …) = f, u_r(R, …) = f, u → F при r → ∞ и ограниченность"))))))))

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
  (pde-zero? (pde-quiet (lambda () (laplace-beltrami F (nth g 1) (nth g 2))))))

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
                           '() '() '() '() (if (pde-has? ans 'C1) '(C1) '()) 'ok 'separation-curvilinear v :class cls :conditions (vref ch-notes 0)))))))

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
        ((equal? phrase 'neumann)
         (record-step 'pde-curvilinear "Разделение переменных в криволинейных координатах"
                      "Круг, Нейман: u_r(R, φ) = f(φ); условие разрешимости — среднее f равно нулю (суммарный поток); u = C + Σ (R/n)(r/R)ⁿ(aₙ cos nφ + bₙ sin nφ), решение до константы"
                      eq ans 'main))
        ((equal? phrase 'neumann-ball)
         (record-step 'pde-curvilinear "Разделение переменных в криволинейных координатах"
                      "Шар, Нейман: u_r(R, θ, φ) = f; условие разрешимости — среднее f по сфере равно нулю; u = C + Σ (R/l)(r/R)^l c_l Y_l (вне шара: −R/(l+1)(R/r)^{l+1}), решение до константы"
                      eq ans 'main))
        ((equal? phrase 'heat-neumann)
         (record-step 'pde-curvilinear "Разделение переменных в криволинейных координатах"
                      "Тепло в круге с теплоизолированной границей: R(r) = J₀(jₙ r/R₀) с J₀′ = −J₁, jₙ — нули J₁ (первый нуль 0 даёт постоянную — среднюю температуру); коэффициенты — проекции с весом r"
                      eq ans 'main))
        ((equal? phrase 'heat-phi)
         (record-step 'pde-curvilinear "Разделение переменных в криволинейных координатах"
                      "Тепло в круге с зависимостью от φ: u = J_m(j_{m,n} r/R)(cos mφ, sin mφ)e^{−k j² t/R²}, j_{m,n} — нули J_m; коэффициенты — проекции начальных данных с весом r, для g = r^m замкнуто: 2R^m/(j J_{m+1}(j))"
                      eq ans 'main))
        ((equal? phrase 'cylinder-m)
         (record-step 'pde-curvilinear "Разделение переменных в криволинейных координатах"
                      "Цилиндр с зависимостью от φ: u = J_m(j_{m,n} r/R)(cos mφ, sin mφ)·Z(z), Z = sh(j(H − z)/R), sh(j z/R); коэффициенты — проекции данных на торцах с весом r"
                      eq ans 'main))
        ((equal? phrase 'heat-ball)
         (record-step 'pde-curvilinear "Разделение переменных в криволинейных координатах"
                      "Тепло в шаре, сферически симметрично: v = r u удовлетворяет теплу на отрезке, v(0) = v(R) = 0; u = (1/r) Σ bₙ sin(nπr/R) e^{−k n²π² t/R²}, bₙ = (2/R)∫ r f sin(nπr/R) dr (j₀(x) = sin x/x)"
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
  (let* ((vars (cdr uv)) (rv (car vars)) (tv (cadr vars)) (src (nth g 3))
         (cs (pdc-split-conds pc uv rv)) (dir (car cs)) (far (cadr cs)) (at (caddr cs)) (bnd (cadddr cs)) (neu (nth cs 4)))
    (cond ((and (= (length neu) 1) (null? dir)) (pdc-disc-neumann eq uv cls pc dom opts conds g cs))
          ((not (and (= (length dir) 1) (null? at) (null? neu))) (ch-fail "круг: нужно одно условие на окружности u(R, φ) = f(φ)"))
          ((> (length far) 1) (ch-fail "круг: одно условие на бесконечности"))
          (else
           (let* ((R (cadr (car (caddr (car dir))))) (f (cadddr (car dir)))
                  (region0 (pdc-region dom rv R))
                  (region (cond ((pair? far) 'exterior) (region0 region0) (else #f)))
                  (F (if (pair? far) (pdc-far-field (car far) uv) 0))
                  (up (cond ((pde-zero? src) 0)
                            ((equal? region 'interior) (pdc-particular src rv tv (car g)))
                            (else (ch-fail "Пуассон: источник поддержан внутри круга/шара (r 0 R)")))))
             (cond ((not region) (ch-fail "круг: укажите область — (r 0 R) внутри или (r R inf) вне круга"))
                   ((equal? region 'other) (ch-fail "круг: область должна быть r < R или r > R"))
                   ((and (pair? far) (equal? region0 'interior)) (ch-fail "условие на бесконечности задано для внутренности круга"))
                   ((not (pdc-harmonic? F g)) (ch-fail "условие на бесконечности: F должно быть гармонической функцией"))
                   (else
                    (let* ((fr (simplify (list '- f (simplify (pde-replace (list '+ F up) rv R)))))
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
                             (pdc-finish eq uv cls (list '= uv (simplify (list '+ F up (pdc-disc-series terms region rv R tv))))
                                         conds dom2 extra opts 'closed 'disc))
                            ((pde-zero? F)
                             (pdc-finish eq uv cls (list '= uv (if (pde-zero? up) (pdc-poisson-integral fr region rv tv R) (list '+ up (pdc-poisson-integral fr region rv tv R))))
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
                                     (c (simplify (list '* (/ (+ (* 2 l) 1) 2) (pdc-int-sym1 (simplify (expand (list '* gx p))) x)))))
                                (list '* c (pdc-ball-radial region rv R l) (legendre-p l (list 'cos th)))))
                            (range (+ deg 1))))))))))

(define (pdc-y-series terms rv R region th ph)
  (simplify (cons '+ (map (lambda (t) (list '* (car t) (pdc-ball-radial region rv R (cadr t))
                                            (list 'spherical-y (cadr t) (caddr t) th ph)))
                          terms))))

; ---------- сфера: многочлен от cos θ, sin θ cos φ, sin θ sin φ (PDE.6b.2) ----------
; Данные — конечная сумма c·cos^a θ·sin^b θ·cos^p φ·sin^q φ. По φ — гармоники (произведение в сумму), по θ — при гармонике m
; множитель sin^m θ·P(cos θ) (b − m чётно, ≥ 0), P раскладывается по Q_l^m = d^m P_l/dx^m (ортогональны с весом (1 − x²)^m):
; u = Σ b_l (r/R)^l sin^m θ Q_l^m(cos θ)·{cos, sin} mφ. Сумма не такого вида (sin θ cos² φ: бесконечный ряд) — #f.

; гармоники: список (вид m коэффициент); умножение на cos φ / sin φ
(define (pdc-hm-add acc kind m c)
  (cond ((and (equal? kind 'sin) (= m 0)) acc)
        ((assoc2 acc kind m) (map (lambda (e) (if (and (equal? (car e) kind) (= (cadr e) m)) (list kind m (+ (caddr e) c)) e)) acc))
        (else (append acc (list (list kind m c))))))

(define (assoc2 l kind m)
  (cond ((null? l) #f)
        ((and (equal? (car (car l)) kind) (= (cadr (car l)) m)) (car l))
        (else (assoc2 (cdr l) kind m))))

(define (pdc-hm-sin acc kind m c)
  (if (< m 0) (pdc-hm-add acc kind (- 0 m) (- 0 c)) (pdc-hm-add acc kind m c)))

(define (pdc-hm-mul hs w)
  (foldl (lambda (acc e)
           (let ((k (car e)) (m (cadr e)) (c (/ (caddr e) 2)))
             (cond ((and (equal? w 'cos) (equal? k 'cos))
                    (pdc-hm-add (pdc-hm-add acc 'cos (+ m 1) c) 'cos (abs (- m 1)) c))
                   ((and (equal? w 'cos) (equal? k 'sin))
                    (pdc-hm-sin (pdc-hm-add acc 'sin (+ m 1) c) 'sin (- m 1) c))
                   ((equal? k 'cos)
                    (pdc-hm-sin (pdc-hm-add acc 'sin (+ m 1) c) 'sin (- m 1) (- 0 c)))
                   (else
                    (pdc-hm-add (pdc-hm-add acc 'cos (abs (- m 1)) c) 'cos (+ m 1) (- 0 c))))))
         '() hs))

(define (pdc-hm-pow hs w n) (if (= n 0) hs (pdc-hm-pow (pdc-hm-mul hs w) w (- n 1))))

; слагаемое → (c a b гармоники) или #f
(define (pdc-sphere-term t th ph)
  (let loop ((fs (pdt-factors t)) (c 1) (a 0) (b 0) (hs (list (list 'cos 0 1))))
    (if (null? fs)
        (list c a b hs)
        (let* ((z (car fs)) (base (if (and (pair? z) (equal? (car z) '^) (integer? (caddr z)) (> (caddr z) 0)) (cadr z) z))
               (n (if (equal? base z) 1 (caddr z))))
          (cond ((not (or (pde-has? z th) (pde-has? z ph))) (loop (cdr fs) (simplify (list '* c z)) a b hs))
                ((equal? base (list 'cos th)) (loop (cdr fs) c (+ a n) b hs))
                ((equal? base (list 'sin th)) (loop (cdr fs) c a (+ b n) hs))
                ((equal? base (list 'cos ph)) (loop (cdr fs) c a b (pdc-hm-pow hs 'cos n)))
                ((equal? base (list 'sin ph)) (loop (cdr fs) c a b (pdc-hm-pow hs 'sin n)))
                ((and (pair? base) (= (length base) 2) (member? (car base) '(cos sin)) (pdc-mult (cadr base) ph) (= n 1)
                      (equal? hs (list (list 'cos 0 1))))
                 (loop (cdr fs) c a b (list (list (car base) (pdc-mult (cadr base) ph) 1))))
                (else #f))))))

(define (pdc-fact n) (if (<= n 1) 1 (* n (pdc-fact (- n 1)))))

; ряд для данных fr: (+ …) или #f
(define (pdc-sphere-poly fr th ph rv R region)
  (let* ((x 'pdc_x)
         (terms (let loop ((l (pdt-terms fr)) (acc '()))
                  (if (null? l) (reverse acc)
                      (let ((p (pdc-sphere-term (car l) th ph))) (and p (loop (cdr l) (cons p acc)))))))
         ; (вид m) → многочлен P(x)
         (groups (and terms
                      (foldl (lambda (acc tm)
                               (and acc
                                    (foldl (lambda (acc2 h)
                                             (let* ((m (cadr h)) (b (nth tm 2)))
                                               (cond ((not acc2) #f)
                                                     ((or (< b m) (= (remainder (- b m) 2) 1)) #f)
                                                     (else
                                                      (let* ((key (list (car h) m))
                                                             (poly (list '* (car tm) (caddr h) (list '^ x (cadr tm))
                                                                         (list '^ (list '- 1 (list '^ x 2)) (/ (- b m) 2))))
                                                             (old (assoc key acc2)))
                                                        (if old
                                                            (map (lambda (e) (if (equal? (car e) key) (cons key (list '+ (cdr e) poly)) e)) acc2)
                                                            (append acc2 (list (cons key poly)))))))))
                                           acc (nth tm 3))))
                             '() terms))))
    (and groups
         (simplify
          (cons '+ (append-map
                    (lambda (g)
                      (let* ((kind (car (car g))) (m (cadr (car g)))
                             (p (simplify (expand (cdr g))))
                             (cs (and (not (pde-zero? p)) (pdc-poly-coefs p x))))
                        (if (not cs)
                            '()
                            (let ((d (apply max (map car cs))))
                              (map (lambda (l)
                                     (let* ((q (let dl ((e (legendre-p l x)) (i 0)) (if (= i m) (simplify (expand e)) (dl (diff x e) (+ i 1)))))
                                            (num (pdc-int-sym1 (simplify (expand (list '* p q (list '^ (list '- 1 (list '^ x 2)) m)))) x))
                                            (bl (simplify (list '* num (/ (* (+ (* 2 l) 1) (pdc-fact (- l m))) (* 2 (pdc-fact (+ l m)))))))
                                            (qc (subst (list (list x (list 'cos th))) q)))
                                       (if (pde-zero? bl)
                                           0
                                           (list '* bl (pdc-ball-radial region rv R l) (list '^ (list 'sin th) m) qc
                                                 (if (= m 0) 1 (list kind (list '* m ph)))))))
                                   (map (lambda (i) (+ m i)) (range (+ d 1))))))))
                    groups))))))

(define (pdc-ball eq uv cls pc dom opts conds g)
  (let* ((vars (cdr uv)) (rv (car vars)) (th (cadr vars)) (tv th) (src (nth g 3)) (ph (if (= (length vars) 3) (caddr vars) 'pdc_ph))
         (cs (pdc-split-conds pc uv rv)) (dir (car cs)) (far (cadr cs)) (at (caddr cs)) (bnd (cadddr cs)) (neu (nth cs 4)))
    (cond ((and (= (length neu) 1) (null? dir)) (pdc-ball-neumann eq uv cls pc dom opts conds g cs))
          ((not (and (= (length dir) 1) (null? at) (null? neu))) (ch-fail "шар: нужно одно условие на сфере u(R, θ, φ) = f"))
          ((> (length far) 1) (ch-fail "шар: одно условие на бесконечности"))
          (else
           (let* ((R (cadr (car (caddr (car dir))))) (f (cadddr (car dir)))
                  (region0 (pdc-region dom rv R))
                  (region (cond ((pair? far) 'exterior) (region0 region0) (else #f)))
                  (F (if (pair? far) (pdc-far-field (car far) uv) 0))
                  (up (cond ((pde-zero? src) 0)
                            ((equal? region 'interior) (pdc-particular src rv tv (car g)))
                            (else (ch-fail "Пуассон: источник поддержан внутри круга/шара (r 0 R)")))))
             (cond ((not region) (ch-fail "шар: укажите область — (r 0 R) внутри или (r R inf) вне шара"))
                   ((equal? region 'other) (ch-fail "шар: область должна быть r < R или r > R"))
                   ((and (pair? far) (equal? region0 'interior)) (ch-fail "условие на бесконечности задано для внутренности шара"))
                   ((not (pdc-harmonic? F g)) (ch-fail "условие на бесконечности: F должно быть гармонической функцией"))
                   (else
                    (let* ((fr (simplify (list '- f (simplify (pde-replace (list '+ F up) rv R)))))
                           (yt (let loop ((l (pdt-terms fr)) (acc '()))
                                 (if (null? l) (reverse acc)
                                     (let ((p (pdc-y-term (car l) th ph))) (and p (loop (cdr l) (cons p acc)))))))
                           (axi (and (not (pde-has? fr ph)) (not yt)))
                           (ser (or (cond ((and yt (not (pde-zero? fr))) (pdc-y-series yt rv R region th ph))
                                          ((pde-zero? fr) 0)
                                          (axi (pdc-legendre-series fr th rv R region))
                                          (else #f))
                                    (pdc-sphere-poly fr th ph rv R region)))
                           (dom2 (if (pdt-dom-entry dom rv) dom
                                     (cons (if (equal? region 'interior) (list rv 0 R) (list rv R 'inf)) dom)))
                           (extra (if (and (equal? region 'interior) (null? bnd)) (list (list 'bounded uv (list '= rv 0))) '())))
                      (if (and (equal? region 'exterior) (null? far))
                          (ch-note! (list 'pde-bounded uv) "pde: решение вне шара ищется ограниченным (спадающим) при r → ∞")
                          #t)
                      (if (not ser)
                          (ch-fail "шар: данные — многочлен от cos θ, sin θ cos φ, sin θ sin φ или сумма c·Y_l^m(θ, φ); иное не разобрано")
                          (pdc-finish eq uv cls (list '= uv (simplify (list '+ F up ser))) conds dom2 extra opts 'closed 'ball))))))))))

; ∫_{−1}^{1} P(x) dx для многочлена по x с символьными коэффициентами (integrate оставляет такой интеграл невычисленным)
(define (pdc-int-sym1 e x)
  (let ((cs (pdc-poly-coefs (simplify (expand e)) x)))
    (if cs
        (simplify (cons '+ (map (lambda (q) (if (= (remainder (car q) 2) 0) (list '* (cdr q) (/ 2 (+ (car q) 1))) 0)) cs)))
        (integrate e x -1 1))))

; ---------- Пуассон: частное решение ----------

; круг: Δu = s, s = Σ c·r^p·{1, cos mφ, sin mφ} → u = c r^{p+2}/((p+2)² − m²)·{…}; шар (радиальный источник): Δu = c r^p → c r^{p+2}/((p+2)(p+3))
(define (pdc-particular s rv tv kind)
  (if (equal? kind 'disc)
      (let ((terms (pdc-trig-terms (simplify (expand s)) tv)))
        (if (not terms) (ch-fail "Пуассон в круге: источник — сумма c·r^p·{1, cos mφ, sin mφ}"))
        (simplify
         (cons '+ (append-map
                   (lambda (t)
                     (let ((cs (pdc-poly-coefs (simplify (car t)) rv)) (m (caddr t)) (k (cadr t)))
                       (if (not cs) (ch-fail "Пуассон в круге: коэффициент источника — степень r"))
                       (map (lambda (q)
                              (let* ((p (car q)) (d (- (* (+ p 2) (+ p 2)) (* m m))))
                                (if (= d 0) (ch-fail "Пуассон в круге: резонанс r^p с гармоникой mφ не поддержан"))
                                (list '* (cdr q) (list '/ (list '^ rv (+ p 2)) d) (if (= m 0) 1 (list k (list '* m tv))))))
                            cs)))
                   terms))))
      (let ((cs (pdc-poly-coefs (simplify (expand s)) rv)))
        (if (or (not cs) (pde-has? s tv)) (ch-fail "Пуассон в шаре: источник — радиальный многочлен по r"))
        (simplify (cons '+ (map (lambda (q) (list '* (cdr q) (list '/ (list '^ rv (+ (car q) 2)) (* (+ (car q) 2) (+ (car q) 3))))) cs))))))

; ---------- Нейман: круг и шар ----------

(define (pdc-inconsistent cls msg)
  (pde-solution 'none '() '() '() '() '() '() 'inconsistent 'separation-curvilinear 'none :class cls :comment msg))

; круг: u_r(R, φ) = f(φ) (данные — многочлен Фурье): внутри Σ c (R/n)(r/R)ⁿ trig(nφ) + C1, вне −c (R/n)(R/r)ⁿ trig(nφ) + C1;
; внутри — условие разрешимости: среднее f равно нулю (иначе inconsistent)
(define (pdc-disc-neumann eq uv cls pc dom opts conds g cs)
  (let* ((vars (cdr uv)) (rv (car vars)) (tv (cadr vars)) (src (nth g 3))
         (neu (nth cs 4)) (far (cadr cs)) (at (caddr cs)) (bnd (cadddr cs)))
    (cond ((or (pair? far) (pair? at)) (ch-fail "круг: условие Неймана u_r(R, φ) = f(φ) — одно, без других условий"))
          ((not (pde-zero? src)) (ch-fail "круг: Пуассон с условием Неймана не поддержан"))
          (else
           (let* ((c (car neu)) (R (cadr (car (caddr c)))) (f (cadddr c))
                  (region (pdc-region dom rv R)))
             (cond ((not region) (ch-fail "круг: укажите область — (r 0 R) внутри или (r R inf) вне круга"))
                   ((equal? region 'other) (ch-fail "круг: область должна быть r < R или r > R"))
                   (else
                    (let ((terms (pdc-trig-terms (simplify f) tv)))
                      (if (not terms) (ch-fail "круг, Нейман: данные — многочлен Фурье по φ"))
                      (let* ((c0 (simplify (cons '+ (map car (filter (lambda (t) (= (caddr t) 0)) terms)))))
                             (rest (filter (lambda (t) (> (caddr t) 0)) terms)))
                        (cond ((and (not (pde-zero? c0)) (number? c0))
                               (pdc-inconsistent cls "условие разрешимости задачи Неймана нарушено: среднее u_r(R, φ) по окружности (суммарный поток) не равно нулю"))
                              ((not (pde-zero? c0)) (ch-fail "круг, Нейман: условие разрешимости (среднее u_r(R, φ) равно нулю) не проверено"))
                              (else
                               (let* ((sgn (if (equal? region 'interior) 1 -1))
                                      (ser (simplify
                                            (cons '+ (map (lambda (t)
                                                            (let ((cf (car t)) (k (cadr t)) (n (caddr t)))
                                                              (list '* sgn cf (list '/ R n) (pdc-radial region rv R n) (list k (list '* n tv)))))
                                                          rest))))
                                      (dom2 (if (pdt-dom-entry dom rv) dom
                                                (cons (if (equal? region 'interior) (list rv 0 R) (list rv R 'inf)) dom)))
                                      (extra (if (and (equal? region 'interior) (null? bnd)) (list (list 'bounded uv (list '= rv 0))) '())))
                                 (ch-note! (list 'pde-up-to-constant 'C1) "pde: задача Неймана — решение определено с точностью до аддитивной постоянной C1")
                                 (if (equal? region 'exterior) (ch-note! (list 'pde-bounded uv) "pde: решение вне круга ищется ограниченным при r → ∞"))
                                 (pdc-finish eq uv cls (list '= uv (simplify (list '+ 'C1 ser))) conds dom2 extra opts 'closed 'neumann)))))))))))))

; список (c l y) для осесимметричных данных: g — многочлен от cos θ → c·P_l(cos θ)
(define (pdc-legendre-list g th)
  (let* ((x 'pdc_x) (gx (try (simplify (expand (pdc-cos-poly g th x))) (lambda (e) #f))))
    (cond ((not gx) #f)
          ((not (polynomial? gx x)) #f)
          (else
           (let ((deg (apply max (map car (pdc-poly-coefs gx x)))))
             (filter (lambda (e) (not (pde-zero? (car e))))
                     (map (lambda (l)
                            (list (simplify (list '* (/ (+ (* 2 l) 1) 2) (pdc-int-sym1 (simplify (expand (list '* gx (legendre-p l x)))) x)))
                                  l (legendre-p l (list 'cos th))))
                          (range (+ deg 1)))))))))

; шар: u_r(R, θ, φ) = f: внутри c (R/l)(r/R)^l Y + C1 (l = 0 — условие разрешимости), вне −c (R/(l+1))(R/r)^{l+1} Y + C1
(define (pdc-ball-neumann eq uv cls pc dom opts conds g cs)
  (let* ((vars (cdr uv)) (rv (car vars)) (th (cadr vars)) (ph (if (= (length vars) 3) (caddr vars) 'pdc_ph)) (src (nth g 3))
         (neu (nth cs 4)) (far (cadr cs)) (at (caddr cs)) (bnd (cadddr cs)))
    (cond ((or (pair? far) (pair? at)) (ch-fail "шар: условие Неймана u_r(R, θ, φ) = f — одно, без других условий"))
          ((not (pde-zero? src)) (ch-fail "шар: Пуассон с условием Неймана не поддержан"))
          (else
           (let* ((c (car neu)) (R (cadr (car (caddr c)))) (f (simplify (cadddr c)))
                  (region (pdc-region dom rv R)))
             (cond ((not region) (ch-fail "шар: укажите область — (r 0 R) внутри или (r R inf) вне шара"))
                   ((equal? region 'other) (ch-fail "шар: область должна быть r < R или r > R"))
                   (else
                    (let* ((yt (let loop ((l (pdt-terms f)) (acc '()))
                                 (if (null? l) (reverse acc)
                                     (let ((p (pdc-y-term (car l) th ph))) (and p (loop (cdr l) (cons p acc)))))))
                           (lst (cond ((pde-zero? f) '())
                                      (yt (map (lambda (p) (list (car p) (cadr p) (list 'spherical-y (cadr p) (caddr p) th ph))) yt))
                                      ((not (pde-has? f ph)) (pdc-legendre-list f th))
                                      (else #f))))
                      (if (not lst) (ch-fail "шар, Нейман: данные — многочлен от cos θ или сумма c·Y_l^m(θ, φ)"))
                      (let* ((c0 (simplify (cons '+ (map car (filter (lambda (e) (= (cadr e) 0)) lst))))))
                        (cond ((and (equal? region 'interior) (not (pde-zero? c0)) (number? c0))
                               (pdc-inconsistent cls "условие разрешимости задачи Неймана нарушено: среднее u_r(R, θ, φ) по сфере (суммарный поток) не равно нулю"))
                              ((and (equal? region 'interior) (not (pde-zero? c0)))
                               (ch-fail "шар, Нейман: условие разрешимости (среднее u_r(R, θ, φ) равно нулю) не проверено"))
                              (else
                               (let* ((ser (simplify
                                            (cons '+ (map (lambda (e)
                                                            (let ((cf (car e)) (l (cadr e)) (y (nth e 2)))
                                                              (if (equal? region 'interior)
                                                                  (if (= l 0) 0 (list '* cf (/ R l) (pdc-ball-radial region rv R l) y))
                                                                  (list '* -1 cf (list '/ R (+ l 1)) (pdc-ball-radial region rv R l) y))))
                                                          lst))))
                                      (dom2 (if (pdt-dom-entry dom rv) dom
                                                (cons (if (equal? region 'interior) (list rv 0 R) (list rv R 'inf)) dom)))
                                      (extra (if (and (equal? region 'interior) (null? bnd)) (list (list 'bounded uv (list '= rv 0))) '())))
                                 (ch-note! (list 'pde-up-to-constant 'C1) "pde: задача Неймана — решение определено с точностью до аддитивной постоянной C1")
                                 (if (equal? region 'exterior) (ch-note! (list 'pde-bounded uv) "pde: решение вне шара ищется ограниченным (спадающим) при r → ∞"))
                                 (pdc-finish eq uv cls (list '= uv (simplify (list '+ 'C1 ser))) conds dom2 extra opts 'closed 'neumann-ball)))))))))))))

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
    (cond ((and (null? dir) (= (length (nth cs 4)) 1) (= (length at) 1) (null? far))
           (pdc-heat-neumann eq uv cls pc dom opts conds g ab cs))
          ((not (and (= (length dir) 1) (= (length at) 1) (null? far))) (ch-fail "тепло в круге: условия u(R, t) = 0 и u(r, 0) = f(r)"))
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

; W_m(j): ∫₀¹ x^m J₀(jx) dx = J₀(j)·W_m(j) при J₁(j) = 0, m нечётное: W₁ = 0, W_m = (m−1)/j² − ((m−1)/j)² W_{m−2}
(define (pdc-w m j)
  (if (= m 1)
      0
      (list '+ (list '/ (- m 1) (list '^ j 2)) (list '* -1 (list '/ (* (- m 1) (- m 1)) (list '^ j 2)) (pdc-w (- m 2) j)))))

; c_n = (2/J₀(jₙ)²) ∫₀¹ x f(Rx) J₀(jₙ x) dx, jₙ = bessel-zero(1, n) (J₀′ = −J₁ = 0); замкнуто для многочлена по r²
(define (pdc-bessel-coef-n f rv R n)
  (let* ((jn (list 'bessel-zero 1 n)) (j0 (list 'bessel-j 0 jn))
         (cs (and (not (pde-zero? f)) (pdc-poly-coefs (simplify (expand f)) rv))))
    (cond ((pde-zero? f) 0)
          ((and cs (every? (lambda (p) (= (remainder (car p) 2) 0)) cs))
           (simplify (list '* 2 (list '^ j0 -1)
                           (cons '+ (map (lambda (p) (list '* (cdr p) (list '^ R (car p)) (pdc-w (+ (car p) 1) jn))) cs)))))
          (else
           (let ((x 'pdc_x))
             (list '* 2 (list '^ j0 -2)
                   (list 'integrate (list '* x (pde-replace f rv (list '* R x)) (list 'bessel-j 0 (list '* jn x))) x 0 1)))))))

; среднее f по кругу: c0 = (2/R²)∫₀^R f r dr
(define (pdc-disc-mean f rv R)
  (let ((cs (pdc-poly-coefs (simplify (expand f)) rv)))
    (if cs
        (simplify (cons '+ (map (lambda (p) (list '* (cdr p) (list '^ R (car p)) (/ 2 (+ (car p) 2)))) cs)))
        (let ((x 'pdc_x))
          (simplify (list '* 2 (list 'integrate (list '* x (pde-replace f rv (list '* R x))) x 0 1)))))))

; тепло в круге, u_r(R, t) = 0: c0 + Σ cₙ J₀(jₙ r/R) e^{−k jₙ² t/R²}, jₙ — нули J₁
(define (pdc-heat-neumann eq uv cls pc dom opts conds g ab cs)
  (let* ((vars (cdr uv)) (rv (car vars)) (tv (cadr vars))
         (neu (nth cs 4)) (at (caddr cs))
         (a (car ab)) (b (cadr ab)) (k (simplify (list '/ (list '* -1 b) a))))
    (cond ((not (pde-zero? (cadddr (car neu)))) (ch-fail "тепло в круге: поддержано однородное u_r(R, t) = 0"))
          ((not (and (= (length (caddr (car at))) 1) (equal? (car (car (caddr (car at)))) tv) (pde-zero? (cadr (car (caddr (car at)))))))
           (ch-fail "тепло в круге: начальное условие u(r, 0) = f(r)"))
          (else
           (let* ((R (cadr (car (caddr (car neu))))) (f (cadddr (car at)))
                  (ent (pdt-dom-entry dom rv)))
             (cond ((and ent (not (equal? (pdc-region dom rv R) 'interior))) (ch-fail "тепло в круге: область r ∈ [0, R]"))
                   ((pde-has? f tv) (ch-fail "начальные данные зависят от t"))
                   (else
                    (begin
                      (if (number? k) (if (> k 0) #t (ch-fail "коэффициент температуропроводности должен быть положительным"))
                          (ch-note! (list 'pde-positive k) "pde: коэффициент считается положительным"))
                      (ch-note! (list 'pde-bounded uv) "pde: решение ограничено при r → 0 (J₀)")
                      (let* ((n 'n) (jn (list 'bessel-zero 1 n))
                             (c0 (pdc-disc-mean f rv R))
                             (c (pdc-bessel-coef-n f rv R n))
                             (term (list '* c (list 'bessel-j 0 (list '* jn rv (list '^ R -1)))
                                         (list 'exp (list '* -1 k (list '^ jn 2) tv (list '^ R -2)))))
                             (ans (list '= uv (let ((s (if (pde-zero? c) 0 (list 'sum term n 1 'inf))))
                                               (cond ((pde-zero? c0) s) ((pde-zero? c) c0) (else (list '+ c0 s))))))
                             (dom2 (append (if ent '() (list (list rv 0 R))) (if (pdt-dom-entry dom tv) '() (list (list tv 0 'inf))) dom))
                             (extra (list (list 'bounded uv (list '= rv 0)))))
                        (pdc-finish eq uv cls ans conds dom2 extra opts 'series 'heat-neumann))))))))))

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
(define (pdc-bessel-proj term nn c uv dom ord)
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
                       (jk (lambda (k) (let ((jz (eval-num (list 'bessel-zero ord k))))
                                         (vals (pdc-fn (list 'bessel-j 0 (list '* jz rv (/ 1.0 Rn))) rv)))))
                       ; нули J₁ (Нейман): постоянная мода ортогональна всем J₀(jₖ r/R) — среднее данных за вычетом постоянной ответа должно быть 0
                       (m0 (and fv (= ord 1) (simp (wr fv))))
                       (res (if (not s2)
                                (list 'unknown 0)
                                (if (and m0 (> (abs m0) (* 1e-6 (+ 1 (abs s2)))))
                                (list 'bad 0)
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
                                                    (else (kloop (+ k 1) (+ sumn nt)))))))))))))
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
(define (pdc-sum? e) (and (pair? e) (equal? (car e) 'sum) (= (length e) 5) (equal? (nth e 3) 1) (equal? (nth e 4) 'inf)))

; порядок нулей Бесселя в члене: (bessel-zero ν n) → ν (0 — J₀, Дирихле; 1 — нули J₁, Нейман)
(define (pdc-zero-order e)
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) 'bessel-zero) (= (length e) 3)) (cadr e))
        (else (let loop ((l e)) (cond ((null? l) #f) ((pdc-zero-order (car l)) (pdc-zero-order (car l))) (else (loop (cdr l))))))))

; ответ — ряд или «постоянная + ряд»
(define (pdc-bessel-split rhs)
  (cond ((pdc-sum? rhs) (list 0 rhs))
        ((and (pair? rhs) (equal? (car rhs) '+) (= (length rhs) 3) (pdc-sum? (caddr rhs))) (list (cadr rhs) (caddr rhs)))
        ((and (pair? rhs) (equal? (car rhs) '+) (= (length rhs) 3) (pdc-sum? (cadr rhs))) (list (caddr rhs) (cadr rhs)))
        (else #f)))

; → (вердикт остаток ((условие вердикт) …)) для ответа (sum член n 1 inf) или (+ постоянная (sum …)); Нейман: нули J₁
(define (pdc-bessel-parts eq rhs uv pc dom conds)
  (if (= (length uv) 4)
      (pdc-rad-parts eq rhs uv pc dom conds 'bessel)
      (pdc-bessel-parts-axi eq rhs uv pc dom conds)))

(define (pdc-bessel-parts-axi eq rhs uv pc dom conds)
  (try
   (let* ((vars (cdr uv)) (rv (car vars))
          (sp (pdc-bessel-split rhs))
          (rest (if sp (car sp) 0))
          (sm (and sp (cadr sp)))
          (term0 (and sm (nth sm 1))) (nn (and sm (nth sm 2)))
          (ord (or (and term0 (pdc-zero-order term0)) 0))
          (term (and sm (pdc-sym-integrals term0 vars)))
          (neq (pde-normalize (pde-prep eq uv))))
     (if (not sm)
         (list 'unknown #f '())
         (pde-quiet
          (lambda ()
            (let* ((ev (pdc-bessel-equation neq uv term nn dom))
                   (er (if (pde-zero? (simplify (pde-subst neq uv rest))) #t 'unknown))
                   (rs (map (lambda (c)
                              (cond ((not c) 'unknown)
                                    ((equal? (car c) 'bounded) (pdc-bessel-bounded term rv))
                                    ; Нейман на r = R: производная члена по r (J₀′ = −J₁, нуль числом), постоянная не вносит вклада
                                    ((and (equal? (cadr c) (list 'diff uv rv)) (= (length (caddr c)) 1) (equal? (car (car (caddr c))) rv))
                                     (pdc-bessel-wall (simplify (diff rv term)) nn rv (cadr (car (caddr c))) (cadddr c) uv dom))
                                    ((not (equal? (cadr c) uv)) 'unknown)
                                    ((and (= (length (caddr c)) 1) (equal? (car (car (caddr c))) rv))
                                     (pdc-bessel-wall term nn rv (cadr (car (caddr c))) (simplify (list '- (cadddr c) rest)) uv dom))
                                    ((= (length (caddr c)) 1)
                                     (pdc-bessel-proj term0 nn (list (car c) (cadr c) (caddr c) (simplify (list '- (cadddr c) rest))) uv dom ord))
                                    (else 'unknown)))
                            pc)))
              (list (pdc-combine (cons ev (cons er rs))) #f (map2 list conds rs)))))))
   (lambda (er) (list 'unknown #f '()))))

; ---------- PDE.6b.2: зависимость от φ (J_m), цилиндр с J_m, тепло в шаре ----------

; слагаемое → (c гармоники) по φ или #f: множители без φ — в c; cos φ, sin φ, их степени, cos kφ, sin kφ
(define (pdc-phi-term t ph)
  (let loop ((fs (pdt-factors t)) (c 1) (hs (list (list 'cos 0 1))))
    (if (null? fs)
        (list c hs)
        (let* ((z (car fs)) (base (if (and (pair? z) (equal? (car z) '^) (integer? (caddr z)) (> (caddr z) 0)) (cadr z) z))
               (n (if (equal? base z) 1 (caddr z))))
          (cond ((not (pde-has? z ph)) (loop (cdr fs) (simplify (list '* c z)) hs))
                ((equal? base (list 'cos ph)) (loop (cdr fs) c (pdc-hm-pow hs 'cos n)))
                ((equal? base (list 'sin ph)) (loop (cdr fs) c (pdc-hm-pow hs 'sin n)))
                ((and (pair? base) (= (length base) 2) (member? (car base) '(cos sin)) (pdc-mult (cadr base) ph) (= n 1)
                      (equal? hs (list (list 'cos 0 1))))
                 (loop (cdr fs) c (list (list (car base) (pdc-mult (cadr base) ph) 1))))
                (else #f))))))

; данные f(r, φ) → список ((вид m) . g(r)): f = Σ g·{cos, sin} mφ; #f — не тригонометрический многочлен по φ
(define (pdc-phi-groups f ph)
  (let ((terms (let loop ((l (pdt-terms f)) (acc '()))
                 (if (null? l) (reverse acc)
                     (let ((p (pdc-phi-term (car l) ph))) (and p (loop (cdr l) (cons p acc))))))))
    (and terms
         (filter (lambda (e) (not (pde-zero? (cdr e))))
                 (map (lambda (e) (cons (car e) (simplify (expand (cdr e)))))
                      (foldl (lambda (acc tm)
                               (foldl (lambda (acc2 h)
                                        (let* ((key (list (car h) (cadr h))) (cc (list '* (car tm) (caddr h))) (old (assoc key acc2)))
                                          (if old
                                              (map (lambda (e) (if (equal? (car e) key) (cons key (list '+ (cdr e) cc)) e)) acc2)
                                              (append acc2 (list (cons key cc))))))
                                      acc (cadr tm)))
                             '() terms))))))

; K_μ(j): ∫₀¹ x^μ J_m(jx) dx = J_{m+1}(j)·K_μ(j) при J_m(j) = 0 (μ − m − 1 чётно, ≥ 0):
; K_{m+1} = 1/j, K_μ = 1/j − ((μ−1)² − m²)/j²·K_{μ−2}
(define (pdc-qm mu j m)
  (if (= mu (+ m 1))
      (list '^ j -1)
      (list '+ (list '^ j -1) (list '* -1 (- (* (- mu 1) (- mu 1)) (* m m)) (list '^ j -2) (pdc-qm (- mu 2) j m)))))

; c_n = (2/J_{m+1}(jₙ)²)∫₀¹ x g(Rx) J_m(jₙ x) dx, jₙ = bessel-zero(m, n): замкнуто для g = Σ c·r^p, p − m чётно, p ≥ m
(define (pdc-bessel-coef-m g rv R n m)
  (let* ((jn (list 'bessel-zero m n)) (jm1 (list 'bessel-j (+ m 1) jn))
         (cs (and (not (pde-zero? g)) (pdc-poly-coefs (simplify (expand g)) rv))))
    (cond ((pde-zero? g) 0)
          ((and cs (every? (lambda (p) (and (>= (car p) m) (= (remainder (- (car p) m) 2) 0))) cs))
           (simplify (list '* 2 (list '^ jm1 -1)
                           (cons '+ (map (lambda (p) (list '* (cdr p) (list '^ R (car p)) (pdc-qm (+ (car p) 1) jn m))) cs)))))
          (else
           (let ((x 'pdc_x))
             (list '* 2 (list '^ jm1 -2)
                   (list 'integrate (list '* x (pde-replace g rv (list '* R x)) (list 'bessel-j m (list '* jn x))) x 0 1)))))))

(define (pdc-trig-factor kind m ph)
  (cond ((= m 0) 1) ((= m 1) (list kind ph)) (else (list kind (list '* m ph)))))

; тепло в круге с зависимостью от φ: u(R, φ, t) = 0, u(r, φ, 0) = f(r, φ)
(define (pdc-heat-phi eq uv cls pc dom opts conds g ab)
  (let* ((vars (cdr uv)) (rv (car vars)) (ph (cadr vars)) (tv (caddr vars))
         (cs (pdc-split-conds pc uv rv)) (dir (car cs)) (far (cadr cs)) (at (caddr cs))
         (a (car ab)) (b (cadr ab)) (k (simplify (list '/ (list '* -1 b) a))))
    (cond ((not (and (= (length dir) 1) (= (length at) 1) (null? far) (null? (nth cs 4))))
           (ch-fail "тепло в круге: условия u(R, φ, t) = 0 и u(r, φ, 0) = f(r, φ)"))
          ((not (pde-zero? (cadddr (car dir)))) (ch-fail "тепло в круге: поддержано однородное u(R, φ, t) = 0"))
          ((not (and (= (length (caddr (car at))) 1) (equal? (car (car (caddr (car at)))) tv) (pde-zero? (cadr (car (caddr (car at)))))))
           (ch-fail "тепло в круге: начальное условие u(r, φ, 0) = f(r, φ)"))
          (else
           (let* ((R (cadr (car (caddr (car dir))))) (f (cadddr (car at)))
                  (ent (pdt-dom-entry dom rv)))
             (cond ((and ent (not (equal? (pdc-region dom rv R) 'interior))) (ch-fail "тепло в круге: область r ∈ [0, R]"))
                   ((pde-has? f tv) (ch-fail "начальные данные зависят от t"))
                   (else
                    (let ((groups (pdc-phi-groups (simplify f) ph)))
                      (if (not groups) (ch-fail "тепло в круге: начальные данные — тригонометрический многочлен по φ с коэффициентами g(r)"))
                      (if (number? k) (if (> k 0) #t (ch-fail "коэффициент температуропроводности должен быть положительным"))
                          (ch-note! (list 'pde-positive k) "pde: коэффициент считается положительным"))
                      (ch-note! (list 'pde-bounded uv) "pde: решение ограничено при r → 0 (J_m)")
                      (let* ((n 'n)
                             (sums (map (lambda (e)
                                          (let* ((m (cadr (car e))) (jn (list 'bessel-zero m n))
                                                 (c (pdc-bessel-coef-m (cdr e) rv R n m)))
                                            (list 'sum (list '* c (list 'bessel-j m (list '* jn rv (list '^ R -1)))
                                                             (list 'exp (list '* -1 k (list '^ jn 2) tv (list '^ R -2)))
                                                             (pdc-trig-factor (car (car e)) m ph))
                                                  n 1 'inf)))
                                        groups))
                             (ans (list '= uv (if (null? sums) 0 (if (null? (cdr sums)) (car sums) (cons '+ sums)))))
                             (dom2 (append (if ent '() (list (list rv 0 R))) (if (pdt-dom-entry dom tv) '() (list (list tv 0 'inf))) dom))
                             (extra (list (list 'bounded uv (list '= rv 0)))))
                        (pdc-finish eq uv cls ans conds dom2 extra opts 'series 'heat-phi))))))))))

; Лаплас в цилиндре без осевой симметрии: u(R, φ, z) = 0, u(r, φ, 0) = f₀, u(r, φ, H) = f_H
(define (pdc-cyl-phi eq uv cls pc dom opts conds g)
  (let* ((vars (cdr uv)) (rv (car vars)) (ph (cadr vars)) (zv (caddr vars))
         (cs (pdc-split-conds pc uv rv)) (dir (car cs)) (far (cadr cs)) (at (caddr cs)))
    (cond ((not (and (= (length dir) 1) (null? far) (= (length at) 2) (null? (nth cs 4))))
           (ch-fail "цилиндр: условия u(R, φ, z) = 0 и данные на обоих торцах u(r, φ, 0), u(r, φ, H)"))
          ((not (pde-zero? (cadddr (car dir)))) (ch-fail "цилиндр: поддержано однородное u(R, φ, z) = 0 на боковой поверхности"))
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
                       (let* ((g0 (pdc-phi-groups (simplify (cadddr c0)) ph)) (gH (pdc-phi-groups (simplify (cadddr cH)) ph)))
                         (if (not (and g0 gH))
                             (ch-fail "цилиндр: данные на торцах — тригонометрический многочлен по φ с коэффициентами g(r)")
                             (let* ((keys (let loop ((l (append (map car g0) (map car gH))) (acc '()))
                                            (cond ((null? l) (reverse acc)) ((member? (car l) acc) (loop (cdr l) acc)) (else (loop (cdr l) (cons (car l) acc))))))
                                    (n 'n)
                                    (sums (map (lambda (key)
                                                 (let* ((m (cadr key)) (jn (list 'bessel-zero m n))
                                                        (e0 (assoc key g0)) (eH (assoc key gH))
                                                        (a (if e0 (pdc-bessel-coef-m (cdr e0) rv R n m) 0))
                                                        (b (if eH (pdc-bessel-coef-m (cdr eH) rv R n m) 0))
                                                        (num (simplify (list '+
                                                                             (if (pde-zero? a) 0 (list '* a (list 'sinh (list '* jn (list '- H zv) (list '^ R -1)))))
                                                                             (if (pde-zero? b) 0 (list '* b (list 'sinh (list '* jn zv (list '^ R -1)))))))))
                                                   (list 'sum (list '* (list 'bessel-j m (list '* jn rv (list '^ R -1))) num
                                                                    (list '^ (list 'sinh (list '* jn H (list '^ R -1))) -1)
                                                                    (pdc-trig-factor (car key) m ph))
                                                         n 1 'inf)))
                                               keys))
                                    (ans (list '= uv (if (null? sums) 0 (if (null? (cdr sums)) (car sums) (cons '+ sums)))))
                                    (dom2 (append (if (pdt-dom-entry dom rv) '() (list (list rv 0 R)))
                                                  (if (pdt-dom-entry dom zv) '() (list (list zv 0 H))) dom))
                                    (extra (list (list 'bounded uv (list '= rv 0)))))
                               (ch-note! (list 'pde-positive R) "pde: радиус и высота положительны")
                               (pdc-finish eq uv cls ans conds dom2 extra opts 'series 'cylinder-m))))))))))))

; тепло в шаре, сферически симметрично: u(R, t) = 0, u(r, 0) = f(r): u = (1/r) Σ bₙ sin(nπr/R) e^{−k n²π² t/R²}, bₙ = (2/R)∫₀^R r f sin(nπr/R) dr
(define (pdc-sin-int q a)   ; (S_q . C_q) = ∫₀¹ x^q {sin, cos}(a x) dx при sin a = 0, cos a = (−1)^n
  (let loop ((i 0) (s (list '/ (list '- 1 (list '^ -1 'n)) a)) (c 0))
    (if (= i q) (cons s c)
        (let* ((i1 (+ i 1))
               (c1 (list '* -1 (list '/ i1 a) s))
               (s1 (list '+ (list '* -1 (list '/ (list '^ -1 'n) a)) (list '* (list '/ i1 a) c))))
          (loop i1 s1 c1)))))

(define (pdc-ball-coef f rv R n)
  (let* ((a (list '* n 'pi)) (cs (and (not (pde-zero? f)) (pdc-poly-coefs (simplify (expand f)) rv))))
    (cond ((pde-zero? f) 0)
          (cs (simplify (list '* 2 R
                              (cons '+ (map (lambda (p) (list '* (cdr p) (list '^ R (car p)) (car (pdc-sin-int (+ (car p) 1) a)))) cs)))))
          (else (let ((x 'pdc_x))
                  (list '* 2 R (list 'integrate (list '* x (pde-replace f rv (list '* R x)) (list 'sin (list '* n 'pi x))) x 0 1)))))))

(define (pdc-ball-heat eq uv cls pc dom opts conds g ab)
  (let* ((vars (cdr uv)) (rv (car vars)) (tv (cadr vars))
         (cs (pdc-split-conds pc uv rv)) (dir (car cs)) (far (cadr cs)) (at (caddr cs))
         (a (car ab)) (b (cadr ab)) (k (simplify (list '/ (list '* -1 b) a))))
    (cond ((not (and (= (length dir) 1) (= (length at) 1) (null? far) (null? (nth cs 4))))
           (ch-fail "тепло в шаре: условия u(R, t) = 0 и u(r, 0) = f(r)"))
          ((not (pde-zero? (cadddr (car dir)))) (ch-fail "тепло в шаре: поддержано однородное u(R, t) = 0"))
          ((not (and (= (length (caddr (car at))) 1) (equal? (car (car (caddr (car at)))) tv) (pde-zero? (cadr (car (caddr (car at)))))))
           (ch-fail "тепло в шаре: начальное условие u(r, 0) = f(r)"))
          (else
           (let* ((R (cadr (car (caddr (car dir))))) (f (cadddr (car at)))
                  (ent (pdt-dom-entry dom rv)))
             (cond ((and ent (not (equal? (pdc-region dom rv R) 'interior))) (ch-fail "тепло в шаре: область r ∈ [0, R]"))
                   ((pde-has? f tv) (ch-fail "начальные данные зависят от t"))
                   (else
                    (begin
                      (if (number? k) (if (> k 0) #t (ch-fail "коэффициент температуропроводности должен быть положительным"))
                          (ch-note! (list 'pde-positive k) "pde: коэффициент считается положительным"))
                      (ch-note! (list 'pde-bounded uv) "pde: решение ограничено при r → 0")
                      (let* ((n 'n) (bn (pdc-ball-coef (simplify f) rv R n))
                             (term (list '* bn (list '^ rv -1) (list 'sin (list '* n 'pi rv (list '^ R -1)))
                                         (list 'exp (list '* -1 k (list '^ n 2) (list '^ 'pi 2) tv (list '^ R -2)))))
                             (ans (list '= uv (if (pde-zero? bn) 0 (list 'sum term n 1 'inf))))
                             (dom2 (append (if ent '() (list (list rv 0 R))) (if (pdt-dom-entry dom tv) '() (list (list tv 0 'inf))) dom)))
                        (pdc-finish eq uv cls ans conds dom2 '() opts 'series 'heat-ball))))))))))

; ---------- сертификат: ряды J_m(j r/R)·{cos, sin} mφ (круг, цилиндр) и sin(nπ r/R)/r (шар) ----------

; слагаемые верхнего уровня; множитель, вынесенный за сумму ряда, вносится под знак суммы: c·(sum t n 1 inf) → (sum c·t n 1 inf)
(define (pdc-summands e)
  (map (lambda (s)
         (if (and (pair? s) (equal? (car s) '*))
             (let ((ss (filter (lambda (z) (and (pair? z) (equal? (car z) 'sum))) (cdr s))))
               (if (and (= (length ss) 1) (every? (lambda (z) (or (equal? z (car ss)) (not (pde-has? z (nth (car ss) 2))))) (cdr s)))
                   (list 'sum (cons '* (cons (nth (car ss) 1) (filter (lambda (z) (not (equal? z (car ss)))) (cdr s))))
                         (nth (car ss) 2) (nth (car ss) 3) (nth (car ss) 4))
                   s))
             s))
       (if (and (pair? e) (equal? (car e) '+)) (cdr e) (list e))))

; член → (член-без-тригонометрии вид m) по множителю cos/sin mφ
(define (pdc-flat-factors e)
  (if (and (pair? e) (equal? (car e) '*)) (append-map pdc-flat-factors (cdr e)) (list e)))

(define (pdc-strip-trig term ph)
  (let loop ((fs (pdc-flat-factors term)) (keep '()) (kind 'cos) (m 0))
    (if (null? fs)
        (list (simplify (cons '* (reverse keep))) kind m)
        (let ((z (car fs)))
          (if (and (pair? z) (= (length z) 2) (member? (car z) '(cos sin)) (pde-has? (cadr z) ph) (pdc-mult (cadr z) ph))
              (loop (cdr fs) keep (car z) (pdc-mult (cadr z) ph))
              (loop (cdr fs) (cons z keep) kind m))))))

; значения выражения от rv на сетке (#f, если хоть одно не число)
(define (pdc-grid-vals expr rv grid)
  (let ((l (map (lambda (r) (let ((v (try (eval-num (subst (list (list rv r)) expr)) (lambda (e) #f)))) (and (number? v) v))) grid)))
    (and (every? (lambda (x) x) l) l)))

; стенка u(R, …) = 0: точно (J_m(j_{m,n}) в члене, sin nπ = 0) или численно
(define (pdc-wall2 term nn rv Rv rhs uv dom m fam)
  (if (not (pde-zero? rhs))
      'unknown
      (let ((e (simplify (subst (list (list rv Rv)) term))))
        (if (or (pde-zero? e) (and (equal? fam 'bessel) (pde-has? e (list 'bessel-j m (list 'bessel-zero m nn)))))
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

; ограниченность шарового ряда при r → 0: значения члена n = 1, 2 при r = 1e-3 и 1e-7 не растут
(define (pdc-ball-bounded term nn rv uv dom)
  (let loop ((k 1) (zeros 0))
    (if (> k 2)
        (if (> zeros 0) 'numeric 'unknown)
        (let* ((tk (subst (list (list nn k)) term))
               (syms (pde-union (const-free-syms tk) (pde-dom-syms dom)))
               (rules (filter (lambda (r) (not (equal? (car r) rv))) (pde-sample-rules syms (cdr uv) dom k)))
               (at (lambda (r) (try (eval-num (subst (cons (list rv r) rules) (sep-heads-num tk))) (lambda (x) 'none))))
               (v1 (at 1e-3)) (v2 (at 1e-7)))
          (cond ((not (and (number? v1) (number? v2))) (loop (+ k 1) zeros))
                ((> (abs v2) (+ 1e-6 (* 2 (abs v1)))) #f)
                (else (loop (+ k 1) (+ zeros 1))))))))

; данные на «лице» w = val: проекции на базис, совпадение с членами ряда, полнота; infos — список (член без ?, вид m, nn, сумма)
; → #t | #f | unknown
(define (pdc-face-proj infos c uv dom fam)
  (let* ((vars (cdr uv)) (rv (car vars)) (ph (if (equal? fam 'bessel) (cadr vars) #f))
         (b (car (caddr c))) (wv (car b)) (data (cadddr c))
         (ent (pdt-dom-entry dom rv))
         (syms (pde-union (const-free-syms (cons '+ (cons data (map (lambda (i) (car i)) infos)))) (pde-dom-syms dom)))
         (syms1 (filter (lambda (s) (and (not (member? s (map caddr infos))) (not (equal? s 'pdc_x)))) syms))
         (rules0 (pde-sample-rules syms1 vars dom 0))
         (rules (filter (lambda (r) (not (member? (car r) (cons rv (cons wv (if ph (list ph) '())))))) rules0))
         (Rn (and ent (pde-num (caddr ent) rules0)))
         (val (pde-num (cadr b) rules0)))
    (if (not (and Rn val))
        'unknown
        (let* ((M 100) (h (/ (* 1.0 Rn) M)) (pv 3.141592653589793)
               (grid (map (lambda (i) (if (and (= i 0) (not ph)) (* 1e-9 Rn) (* i h))) (range (+ M 1))))
               (wt (if ph (lambda (r) r) (lambda (r) (* r r))))
               (P 32) (phis (if ph (map (lambda (j) (* j (/ (* 2.0 pv) P))) (range P)) '(0.0)))
               ; данные на сетке: матрица [i][j]
               (dat (let ((rows (map (lambda (r)
                                       (map (lambda (p)
                                              (let ((v (try (eval-num (subst (append (list (list rv r) (list wv val)) (if ph (list (list ph p)) '()) rules) data))
                                                            (lambda (e) #f))))
                                                (and (number? v) v)))
                                            phis))
                                     grid)))
                      (and (every? (lambda (row) (every? (lambda (x) x) row)) rows) rows)))
               (simp (lambda (l) (pdc-simpson l h)))
               (wl (lambda (l) (map2 (lambda (r x) (* (wt r) x)) grid l)))
               (mul (lambda (a bb) (map2 (lambda (x y) (* x y)) a bb)))
               (normphi (lambda (kind m) (if (and (equal? kind 'cos) (= m 0)) (* 2 pv) pv)))
               ; фурье-компонента данных по φ: функция r на сетке
               (comp (lambda (kind m)
                       (if (not ph)
                           (map car dat)
                           (map (lambda (row)
                                  (* (/ (if (and (equal? kind 'cos) (= m 0)) 1.0 2.0) P)
                                     (foldl (lambda (acc x) (+ acc x)) 0.0
                                            (map2 (lambda (v p) (* v (if (equal? kind 'cos) (cos (* m p)) (sin (* m p))))) row phis))))
                                dat))))
               (basis (lambda (m k)
                        (if ph
                            (let ((jz (eval-num (list 'bessel-zero m k))))
                              (pdc-grid-vals (list 'bessel-j m (list '* jz rv (/ 1.0 Rn))) rv grid))
                            (pdc-grid-vals (list '/ (list 'sin (list '* (* k (/ pv Rn)) rv)) rv) rv grid))))
               (s2tot (and dat (simp (wl (map (lambda (row) (* (if ph (* 2 pv) 1.0) (/ (foldl (lambda (acc x) (+ acc (* x x))) 0.0 row) (length row)))) dat)))))
               (Kc 10)
               ; член k группы: значения на сетке
               (tk (lambda (info k)
                     (let ((e (pdc-freeze (sep-heads-num (subst (cons (list wv val) rules) (subst (list (list (caddr info) k)) (car info)))) rv)))
                       (pdc-grid-vals e rv grid)))))
          (if (not (and dat s2tot))
              'unknown
              (let iloop ((is infos) (captured 0.0) (seen '()))
                (if (null? is)
                    ; компоненты данных вне ряда: доказуемо пропущены
                    (let ((missing (and ph (let mloop ((ms (range 9)) (bad #f))
                                             (cond ((null? ms) bad)
                                                   (else
                                                    (mloop (cdr ms)
                                                           (or bad
                                                               (any? (lambda (kind)
                                                                       (and (not (and (equal? kind 'sin) (= (car ms) 0)))
                                                                            (not (member? (list kind (car ms)) seen))
                                                                            (> (* (normphi kind (car ms)) (simp (wl (map (lambda (x) (* x x)) (comp kind (car ms))))))
                                                                               (+ 1e-9 (* 1e-6 s2tot)))))
                                                                     '(cos sin))))))))))
                      (cond (missing #f)
                            ((< (- s2tot captured) (- 0 (* 1e-3 (+ s2tot 1e-12)))) #f)
                            ((<= (- s2tot captured) (+ (* 0.25 s2tot) 1e-9)) #t)
                            (else 'unknown)))
                    (let* ((info (car is)) (kind (cadr info)) (m (caddr (cdr info)))
                           (d (comp kind m)))
                      (let kloop ((k 1) (nt-sum 0.0))
                        (if (> k Kc)
                            (iloop (cdr is) (+ captured (* (if ph (normphi kind m) 1.0) nt-sum)) (cons (list kind m) seen))
                            (let ((T (tk info k)) (J (basis m k)))
                              (if (not (and T J))
                                  'unknown
                                  (let ((ip (simp (wl (mul d J)))) (it (simp (wl (mul T J)))) (nt (simp (wl (mul T T)))))
                                    (if (and (<= k 5) (> (abs (- ip it)) (* 1e-5 (+ 1 (abs ip)))))
                                        #f
                                        (kloop (+ k 1) (+ nt-sum nt))))))))))))))))

; → (вердикт остаток ((условие вердикт) …)); fam: bessel (круг/цилиндр, uv = (u r φ w)) | ball (uv = (u r t))
(define (pdc-rad-parts eq rhs uv pc dom conds fam)
  (try
   (let* ((vars (cdr uv)) (rv (car vars)) (ph (if (equal? fam 'bessel) (cadr vars) #f))
          (ss (pdc-summands rhs)))
     (if (not (every? pdc-sum? ss))
         (list 'unknown #f '())
         (let* ((neq (pde-normalize (pde-prep eq uv)))
                (infos (map (lambda (s)
                              (let* ((t0 (pdc-sym-integrals (nth s 1) vars))
                                     (sp (if ph (pdc-strip-trig t0 ph) (list t0 'cos 0))))
                                (list (car sp) (cadr sp) (nth s 2) (caddr sp) t0)))
                            ss)))
           (pde-quiet
            (lambda ()
              (let* ((evs (map (lambda (i) (pdc-bessel-equation neq uv (nth i 4) (caddr i) dom)) infos))
                     (rs (map (lambda (c)
                                (cond ((not c) 'unknown)
                                      ((equal? (car c) 'bounded)
                                       (pdc-combine (map (lambda (i) (if (equal? fam 'bessel)
                                                                         (pdc-bessel-bounded (nth i 4) rv)
                                                                         (pdc-ball-bounded (nth i 4) (caddr i) rv uv dom)))
                                                         infos)))
                                      ((not (equal? (cadr c) uv)) 'unknown)
                                      ((and (= (length (caddr c)) 1) (equal? (car (car (caddr c))) rv))
                                       (pdc-combine (map (lambda (i) (pdc-wall2 (nth i 4) (caddr i) rv (cadr (car (caddr c))) (cadddr c) uv dom (cadddr i) fam)) infos)))
                                      ((= (length (caddr c)) 1) (pdc-face-proj infos c uv dom fam))
                                      (else 'unknown)))
                              pc)))
                (list (pdc-combine (append evs rs)) #f (map2 list conds rs))))))))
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
        (let* ((src (nth (cdr m) 2)) (g (append (car m) (list src))) (kind (car g)) (ab (cdr m)))
          (cond ((and (not (pde-zero? src)) (not (member? kind '(disc sphere sphere-axi))))
                 (ch-fail "источник в уравнении поддержан для Пуассона в круге и шаре"))
                ((equal? kind 'disc) (pdc-disc eq uv cls pc dom opts conds g))
                ((member? kind '(sphere sphere-axi)) (pdc-ball eq uv cls pc dom opts conds g))
                ((equal? kind 'disc-heat) (pdc-heat eq uv cls pc dom opts conds g ab))
                ((equal? kind 'disc-heat-phi) (pdc-heat-phi eq uv cls pc dom opts conds g ab))
                ((equal? kind 'ball-heat) (pdc-ball-heat eq uv cls pc dom opts conds g ab))
                ((equal? kind 'cyl) (pdc-cyl-phi eq uv cls pc dom opts conds g))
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
(pde-hooks 'put 'radial-series-check (lambda (eq rhs uv pc dom conds) (pdc-rad-parts eq rhs uv pc dom conds 'ball)))
(pde-hooks 'put 'periodic-check pdc-periodic-parts)
(pde-hooks 'put 'complex-split pdc-complex-check)
