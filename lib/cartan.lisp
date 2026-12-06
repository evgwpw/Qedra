; cartan.lisp — Шаг DG.2.1: ортонормированные реперы и структурные уравнения Картана.
;
; Корепер e^a = E^a_μ dx^μ ортонормирован: g_{μν} = η_{ab} E^a_μ E^b_ν, η = diag(±1) (евклидова и лоренцева сигнатура; η выводится из g и E).
; Соглашения — как в curvature.lisp (MTW / Wald), второго соглашения нет:
;   первое структурное уравнение  de^a + ω^a_b ∧ e^b = 0,      ω_{ab} = η_{aa} ω^a_b = −ω_{ba};
;   вторая 2-форма кривизны        Ω^a_b = dω^a_b + ω^a_c ∧ ω^c_b = ½ R^a_{bcd} e^c ∧ e^d,   R^a_{bcd} — как в riemann.
; Связность — не решением системы, а формулой Кошуля через коэффициенты неголономности: de^a = ½ c^a_{bc} e^b ∧ e^c,
;   c^a_{bc} = e_b^μ e_c^ν (∂_μ E^a_ν − ∂_ν E^a_μ),   ω_{abc} = ½ (c_{abc} + c_{bca} − c_{cab}),   ω^a_b = η_{aa} ω_{abc} e^c.
; Всё считается по компонентам (один путь); вторая дорога — формами (form-d, wedge) — только в сертификатах cartan-*-check.
; Корепер — вектор #(coframe xs g E Einv eta): E[a][μ], Einv[μ][a] — обратная матрица (векторы репера e_a = Einv[μ][a] ∂_μ).
; ω, Ω — вложенные списки n×n форм модуля forms (1-формы и 2-формы в переменных xs).

(module cartan
  (export make-coframe coframe-diagonal coframe? coframe-matrix coframe-inverse coframe-signature coframe-forms
          cartan-connection cartan-curvature riemann-frame riemann-from-cartan
          cartan-structure-check cartan-curvature-check cartan-bianchi-check cartan-check))

; ---------- нормализация ----------

; curvature-normalize, затем (если результат не атом) simplify∘factor, если он короче: корни (r(r−2m))^{1/2}·(…)^{−1} сокращаются только factor
(define (crt-norm0 e)
  (let ((s (curvature-normalize e)))
    (if (not (pair? s))
        s
        (let ((f (try (simplify (factor s)) (lambda (er) s))))
          (if (< (trigsimp-size f) (trigsimp-size s)) f s)))))

; Корни. Компоненты репера и связности — рациональные функции, умноженные на степень B^{k/2} (B — многочлен, например r² − 2mr),
; а simplify не сводит B^{−3/2}, B^{−1/2} и B к общему виду. Поэтому: (1) основание каждой нецелой степени приводится к
; simplify∘expand (r(r−2m) и r² − 2mr — одно основание); (2) для каждого основания выносится наименьшая степень B^p
; (общая дробная часть), остаток — рациональная функция, нормализуется обычным путём; ответ — B^p · остаток. Нуль не
; зависит от B^p ≠ 0. Корень извлекается из множителей в предположении «координата > 0» (условие записывает coframe-diagonal)
(define (crt-nonint? q)
  (and (number? q) (not (integer? q)) (not (equal? (type-of q) 'float))))

(define (crt-canon-rad e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) '^) (= (length e) 3) (crt-nonint? (caddr e)))
         (list '^ (simplify (expand (crt-canon-rad (cadr e)))) (caddr e)))
        (else (map crt-canon-rad e))))

; пары (основание . список нецелых показателей), без повторов
(define (crt-rad-table e acc)
  (cond ((not (pair? e)) acc)
        ((and (equal? (car e) '^) (= (length e) 3) (crt-nonint? (caddr e)))
         (let* ((b (cadr e)) (q (caddr e)) (hit (assoc b acc))
                (acc1 (if hit
                          (map (lambda (p) (if (equal? (car p) b) (cons b (cons q (cdr p))) p)) acc)
                          (cons (list b q) acc))))
           (crt-rad-table b acc1)))
        (else (foldl (lambda (a x) (crt-rad-table x a)) acc (cdr e)))))

(define (crt-frac q) (- q (floor q)))

(define (crt-norm-rad e done)
  (let* ((tbl (filter (lambda (p) (not (member? (car p) done))) (crt-rad-table e '()))))
    (if (null? tbl)
        (crt-norm0 e)
        (let* ((b (car (car tbl))) (qs (cdr (car tbl))) (p (foldl min (car qs) (cdr qs))))
          (if (not (every? (lambda (q) (= (crt-frac q) (crt-frac p))) qs))
              (crt-norm-rad e (cons b done))
              (let* ((e1 (simplify (expand (list '* e (list '^ b (- p))))))
                     (r (crt-norm-rad e1 (cons b done))))
                (if (equal? r 0) 0 (simplify (list '* (list '^ b p) r)))))))))

(define (crt-norm e)
  (if (not (pair? e))
      e
      (crt-norm-rad (crt-canon-rad (simplify (expand (crt-canon-rad e)))) '())))
(define (crt-zero? e) (equal? (crt-norm e) 0))
(define (crt-sum terms)
  (let ((ts (filter (lambda (t) (not (equal? t 0))) terms)))
    (cond ((null? ts) 0) ((null? (cdr ts)) (car ts)) (else (cons '+ ts)))))
(define (crt-mul a b) (if (or (equal? a 0) (equal? b 0)) 0 (list '* a b)))
(define (crt-neg e) (cond ((equal? e 0) 0) ((number? e) (- e)) (else (list '* -1 e))))
(define (crt-at m i j) (nth (nth m i) j))
(define (crt-list x) (if (tensor? x) (tensor->list x) x))

(define (crt-tab2 n f) (map (lambda (a) (map (lambda (b) (f a b)) (range n))) (range n)))
(define (crt-tab3 n f) (map (lambda (a) (crt-tab2 n (lambda (b c) (f a b c)))) (range n)))
(define (crt-tab4 n f) (map (lambda (a) (crt-tab3 n (lambda (b c d) (f a b c d)))) (range n)))
(define (crt-g3 t a b c) (nth (nth (nth t a) b) c))
(define (crt-g4 t a b c d) (nth (nth (nth (nth t a) b) c) d))

; ---------- корепер ----------

(define (coframe? x) (and (vector? x) (= (vlength x) 6) (equal? (vref x 0) 'coframe)))
(define (coframe-xs cf) (vref cf 1))
(define (crt-g cf) (vref cf 2))
(define (coframe-matrix cf) (vref cf 3))
(define (coframe-inverse cf) (vref cf 4))
(define (coframe-signature cf) (vref cf 5))

; 1-форма → список коэффициентов при dx^μ
(define (crt-f1 f n)
  (let ((v (make-vector n 0)))
    (for-each (lambda (t) (vset! v (car (cadr t)) (car t))) (form-terms f))
    (vector->list v)))

; 2-форма → матрица Ω_{μν} (антисимметричная)
(define (crt-f2 f n)
  (let ((m (make-hash)))
    (for-each (lambda (t) (hash-set! m (cadr t) (car t))) (form-terms f))
    (crt-tab2 n (lambda (i j)
                  (cond ((< i j) (hash-ref m (list i j) 0))
                        ((> i j) (crt-neg (hash-ref m (list j i) 0)))
                        (else 0))))))

(define (crt-diag? m n)
  (every? (lambda (i) (every? (lambda (j) (or (= i j) (equal? (crt-at m i j) 0))) (range n))) (range n)))

; (make-coframe g xs rows): rows — список из n 1-форм (форма модуля forms в переменных xs) или матрица E^a_μ;
; проверка ортонормированности g = η_{ab} E^a E^b, η = diag(±1) выводится; иначе ошибка
(define (make-coframe g xs rows)
  (let* ((xs (crt-list xs)) (n (length xs)) (gl (map (lambda (r) (map crt-norm r)) (crt-list g)))
         (rows (crt-list rows))
         (em (map (lambda (r) (if (form? r) (map crt-norm (crt-f1 r n)) (map crt-norm r))) rows)))
    (cond ((not (and (list? xs) (not (null? xs)) (every? symbol? xs)))
           (error "make-coframe: координаты — непустой список символов"))
          ((not (and (= (length gl) n) (every? (lambda (r) (= (length r) n)) gl)))
           (error "make-coframe: метрика — квадратная матрица по числу координат"))
          ((not (and (= (length em) n) (every? (lambda (r) (= (length r) n)) em)))
           (error "make-coframe: корепер — n 1-форм или матрица n×n")))
    (let* ((ei (if (crt-diag? em n)
                   (crt-tab2 n (lambda (i j) (if (= i j) (crt-norm (list '^ (crt-at em i i) -1)) 0)))
                   (map (lambda (r) (map crt-norm r)) (crt-list (inv em)))))
           (nn (crt-tab2 n (lambda (a b)
                             (crt-norm (crt-sum (append-map
                                                 (lambda (m)
                                                   (map (lambda (v) (crt-mul (crt-at ei m a) (crt-mul (crt-at gl m v) (crt-at ei v b))))
                                                        (range n)))
                                                 (range n)))))))
           (ok (every? (lambda (a)
                         (every? (lambda (b)
                                   (let ((x (crt-at nn a b)))
                                     (if (= a b) (or (equal? x 1) (equal? x -1)) (equal? x 0))))
                                 (range n)))
                       (range n))))
      (if (not ok)
          (error "make-coframe: корепер не ортонормирован (g ≠ η E E, η = diag(±1))" nn)
          (vector 'coframe xs gl em ei (map (lambda (a) (crt-at nn a a)) (range n)))))))

; (coframe-diagonal g xs [знаки]): диагональная метрика, e^a = √|g_aa| dx^a; знаки — список ±1 (знак g_aa, он же η_a);
; без списка знак g_aa определяется численно в трёх пробных точках (как в form-hodge; параметры вроде m в 1 − 2m/r лучше
; задавать знаками). Корень из множителей в нечётной степени (r, sin θ) берётся при условии «координата > 0»;
; знак корня — как у разложения на множители (у (2m − r)^{−1} при r > 2m получается e^r = −√(…) dr): корепер с e^a → −e^a
; тоже ортонормирован, но оборачивает знаки форм с нечётным числом индексов a; нужный знак — явным корепером make-coframe
(define (coframe-diagonal g xs &rest opt)
  (let* ((xs (crt-list xs)) (n (length xs)) (gl (map (lambda (r) (map crt-norm r)) (crt-list g))))
    (cond ((not (and (list? xs) (not (null? xs)) (every? symbol? xs) (= (length gl) n)
                     (every? (lambda (r) (= (length r) n)) gl)))
           (error "coframe-diagonal: метрика n×n и координаты — список символов"))
          ((not (crt-diag? gl n)) (error "coframe-diagonal: метрика не диагональна (задайте корепер через make-coframe)")))
    (let* ((signs (if (null? opt)
                      (map (lambda (a) (try (forms::frm-det-sign (crt-at gl a a))
                                            (lambda (e) (error "coframe-diagonal: знак g_aa не определён, задайте знаки" a))))
                           (range n))
                      (car opt)))
           (rows (crt-tab2 n (lambda (a b)
                               (if (= a b)
                                   (let ((d (crt-at gl a a)) (s (nth signs a)))
                                     (if (number? d)
                                         (crt-norm (list '^ (* s d) 1/2))
                                         (crt-norm (forms::frm-sqrt-abs d s))))
                                   0)))))
      (make-coframe gl xs rows))))

; корепер как список 1-форм e^a
(define (coframe-forms cf)
  (let ((xs (coframe-xs cf)) (n (length (coframe-xs cf))))
    (map (lambda (a)
           (make-form xs 1 (map (lambda (m) (list (crt-at (coframe-matrix cf) a m) (list m))) (range n))))
         (range n))))

; ---------- связность ----------

; W[a][b][μ]: коэффициент 1-формы ω^a_b при dx^μ
(define (crt-conn-comps cf)
  (let* ((xs (coframe-xs cf)) (n (length xs)) (em (coframe-matrix cf)) (ei (coframe-inverse cf)) (eta (coframe-signature cf))
         (de (crt-tab3 n (lambda (a m v)
                           (crt-norm (crt-sum (list (diff (nth xs m) (crt-at em a v))
                                                    (crt-neg (diff (nth xs v) (crt-at em a m)))))))))
         ; c^a_{bc}
         (cu (crt-tab3 n (lambda (a b c)
                           (if (= b c) 0
                               (crt-norm (crt-sum (append-map
                                                   (lambda (m)
                                                     (map (lambda (v) (crt-mul (crt-mul (crt-at ei m b) (crt-at ei v c)) (crt-g3 de a m v)))
                                                          (range n)))
                                                   (range n))))))))
         ; c_{abc} = η_a c^a_{bc}
         (cl (crt-tab3 n (lambda (a b c) (crt-mul (nth eta a) (crt-g3 cu a b c)))))
         ; ω^a_{bc} = η_a · ½ (c_{abc} + c_{bca} − c_{cab})
         (om (crt-tab3 n (lambda (a b c)
                           (crt-norm (crt-mul (/ (nth eta a) 2)
                                              (crt-sum (list (crt-g3 cl a b c) (crt-g3 cl b c a) (crt-neg (crt-g3 cl c a b))))))))))
    (crt-tab3 n (lambda (a b m)
                  (crt-norm (crt-sum (map (lambda (c) (crt-mul (crt-g3 om a b c) (crt-at em c m))) (range n))))))))

(define (crt-conn-forms w xs n)
  (crt-tab2 n (lambda (a b)
                (make-form xs 1 (filter (lambda (t) (not (equal? (car t) 0)))
                                        (map (lambda (m) (list (crt-g3 w a b m) (list m))) (range n)))))))

; ω^a_b: матрица 1-форм (de^a + ω^a_b ∧ e^b = 0, η_a ω^a_b = −η_b ω^b_a)
(define (cartan-connection cf)
  (let ((xs (coframe-xs cf)))
    (crt-conn-forms (crt-conn-comps cf) xs (length xs))))

; ---------- кривизна ----------

; Om[a][b][μ][ν] — компонента Ω^a_b при dx^μ ∧ dx^ν (μ < ν; антисимметрично): ∂_μ W_ν − ∂_ν W_μ + Σ_c (W^a_c,μ W^c_b,ν − W^a_c,ν W^c_b,μ)
(define (crt-curv-comps cf w)
  (let* ((xs (coframe-xs cf)) (n (length xs))
         (raw (crt-tab4 n (lambda (a b m v)
                            (if (< m v)
                                (crt-norm (crt-sum (append
                                                    (list (diff (nth xs m) (crt-g3 w a b v))
                                                          (crt-neg (diff (nth xs v) (crt-g3 w a b m))))
                                                    (map (lambda (c)
                                                           (crt-sum (list (crt-mul (crt-g3 w a c m) (crt-g3 w c b v))
                                                                          (crt-neg (crt-mul (crt-g3 w a c v) (crt-g3 w c b m))))))
                                                         (range n)))))
                                0)))))
    (crt-tab4 n (lambda (a b m v)
                  (cond ((< m v) (crt-g4 raw a b m v))
                        ((> m v) (crt-neg (crt-g4 raw a b v m)))
                        (else 0))))))

(define (crt-curv-forms om xs n)
  (crt-tab2 n (lambda (a b)
                (make-form xs 2 (filter (lambda (t) (not (equal? (car t) 0)))
                                        (append-map (lambda (m)
                                                      (filter (lambda (t) (not (null? t)))
                                                              (map (lambda (v) (if (< m v) (list (crt-g4 om a b m v) (list m v)) '()))
                                                                   (range n))))
                                                    (range n)))))))

; Ω^a_b: матрица 2-форм, Ω^a_b = dω^a_b + ω^a_c ∧ ω^c_b = ½ R^a_{bcd} e^c ∧ e^d
(define (cartan-curvature cf)
  (let* ((xs (coframe-xs cf)) (n (length xs)))
    (crt-curv-forms (crt-curv-comps cf (crt-conn-comps cf)) xs n)))

; R^a_{bcd} в репере (a наверху, остальные — индексы репера): значения Ω^a_b на (e_c, e_d); тензор ранга 4, индексы с 0
(define (riemann-frame cf)
  (let* ((n (length (coframe-xs cf))) (ei (coframe-inverse cf)) (om (crt-curv-comps cf (crt-conn-comps cf))))
    (as-tensor (crt-tab4 n (lambda (a b c d)
                             (crt-norm (crt-sum (append-map
                                                 (lambda (m)
                                                   (map (lambda (v) (crt-mul (crt-mul (crt-at ei m c) (crt-at ei v d)) (crt-g4 om a b m v)))
                                                        (range n)))
                                                 (range n)))))))))

; R^α_{βγδ} в координатах из компонент Ω (Om — вложенный список компонент): e_a^α E^b_β Ω^a_b,γδ
(define (crt-coords-from-om cf om)
  (let* ((n (length (coframe-xs cf))) (em (coframe-matrix cf)) (ei (coframe-inverse cf)))
    (crt-tab4 n (lambda (al be ga de)
                  (crt-norm (crt-sum (append-map
                                      (lambda (a)
                                        (map (lambda (b) (crt-mul (crt-mul (crt-at ei al a) (crt-at em b be)) (crt-g4 om a b ga de)))
                                             (range n)))
                                      (range n))))))))

; R^α_{βγδ} через Картана (перевод Ω в координаты); должен совпасть с riemann g xs
(define (riemann-from-cartan cf)
  (as-tensor (crt-coords-from-om cf (crt-curv-comps cf (crt-conn-comps cf)))))

; ---------- сертификаты (вторая дорога — формами) ----------

(define (crt-form-zero? f)
  (every? (lambda (t) (crt-zero? (car t))) (form-terms f)))

(define (crt-fsum fs)
  (foldl (lambda (acc f) (form-add acc f)) (car fs) (cdr fs)))

(define (crt-check-matrix m n)
  (and (list? m) (= (length m) n)
       (every? (lambda (r) (and (list? r) (= (length r) n) (every? form? r))) m)))

; ω_{ab} = −ω_{ba}: η_a ω^a_b + η_b ω^b_a = 0
(define (crt-antisym-ok? m eta n)
  (every? (lambda (a)
            (every? (lambda (b)
                      (crt-form-zero? (form-add (form-scale (nth eta a) (crt-at m a b)) (form-scale (nth eta b) (crt-at m b a)))))
                    (range n)))
          (range n)))

; первое структурное уравнение de^a + ω^a_b ∧ e^b = 0 для заявленной ω и антисимметрия ω_{ab}
(define (cartan-structure-check cf omega)
  (let* ((xs (coframe-xs cf)) (n (length xs)) (e (coframe-forms cf)) (eta (coframe-signature cf)))
    (and (crt-check-matrix omega n)
         (crt-antisym-ok? omega eta n)
         (every? (lambda (a)
                   (crt-form-zero?
                    (crt-fsum (cons (form-d (nth e a))
                                    (map (lambda (b) (wedge (crt-at omega a b) (nth e b))) (range n))))))
                 (range n)))))

; Ω = dω + ω∧ω (формами, из заявленной ω) и перевод заявленной Ω в координаты совпадает с riemann g xs
(define (cartan-curvature-check cf omega Omega)
  (let* ((xs (coframe-xs cf)) (n (length xs)))
    (and (crt-check-matrix omega n) (crt-check-matrix Omega n)
         (every? (lambda (a)
                   (every? (lambda (b)
                             (crt-form-zero?
                              (form-sub (crt-fsum (cons (form-d (crt-at omega a b))
                                                        (map (lambda (c) (wedge (crt-at omega a c) (crt-at omega c b))) (range n))))
                                        (crt-at Omega a b))))
                           (range n)))
                 (range n))
         (let* ((om (crt-tab4 n (lambda (a b m v) (crt-at (crt-f2 (crt-at Omega a b) n) m v))))
                (mine (crt-coords-from-om cf om))
                (rm (riemann (crt-g cf) xs)))
           (every? (lambda (al)
                     (every? (lambda (be)
                               (every? (lambda (ga)
                                         (every? (lambda (de)
                                                   (crt-zero? (list '+ (crt-g4 mine al be ga de)
                                                                    (crt-neg (tref rm al be ga de)))))
                                                 (range n)))
                                       (range n)))
                             (range n)))
                   (range n))))))

; тождества Бьянки: Ω^a_b ∧ e^b = 0, dΩ + ω∧Ω − Ω∧ω = 0, антисимметрия Ω_{ab}
(define (cartan-bianchi-check cf omega Omega)
  (let* ((xs (coframe-xs cf)) (n (length xs)) (e (coframe-forms cf)) (eta (coframe-signature cf)))
    (and (crt-check-matrix omega n) (crt-check-matrix Omega n)
         (crt-antisym-ok? Omega eta n)
         (every? (lambda (a)
                   (crt-form-zero? (crt-fsum (map (lambda (b) (wedge (crt-at Omega a b) (nth e b))) (range n)))))
                 (range n))
         (every? (lambda (a)
                   (every? (lambda (b)
                             (crt-form-zero?
                              (crt-fsum (cons (form-d (crt-at Omega a b))
                                              (append-map (lambda (c)
                                                            (list (wedge (crt-at omega a c) (crt-at Omega c b))
                                                                  (form-neg (wedge (crt-at Omega a c) (crt-at omega c b)))))
                                                          (range n))))))
                           (range n)))
                 (range n)))))

; все проверки для вычисленных ω, Ω: #t или #f
(define (cartan-check cf)
  (let ((omega (cartan-connection cf)) (Omega (cartan-curvature cf)))
    (and (cartan-structure-check cf omega)
         (cartan-curvature-check cf omega Omega)
         (cartan-bianchi-check cf omega Omega))))
