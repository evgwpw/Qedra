; curvilinear.lisp — дифференциальные операторы в криволинейных координатах по метрике (шаг PDE.6)
; Δf = (1/√|g|) ∂_i(√|g| g^{ij} ∂_j f),  (∇f)^i = g^{ij} ∂_j f,  div V = (1/√|g|) ∂_i(√|g| V^i).
; Метрика g — матрица (список списков или тензор) в координатах coords либо имя: polar (r φ), cylindrical (r φ z),
; spherical (r θ φ): θ — полярный угол 0…π, φ — азимут (как в integrate-change); ds² = dr² + r² dθ² + r² sin²θ dφ².
; √|g| — как в form-hodge (DG.3a): множители (r, sin θ) считаются положительными — условие (positive-coordinates).
; Соглашения:
;   grad-metric f g coords — контравариантные компоненты (∇f)^i в координатном базисе ∂_i; опция 'orthonormal
;     (ортогональные координаты, g_ii > 0) — компоненты в ортонормированном репере ê_i = ∂_i/√g_ii: ∂_i f/√g_ii;
;   div-metric V g coords — V = (V^1 … V^n) в координатном базисе; опция 'orthonormal — V задан в ортонормированном репере
;     (V^i = V̂_i/√g_ii), т. е. привычные «физические» компоненты (V_r, V_θ, V_φ).
; Перекрёстная проверка — ∗d∗d f через form-hodge с той же метрикой и декартов Δ после замены (см. tests/pde-curv.lisp).
(module curvilinear
  (export coord-metric laplace-beltrami grad-metric div-metric))

(define (crvl-list x) (if (tensor? x) (tensor->list x) x))

; встроенная метрика по имени; имена координат — из списка coords (радиус первым)
(define (coord-metric name coords)
  (let ((xs (crvl-list coords)))
    (cond ((not (and (list? xs) (every? symbol? xs))) (error "coord-metric: координаты — список символов"))
          ((equal? name 'polar)
           (if (= (length xs) 2)
               (list (list 1 0) (list 0 (list '^ (car xs) 2)))
               (error "coord-metric: polar — две координаты (r φ)")))
          ((equal? name 'cylindrical)
           (if (= (length xs) 3)
               (list (list 1 0 0) (list 0 (list '^ (car xs) 2) 0) (list 0 0 1))
               (error "coord-metric: cylindrical — три координаты (r φ z)")))
          ((equal? name 'spherical)
           (if (= (length xs) 3)
               (list (list 1 0 0) (list 0 (list '^ (car xs) 2) 0)
                     (list 0 0 (list '* (list '^ (car xs) 2) (list '^ (list 'sin (cadr xs)) 2))))
               (error "coord-metric: spherical — три координаты (r θ φ)")))
          ((equal? name 'cartesian)
           (map (lambda (i) (map (lambda (j) (if (= i j) 1 0)) (range (length xs)))) (range (length xs))))
          (else (error "coord-metric: имя метрики — polar, cylindrical, spherical или cartesian")))))

(define (crvl-metric g xs who)
  (cond ((symbol? g) (coord-metric g xs))
        ((or (tensor? g) (list? g)) (crvl-list g))
        (else (error (string-append who ": метрика — имя (polar, cylindrical, spherical) или матрица")))))

; √|det g| по множителям (знак det — численно); условие (positive-coordinates) пишет form-hodge-помощник
(define (crvl-sqrtg gl)
  (let* ((d (curvature-normalize (det gl))) (s (forms::frm-det-sign d)))
    (forms::frm-sqrt-abs d s)))

(define (crvl-has-diff? e)
  (and (pair? e) (or (equal? (car e) 'diff) (any? crvl-has-diff? e))))

(define (crvl-tidy e)
  (let ((r (simplify (expand e))))
    (if (crvl-has-diff? r) r (curvature-normalize r))))

(define (crvl-prep f g xs who)
  (let* ((cs (crvl-list xs)) (gl (crvl-metric g cs who)))
    (list cs gl (crvl-list (metric-inverse gl cs)) (crvl-sqrtg gl))))

; (laplace-beltrami f g coords)
(define (laplace-beltrami f g xs)
  (let* ((p (crvl-prep f g xs "laplace-beltrami")) (cs (car p)) (gi (caddr p)) (sq (cadddr p)) (n (length cs))
         (flux (map (lambda (i)
                      (list '* sq (cons '+ (map (lambda (j) (list '* (nth (nth gi i) j) (diff (nth cs j) f))) (range n)))))
                    (range n))))
    (crvl-tidy (list '/ (cons '+ (map (lambda (i) (diff (nth cs i) (nth flux i))) (range n))) sq))))

(define (crvl-orthonormal? opt)
  (any? (lambda (o) (member? o '(orthonormal :orthonormal))) opt))

; √g_ii для ортонормированного репера: g диагональна, g_ii > 0
(define (crvl-scale gl i)
  (let ((n (length gl)))
    (if (any? (lambda (j) (and (not (= i j)) (not (equal? (curvature-normalize (nth (nth gl i) j)) 0)))) (range n))
        (error "orthonormal: координаты должны быть ортогональными (g диагональна)")
        (let ((gii (curvature-normalize (nth (nth gl i) i))))
          (forms::frm-sqrt-abs gii (forms::frm-det-sign gii))))))

; (grad-metric f g coords [orthonormal])
(define (grad-metric f g xs &rest opt)
  (let* ((p (crvl-prep f g xs "grad-metric")) (cs (car p)) (gl (cadr p)) (gi (caddr p)) (n (length cs)))
    (if (crvl-orthonormal? opt)
        (map (lambda (i) (crvl-tidy (list '/ (diff (nth cs i) f) (crvl-scale gl i)))) (range n))
        (map (lambda (i)
               (crvl-tidy (cons '+ (map (lambda (j) (list '* (nth (nth gi i) j) (diff (nth cs j) f))) (range n)))))
             (range n)))))

; (div-metric V g coords [orthonormal])
(define (div-metric v g xs &rest opt)
  (let* ((p (crvl-prep 0 g xs "div-metric")) (cs (car p)) (gl (cadr p)) (sq (cadddr p)) (n (length cs))
         (vl (crvl-list v)))
    (if (not (and (list? vl) (= (length vl) n)))
        (error "div-metric: поле — список из n компонент")
        (let ((vc (if (crvl-orthonormal? opt)
                      (map (lambda (i) (list '/ (nth vl i) (crvl-scale gl i))) (range n))
                      vl)))
          (crvl-tidy (list '/ (cons '+ (map (lambda (i) (diff (nth cs i) (list '* sq (nth vc i)))) (range n))) sq))))))
