; dg-killing.lisp — тесты шага DG.2.3: производная Ли, уравнения Киллинга, алгебра, интегралы геодезических (lib/killing.lisp).
; Эталоны: плоскость (3), S² (3, so(3)), S³ (6), Минковский 4D (10, Пуанкаре), Шварцшильд (4), FRW k = 0 (6).
; Решение — анзац с проверкой каждого вектора точно; «complete» только при найденных k = оценка сверху N.

(define dk-plane '((1 0) (0 1)))
(define dk-pxs '(x y))
(define dk-polar '((1 0) (0 (^ r 2))))
(define dk-s2 '((1 0) (0 (^ (sin th) 2))))
(define dk-s2xs '(th ph))
(define dk-s3 '((1 0 0) (0 (^ (sin ch) 2) 0) (0 0 (* (^ (sin ch) 2) (^ (sin th) 2)))))
(define dk-s3xs '(ch th ph))
(define dk-m4 '((-1 0 0 0) (0 1 0 0) (0 0 1 0) (0 0 0 1)))
(define dk-m4xs '(t x y z))
(define dk-f '(+ 1 (* -2 m (^ r -1))))
(define dk-schw (list (list (list '* -1 dk-f) 0 0 0) (list 0 (list '^ dk-f -1) 0 0)
                      (list 0 0 '(^ r 2) 0) (list 0 0 0 '(* (^ r 2) (^ (sin th) 2)))))
(define dk-sxs '(t r th ph))
(define dk-frw '((-1 0 0 0) (0 (^ (a t) 2) 0 0) (0 0 (^ (a t) 2) 0) (0 0 0 (^ (a t) 2))))
(define dk-h2 '(((^ y -2) 0) (0 (^ y -2))))
(define dk-h2xs '(x y))

(define (dk-zero? e) (equal? (curvature-normalize e) 0))
(define (dk-all-zero? l) (every? dk-zero? l))
(define (dk-get s key) (cdr (assoc key s)))
(define (dk-abs x) (if (< x 0) (- x) x))

; ---------- производная Ли ----------

(deftest "lie-derivative: скаляр — L_X f = X(f); L_X (x y) вдоль (x, y) равна 2xy"
  (assert-equal (lie-derivative '(x y) '(* x y) '() '(x y)) '(* 2 x y))
  (assert-equal (lie-derivative '(1 0) '(+ (* x x) y) '() '(x y)) '(* 2 x)))

(deftest "lie-derivative: вектор — L_X Y = [X, Y] (три независимых способа записи, антисимметрия)"
  (let* ((xs '(x y z)) (u '(y (* x z) 0)) (v '(z 0 (^ x 2))))
    (assert-equal (tensor->list (lie-derivative u v '(up) xs)) (lie-bracket u v xs))
    (assert-true (dk-all-zero? (map2 (lambda (a b) (list '+ a b)) (lie-bracket u v xs) (lie-bracket v u xs))))
    ;; [x ∂_y, ∂_x] = −∂_y, [∂_x, x ∂_y] = ∂_y
    (assert-equal (lie-bracket '(0 x) '(1 0) '(x y)) '(0 -1))
    (assert-equal (lie-bracket '(1 0) '(0 x) '(x y)) '(0 1))))

(deftest "lie-derivative: тождество Якоби для коммутаторов трёх полей"
  (let* ((xs '(x y z)) (a '(y (* x z) 0)) (b '(z 0 (^ x 2))) (c '(0 (* x y) (+ x z)))
         (j (map2 (lambda (p qr) (list '+ p qr))
                  (lie-bracket a (lie-bracket b c xs) xs)
                  (map2 (lambda (q r) (list '+ q r))
                        (lie-bracket b (lie-bracket c a xs) xs)
                        (lie-bracket c (lie-bracket a b xs) xs)))))
    (assert-true (dk-all-zero? j))))

(deftest "lie-derivative: 1-форма — формула Картана L_X ω = i_X dω + d(i_X ω) (через forms)"
  (let* ((xs '(x y z)) (om '((^ y 2) (* x z) (* x y))) (xv '(z (* x y) y))
         (w (vf-form1 om xs))
         (lhs (tensor->list (lie-derivative xv om '(down) xs)))
         (rhs (form-add (form-interior xv (form-d w)) (form-d (form-interior xv w)))))
    (assert-true (form-equal? rhs (vf-form1 lhs xs)))
    ;; поправка: подделка (знак перед d(i_X ω)) не совпадает
    (assert-equal (form-equal? (form-sub (form-interior xv (form-d w)) (form-d (form-interior xv w))) (vf-form1 lhs xs)) #f)))

(deftest "lie-derivative: тензор (0,2) — L_X g, у g = единица и X = x ∂_y: (L g)_{xy} = 1; (1,1): L_X δ = 0"
  (assert-equal (tensor->list (lie-derivative '(0 x) dk-plane '(down down) dk-pxs)) '((0 1) (1 0)))
  (assert-true (every? (lambda (r) (every? dk-zero? r))
                       (tensor->list (lie-derivative '((* x y) (+ x (^ y 2))) '((1 0) (0 1)) '(up down) dk-pxs)))))

(deftest "lie-derivative: ошибки — число компонент поля, длина вариантности, форма тензора"
  (assert-error (lie-derivative '(1) dk-plane '(down down) dk-pxs))
  (assert-error (lie-derivative '(1 0) dk-plane '(down) dk-pxs))
  (assert-error (lie-derivative '(1 0) dk-plane '(down left) dk-pxs)))

; ---------- уравнения Киллинга ----------

(deftest "killing-equations: плоскость — ∂ₓξ¹ = 0, ∂ᵧξ¹ + ∂ₓξ² = 0, ∂ᵧξ² = 0 для неизвестных функций"
  (let ((eqs (killing-equations dk-plane dk-pxs)))
    (assert-equal (length eqs) 3)
    (assert-equal eqs '((= (* 2 (diff (xi1 x y) x)) 0)
                        (= (+ (diff (xi1 x y) y) (diff (xi2 x y) x)) 0)
                        (= (* 2 (diff (xi2 x y) y)) 0)))))

(deftest "killing-equations: S² — при вектор-поле ∂_φ уравнений нет, при ∂_θ остаётся одно (2 sinθ cosθ)"
  (assert-equal (killing-equations dk-s2 dk-s2xs '(0 1)) '())
  (assert-equal (length (killing-equations dk-s2 dk-s2xs '(1 0))) 1))

(deftest "killing-check: эталонные векторы → #t, не киллинговы → #f"
  (assert-true (killing-check dk-plane dk-pxs '((* -1 y) x)))
  (assert-equal (killing-check dk-plane dk-pxs '(x y)) #f)
  (assert-equal (killing-check dk-plane dk-pxs '((* x y) 0)) #f)
  (assert-true (killing-check dk-s2 dk-s2xs '((cos ph) (* -1 (cot th) (sin ph)))))
  ;; подделка: перепутан знак — вектор уже не киллингов
  (assert-equal (killing-check dk-s2 dk-s2xs '((cos ph) (* (cot th) (sin ph)))) #f)
  (assert-equal (killing-check dk-s2 dk-s2xs '((sin ph) (* -1 (cot th) (sin ph)))) #f)
  (assert-true (killing-check dk-polar '(r ph) '((* -1 (cos ph)) (* (^ r -1) (sin ph))))))

(deftest "killing-residual: L_ξ g = 0 на найденных векторах (все компоненты)"
  (for-each (lambda (v)
              (assert-true (every? (lambda (r) (every? dk-zero? r))
                                   (tensor->list (killing-residual dk-s2 dk-s2xs v)))))
            (killing-vectors dk-s2 dk-s2xs)))

; ---------- решение: базис ----------

(deftest "killing: плоскость — 3 вектора, оценка 3, полный базис; ровно два сдвига и поворот"
  (let ((s (killing-summary dk-plane dk-pxs)))
    (assert-equal (dk-get s 'found) 3)
    (assert-equal (dk-get s 'bound) 3)
    (assert-true (dk-get s 'complete))
    (assert-true (member? '(1 0) (dk-get s 'vectors)))
    (assert-true (member? '(0 1) (dk-get s 'vectors)))
    (assert-true (member? '((* -1 y) x) (dk-get s 'vectors)))))

(deftest "killing: плоскость в полярных координатах — 3 вектора (∂_φ и два сдвига cos φ ∂_r ∓ sin φ/r ∂_φ)"
  (let ((s (killing-summary dk-polar '(r ph))))
    (assert-equal (dk-get s 'found) 3)
    (assert-true (dk-get s 'complete))
    (assert-true (every? (lambda (v) (killing-check dk-polar '(r ph) v)) (dk-get s 'vectors)))))

(deftest "killing: S² — 3 вектора (so(3)), оценка 3, полный"
  (let ((s (killing-summary dk-s2 dk-s2xs)))
    (assert-equal (dk-get s 'found) 3)
    (assert-equal (dk-get s 'bound) 3)
    (assert-true (dk-get s 'complete))
    (assert-true (member? '(0 1) (dk-get s 'vectors)))))

(deftest "killing: Минковский 4D — 10 векторов (Пуанкаре: 4 сдвига, 3 поворота, 3 буста), оценка 10, полный"
  (let ((s (killing-summary dk-m4 dk-m4xs)))
    (assert-equal (dk-get s 'found) 10)
    (assert-equal (dk-get s 'bound) 10)
    (assert-true (dk-get s 'complete))
    (assert-true (member? '(x t 0 0) (dk-get s 'vectors)))
    (assert-true (member? '(0 0 (* -1 z) y) (dk-get s 'vectors)))))

(deftest "killing: FRW k = 0 с произвольной a(t) — 6 векторов (сдвиги и повороты), оценка 6; буст ξ = x ∂_t + … нет"
  (let ((s (killing-summary dk-frw dk-m4xs)))
    (assert-equal (dk-get s 'found) 6)
    (assert-equal (dk-get s 'bound) 6)
    (assert-true (dk-get s 'complete))
    (assert-true (every? (lambda (v) (equal? (car v) 0)) (dk-get s 'vectors)))
    ;; буст Минковского не киллингов для FRW
    (assert-equal (killing-check dk-frw dk-m4xs '(x t 0 0)) #f)))

(deftest "killing: Шварцшильд — 4 вектора (∂_t и so(3)), оценка 4 (с ∇R и инвариантами), полный"
  (let ((s (killing-summary dk-schw dk-sxs)))
    (assert-equal (dk-get s 'found) 4)
    (assert-equal (dk-get s 'bound) 4)
    (assert-true (dk-get s 'complete))
    (assert-true (member? '(1 0 0 0) (dk-get s 'vectors)))
    (assert-true (member? '(0 0 0 1) (dk-get s 'vectors)))))

(deftest "killing: S³ — 6 векторов (so(4)), оценка 6, полный (уровень анзаца со степенью 3)"
  (let ((s (killing-summary dk-s3 dk-s3xs)))
    (assert-equal (dk-get s 'found) 6)
    (assert-equal (dk-get s 'bound) 6)
    (assert-true (dk-get s 'complete))
    (assert-true (every? (lambda (v) (killing-check dk-s3 dk-s3xs v)) (dk-get s 'vectors)))))

(deftest "killing: верхняя полуплоскость Лобачевского — анзац находит 2 из 3: оценка 3, complete = #f (честно); с атомами x², y² — 3"
  (let ((s (killing-summary dk-h2 dk-h2xs)))
    (assert-equal (dk-get s 'found) 2)
    (assert-equal (dk-get s 'bound) 3)
    (assert-equal (dk-get s 'complete) #f))
  (let ((s (killing-summary dk-h2 dk-h2xs '((1 x (^ x 2)) (1 y (^ y 2))) 2)))
    (assert-equal (dk-get s 'found) 3)
    (assert-true (dk-get s 'complete))
    (assert-true (member? '((+ (^ x 2) (* -1 (^ y 2))) (* 2 x y)) (dk-get s 'vectors)))))

(deftest "killing-bound: плоскость 3, плоскость 3D — 6, сфера S² — 3, Шварцшильд — 4"
  (assert-equal (killing-bound dk-plane dk-pxs) 3)
  (assert-equal (killing-bound '((1 0 0) (0 1 0) (0 0 1)) '(x y z)) 6)
  (assert-equal (killing-bound dk-s2 dk-s2xs) 3)
  (assert-equal (killing-bound dk-schw dk-sxs) 4))

(deftest "killing: метрика без симметрий — ни одного вектора, оценка 0, «полный» пустой базис"
  (let ((s (killing-summary '(((+ 1 (^ x 2) (^ y 2)) 0) (0 (+ 1 (* 3 (^ x 2)) (^ y 4)))) '(x y))))
    (assert-equal (dk-get s 'found) 0)
    (assert-equal (dk-get s 'bound) 0)
    (assert-equal (dk-get s 'vectors) '())))

; ---------- алгебра Ли ----------

(deftest "killing-algebra: S² — so(3): [ξ_i, ξ_j] = ±ξ_k, замкнута, Якоби"
  (let* ((vs (killing-vectors dk-s2 dk-s2xs)) (al (killing-algebra dk-s2 dk-s2xs vs)))
    (assert-equal (length al) 3)
    (assert-true (every? (lambda (e) (= 1 (length (cadr e)))) al))
    (assert-true (every? (lambda (e) (= 1 (dk-abs (cdr (car (cadr e)))))) al))
    (assert-true (killing-algebra-check dk-s2 dk-s2xs vs al))
    (assert-true (killing-jacobi? al 3))))

(deftest "killing-algebra: подделки таблицы — неверный знак, пропущенная пара, лишний член → #f"
  (let* ((vs (killing-vectors dk-s2 dk-s2xs)) (al (killing-algebra dk-s2 dk-s2xs vs))
         (flip (cons (list (car (car al)) (map (lambda (p) (cons (car p) (- (cdr p)))) (cadr (car al)))) (cdr al))))
    (assert-equal (killing-algebra-check dk-s2 dk-s2xs vs flip) #f)
    (assert-equal (killing-algebra-check dk-s2 dk-s2xs vs (cdr al)) #f)
    (assert-equal (killing-algebra-check dk-s2 dk-s2xs vs (cons (list '(0 1) '((0 . 1) (1 . 1))) (cdr al))) #f)
    (assert-equal (killing-algebra-check dk-s2 dk-s2xs vs '()) #f)))

(deftest "killing-algebra: набор не из векторов Киллинга или незамкнутый → #f"
  (assert-equal (killing-algebra dk-plane dk-pxs '((x y) (1 0))) #f)
  (assert-equal (killing-algebra-check dk-plane dk-pxs '((x y)) '()) #f))

(deftest "killing-algebra: плоскость — e(2): [∂_x, ξ_rot] = −∂_y, [∂_y, ξ_rot] = ∂_x, сдвиги коммутируют"
  (let* ((vs '((1 0) (0 1) ((* -1 y) x))) (al (killing-algebra dk-plane dk-pxs vs)))
    (assert-equal al '(((0 2) ((1 . 1))) ((1 2) ((0 . -1)))))
    (assert-true (killing-algebra-check dk-plane dk-pxs vs al))
    (assert-true (killing-jacobi? al 3))))

(deftest "killing-algebra: Шварцшильд — ∂_t центральный, остальные — so(3); Якоби"
  (let* ((vs (killing-vectors dk-schw dk-sxs)) (al (killing-algebra dk-schw dk-sxs vs)))
    (assert-equal (length al) 3)
    (assert-true (every? (lambda (e) (and (> (car (car e)) 0) (> (cadr (car e)) 0))) al))
    (assert-true (killing-algebra-check dk-schw dk-sxs vs al))
    (assert-true (killing-jacobi? al 4))))

(deftest "killing-algebra: Минковский 4D — алгебра Пуанкаре замкнута (24 ненулевых коммутатора), Якоби, подделка знака → #f"
  (let* ((vs (killing-vectors dk-m4 dk-m4xs)) (al (killing-algebra dk-m4 dk-m4xs vs)))
    (assert-equal (length al) 24)
    (assert-true (killing-jacobi? al 10))
    (assert-true (killing-algebra-check dk-m4 dk-m4xs vs al))
    (assert-equal (killing-algebra-check dk-m4 dk-m4xs vs
                                         (cons (list (car (car al)) (map (lambda (p) (cons (car p) (- (cdr p)))) (cadr (car al)))) (cdr al)))
                  #f)))

(deftest "killing-jacobi?: таблица, не удовлетворяющая тождеству Якоби → #f"
  (assert-true (killing-jacobi? '(((0 1) ((2 . 1))) ((1 2) ((0 . 1))) ((0 2) ((1 . -1)))) 3))
  (assert-equal (killing-jacobi? '(((0 1) ((2 . 1))) ((1 2) ((2 . 1))) ((0 2) ((1 . -1)))) 3) #f))

; ---------- первые интегралы геодезических ----------

(deftest "geodesic-integrals: Шварцшильд — энергия −(1−2m/r)ṫ и момент r² sin²θ φ̇ среди четырёх интегралов, все сохраняются"
  (let* ((vs (killing-vectors dk-schw dk-sxs)) (ints (geodesic-integrals dk-schw dk-sxs vs 's)))
    (assert-equal (length ints) 4)
    (assert-true (every? (lambda (i) (geodesic-integral-check dk-schw dk-sxs 's i)) ints))
    (assert-true (geodesic-integral-check dk-schw dk-sxs 's
                                          '(* (+ -1 (* 2 m (^ (r s) -1))) (diff (t s) s))))
    (assert-true (geodesic-integral-check dk-schw dk-sxs 's
                                          '(* (^ (r s) 2) (^ (sin (th s)) 2) (diff (ph s) s))))))

(deftest "geodesic-integral-check: подделки «интегралов» без сохранения → #f"
  (assert-equal (geodesic-integral-check dk-schw dk-sxs 's '(diff (t s) s)) #f)
  (assert-equal (geodesic-integral-check dk-schw dk-sxs 's '(diff (r s) s)) #f)
  (assert-equal (geodesic-integral-check dk-schw dk-sxs 's '(* (^ (r s) 2) (diff (ph s) s))) #f)
  (assert-equal (geodesic-integral-check dk-schw dk-sxs 's '(* (+ 1 (* 2 m (^ (r s) -1))) (diff (t s) s))) #f))

(deftest "geodesic-integrals: S² — момент вращения sin²θ φ̇ и два остальных; плоскость — p_x, p_y и L = x ẏ − y ẋ"
  (let* ((vs (killing-vectors dk-s2 dk-s2xs)) (ints (geodesic-integrals dk-s2 dk-s2xs vs 's)))
    (assert-equal (length ints) 3)
    (assert-true (every? (lambda (i) (geodesic-integral-check dk-s2 dk-s2xs 's i)) ints))
    (assert-true (geodesic-integral-check dk-s2 dk-s2xs 's '(* (^ (sin (th s)) 2) (diff (ph s) s)))))
  (assert-true (geodesic-integral-check dk-plane dk-pxs 's '(diff (x s) s)))
  (assert-true (geodesic-integral-check dk-plane dk-pxs 's '(+ (* (x s) (diff (y s) s)) (* -1 (y s) (diff (x s) s)))))
  (assert-equal (geodesic-integral-check dk-plane dk-pxs 's '(+ (* (x s) (diff (y s) s)) (* (y s) (diff (x s) s)))) #f)
  ;; квадратичный (норма скорости) тоже сохраняется
  (assert-true (geodesic-integral-check dk-s2 dk-s2xs 's
                                        '(+ (^ (diff (th s) s) 2) (* (^ (sin (th s)) 2) (^ (diff (ph s) s) 2))))))

(deftest "geodesic-integrals: Минковский 4D — 10 интегралов (импульс, момент, буст) сохраняются; FRW — только импульс и момент"
  (let* ((vs (killing-vectors dk-m4 dk-m4xs)) (ints (geodesic-integrals dk-m4 dk-m4xs vs 's)))
    (assert-equal (length ints) 10)
    (assert-true (every? (lambda (i) (geodesic-integral-check dk-m4 dk-m4xs 's i)) ints)))
  (assert-true (geodesic-integral-check dk-frw dk-m4xs 's '(* (^ (a (t s)) 2) (diff (x s) s))))
  (assert-equal (geodesic-integral-check dk-frw dk-m4xs 's '(diff (t s) s)) #f))
