; elliptic.lisp — тесты A3′.3 (часть): численные значения и производные эллиптических голов.

(deftest "a3p3: полные K(k) и E(k) — известные значения"
  (assert-true (< (abs (- (eval-num '(elliptic-k 1/2)) 1.685750354812596)) 1e-12))
  (assert-true (< (abs (- (eval-num '(elliptic-ec 1/2)) 1.4674622093394272)) 1e-12))
  ; K(0) = E(0) = π/2
  (assert-true (< (abs (- (eval-num '(elliptic-k 0)) 1.5707963267948966)) 1e-12))
  (assert-true (< (abs (- (eval-num '(elliptic-ec 0)) 1.5707963267948966)) 1e-12)))

(deftest "a3p3: неполные F, E, Π — численно и монотонно"
  (let ((f1 (eval-num '(elliptic-f 1/2 1/2)))
        (f2 (eval-num '(elliptic-f 1 1/2))))
    (assert-true (number? f1))
    (assert-true (> f2 f1)))
  (assert-true (< (abs (- (eval-num '(elliptic-e 1/2 1/2)) 0.4950017030164152)) 1e-12))
  (assert-true (number? (eval-num '(elliptic-pi 1/5 1/2 1/2)))))

(deftest "a3p3: производные по φ (d/dφ F, E, Π)"
  ; d/dφ F(φ,k) = 1/√(1−k² sin²φ)
  (let* ((d (diff 'phi '(elliptic-f phi 1/2)))
         (v (eval-num (subst '(phi 3/10) d)))
         (ref (/ 1 (sqrt (- 1 (* 1/4 (^ (sin 3/10) 2)))))))
    (assert-true (< (abs (- v (eval-num ref))) 1e-10)))
  ; d/dφ E(φ,k) = √(1−k² sin²φ)
  (let* ((d (diff 'phi '(elliptic-e phi 1/2)))
         (v (eval-num (subst '(phi 3/10) d)))
         (ref (sqrt (- 1 (* 1/4 (^ (sin 3/10) 2))))))
    (assert-true (< (abs (- v (eval-num ref))) 1e-10)))
  ; d/dφ Π(n;φ,k) = 1/((1−n sin²φ)√(1−k² sin²φ))
  (let* ((d (diff 'phi '(elliptic-pi 1/5 phi 1/2)))
         (s2 (^ (sin 3/10) 2))
         (v (eval-num (subst '(phi 3/10) d)))
         (ref (/ 1 (* (- 1 (* 1/5 s2)) (sqrt (- 1 (* 1/4 s2)))))))
    (assert-true (< (abs (- v (eval-num ref))) 1e-10))))

; ---------- A3′.3: таблица приведения к F/E ----------

(deftest "a3p3: таблица — 1/√(1−x⁴), F и E (с численной проверкой)"
  ; первый род: ответ через F, проверка квадратурой
  (let* ((e '(^ (+ 1 (* -1 (^ x 4))) -1/2))
         (a (integrate e 'x)))
    (assert-true (contains-sym? a 'elliptic-f))
    (assert-true (integrate::int-ell-check a e 'x)))
  ; F(asin x, 1/2)
  (let* ((e '(^ (* (+ 1 (* -1 (^ x 2))) (+ 1 (* -1/4 (^ x 2)))) -1/2))
         (a (integrate e 'x)))
    (assert-equal (car a) 'elliptic-f)
    (assert-true (integrate::int-ell-check a e 'x)))
  ; E(asin x, 1/2)
  (let* ((e '(* (^ (+ 1 (* -1 (^ x 2))) -1/2) (^ (+ 1 (* -1/4 (^ x 2))) 1/2)))
         (a (integrate e 'x)))
    (assert-equal (car a) 'elliptic-e)
    (assert-true (integrate::int-ell-check a e 'x))))

(deftest "a3p3: вне таблицы — честный отказ, подделка отвергается"
  ; 1/√(x⁴+2) вне таблицы (четвертая степень не сводится к 1−x⁴); с RUBI.6.5 отвечает Rubi (EllipticF от 2·atan) —
  ; невычисленный интеграл или ответ с elliptic-f, прошедший численную проверку
  (let* ((e '(^ (+ 2 (^ x 4)) -1/2)) (a (integrate e 'x)))
    (assert-true (or (equal? (car a) 'integrate)
                     (and (contains-sym? a 'elliptic-f) (integrate::int-ell-check a e 'x)))))
  ; E вместо F для первого рода не проходит численную проверку
  (assert-equal (integrate::int-ell-check
                 '(elliptic-e (asin x) 1/2)
                 '(^ (* (+ 1 (* -1 (^ x 2))) (+ 1 (* -1/4 (^ x 2)))) -1/2)
                 'x)
                #f))

(deftest "a3p3: кубика x³+1 — комплексный модуль, производная верна"
  (let* ((e '(^ (+ 1 (^ x 3)) -1/2))
         (a (integrate e 'x)))
    (assert-true (contains-sym? a 'elliptic-f))
    ; сертификат: конечные разности ответа = 1/√(x³+1) в трёх точках
    (assert-true (integrate::int-ell-cubic-check (integrate::int-ell-cubic-answer 'x) 'x))
    ; разность значений = определённый интеграл 0..1 (квадратура 0.9096042426549512)
    (let ((v (integrate::int-ell-re (eval-num (subst '(x 1) a))))
          (v0 (integrate::int-ell-re (eval-num (subst '(x 0) a)))))
      (assert-true (number? v))
      (assert-true (< (abs (- (- v v0) 0.9096042426549512)) 1/100000)))))

; ---------- A3′.6: расширенная таблица и Π ----------

(define (a3p6-nonelementary? e)
  (let* ((r (capture-conditions (lambda () (integrate e 'x))))
         (cs (cadr r)))
    (any? (lambda (pr) (and (pair? (car pr)) (equal? (car (car pr)) 'risch-nonelementary))) cs)))

(define a3p6-rows
  (list '(* (^ x 2) (^ (- 1 (^ x 4)) -1/2))
        (list '^ '(+ 2 (* 3 (^ x 3))) -1/2)
        (list '^ '(- 1 (^ x 3)) -1/2)
        (list '^ '(* (- x 1) (- x 2) (- x 3)) -1/2)
        (list '^ '(* (+ (^ x 2) 4) (+ (^ x 2) 1)) -1/2)
        (list '^ '(* (- 4 (^ x 2)) (- 1 (^ x 2))) -1/2)))

(deftest "a3p6: новые строки таблицы — ответ через F/E/K, сертификат проходит"
  (assert-true
   (every? (lambda (e)
             (let* ((f (integrate::int-ell-form e 'x))
                    (F (integrate e 'x)))
               (and f
                    (not (integrate::int-unevaluated? F))
                    (integrate::int-ell-cert-ok? f F e 'x)
                    (or (contains-sym? F 'elliptic-f)
                        (contains-sym? F 'elliptic-e)
                        (contains-sym? F 'elliptic-k)))))
           a3p6-rows)))

(deftest "a3p6: Π третьего рода — ответ, сертификат и род"
  (let* ((e '(/ 1 (* (- 1 (* 1/2 (^ x 2))) (^ (* (- 1 (^ x 2)) (- 1 (* 1/4 (^ x 2)))) 1/2))))
         (F (integrate e 'x)))
    (assert-equal (simplify F) (simplify '(elliptic-pi 1/2 (asin x) 1/2)))
    (assert-true (integrate::int-ell-check F e 'x))
    ; третий род: nonelementary не заявляется
    (assert-true (not (a3p6-nonelementary? e))))
  ; первый род — nonelementary есть, второй (E) — нет
  (assert-true (a3p6-nonelementary? (list '^ '(* (- 4 (^ x 2)) (- 1 (^ x 2))) -1/2)))
  (assert-true (not (a3p6-nonelementary? '(* (^ (- 1 (^ x 2)) -1/2)
                                              (^ (- 1 (* 1/4 (^ x 2))) 1/2))))))

(deftest "a3p6: подделка модуля k и параметра Π ловится сертификатом"
  (let ((e (list '^ '(* (- 4 (^ x 2)) (- 1 (^ x 2))) -1/2)))
    (assert-true (integrate::int-ell-check '(* 1/2 (elliptic-f (asin x) 1/2)) e 'x))
    (assert-true (not (integrate::int-ell-check '(* 1/2 (elliptic-f (asin x) 1/3)) e 'x))))
  (let ((e '(/ 1 (* (- 1 (* 1/2 (^ x 2))) (^ (* (- 1 (^ x 2)) (- 1 (* 1/4 (^ x 2)))) 1/2)))))
    (assert-true (not (integrate::int-ell-check '(elliptic-pi 1/3 (asin x) 1/2) e 'x)))))

; ---------- ELL.2: численная проверка ответов с эллиптическими функциями ----------
; eval-num считает F/E/Π главным значением, а формулы Rubi используют продолжение по периодам, поэтому
; в произвольной точке F′ и f расходятся знаком мнимой части (ветвь √) — это не ошибка ответа. Проверка
; судит по точкам, где И f, И F′ вещественны (≥ 3 совпадения); подделки модуля, параметра Π, амплитуды
; и знака там не совпадают и не подтверждаются.

(deftest "ell2: верные F/E/Π подтверждаются, подделки отвергаются"
  ; первый род: ∫dx/√(1−x⁴) = (1/√2)·F(asin(√2x/√(1+x²)), 1/√2)
  (let ((f1 '(^ (+ 1 (* -1 (^ x 4))) -1/2))
        (F1 '(* (/ 1 (^ 2 1/2))
                (elliptic-f (asin (/ (* (^ 2 1/2) x) (^ (+ 1 (^ x 2)) 1/2))) (/ 1 (^ 2 1/2))))))
    (assert-true (int-check F1 f1 'x))
    (assert-equal (int-check-how F1 f1 'x) 'numeric)
    ; модуль k → 1/2 и смена знака — неверные ответы (в записи k; формально 'bad или 'skip — оба не приняты)
    (assert-true (not (member? (integrate::int-check-rubi-formal
                                '(* (/ 1 (^ 2 1/2))
                                    (elliptic-f (asin (/ (* (^ 2 1/2) x) (^ (+ 1 (^ x 2)) 1/2))) 1/2))
                                f1 'x)
                              '(simplify together numeric))))
    (assert-true (not (int-check (list '* -1 F1) f1 'x))))
  ; первый род с амплитудой asin x: F(asin x, 1/2) и подделки модуля/амплитуды
  (let ((f2 '(^ (* (+ 1 (* -1 (^ x 2))) (+ 1 (* -1/4 (^ x 2)))) -1/2)))
    (assert-equal (integrate::int-check-rubi-formal '(elliptic-f (asin x) 1/2) f2 'x) 'numeric)
    (assert-true (not (int-check '(elliptic-f (asin x) 1/3) f2 'x)))
    (assert-true (not (int-check '(elliptic-f (asin (* 2 x)) 1/2) f2 'x))))
  ; второй род: ∫√(1−x²/4)/√(1−x²) dx = E(asin x, 1/2)
  (let ((f3 '(* (^ (+ 1 (* -1 (^ x 2))) -1/2) (^ (+ 1 (* -1/4 (^ x 2))) 1/2))))
    (assert-equal (integrate::int-check-rubi-formal '(elliptic-e (asin x) 1/2) f3 'x) 'numeric)
    (assert-true (not (int-check '(elliptic-e (asin x) 1/3) f3 'x))))
  ; третий род: Π(1/2; asin x, 1/2) и подделка параметра n
  (let ((f4 '(/ 1 (* (- 1 (* 1/2 (^ x 2)))
                     (^ (* (- 1 (^ x 2)) (- 1 (* 1/4 (^ x 2)))) 1/2)))))
    (assert-equal (integrate::int-check-rubi-formal '(elliptic-pi 1/2 (asin x) 1/2) f4 'x) 'numeric)
    (assert-true (not (int-check '(elliptic-pi 1/3 (asin x) 1/2) f4 'x)))
    (assert-true (not (int-check '(elliptic-pi 1/2 (asin x) 1/3) f4 'x))))
  ; модуль m = 2 (k = √2): F/E в главном значении комплексны, ответ подтверждается символьно
  (let ((f5 '(^ (+ 1 (* -2 (^ (sin x) 2))) 1/2)))
    (assert-true (int-check '(elliptic-e x (^ 2 1/2)) f5 'x))
    (assert-true (not (int-check '(elliptic-e x 3/2) f5 'x)))))

; ---------- ELL.3: численное Π на Lisp (комплексные аргументы) ----------
(deftest "ell3: Π на Lisp совпадает с eval-num, при n = 0 — с F, и держит производную"
  ; вещественные аргументы: у F# Π считается квадратурой Симпсона — независимая сверка
  (for-each
   (lambda (c)
     (let* ((n (car c)) (phi (cadr c)) (k (caddr c))
            (ref (eval-num (list 'elliptic-pi n phi k)))
            (mine (elliptic-pi-num n phi k)))
       (assert-true (and mine (number? ref)
                         (< (abs (- (car mine) ref)) (* 1e-10 (+ 1 (abs ref))))))))
   '((1/2 7/10 3/10) (1/3 1/2 1/2) (9/10 1 1/2) (-1/2 1/5 2/5)))
  ; Π(0; φ, k) = F(φ, k)
  (for-each
   (lambda (c)
     (let* ((phi (car c)) (k (cadr c))
            (ref (eval-num (list 'elliptic-f phi k)))
            (mine (elliptic-pi-num 0.0 phi k)))
       (assert-true (and mine (< (abs (- (car mine) ref)) (* 1e-10 (+ 1 (abs ref))))))))
   '((7/10 3/10) (1 1/2) (3/10 9/10)))
  ; комплексный модуль k = 1.4: производная Π по φ равна подынтегральному (центральная разность)
  (let* ((n (cons 1/2 0.0)) (k (cons 7/5 0.0)) (h 1e-6)
         (a (elliptic-pi-num n (cons (- 0.4 h) 0.0) k))
         (b (elliptic-pi-num n (cons (+ 0.4 h) 0.0) k)))
    (assert-true (and a b))
    (let* ((der (/ (- (car b) (car a)) (* 2 h)))
           (s (sin 0.4))
           (ex (/ 1.0 (* (- 1.0 (* 1/2 s s)) (sqrt (- 1.0 (* 49/25 s s)))))))
      (assert-true (< (abs (- der ex)) (* 1e-6 (+ 1 (abs ex))))))))

; ---------- ELL.3.1: atan2 с комплексным аргументом на Lisp ----------
(deftest "ell3.1: atan2 совпадает с вещественным и даёт главную ветвь при комплексном y"
  ; вещественные аргументы — сверка со встроенным atan2 (все квадранты и граница x < 0)
  (for-each
   (lambda (c)
     (let* ((y (car c)) (x (cadr c))
            (ref (eval-num (list 'atan2 y x)))
            (mine (elliptic-atan2-num y x)))
       (assert-true (and mine (number? ref)
                         (< (abs (- (car mine) ref)) 1e-12)))))
   '((1.0 0.0) (0.0 -1.0) (-1.0 0.0) (7/10 3/10) (-7/10 3/10) (0.0 2.0)))
  ; atan2(i, 2) = −i·log((2 + i·i)/√(2² + i²)) = −i·log(1/√3) = i·½·ln 3
  (let ((v (elliptic-atan2-num (cons 0.0 1.0) 2.0)))
    (assert-true v)
    (assert-true (< (abs (car v)) 1e-12))
    (assert-true (< (abs (- (cdr v) (* 0.5 (log 3.0)))) 1e-12))))

; ---------- ELL.3.2: Карлсон R_F, R_C, R_J и Π через них ----------
(deftest "ell3.2: R_F, K, E(k) и Π через R_J совпадают с квадратурой определения"
  (define (c-near? a b tol) (< (num-abs (- a b)) (* tol (+ 1 (num-abs b)))))
  ; R_F(1,1,1) = 1; K(0) = π/2; K(1/2) = 1.6857503548125963
  (assert-true (c-near? (car (elliptic-rf-num 1.0 1.0 1.0)) 1.0 1e-13))
  (assert-true (c-near? (car (elliptic-k-num 0.0)) 1.5707963267948966 1e-13))
  (assert-true (c-near? (car (elliptic-k-num 1/2)) 1.6857503548125963 1e-12))
  ; E(k = 1/2) = 1.4674622093394272
  (assert-true (c-near? (car (elliptic-ec-num 1/2)) 1.4674622093394272 1e-12))
  ; Π(0.5; π/2; 0) = π/(2√(1−0.5)) = 2.221441469079183
  (assert-true (c-near? (car (elliptic-pi-num 1/2 1.5707963267948966 0.0))
                        2.221441469079183 1e-12))
  ; Π через R_J против квадратуры определения (та же ветвь), вещественные и комплексные
  (for-each
   (lambda (c)
     (let* ((n (car c)) (phi (cadr c)) (k (caddr c))
            (a (elliptic-pi-num n phi k))
            (b (elliptic-pi-quad n phi k)))
       (assert-true (and a b (< (num-abs (- (car a) (car b))) (* 1e-10 (+ 1 (num-abs (car b)))))))))
   '((1/2 7/10 3/10) (1/3 1/2 1/2) (9/10 1 1/2) (1/2 -2 1/2) (1/2 3.5 0.4)
     (1/2 (2.0 . 0.5) 0.3) (1/2 7/10 (1.4 . 0.0)))))

; INT.ELL.PI-C: eval-num считает Π с комплексными аргументами (Карлсон, R_J) — проверка по определению:
; (Π(φ+h) − Π(φ−h))/2h = 1/((1 − n·sin²φ)·√(1 − k²·sin²φ)); раньше значение «не число» (ответы порта через Π(…, %i) не проверялись)
(deftest "elliptic: eval-num Π с комплексными n, φ, k — производная по φ равна подынтегральной"
  (for-each
   (lambda (c)
     (let* ((n (car c)) (phi (cadr c)) (k (caddr c)) (h 1e-5)
            (d (eval-num (list '/ (list '- (list 'elliptic-pi n (list '+ phi h) k) (list 'elliptic-pi n (list '- phi h) k)) (* 2 h))))
            (f (eval-num (list '/ 1 (list '* (list '- 1 (list '* n (list '^ (list 'sin phi) 2)))
                                             (list 'sqrt (list '- 1 (list '* (list '^ k 2) (list '^ (list 'sin phi) 2)))))))))
       (assert-true (< (eval-num (list 'abs (list '- d f))) 1e-6))))
   '(((* 1/5 %i) 0.9 0.4) (1/2 0.4 (+ 0.6 (* 0.3 %i))) (-1 4.0 %i) ((+ 0.3 (* 0.4 %i)) 2.0 (* 1.5 %i)))))
