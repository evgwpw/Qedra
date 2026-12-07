; lean/ne.lisp — генератор отрицательных сертификатов LEAN.NE (шаг LEAN.NE.8, карточка lean1.md).
; Вход — подынтегральное выражение класса A·e^(x²)/(b·x + c): A ≠ 0, b ≠ 0, c, все рациональные.
; Выход — текст .lean с теоремой «у f нет элементарной первообразной»: она применяет
; Spivak.ExpSq.Gauss.exp_rat_simple_pole_not_elementary (простой полюс в x = −c/b,
; после нормировки r = A'/(x − a), A' = A/b, a = −c/b).
; Форма вне класса — (unsupported причина), как у lean-emit-antiderivative.
;
; Сертификат не берётся из таблицы Риша: p и r восстанавливаются из формы интеграла.
(module lean-ne
  (export lean-ne-certificate lean-ne-shape))

; ----- числа: литерал ℚ для Lean -----

(define (lean-ne-num n)
  (cond ((integer? n) (string-append "(" (number->string n) " : ℚ)"))
        ((equal? (type-of n) 'rational)
         (let ((parts (string-split (number->string n) "/")))
           (if (= (length parts) 2)
               (string-append "((" (car parts) " : ℚ) / (" (cadr parts) " : ℚ))")
               (string-append "(" (number->string n) " : ℚ)"))))
        (else (string-append "(" (number->string n) " : ℚ)"))))

(define (lean-ne-nonzero-number? n) (and (number? n) (not (equal? n 0))))

; ----- линейная форма по x: (b . c) для b·x + c; #f — не линейная -----

(define (lean-ne-linear e x)
  (cond ((equal? e x) (cons 1 0))
        ((number? e) (cons 0 e))
        ((not (pair? e)) #f)
        (else
         (let ((h (car e)) (args (cdr e)))
           (cond
            ((and (equal? h '+) (= (length args) 2))
             (let ((p (lean-ne-linear (car args) x)) (q (lean-ne-linear (cadr args) x)))
               (if (and p q) (cons (+ (car p) (car q)) (+ (cdr p) (cdr q))) #f)))
            ((and (equal? h '-) (= (length args) 2))
             (let ((p (lean-ne-linear (car args) x)) (q (lean-ne-linear (cadr args) x)))
               (if (and p q) (cons (- (car p) (car q)) (- (cdr p) (cdr q))) #f)))
            ((and (equal? h '-) (= (length args) 1))
             (let ((p (lean-ne-linear (car args) x)))
               (if p (cons (- (car p)) (- (cdr p))) #f)))
            ((and (equal? h '*) (= (length args) 2))
             (let ((u (car args)) (v (cadr args)))
               (cond ((and (number? u) (lean-ne-linear v x))
                      (let ((p (lean-ne-linear v x))) (cons (* u (car p)) (* u (cdr p)))))
                     ((and (number? v) (lean-ne-linear u x))
                      (let ((p (lean-ne-linear u x))) (cons (* v (car p)) (* v (cdr p)))))
                     (else #f))))
            ((and (equal? h '/) (= (length args) 2) (lean-ne-nonzero-number? (cadr args)))
             (let ((p (lean-ne-linear (car args) x)) (d (cadr args)))
               (if p (cons (/ (car p) d) (/ (cdr p) d)) #f)))
            (else #f))))))

; ----- множители произведения (унарный минус — множитель −1) -----

(define (lean-ne-factor-list xs)
  (if (null? xs) '() (append (lean-ne-factors (car xs)) (lean-ne-factor-list (cdr xs)))))

(define (lean-ne-factors e)
  (cond ((and (pair? e) (equal? (car e) '*)) (lean-ne-factor-list (cdr e)))
        ((and (pair? e) (equal? (car e) '-) (= (length e) 2))
         (cons -1 (lean-ne-factors (cadr e))))
        ; деление на нечисло — это множитель (^ знаменатель -1)
        ((and (pair? e) (equal? (car e) '/) (= (length e) 3) (not (number? (caddr e))))
         (append (lean-ne-factors (cadr e)) (list (list '^ (caddr e) -1))))
        (else (list e))))

; ----- множитель e^(±x²): 1, -1 либо #f -----

; x^m при целом m ≥ 2; #f — не степень x
(define (lean-ne-x-pow e x)
  (if (and (pair? e) (equal? (car e) '^) (= (length e) 3) (equal? (cadr e) x)
           (integer? (caddr e)) (>= (caddr e) 2))
      (caddr e)
      #f))

; семейство e^(±x^k): 1 / -1 для k = 2 (старый путь) либо (k . sign) для k ≥ 3
(define (lean-ne-exp-family e x)
  (if (and (pair? e) (equal? (car e) 'exp) (= (length e) 2))
      (let ((a (cadr e)))
        (let ((m (lean-ne-x-pow a x)))
          (if m
              (if (= m 2) 1 (cons m 1))
              ; отрицательные формы: -x^m, 0 - x^m, -1 * x^m
              (let ((b (cond ((and (pair? a) (equal? (car a) '-) (= (length a) 2)) (cadr a))
                             ((and (pair? a) (equal? (car a) '-) (= (length a) 3)
                                   (equal? (cadr a) 0)) (caddr a))
                             ((and (pair? a) (equal? (car a) '*) (= (length a) 3)
                                   (equal? (cadr a) -1)) (caddr a))
                             (else #f))))
                (if b
                    (let ((m (lean-ne-x-pow b x)))
                      (if m (if (= m 2) -1 (cons m -1)) #f))
                    #f)))))
      #f))

; ----- множитель 1/(b·x + c): (b . c); 'multi — полюс кратности > 1; #f — не он -----

(define (lean-ne-recip-linear e x)
  (cond ((and (pair? e) (equal? (car e) '^) (= (length e) 3) (equal? (caddr e) -1))
         (let ((base (cadr e)))
           (cond ((lean-ne-linear base x) (lean-ne-linear base x))
                 ((and (pair? base) (equal? (car base) '^) (= (length base) 3)
                       (integer? (caddr base)) (>= (caddr base) 2)
                       (lean-ne-linear (cadr base) x))
                  'multi)
                 (else #f))))
        ((and (pair? e) (equal? (car e) '/) (= (length e) 3) (equal? (cadr e) 1))
         (lean-ne-linear (caddr e) x))
        (else #f)))

; ----- полиномиальный множитель r = P(x): коэффициенты по возрастанию степени -----

(define (lean-ne-cnorm cs)
  (cond ((null? cs) '(0))
        ((equal? (car (reverse cs)) 0)
         (let ((r (lean-ne-cnorm (reverse (cdr (reverse cs))))))
           (if (and (= (length r) 1) (equal? (car r) 0)) '(0) r)))
        (else cs)))

(define (lean-ne-cget cs k)
  (cond ((null? cs) 0)
        ((= k 0) (car cs))
        (else (lean-ne-cget (cdr cs) (- k 1)))))

(define (lean-ne-cdeg cs)
  (let loop ((xs cs) (k 0) (d -1))
    (if (null? xs) d (loop (cdr xs) (+ k 1) (if (equal? (car xs) 0) d k)))))

(define (lean-ne-czeros n) (if (= n 0) '() (cons 0 (lean-ne-czeros (- n 1)))))

(define (lean-ne-cadd a b)
  (let loop ((xs a) (ys b) (acc '()))
    (cond ((and (null? xs) (null? ys)) (lean-ne-cnorm (reverse acc)))
          (else
           (loop (if (null? xs) '() (cdr xs))
                 (if (null? ys) '() (cdr ys))
                 (cons (+ (if (null? xs) 0 (car xs)) (if (null? ys) 0 (car ys))) acc))))))

(define (lean-ne-cscale a k) (lean-ne-cnorm (map (lambda (c) (* c k)) a)))

(define (lean-ne-cshift a k) (append (lean-ne-czeros k) a))

(define (lean-ne-cmul a b)
  (let ((da (lean-ne-cdeg a)))
    (if (< da 0)
        '(0)
        (let loop ((i 0) (acc '(0)))
          (if (> i da)
              (lean-ne-cnorm acc)
              (loop (+ i 1)
                    (lean-ne-cadd acc (lean-ne-cshift (lean-ne-cscale b (lean-ne-cget a i)) i))))))))

; разбор выражения как полинома от x; #f — не полином (функции, отрицательные степени и т. п.)
(define (lean-ne-cpoly e x)
  (cond ((number? e) (list e))
        ((equal? e x) (list 0 1))
        ((not (pair? e)) #f)
        (else
         (let ((h (car e)) (args (cdr e)))
           (cond
            ((equal? h '+)
             (let loop ((as args) (acc '(0)))
               (if (null? as)
                   (lean-ne-cnorm acc)
                   (let ((p (lean-ne-cpoly (car as) x)))
                     (if p (loop (cdr as) (lean-ne-cadd acc p)) #f)))))
            ((and (equal? h '-) (= (length args) 2))
             (let ((p (lean-ne-cpoly (car args) x)) (q (lean-ne-cpoly (cadr args) x)))
               (if (and p q) (lean-ne-cadd p (lean-ne-cscale q -1)) #f)))
            ((and (equal? h '-) (= (length args) 1))
             (let ((p (lean-ne-cpoly (car args) x))) (if p (lean-ne-cscale p -1) #f)))
            ((equal? h '*)
             (let loop ((as args) (acc '(1)))
               (if (null? as)
                   (lean-ne-cnorm acc)
                   (let ((p (lean-ne-cpoly (car as) x)))
                     (if p (loop (cdr as) (lean-ne-cmul acc p)) #f)))))
            ((and (equal? h '/) (= (length args) 2) (lean-ne-nonzero-number? (cadr args)))
             (let ((p (lean-ne-cpoly (car args) x)))
               (if p (lean-ne-cscale p (/ 1 (cadr args))) #f)))
            ((and (equal? h '^) (= (length args) 2) (integer? (cadr args)) (>= (cadr args) 0))
             (let ((p (lean-ne-cpoly (car args) x)) (n (cadr args)))
               (if (not p)
                   #f
                   (let loop ((k n) (acc '(1)))
                     (if (= k 0) acc (loop (- k 1) (lean-ne-cmul acc p)))))))
            (else #f))))))

; коэффициенты Q в виде списка (низ → верх) из alist (степень . коэффициент)
(define (lean-ne-aget al k)
  (cond ((null? al) 0) ((= (car (car al)) k) (cdr (car al))) (else (lean-ne-aget (cdr al) k))))

(define (lean-ne-alist-coeffs al d)
  (let loop ((k 0) (acc '()))
    (if (> k d)
        (lean-ne-cnorm (reverse acc))
        (loop (+ k 1) (cons (lean-ne-aget al k) acc)))))

; спуск по степеням: Q′ + b·Q = P − c, b = 2·fam·X; вернуть (ok poly fam Q c P)
(define (lean-ne-solve-poly P fam)
  (let ((D (lean-ne-cdeg P)))
    (cond ((< D 0) (list 'unsupported "нулевое подынтегральное"))
          ((= D 0) (list 'unsupported "r-полином нулевой степени — это класс A·e^(x^2)"))
          (else
           (let ((b2 (* 2 fam)) (d (- D 1)))
             (let loop ((j d) (al (list (cons d (/ (lean-ne-cget P D) b2)))))
               (if (< j 1)
                   (let ((c (- (lean-ne-cget P 0) (lean-ne-aget al 1))))
                     (if (equal? c 0)
                         (list 'unsupported "полиномиальный r: остаток 0, первообразная элементарна")
                         (list 'ok 'poly fam (lean-ne-alist-coeffs al d) c P)))
                   (loop (- j 1)
                         (cons (cons (- j 1)
                                     (/ (- (lean-ne-cget P j)
                                           (* (+ j 1) (lean-ne-aget al (+ j 1))))
                                        b2))
                               al)))))))))

; ----- класс e^(±x^k), k ≥ 3: общее деление на L(Q) = Q′ + b·Q, остаток R степени < deg b -----

; коэффициенты b = s·k·x^(k−1) (низ → верх)
(define (lean-ne-bcoefs k s)
  (append (lean-ne-czeros (- k 1)) (list (* s k))))

; производная полинома: коэффициенты Q′
(define (lean-ne-cderiv cs)
  (let loop ((xs (cdr cs)) (j 1) (acc '()))
    (if (null? xs)
        (lean-ne-cnorm (reverse acc))
        (loop (cdr xs) (+ j 1) (cons (* j (car xs)) acc)))))

; L(Q) = Q′ + b·Q
(define (lean-ne-clq Q bs)
  (lean-ne-cadd (lean-ne-cderiv Q) (lean-ne-cmul bs Q)))

; деление: P = Q′ + b·Q + R, deg R < deg b; вернуть (ok Q R) либо (elementary) при R = 0
(define (lean-ne-solve-small P bs)
  (let* ((k (- (length (lean-ne-cnorm bs)) 1))
         (lead (lean-ne-cget bs k))
         (D (lean-ne-cdeg P)))
    (cond ((< D 0) (list 'unsupported "нулевое подынтегральное"))
          ((< D k)
           ; P уже мал: Q = 0, R = P
           (list 'ok '(0) (lean-ne-cnorm P)))
          (else
           (let ((d (- D k)))
             (let loop ((j D) (al '()))
               (if (< j k)
                   (let* ((Q (lean-ne-alist-coeffs al d))
                          (R (lean-ne-cadd P (lean-ne-cscale (lean-ne-clq Q bs) -1))))
                     (if (< (lean-ne-cdeg R) 0)
                         (list 'unsupported "класс e^(±x^k): остаток 0, первообразная элементарна")
                         (list 'ok Q (lean-ne-cnorm R))))
                   (let ((known (+ (* (+ j 1) (lean-ne-aget al (+ j 1)))
                                   (let sum ((i 0) (acc 0))
                                     (if (>= i k)
                                         acc
                                         (sum (+ i 1)
                                              (+ acc (* (lean-ne-cget bs i)
                                                        (lean-ne-aget al (- j i))))))))))
                     (loop (- j 1)
                           (cons (cons (- j k) (/ (- (lean-ne-cget P j) known) lead)) al))))))))))

; выбор пути: k = 2 — старый (остаток-константа при b = ±2X), k ≥ 3 — общий остаток R
(define (lean-ne-solve-expr P fam)
  (if (pair? fam)
      (let ((k (car fam)) (s (cdr fam)))
        (if (and (= k 4) (= s -1))
            (let ((r (lean-ne-solve-small P (lean-ne-bcoefs k s))))
              (if (equal? (car r) 'ok)
                  (list 'ok 'expk k s (cadr r) (caddr r) P)
                  r))
            (list 'unsupported
                  (string-append "класс e^(±x^" (number->string k)
                                 ") пока не поддержан (есть k = 2 и e^(−x^4))"))))
      (lean-ne-solve-poly P fam)))

; печать полинома: сумма (C c * X ^ k) по убыванию степени
(define (lean-ne-cpoly-text cs)
  (let ((d (lean-ne-cdeg cs)))
    (if (< d 0)
        "(0 : ℚ[X])"
        (let loop ((k d) (acc ""))
          (if (< k 0)
              (string-append "(" acc ")")
              (let ((c (lean-ne-cget cs k)))
                (if (equal? c 0)
                    (loop (- k 1) acc)
                    (let ((term (if (= k 0)
                                    (string-append "(C " (lean-ne-num c) ")")
                                    (string-append "(C " (lean-ne-num c) " * X ^ "
                                                   (number->string k) ")"))))
                      (loop (- k 1) (if (equal? acc "") term (string-append acc " + " term)))))))))))

; ----- показатель-квадрат с символьными коэффициентами: (c2 c1) -----
; q = c2·x² + c1·x + c0; c0 не нужен (θ′ = (2c2·x + c1)·θ). Коэффициенты — выражения от
; параметров (символы, +, -, *, /, целые степени). c2 ≠ 0 проверяет сертификат: числом —
; norm_num, символьным выражением — гипотеза h2 в теореме.

(define (lean-ne-free-of? e x)
  (cond ((equal? e x) #f)
        ((pair? e)
         (let loop ((xs (cdr e)))
           (cond ((null? xs) #t)
                 ((lean-ne-free-of? (car xs) x) (loop (cdr xs)))
                 (else #f))))
        (else #t)))

; сложение/умножение коэффициентов: числа сворачиваются, 0 и 1 убираются
(define (lean-ne-cadd2 a b)
  (cond ((equal? a 0) b)
        ((equal? b 0) a)
        ((and (number? a) (number? b)) (+ a b))
        (else (list '+ a b))))

(define (lean-ne-cmul2 a b)
  (cond ((or (equal? a 0) (equal? b 0)) 0)
        ((equal? a 1) b)
        ((equal? b 1) a)
        ((and (number? a) (number? b)) (* a b))
        (else (list '* a b))))

; моном → (степень . коэффициент) либо #f (вторая степень x, чужая функция)
(define (lean-ne-monomial m x)
  (let loop ((fs (lean-ne-factors m)) (deg 0) (coef 1))
    (cond ((null? fs) (cons deg coef))
          ((equal? (car fs) x) (if (> deg 0) #f (loop (cdr fs) 1 coef)))
          ((lean-ne-x-pow (car fs) x)
           (if (> deg 0) #f (loop (cdr fs) (lean-ne-x-pow (car fs) x) coef)))
          ((lean-ne-free-of? (car fs) x) (loop (cdr fs) deg (lean-ne-cmul2 coef (car fs))))
          (else #f))))

; q как c2·x² + c1·x + c0: (c2 c1 c0); #f — не квадратичный по x
(define (lean-ne-quad-coeffs q x)
  (let ((e (expand q)))
    (let loop ((terms (if (and (pair? e) (equal? (car e) '+)) (cdr e) (list e)))
               (c2 0) (c1 0) (c0 0))
      (if (null? terms)
          (list c2 c1 c0)
          (let ((m (lean-ne-monomial (car terms) x)))
            (if (not m)
                #f
                (let ((d (car m)) (c (cdr m)))
                  (cond ((> d 2) #f)
                        ((= d 2) (loop (cdr terms) (lean-ne-cadd2 c2 c) c1 c0))
                        ((= d 1) (loop (cdr terms) c2 (lean-ne-cadd2 c1 c) c0))
                        (else (loop (cdr terms) c2 c1 (lean-ne-cadd2 c0 c)))))))))))

; exp(q) с квадратичным показателем и c2 ≠ 0: (c2 c1) либо #f.
; Чистые e^(±x²) сюда не доходят: их раньше забирает lean-ne-exp-family.
(define (lean-ne-exp-quad e x)
  (if (and (pair? e) (equal? (car e) 'exp) (= (length e) 2))
      (let ((qc (lean-ne-quad-coeffs (cadr e) x)))
        (if (and qc (not (equal? (car qc) 0))) (list (car qc) (cadr qc)) #f))
      #f))

; свободные символы коэффициентов (параметры теоремы), кроме pi/e/%i
(define (lean-ne-cparams e acc)
  (cond ((symbol? e) (if (or (member? e '(pi e %i)) (member? e acc)) acc (append acc (list e))))
        ((pair? e)
         (let loop ((xs (cdr e)) (a acc))
           (if (null? xs) a (loop (cdr xs) (lean-ne-cparams (car xs) a)))))
        (else acc)))

; свободные символы списка коэффициентов многочлена
(define (lean-ne-pparams cs acc)
  (if (null? cs) acc (lean-ne-pparams (cdr cs) (lean-ne-cparams (car cs) acc))))

; ----- печать коэффициента как Lean-терма типа fld ("k" либо "ℚ") -----

(define (lean-ne-join sep xs)
  (cond ((null? xs) "")
        ((null? (cdr xs)) (car xs))
        (else (string-append (car xs) sep (lean-ne-join sep (cdr xs))))))

(define (lean-ne-cnum n fld)
  (cond ((integer? n) (string-append "(" (number->string n) " : " fld ")"))
        ((equal? (type-of n) 'rational)
         (let ((parts (string-split (number->string n) "/")))
           (if (= (length parts) 2)
               (string-append "((" (car parts) " : " fld ") / (" (cadr parts) " : " fld "))")
               (string-append "(" (number->string n) " : " fld ")"))))
        (else (string-append "(" (number->string n) " : " fld ")"))))

(define (lean-ne-cexpr e fld)
  (cond ((number? e) (lean-ne-cnum e fld))
        ((symbol? e) (symbol->string e))
        ((pair? e)
         (let ((h (car e)) (args (cdr e)))
           (cond
            ((equal? h '+)
             (string-append "(" (lean-ne-join " + " (map (lambda (a) (lean-ne-cexpr a fld)) args)) ")"))
            ((and (equal? h '-) (= (length args) 1))
             (string-append "(-" (lean-ne-cexpr (car args) fld) ")"))
            ((equal? h '-)
             (string-append "(" (lean-ne-cexpr (car args) fld) " - "
                            (lean-ne-join " - " (map (lambda (a) (lean-ne-cexpr a fld)) (cdr args))) ")"))
            ((equal? h '*)
             (string-append "(" (lean-ne-join " * " (map (lambda (a) (lean-ne-cexpr a fld)) args)) ")"))
            ((equal? h '/)
             (string-append "(" (lean-ne-cexpr (car args) fld) " / " (lean-ne-cexpr (cadr args) fld) ")"))
            ((and (equal? h '^) (= (length args) 2) (equal? (cadr args) -1))
             (string-append "((1 : " fld ") / " (lean-ne-cexpr (car args) fld) ")"))
            ((and (equal? h '^) (= (length args) 2) (integer? (cadr args)))
             (string-append "(" (lean-ne-cexpr (car args) fld) " ^ " (number->string (cadr args)) ")"))
            (else #f))))
        (else #f)))

; печать многочлена от X с коэффициентами-выражениями в поле fld ("k" либо "ℚ")
(define (lean-ne-cpoly-text-fld cs fld)
  (let ((d (lean-ne-cdeg cs)))
    (if (< d 0)
        (string-append "(0 : " fld "[X])")
        (let loop ((k d) (acc ""))
          (if (< k 0)
              (string-append "(" acc ")")
              (let ((c (lean-ne-cget cs k)))
                (if (equal? c 0)
                    (loop (- k 1) acc)
                    (let ((term (if (= k 0)
                                    (string-append "(C " (lean-ne-cexpr c fld) ")")
                                    (string-append "(C " (lean-ne-cexpr c fld) " * X ^ "
                                                   (number->string k) ")"))))
                      (loop (- k 1) (if (equal? acc "") term (string-append acc " + " term)))))))))))

; ----- псевдоделение d·P = Q′ + b·Q + r (b = c1 + lc·x, lc = 2·c2) -----
; Деления нет: масштаб d = lc^D накапливает степени старшего коэффициента b, поэтому Q и r
; остаются многочленами от параметров. Рекурсия по степеням сверху вниз:
;   M_{k−1} = lc^{D−k}·p_k − (k+1)·lc·M_{k+1} − c1·M_k,   q_k = lc^k·M_k,
;   r = lc^D·p_0 − q_1 − c1·q_0.

(define (lean-ne-cneg-exp e)
  (cond ((equal? e 0) 0) ((number? e) (- e)) (else (list '- e))))

(define (lean-ne-cmap f cs) (lean-ne-cnorm (map f cs)))

; сложение коэффициентов как выражений (lean-ne-cadd — только для чисел); аргументы — списки
(define (lean-ne-cadds a b)
  (let loop ((xs a) (ys b) (acc '()))
    (if (and (null? xs) (null? ys))
        (lean-ne-cnorm (reverse acc))
        (loop (if (null? xs) '() (cdr xs))
              (if (null? ys) '() (cdr ys))
              (cons (lean-ne-cadd2 (if (null? xs) 0 (car xs))
                                   (if (null? ys) 0 (car ys)))
                    acc)))))

(define (lean-ne-csub a b)
  (lean-ne-cadds a (lean-ne-cmap (lambda (c) (lean-ne-cneg-exp c)) (lean-ne-cnorm b))))

; умножение всех коэффициентов на выражение e (e — первым множителем: так совпадают
; старшие члены при вычитании)
(define (lean-ne-cmulby-exp cs e)
  (lean-ne-cmap (lambda (c) (lean-ne-cmul2 e c)) cs))

(define (lean-ne-cpow e n)
  (if (<= n 0) 1 (lean-ne-cmul2 e (lean-ne-cpow e (- n 1)))))

; L(Q) = Q′ + b·Q с символьными коэффициентами
(define (lean-ne-clq-sym Q bs)
  (lean-ne-cadds (lean-ne-cderiv Q) (lean-ne-cmul-sym bs Q)))

; произведение многочленов с символьными коэффициентами
(define (lean-ne-cmul-sym a b)
  (let ((da (lean-ne-cdeg a)))
    (if (< da 0)
        '(0)
        (let loop ((i 0) (acc '(0)))
          (if (> i da)
              (lean-ne-cnorm acc)
              (loop (+ i 1)
                    (lean-ne-cadds acc
                                   (lean-ne-cshift (lean-ne-cmulby-exp b (lean-ne-cget a i)) i))))))))

; вернуть (ok d Q r) либо (zero); P — коэффициенты (низ → верх), bs = (c1 lc)
(define (lean-ne-psolve P bs)
  (let* ((D (lean-ne-cdeg (lean-ne-cnorm P)))
         (lc (lean-ne-cget bs 1))
         (c1 (lean-ne-cget bs 0)))
    (if (< D 0)
        '(zero)
        (let* ((al (let loop ((k D) (al (list (cons (+ D 1) 0) (cons D 0))))
                     (if (< k 1)
                         al
                         (let ((Mk (lean-ne-aget al k))
                               (Mk1 (lean-ne-aget al (+ k 1)))
                               (pk (lean-ne-cget P k)))
                           (loop (- k 1)
                                 (cons (cons (- k 1)
                                             (lean-ne-cget
                                              (lean-ne-csub
                                               (list (lean-ne-cmul2 (lean-ne-cpow lc (- D k)) pk))
                                               (lean-ne-cadds
                                                (list (lean-ne-cmul2 (lean-ne-cmul2 (+ k 1) lc) Mk1))
                                                (list (lean-ne-cmul2 c1 Mk))))
                                              0))
                                       al))))))
               (dp (lean-ne-cpow lc D))
               (Qs (let loop ((j 0) (acc '()))
                     (if (>= j D)
                         (lean-ne-cnorm (reverse acc))
                         (loop (+ j 1)
                               (cons (lean-ne-cmul2 (lean-ne-cpow lc j) (lean-ne-aget al j))
                                     acc)))))
               (q0 (lean-ne-cget Qs 0))
               (q1 (lean-ne-cget Qs 1))
               (r (lean-ne-csub (list (lean-ne-cmul2 dp (lean-ne-cget P 0)))
                                (lean-ne-cadds (list q1) (list (lean-ne-cmul2 c1 q0))))))
          (list 'ok dp (lean-ne-cnorm Qs) (lean-ne-cnorm r))))))

; ----- разбор формы: (ok A a family) либо (unsupported причина); family = 1 или -1 -----

(define (lean-ne-shape f x)
  (let loop ((rest (lean-ne-factors f)) (A 1) (lin #f) (fam #f) (rp #f))
    (cond
     ((null? rest)
      (cond ((not fam) (list 'unsupported "нет множителя e^(x^2) или e^(-x^2)"))
            ((equal? A 0) (list 'unsupported "нулевое подынтегральное"))
            ; параметрический квадратичный показатель: A·P(x)·e^(quad), P = #f — без множителя
            ((and (pair? fam) (equal? (car fam) 'quad))
             (cond (lin (list 'unsupported "квадратичный показатель с полюсом пока не поддержан"))
                   (else (list 'ok 'quad (cadr fam) (caddr fam)
                               (lean-ne-cnorm
                                (if rp
                                    (lean-ne-cmap (lambda (c) (lean-ne-cmul2 A c)) rp)
                                    (list A)))))))
            ; полиномиальный r: P(x)·e^(±x²) — сведение к остатку c (ratFunc_no_solution_poly)
            (rp (if lin
                    (list 'unsupported "полиномиальный r вместе с полюсом пока не поддержан")
                    (lean-ne-solve-expr (lean-ne-cscale rp A) fam)))
            ; класс без полюса: A·e^(±x²) — лемма только для A = 1 (Gauss.θ)
            ((not lin) (if (pair? fam)
                           (lean-ne-solve-expr (list A) fam)
                           (list 'ok A 'none fam)))
            ((equal? (car lin) 0) (list 'unsupported "знаменатель не зависит от x"))
            (else
             ; 1/(b·x + c) = (1/b)/(x − a), a = −c/b; для k ≥ 3 полюс пока не поддержан
             (if (pair? fam)
                 (list 'unsupported
                       (string-append "класс e^(±x^" (number->string (car fam))
                                      ") с полюсом пока не поддержан"))
                 (list 'ok (* A (/ 1 (car lin))) (/ (- (cdr lin)) (car lin)) fam)))))
     ((number? (car rest))
      (loop (cdr rest) (* A (car rest)) lin fam rp))
     ((lean-ne-exp-family (car rest) x)
      (if fam
          (list 'unsupported "два множителя экспоненты")
          (loop (cdr rest) A lin (lean-ne-exp-family (car rest) x) rp)))
     ((lean-ne-exp-quad (car rest) x)
      (if fam
          (list 'unsupported "два множителя экспоненты")
          (loop (cdr rest) A lin (cons 'quad (lean-ne-exp-quad (car rest) x)) rp)))
     ((equal? (lean-ne-recip-linear (car rest) x) 'multi)
      (list 'unsupported "кратность полюса больше 1"))
     ((lean-ne-recip-linear (car rest) x)
      (if lin
          (list 'unsupported "произведение двух полюсов")
          (loop (cdr rest) A (lean-ne-recip-linear (car rest) x) fam rp)))
     ; молча пропускать нельзя: сертификат оказался бы про другое подынтегральное
     ((and (pair? (car rest)) (equal? (car (car rest)) 'exp))
      (list 'unsupported "показатель экспоненты не ±x^2 (классы e^(x^2), e^(-x^2))"))
     ; полиномиальный множитель: один P(x), дальше он уходит в остаток через Q
     ((lean-ne-cpoly (car rest) x)
      (if rp
          (list 'unsupported "произведение двух полиномиальных множителей")
          (loop (cdr rest) A lin fam (lean-ne-cpoly (car rest) x))))
     (else
      (list 'unsupported (string-append "непонятный множитель: " (to-string (car rest))))))))

; ----- текст .lean -----

(define (lean-ne-certificate f x &rest rest)
  (let ((id (if (null? rest) "nonelementary" (to-string (car rest)))))
    (let ((sh (lean-ne-shape f x)))
      (cond
       ((equal? (car sh) 'unsupported)
        (list 'unsupported (cadr sh)))
       ; ----- параметрический квадратичный показатель e^(c2·x² + c1·x + c0), c2 ≠ 0 -----
       ((equal? (cadr sh) 'quad)
        (let* ((c2 (caddr sh))
               (c1 (cadddr sh))
               (P (lean-ne-cnorm (nth sh 4)))
               (ps (lean-ne-cparams c2 (lean-ne-cparams c1 (lean-ne-pparams P '()))))
               (fld (if (null? ps) "ℚ" "k"))
               (c2t (lean-ne-cexpr c2 fld))
               (c1t (lean-ne-cexpr c1 fld))
               (karg (if (null? ps) "ℚ" "k"))
               (gauss (string-append "(Spivak.ExpQuadParam.Gauss " karg " " c2t " " c1t ")"))
               (kdecl (if (null? ps) ""
                          (string-append
                           "    (k : Type*) [Field k] [CharZero k]\n"
                           "    (" (lean-ne-join " " (map symbol->string ps)) " : k)\n")))
               (head (string-append
                      "-- Отрицательный сертификат LEAN.NE (сгенерировано lib/lean/ne.lisp)\n"
                      "-- подынтегральное (Lisp): " (to-string f) "\n"
                      "-- класс: e^(c2·x^2 + c1·x + c0); c2 = " (to-string c2)
                      ", c1 = " (to-string c1) "\n"
                      "import SpivakCalculus.ExpQuadParam\n\n"
                      "set_option maxHeartbeats 2000000\n"
                      "set_option linter.unusedSimpArgs false\n\n"
                      "open Polynomial Differential Spivak.Liouville Spivak.ExpQuadParam\n"
                      "open scoped Differential\n\n"
                      "namespace Spivak.ExpQuadParam\n\n"))
               (tail (string-append "#print axioms " id "\n\nend Spivak.ExpQuadParam\n"))
               (kK (if (null? ps)
                       " (K : Type*) [Field K] [Differential K]\n"
                       (string-append "\n" kdecl "    (h2 : " c2t " ≠ 0)\n"
                                      "    (K : Type*) [Field K] [Differential K]\n")))
               (Kcls (string-append
                      "    [Algebra " gauss " K] [DifferentialAlgebra " gauss " K]\n"
                      "    [Differential.ContainConstants " gauss " K] (hK : IsElementary " gauss " K) :\n")))
          (if (equal? P '(1))
              ; чистый e^(quad): θ не логарифмического вида
              (string-append head
               "/-- У `e^(c2·x² + c1·x + c0)` при `c2 ≠ 0` нет элементарной первообразной\n"
               "(параметрический квадратичный показатель; постоянное слагаемое `c0` на\n"
               "неэлементарность не влияет — оно даёт постоянный множитель). -/\n"
               "theorem " id kK Kcls
               "    ¬ ∃ y : K, y′ = algebraMap " gauss " K (Gauss.θ " karg " " c2t " " c1t ") :=\n"
               "  exp_quad_param_not_elementary " karg " " c2t " " c1t " "
               (if (null? ps) "(by norm_num)" "h2") " K hK\n\n"
               tail)
              ; P(x)·e^(quad): псевдоделение d·P = Q′ + b·Q + r, r — константа
              (let ((sol (lean-ne-psolve P (list c1 (lean-ne-cmul2 2 c2)))))
                (cond
                 ((equal? (car sol) 'zero) (list 'unsupported "нулевое подынтегральное"))
                 ((equal? (lean-ne-cget (lean-ne-cnorm (nth sol 3)) 0) 0)
                  (list 'unsupported
                        "квадратичный показатель: остаток 0, первообразная элементарна"))
                 (else
                  (let* ((d (nth sol 1))
                         (Q (nth sol 2))
                         (r (lean-ne-cget (lean-ne-cnorm (nth sol 3)) 0))
                         (pt (lean-ne-cpoly-text-fld P fld))
                         (qt (lean-ne-cpoly-text-fld Q fld))
                         (dt (lean-ne-cexpr d fld))
                         (rt (lean-ne-cexpr r fld))
                         (kKp (if (null? ps)
                                  " (K : Type*) [Field K] [Differential K]\n"
                                  (string-append "\n" kdecl
                                                 "    (h2 : " c2t " ≠ 0)\n"
                                                 "    (hd : " dt " ≠ 0)\n"
                                                 "    (hr : " rt " ≠ 0)\n"
                                                 "    (K : Type*) [Field K] [Differential K]\n")))
                         (hargs (if (null? ps)
                                    "(by norm_num) (by norm_num)"
                                    "hd hr")))
                    (string-append head
                     "/-- У `P(x)·e^(c2·x² + c1·x + c0)` с полиномиальным `P` при `c2 ≠ 0`\n"
                     "нет элементарной первообразной; деление `d·P = Q′ + (2c₂x + c₁)·Q + r`\n"
                     "даёт `r ≠ 0` (нормировка `d` убирает деление на `2c₂`). -/\n"
                     "theorem " id kKp Kcls
                     "    ¬ ∃ y : K, y′ = algebraMap " gauss " K\n"
                     "      (algebraMap (RatFunc " karg ") " gauss "\n"
                     "        (algebraMap " karg "[X] (RatFunc " karg ") " pt
                     ") * Gauss.θ " karg " " c2t " " c1t ") :=\n"
                     "  Gauss.exp_quad_param_poly_not_elementary " karg " " c2t " " c1t " "
                     (if (null? ps) "(by norm_num)" "h2") " " pt " " qt " " dt " " rt
                     " " hargs "\n"
                     "    (by\n"
                     "      have : Infinite " karg " := Infinite.of_injective (fun n : ℕ => (n : "
                     karg ")) Nat.cast_injective\n"
                     "      apply Polynomial.funext\n"
                     "      intro z\n"
                     "      simp [eval_add, eval_mul, eval_C, eval_X, eval_pow, Gauss.thetaCoef]\n"
                     "      try ring) K hK\n\n"
                     tail))))))))
       ; ----- класс e^(±x^k), k ≥ 3: r — полином, остаток R степени < k−1 -----
       ((equal? (cadr sh) 'expk)
        (let* ((k (caddr sh))
               (Q (nth sh 4))
               (R (nth sh 5))
               (P (nth sh 6))
               (Ptext (lean-ne-cpoly-text P))
               (Qtext (lean-ne-cpoly-text Q))
               (Rtext (lean-ne-cpoly-text R))
               (j (lean-ne-cdeg R)))
          (string-append
           "-- Отрицательный сертификат LEAN.NE (сгенерировано lib/lean/ne.lisp)\n"
           "-- подынтегральное (Lisp): " (to-string f) "\n"
           "-- класс: e^(-x^" (number->string k) "); r — полином, остаток степени "
           (number->string j) "\n"
           "import SpivakCalculus.ExpNegQuartic\n\n"
           "set_option maxHeartbeats 2000000\n\n"
           "open Polynomial Differential Spivak.Liouville Spivak.ExpNegQuartic Gauss\n"
           "open scoped Differential\n\n"
           "namespace Spivak.ExpNegQuartic.Gauss\n\n"
           "/-- У `r·e^(−x^" (number->string k) ")` с полиномиальным `r` нет элементарной\n"
           "первообразной: остаток от деления на `Q′ − " (number->string k)
           "x^" (number->string (- k 1)) "·Q` не ноль. -/\n"
           "theorem " id " (K : Type*) [Field K] [Differential K]\n"
           "    [Algebra (Gauss ℚ) K] [DifferentialAlgebra (Gauss ℚ) K]\n"
           "    [Differential.ContainConstants (Gauss ℚ) K] (hK : IsElementary (Gauss ℚ) K) :\n"
           "    ¬ ∃ y : K, y′ = algebraMap (Gauss ℚ) K\n"
           "      (algebraMap (RatFunc ℚ) (Gauss ℚ)\n"
           "        (algebraMap ℚ[X] (RatFunc ℚ) " Ptext ") * θ ℚ) :=\n"
           "  exp_neg_quartic_rat_not_elementary ℚ (algebraMap ℚ[X] (RatFunc ℚ) " Ptext ")\n"
           "    (Spivak.NeGen.ratFunc_no_solution_neg_four_cube_X " Ptext " " Qtext " " Rtext "\n"
           "      (by\n"
           "        intro h\n"
           "        have hc := congrArg (fun q : ℚ[X] => q.coeff " (number->string j) ") h\n"
           "        simp at hc)\n"
           "      (by compute_degree!)\n"
           "      (by\n"
           "        apply Polynomial.funext\n"
           "        intro z\n"
           "        simp [eval_add, eval_mul, eval_C, eval_X, eval_pow]\n"
           "        ring)) K hK\n\n"
           "#print axioms " id "\n\n"
           "end Spivak.ExpNegQuartic.Gauss\n")))
       ; ----- полиномиальный r: P(x)·e^(±x²), сведение к остатку c -----
       ((equal? (cadr sh) 'poly)
        (let* ((fam (caddr sh))
               (Qcs (cadddr sh))
               (c (nth sh 4))
               (P (nth sh 5))
               (Ptext (lean-ne-cpoly-text P))
               (Qtext (lean-ne-cpoly-text Qcs))
               (ctext (lean-ne-num c))
               (btext (if (= fam 1) "(2 * X)" "(-(2 * X))"))
               (hb (if (= fam 1)
                       "(by rw [show (2 * X : ℚ[X]) = C 2 * X by rw [C_ofNat], natDegree_C_mul (by norm_num), natDegree_X]; norm_num)"
                       "(by rw [natDegree_neg, show (2 * X : ℚ[X]) = C 2 * X by rw [C_ofNat], natDegree_C_mul (by norm_num), natDegree_X]; norm_num)"))
               (bridge (if (= fam 1)
                           "Spivak.NeGen.algebraMap_two_mul_X"
                           "Spivak.NeGen.algebraMap_neg_two_mul_X"))
               (imp (if (= fam 1)
                        "SpivakCalculus.ExpRat\nimport SpivakCalculus.RatFuncDeriv"
                        "SpivakCalculus.ExpMinusSq\nimport SpivakCalculus.RatFuncDeriv"))
               (ns (if (= fam 1) "Spivak.ExpSq" "Spivak.ExpNegSq"))
               (openp (if (= fam 1) "Spivak.ExpSq Gauss" "Spivak.ExpNegSq Gauss"))
               (thm (if (= fam 1) "exp_rat_not_elementary" "exp_neg_sq_rat_not_elementary")))
          (string-append
           "-- Отрицательный сертификат LEAN.NE (сгенерировано lib/lean/ne.lisp)\n"
           "-- подынтегральное (Lisp): " (to-string f) "\n"
           "-- класс: e^(" (if (= fam 1) "x^2" "-x^2") "); r — полином, остаток c = "
           (to-string c) "\n"
           "import " imp "\n\n"
           "set_option maxHeartbeats 2000000\n\n"
           "open Polynomial Differential Spivak.Liouville " openp "\n"
           "open scoped Differential\n\n"
           "namespace " ns ".Gauss\n\n"
           "/-- У `r·e^(" (if (= fam 1) "x²" "−x²") ")` с полиномиальным `r` нет элементарной\n"
           "первообразной: остаток `c = " (to-string c) "` не ноль. -/\n"
           "theorem " id " (K : Type*) [Field K] [Differential K]\n"
           "    [Algebra (Gauss ℚ) K] [DifferentialAlgebra (Gauss ℚ) K]\n"
           "    [Differential.ContainConstants (Gauss ℚ) K] (hK : IsElementary (Gauss ℚ) K) :\n"
           "    ¬ ∃ y : K, y′ = algebraMap (Gauss ℚ) K\n"
           "      (algebraMap (RatFunc ℚ) (Gauss ℚ)\n"
           "        (algebraMap ℚ[X] (RatFunc ℚ) " Ptext ") * θ ℚ) :=\n"
           "  " thm " ℚ (algebraMap ℚ[X] (RatFunc ℚ) " Ptext ")\n"
           "    (Spivak.NeGen.ratFunc_no_solution_" (if (= fam 1) "two_X" "neg_two_X") " "
           Ptext " " Qtext " " ctext " (by norm_num)\n"
           "      (by\n"
           "        apply Polynomial.funext\n"
           "        intro z\n"
           "        simp [eval_add, eval_mul, eval_C, eval_X, eval_pow]\n"
           "        ring)) K hK\n\n"
           "#print axioms " id "\n\n"
           "end " ns ".Gauss\n")))
       ; ----- класс без полюса: A·e^(±x²); леммы Гаусса — только для θ (A = 1) -----
       ((equal? (caddr sh) 'none)
        (if (not (equal? (cadr sh) 1))
            (list 'unsupported "класс без полюса: поддерживается только A = 1")
            (let* ((fam (car (cdddr sh)))
                   (imp (if (= fam 1) "SpivakCalculus.ExpSq" "SpivakCalculus.ExpMinusSq"))
                   (ns (if (= fam 1) "Spivak.ExpSq" "Spivak.ExpNegSq"))
                   (openp (if (= fam 1) "Spivak.ExpSq Gauss" "Spivak.ExpNegSq Gauss"))
                   (thm (if (= fam 1) "exp_sq_not_elementary" "exp_neg_sq_not_elementary")))
              (string-append
               "-- Отрицательный сертификат LEAN.NE (сгенерировано lib/lean/ne.lisp)\n"
               "-- подынтегральное (Lisp): " (to-string f) "\n"
               "-- класс: e^(" (if (= fam 1) "x^2" "-x^2") "); полюса нет, A = 1\n"
               "import " imp "\n\n"
               "set_option maxHeartbeats 2000000\n\n"
               "open Polynomial Differential Spivak.Liouville " openp "\n"
               "open scoped Differential\n\n"
               "namespace " ns ".Gauss\n\n"
               "/-- У `e^(" (if (= fam 1) "x²" "−x²") ")` нет элементарной первообразной\n"
               "(Лиувилль; Спивак, гл. 19). -/\n"
               "theorem " id " (K : Type*) [Field K] [Differential K]\n"
               "    [Algebra (Gauss ℚ) K] [DifferentialAlgebra (Gauss ℚ) K]\n"
               "    [Differential.ContainConstants (Gauss ℚ) K] (hK : IsElementary (Gauss ℚ) K) :\n"
               "    ¬ ∃ y : K, y′ = algebraMap (Gauss ℚ) K (Gauss.θ ℚ) :=\n"
               "  " thm " ℚ K hK\n\n"
               "#print axioms " id "\n\n"
               "end " ns ".Gauss\n"))))
       ; ----- класс с простым полюсом: A·e^(±x²)/(x − a) -----
       (else
        (let* ((A (lean-ne-num (cadr sh)))
               (a (lean-ne-num (caddr sh)))
               (fam (car (cdddr sh)))
               (ftxt (to-string f))
               ; +e^(x²) — ExpRatInv (+2x·θ), −e^(−x²) — ExpMinusSq (−2x·θ)
               (imp (if (= fam 1) "SpivakCalculus.ExpRatInv" "SpivakCalculus.ExpMinusSq"))
               (ns (if (= fam 1) "Spivak.ExpSq" "Spivak.ExpNegSq"))
               (openp (if (= fam 1) "Spivak.ExpSq Gauss" "Spivak.ExpNegSq Gauss"))
               (thm (if (= fam 1)
                        "exp_rat_simple_pole_not_elementary"
                        "exp_neg_sq_simple_pole_not_elementary")))
          (string-append
           "-- Отрицательный сертификат LEAN.NE (сгенерировано lib/lean/ne.lisp)\n"
           "-- подынтегральное (Lisp): " ftxt "\n"
           "-- класс: e^(" (if (= fam 1) "x^2" "-x^2") "); нормировка: r = A'/(x - a), A' = "
           (number->string (cadr sh)) ", a = " (number->string (caddr sh)) "\n"
           "import " imp "\n\n"
           "set_option maxHeartbeats 2000000\n\n"
           "open Polynomial Differential Spivak.Liouville " openp "\n"
           "open scoped Differential\n\n"
           "namespace " ns ".Gauss\n\n"
           "/-- У `A·e^(" (if (= fam 1) "x²" "−x²") ")/(x − a)` при `A ≠ 0` нет элементарной\n"
           "первообразной (простой полюс в `x = a`). -/\n"
           "theorem " id " (K : Type*) [Field K] [Differential K]\n"
           "    [Algebra (Gauss ℚ) K] [DifferentialAlgebra (Gauss ℚ) K]\n"
           "    [Differential.ContainConstants (Gauss ℚ) K] (hK : IsElementary (Gauss ℚ) K) :\n"
           "    ¬ ∃ y : K, y′ = algebraMap (Gauss ℚ) K\n"
           "      (algebraMap (RatFunc ℚ) (Gauss ℚ)\n"
           "        (algebraMap ℚ[X] (RatFunc ℚ) (C " A ") *\n"
           "          (algebraMap ℚ[X] (RatFunc ℚ) (X - C " a "))⁻¹) * θ ℚ) :=\n"
           "  " thm " ℚ " A " (by norm_num) " a " K hK\n\n"
           "#print axioms " id "\n\n"
           "end " ns ".Gauss\n")))))))
