; diffn.lisp — n-я производная при символьном n (DIFF.N).
; Формула F_n строится по классам; ответ выдаётся только после сертификата:
; база F_0 = f и шаг d/dx F_n = F_{n+1} (символьно или численно в точках).

(module diffn
  (export diff-n diff-n-check))

(define dn-record-conditions #t)

(define (dn-record! c why)
  (if dn-record-conditions (record-condition c why) #f))

(define (dn-unknown reason)
  (raise (list 'unknown reason)))

; Ошибка внутри алгоритма → значение (unknown причина), а не исключение наружу.
(define (dn-error->unknown err)
  (let ((d (try (error-data err) (lambda (e) #f))))
    (if (and (pair? d) (equal? (car d) 'unknown))
        d
        (list 'unknown
              (string-append "nth derivative: "
                             (try (error-message err) (lambda (e) "ошибка")))))))

(define (dn-free? x e) (not (contains-sym? e x)))

; Выражение — линейная функция a*x+b с коэффициентами, не содержащими x.
(define (dn-linear e x)
  (let ((d (try (degree e x) (lambda (err) #f))))
    (if (and (integer? d) (= d 1))
        (let ((a (try (coeff e x 1) (lambda (err) #f)))
              (b (try (coeff e x 0) (lambda (err) #f))))
          (if (and a b (dn-free? x a) (dn-free? x b)
                   (equal? (simplify (list '- e (list '+ (list '* a x) b))) 0))
              (list a b)
              #f))
        #f)))

; Многочлен е — один моном c*x^k (k — целое ≥ 0).
(define (dn-monomial e x)
  (let ((d (try (degree e x) (lambda (err) #f))))
    (if (and (integer? d) (>= d 0))
        (let ((c (try (coeff e x d) (lambda (err) #f))))
          (if (and c (dn-free? x c)
                   (equal? (simplify (list '- e (list '* c (list '^ x d)))) 0))
              (list c d)
              #f))
        #f)))

(define (dn-poly? e x)
  (cond ((dn-free? x e) #t)
        ((and (pair? e) (equal? (car e) '+))
         (every? (lambda (t) (dn-poly? t x)) (cdr e)))
        (else
         (let ((d (try (degree e x) (lambda (err) #f))))
           (and (integer? d) (>= d 0) (dn-monomial e x) #t)))))

; Индикатор n = 0 для целого n ≥ 0: (ff 0 n) = 1 при n = 0 и 0 при n > 0.
(define (dn-at-zero n) (list 'ff 0 n))

; Формула для одного монома c*x^k: c·(k)↓n·x^(k−n).
(define (dn-poly-term e x n)
  (let ((m (dn-monomial e x)))
    (if m
        (list '* (car m) (list 'ff (cadr m) n) (list '^ x (list '- (cadr m) n)))
        #f)))

(define (dn-poly-sum e x n)
  (cond ((not (pair? e)) (dn-poly-term e x n))
        ((equal? (car e) '+)
         (simplify (cons '+ (map (lambda (t) (dn-poly-term t x n)) (cdr e)))))
        (else (dn-poly-term e x n))))

; Точка входа построения формулы: f, переменная x, порядок n (символ или выражение).
(define (diff-n-formula f x n)
  (cond
    ; Константа: c·(0)↓n (при n = 0 равно c, при n ≥ 1 — 0).
    ((dn-free? x f)
     (list '* f (dn-at-zero n)))

    ; Сумма — по линейности.
    ((and (pair? f) (equal? (car f) '+))
     (simplify (cons '+ (map (lambda (t) (diff-n-formula t x n)) (cdr f)))))

    ; e^(a*x+b) → a^n·e^(a*x+b).
    ((and (pair? f) (equal? (car f) 'exp))
     (let ((lin (dn-linear (cadr f) x)))
       (if lin
           (list '* (list '^ (car lin) n) f)
           (dn-exp-quadratic f x n))))

    ; sin/cos(a*x+b) → a^n·sin/cos(a*x+b + nπ/2).
    ((and (pair? f) (member? (car f) '(sin cos)))
     (let ((lin (dn-linear (cadr f) x)))
       (if lin
           (list '* (list '^ (car lin) n)
                 (list (car f) (list '+ (cadr f) (list '* n 'pi 1/2))))
           (dn-unknown (string-append "nth derivative: no closed form for " (to-string f))))))

    ; sinh/cosh(a*x+b): a^n/2·((1+(−1)^n)·sinh/cosh + (1−(−1)^n)·cosh/sinh).
    ((and (pair? f) (member? (car f) '(sinh cosh)))
     (let ((lin (dn-linear (cadr f) x)))
       (if lin
           (let* ((u (cadr f))
                  (s (if (equal? (car f) 'sinh) (list 'sinh u) (list 'cosh u)))
                  (c (if (equal? (car f) 'sinh) (list 'cosh u) (list 'sinh u)))
                  (p (list '^ -1 n))
                  (mix (list '+ (list '* 1/2 (list '+ 1 p) s)
                                (list '* 1/2 (list '- 1 p) c))))
             (list '* (list '^ (car lin) n) mix))
           (dn-unknown (string-append "nth derivative: no closed form for " (to-string f))))))

    ; Рациональная функция — простейшие дроби. Ветка идёт раньше степени:
    ; (^ (+ -1 (^ x 2)) -1) — это 1/(x²−1), а не степень линейного.
    ((dn-rational? f x)
     (dn-rational-formula f x n))

    ; (a*x+b)^α → a^n·(α)↓n·(a*x+b)^(α−n).
    ((and (pair? f) (equal? (car f) '^))
     (let ((lin (dn-linear (cadr f) x)) (alpha (caddr f)))
       (if (and lin (dn-free? x alpha))
           (begin
             (if (and (integer? alpha) (>= alpha 0))
                 (dn-record! (list '<= n alpha)
                             "diff-n: (a·x+b)^α при целом α ≥ 0 равно нулю при n > α"))
             (list '* (list '^ (car lin) n) (list 'ff alpha n)
                   (list '^ (cadr f) (list '- alpha n))))
           (let ((elin (and (dn-free? x (cadr f)) (dn-linear alpha x))))
             (if elin
                 (list '* (list '^ (list '* (car elin) (list 'log (cadr f))) n) f)
                 (dn-unknown (string-append "nth derivative: no closed form for " (to-string f))))))))

    ; log(a*x+b): формула для n ≥ 1; F_0 = log — отдельно (условие в канале).
    ((and (pair? f) (equal? (car f) 'log))
     (let ((lin (dn-linear (cadr f) x)))
       (if lin
           (begin
             (dn-record! (list '>= n 1)
                         "diff-n: формула для log верна при n ≥ 1; F_0 = log отдельно")
             (let ((a (car lin)) (u (cadr f)))
               (list '* (list '^ -1 (list '- n 1))
                     (list 'gamma n)
                     (list '^ a n)
                     (list '^ u (list '- n)))))
           (dn-unknown (string-append "nth derivative: no closed form for " (to-string f))))))

    ; Произведение g·h, g — многочлен: формула Лейбница.
    ((and (pair? f) (equal? (car f) '*))
     (dn-product-formula f x n))

    (else
     (dn-unknown (string-append "nth derivative: no closed form for " (to-string f))))))

; e^(a*x²+c) через многочлены Эрмита: d^n e^(a*x²) = (sqrt(−a))^n·(−1)^n·H_n(sqrt(−a)·x)·e^(a*x²).
(define (dn-exp-quadratic f x n)
  (let ((q (cadr f)))
    (let ((d (try (degree q x) (lambda (err) #f))))
      (if (and (integer? d) (= d 2))
          (let ((a (try (coeff q x 2) (lambda (err) #f)))
                (b (try (coeff q x 1) (lambda (err) #f)))
                (c0 (try (coeff q x 0) (lambda (err) #f))))
            (if (and a b c0 (dn-free? x a) (dn-free? x b) (dn-free? x c0) (= b 0)
                     (equal? (simplify (list '- q (list '+ (list '* a (list '^ x 2)) c0))) 0))
                (let ((s (sqrt (list '- a))) (z (list '* (sqrt (list '- a)) x)))
                  (list '* (list '^ s n) (list '^ -1 n) (list 'hermite-h n z) f))
                (dn-unknown (string-append "nth derivative: no closed form for " (to-string f)))))
          (dn-unknown (string-append "nth derivative: no closed form for " (to-string f)))))))

; ---------- рациональные функции: простейшие дроби ----------

(define (dn-has-div? e)
  (cond ((and (pair? e) (equal? (car e) '^) (= (length e) 3)
              (integer? (caddr e)) (< (caddr e) 0)) #t)
        ((and (pair? e) (equal? (car e) '/)) #t)
        ((pair? e) (any? dn-has-div? (cdr e)))
        (else #f)))

(define (dn-rational? f x) (and (dn-has-div? f) (not (dn-free? x f))))

(define (dn-rat-sum e x n)
  (cond ((not (pair? e)) (dn-rat-term e x n))
        ((equal? (car e) '+)
         (let loop ((ts (cdr e)) (acc '()))
           (if (null? ts)
               (simplify (cons '+ (reverse acc)))
               (let ((r (dn-rat-term (car ts) x n)))
                 (if r (loop (cdr ts) (cons r acc)) #f)))))
        ((equal? (car e) '-)
         (let loop ((ts (cdr e)) (first #t) (acc '()))
           (if (null? ts)
               (simplify (cons '+ (reverse acc)))
               (let* ((r (dn-rat-term (car ts) x n))
                      (s (if (and r (not first)) (list '* -1 r) r)))
                 (if s (loop (cdr ts) #f (cons s acc)) #f)))))
        (else (dn-rat-term e x n))))

(define (dn-rat-term e x n)
  (or (dn-poly-term e x n)
      (dn-linear-power e x n)))

; c/(a*x+b)^k: c·(−1)^n·a^n·(k)↑n/(a*x+b)^(k+n).
(define (dn-linear-power e x n)
  (let ((r (dn-scan-rat (if (and (pair? e) (equal? (car e) '*)) (cdr e) (list e)) x 1 #f)))
    (if r
        (let* ((c (car r)) (base (car (cdr r))) (k (cadr (cdr r))) (a (caddr (cdr r))))
          (list '* c (list '^ -1 n) (list '^ a n) (list 'rf k n)
                (list '^ base (list '- (list '+ k n)))))
        #f)))

; factors: множители x-свободные (в коэффициент) и одна отрицательная степень линейного.
(define (dn-scan-rat factors x c pw)
  (cond ((null? factors) (if pw (list c (car pw) (cadr pw) (caddr pw)) #f))
        ((dn-free? x (car factors))
         (dn-scan-rat (cdr factors) x (simplify (list '* c (car factors))) pw))
        ((and (pair? (car factors)) (equal? (caar factors) '^) (= (length (car factors)) 3)
              (integer? (caddr (car factors))) (< (caddr (car factors)) 0)
              (not pw))
         (let* ((base (cadr (car factors))) (lin (dn-linear base x)))
           (if lin
               (dn-scan-rat (cdr factors) x c (list base (- (caddr (car factors))) (car lin)))
               #f)))
        (else #f)))

(define (dn-rational-formula f x n)
  (let ((a (try (apart f x) (lambda (err) #f))))
    (if a
        (let ((r (dn-rat-sum a x n)))
          (if r r
              (dn-unknown (string-append "nth derivative: no closed form for " (to-string f)))))
        (dn-unknown (string-append "nth derivative: no closed form for " (to-string f))))))

; ---------- произведение g·h (g — многочлен): Лейбниц ----------

(define (dn-numeric-diff e x k)
  (if (= k 0) e (dn-numeric-diff (diff x e) x (- k 1))))

(define (dn-binomial n k)
  (cond ((= k 0) 1)
        ((= k 1) n)
        ((= k 2) (list '* 1/2 n (list '- n 1)))
        (else (list 'binomial n k))))

(define (dn-leibniz g h d x n)
  (let loop ((k 0) (acc '()))
    (if (> k d)
        (simplify (cons '+ (reverse acc)))
        (loop (+ k 1)
              (cons (list '* (dn-binomial n k) (dn-numeric-diff g x k)
                          (diff-n-formula h x (list '- n k)))
                    acc)))))

(define (dn-product-formula f x n)
  (let loop ((fs (cdr f)) (gs '()) (hs '()))
    (cond ((null? fs)
           (let ((g (if (null? gs) #f (simplify (cons '* gs))))
                 (h (cond ((null? hs) #f)
                          ((null? (cdr hs)) (car hs))
                          (else (simplify (cons '* hs))))))
             (if (and g h (dn-poly? g x))
                 (let ((d (degree g x)))
                   (if (integer? d) (dn-leibniz g h d x n)
                       (dn-unknown (string-append "nth derivative: no closed form for " (to-string f)))))
                 (if h
                     (dn-unknown (string-append "nth derivative: no closed form for " (to-string f)))
                     (dn-poly-sum (expand f) x n)))))
          ((dn-poly? (car fs) x)
           (loop (cdr fs) (cons (car fs) gs) hs))
          (else
           (loop (cdr fs) gs (cons (car fs) hs))))))


; ---------- сертификат ----------

(define (dfn-zero? e)
  (or (equal? (simplify e) 0)
      (equal? (try (simplify (together e)) (lambda (err) e)) 0)))

; Явные многочлены Эрмита при целом порядке (сертификат и численная сверка).
(define (dn-spec-eval e)
  (cond ((and (pair? e) (equal? (car e) 'hermite-h) (= (length e) 3)
              (integer? (cadr e)) (>= (cadr e) 0) (<= (cadr e) 60))
         (simplify (hermite-h (cadr e) (dn-spec-eval (caddr e)))))
        ((pair? e) (map dn-spec-eval e))
        (else e)))

(define (dn-specialize F nval)
  (dn-spec-eval (simplify (subst (list (list 'n nval)) F))))

; свободные символы выражения (головы операций не считаются)
(define (dn-syms e acc)
  (cond ((symbol? e) (if (member? e acc) acc (cons e acc)))
        ((and (pair? e) (symbol? (car e)))
         (foldl (lambda (a z) (dn-syms z a)) acc (cdr e)))
        ((pair? e) (foldl (lambda (a z) (dn-syms z a)) acc e))
        (else acc)))

(define (dn-param-rules e x xv)
  (let ((skip (list x 'n 'pi '%i 'e 'inf '-inf 'unknown)))
    (map (lambda (s) (list s 1/2))
         (filter (lambda (s) (not (member? s skip))) (dn-syms e '())))))

(define (dfn-re z)
  (cond ((number? z) z)
        ((and (pair? z) (equal? (car z) '+)) (+ (dfn-re (cadr z)) (dfn-re (caddr z))))
        ((and (pair? z) (equal? (car z) '*))
         (if (or (equal? (cadr z) '%i) (equal? (caddr z) '%i)) 0
             (* (dfn-re (cadr z)) (dfn-re (caddr z)))))
        (else 0)))

(define (dfn-im z)
  (cond ((number? z) 0)
        ((and (pair? z) (equal? (car z) '+)) (+ (dfn-im (cadr z)) (dfn-im (caddr z))))
        ((and (pair? z) (equal? (car z) '*))
         (cond ((equal? (caddr z) '%i) (cadr z))
               ((equal? (cadr z) '%i) (caddr z))
               (else 0)))
        (else 0)))

(define (dn-cabs z)
  (if (number? z)
      (abs z)
      (sqrt (+ (^ (dfn-re z) 2) (^ (dfn-im z) 2)))))

(define (dn-eval-at e x xv)
  (let ((rules (cons (list x xv) (dn-param-rules e x xv))))
    (try (eval-num (simplify (subst rules e))) (lambda (err) #f))))

(define (dn-step-symbolic f x n F)
  (let ((Fn1 (diff-n-formula f x (list '+ n 1))))
    (dfn-zero? (list '- (diff x F) Fn1))))

; База индукции: либо F_0 = f, либо (для формул с условием n ≥ 1) F_1 = f'.
(define (dn-base-ok? f x F)
  (or (try (dfn-zero? (list '- f (dn-specialize F 0))) (lambda (err) #f))
      (dfn-zero? (list '- (diff x f) (dn-specialize F 1)))))

(define (dn-check-point f x F nval xv)
  (let* ((Fn (dn-specialize F nval))
         (Fn1 (dn-specialize F (+ nval 1)))
         (D (try (diff x Fn) (lambda (err) #f)))
         (v (if D (dn-eval-at (list '- D Fn1) x xv) #f)))
    (cond ((not v) 'skip)
          ((< (dn-cabs v) 0.000001) 'ok)
          (else 'bad))))

(define (dn-numeric-check f x F)
  (let loop ((pts (list (list 1/2 1) (list 3/2 2) (list 1/2 3)
                        (list 3/2 4) (list 1/2 5) (list 3/2 6)))
             (ok 0))
    (cond ((null? pts) (if (>= ok 3) 'numeric #f))
          (else
           (let ((r (dn-check-point f x F (cadr (car pts)) (car (car pts)))))
             (cond ((equal? r 'bad) #f)
                   ((equal? r 'ok) (loop (cdr pts) (+ ok 1)))
                   (else (loop (cdr pts) ok))))))))

(define (diff-n-check f x n F)
  (let ((base (try (dn-base-ok? f x F) (lambda (err) #f))))
    (if (not base)
        #f
        (let ((sym (try (dn-step-symbolic f x n F) (lambda (err) #f))))
          (if sym #t (dn-numeric-check f x F))))))

; Сертификат не должен добавлять в канал условия вида (>= (+ n 1) 1).
(define (dn-check-silent f x n F)
  (let ((old dn-record-conditions))
    (set! dn-record-conditions #f)
    (unwind-protect (diff-n-check f x n F)
                    (set! dn-record-conditions old))))

; ---------- публичная функция ----------

(define (diff-n f x n)
  (try
   (cond ((and (integer? n) (>= n 0))
          (let loop ((k n) (e f))
            (if (= k 0) (simplify e) (loop (- k 1) (diff x e)))))
         ((symbol? n)
          (let ((F (simplify (diff-n-formula f x n))))
            (let ((v (dn-check-silent f x n F)))
              (if (or (equal? v #t) (equal? v 'numeric))
                  F
                  (dn-unknown "nth derivative: формула не прошла проверку")))))
         (else
          (dn-unknown "nth derivative: порядок — неотрицательное целое или символ")))
   (lambda (err) (dn-error->unknown err))))

