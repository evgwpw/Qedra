; summation/infinite.lisp — шаг MBO.SUM.MAXMIN: бесконечные суммы Σ_{k=lo}^{inf} в замкнутой форме.
; Вход — sum-symbolic при hi = inf (lo — целое 0..60). Классы слагаемого c·P(k)·r^k·[1/k!]·[sin(ck) | cos(ck)]:
;   - геометрический ряд с многочленом P: Σ_{k>=0} P(k) r^k = P(t d/dt) 1/(1−t) при t = r, |r| < 1;
;   - с тригонометрией: Σ r^k sin(ck) = r sin c/(1 − 2r cos c + r²), Σ r^k cos(ck) = (1 − r cos c)/(1 − 2r cos c + r²), те же операторы;
;   - экспоненциальный: Σ P(k) r^k/k! = e^r Σ_j a_j r^j (a_j — коэффициенты P по убывающим факториалам), при любом r;
;   - биномиальный binomial(k+m, k) — многочлен степени m (сводится к первым двум);
;   - без параметров: запасной путь — замкнутая форма конечной суммы и предел N → inf (только конечное значение).
; Условие сходимости |r| < 1 при параметре пишется в `record-condition`; числовое |r| >= 1 — отказ (невычисленная форма).
; Каждый ответ сверяется с частичной суммой (≈ 500 членов) при допустимых значениях параметров; нет допустимых
; значений или расхождение — отказ. Расходящийся ряд ответа-числа не получает.

(module summation
  (export sum-infinite si-free-params))

(define si-t 'si-t)
(define si-N 'si-N)
(define si-conds '())

(define (si-range a b) (if (> a b) '() (cons a (si-range (+ a 1) b))))
(define (si-fact n) (if (< n 2) 1 (* n (si-fact (- n 1)))))
(define (si-prod l)
  (cond ((null? l) 1) ((null? (cdr l)) (car l)) (else (simplify (cons '* l)))))
(define (si-sum l)
  (cond ((null? l) 0) ((null? (cdr l)) (car l)) (else (simplify (cons '+ l)))))

; (factorial n) с целым n >= 0 → число (simplify и eval-num факториал не считают)
(define (si-fix-fact e)
  (cond ((not (and (list? e) (not (null? e)))) e)
        ((and (equal? (car e) 'factorial) (= (length e) 2) (integer? (cadr e)) (>= (cadr e) 0)) (si-fact (cadr e)))
        (else (cons (car e) (map si-fix-fact (cdr e))))))

; число (double/рациональное) значения постоянного выражения или #f
(define (si-num e)
  (if (number? e)
      e
      (let ((n (try (eval-num e) (lambda (er) #f)))) (if (and n (number? n)) n #f))))

(define (si-free-params e k)
  (filter (lambda (v) (not (member? v '(pi e %i inf -inf))))
          (reverse (sum-free-syms e k '()))))

; ---------- разбор слагаемого ----------

; ex линейно по k: (a b) при ex = a·k + b, иначе #f
(define (si-linear ex k)
  (and (polynomial? ex k) (not (x-free? ex k)) (= (degree ex k) 1)
       (list (coeff ex k 1) (coeff ex k 0))))

; binomial(k+m, k) и binomial(k+m, m) (m — целое 0..12): многочлен Π_{i=1..m}(k+i)/m!
(define (si-binom-poly f k)
  (and (op-expr? f) (equal? (car f) 'binomial) (= (length f) 3)
       (let* ((top (cadr f)) (bot (caddr f)) (ab (si-linear top k)))
         (and ab (equal? (car ab) 1) (integer? (cadr ab)) (>= (cadr ab) 0) (<= (cadr ab) 12)
              (or (equal? bot k) (equal? bot (cadr ab)))
              (if (= (cadr ab) 0)
                  1
                  (simplify (list '/ (cons '* (map (lambda (i) (list '+ k i)) (si-range 1 (cadr ab))))
                                  (si-fact (cadr ab)))))))))

; состояние st = (константы отношения многочлены факториал тригонометрия); #f — отказ
(define (si-parse-factor f k st)
  (let ((cs (nth st 0)) (rs (nth st 1)) (ps (nth st 2)) (fa (nth st 3)) (tg (nth st 4)))
    (cond
      ((x-free? f k) (list (cons f cs) rs ps fa tg))
      ((polynomial? f k) (list cs rs (cons f ps) fa tg))
      ((si-binom-poly f k) (list cs rs (cons (si-binom-poly f k) ps) fa tg))
      ((equal? f (list '^ (list 'factorial k) -1))
       (and (not fa) (list cs rs ps #t tg)))
      ((and (op-expr? f) (equal? (car f) '^) (= (length f) 3) (x-free? (cadr f) k) (si-linear (caddr f) k))
       (let ((ab (si-linear (caddr f) k)))
         (list (cons (simplify (list '^ (cadr f) (cadr ab))) cs)
               (cons (simplify (list '^ (cadr f) (car ab))) rs) ps fa tg)))
      ((and (op-expr? f) (equal? (car f) 'exp) (= (length f) 2) (si-linear (cadr f) k))
       (let ((ab (si-linear (cadr f) k)))
         (list (cons (simplify (list 'exp (cadr ab))) cs) (cons (simplify (list 'exp (car ab))) rs) ps fa tg)))
      ((and (op-expr? f) (member? (car f) '(sin cos)) (= (length f) 2) (si-linear (cadr f) k)
            (equal? (si-linear (cadr f) k) (list (car (si-linear (cadr f) k)) 0)) (not tg))
       (list cs rs ps fa (list (car f) (car (si-linear (cadr f) k)))))
      (else #f))))

(define (si-parse-factors fs k st)
  (if (null? fs)
      st
      (let ((ns (si-parse-factor (car fs) k st)))
        (and ns (si-parse-factors (cdr fs) k ns)))))

(define (si-factors body)
  (if (and (op-expr? body) (equal? (car body) '*)) (cdr body) (list body)))

; ---------- замкнутые формы Σ_{k>=0} ----------

; оператор t d/dt
(define (si-theta F) (simplify (list '* si-t (diff si-t F))))

(define (si-gen tg)
  (if (not tg)
      (list '/ 1 (list '- 1 si-t))
      (let* ((c (cadr tg)) (cc (simplify (list 'cos c))) (sc (simplify (list 'sin c)))
             (den (list '+ 1 (list '* -2 si-t cc) (list '^ si-t 2))))
        (if (equal? (car tg) 'sin)
            (list '/ (list '* si-t sc) den)
            (list '/ (list '- 1 (list '* si-t cc)) den)))))

(define (si-poly-coeffs P k)
  (if (x-free? P k)
      (list P)
      (map (lambda (j) (coeff P k j)) (si-range 0 (degree P k)))))

; Σ_j c_j θ^j G, затем t := r
(define (si-geom-closed P k r tg)
  (let loop ((cs (si-poly-coeffs P k)) (G (si-gen tg)) (acc '()))
    (if (null? cs)
        (simplify (subst (list '= si-t r) (si-sum (reverse acc))))
        (loop (cdr cs) (si-theta G)
              (if (equal? (car cs) 0) acc (cons (simplify (list '* (car cs) G)) acc))))))

; Σ_{k>=0} P(k) r^k/k! = e^r Σ_j a_j r^j, a_j = Δ^j P(0)/j!
(define (si-exp-closed P k r)
  (let* ((d (if (x-free? P k) 0 (degree P k)))
         (vals (map (lambda (i) (simplify (subst (list '= k i) P))) (si-range 0 d))))
    (let loop ((v vals) (j 0) (acc '()))
      (if (null? v)
          (simplify (list '* (list 'exp r) (si-sum (reverse acc))))
          (loop (map2 (lambda (a b) (simplify (list '- b a))) (reverse (cdr (reverse v))) (cdr v))
                (+ j 1)
                (cons (simplify (list '* (list '/ (car v) (si-fact j)) (list '^ r j))) acc))))))

; Σ_{k>=0} слагаемого (одно произведение) или #f; условия сходимости — в si-conds
(define (si-term0 body k)
  (let ((st (si-parse-factors (si-factors body) k (list '() '() '() #f #f))))
    (and st
         (let* ((c (si-prod (nth st 0))) (r (si-prod (nth st 1)))
                (P (expand (si-prod (nth st 2)))) (fa (nth st 3)) (tg (nth st 4)))
           (and (or (x-free? P k) (<= (degree P k) 14))
                (cond
                  ((and fa tg) #f)
                  (fa (simplify (list '* c (si-exp-closed P k r))))
                  (else
                   (let ((rv (si-num r)))
                     (cond ((x-free? r k)
                            (cond ((null? (si-free-params r k))
                                   (and rv (< (abs rv) 1)
                                        (simplify (list '* c (si-geom-closed P k r tg)))))
                                  (else
                                   (set! si-conds (cons (list '< (list 'abs r) 1) si-conds))
                                   (simplify (list '* c (si-geom-closed P k r tg))))))
                           (else #f))))))))) )

; слагаемые верхнего уровня (+ …)
(define (si-terms body) (if (and (op-expr? body) (equal? (car body) '+)) (cdr body) (list body)))

(define (si-closed0 body k)
  (let ((vals (map (lambda (t) (si-term0 t k)) (si-terms body))))
    (and (every? (lambda (v) v) vals) (si-sum vals))))

; ---------- проверка частичной суммой ----------

; значения параметров: геометрические ряды — умеренные; с 1/k! — малые (иначе ряд не сходится за 120 членов)
(define si-cands-geo '(1/3 -1/3 1/2 2/5 1/10 -3/4 3/4))
(define si-cands-fact '(1/1000 -1/1000 1/500 -1/700))

(define (si-assign ps j cands)
  (map2 (lambda (p i) (list p (nth cands (modulo (+ i j) (length cands))))) ps (si-range 0 (- (length ps) 1))))

(define (si-has-fact? body k)
  (any? (lambda (t) (equal? (si-parse-factor-fact t k) #t)) (si-terms body)))

(define (si-conds-hold? conds rules)
  (every? (lambda (c)
            (let ((a (si-num (subst rules (cadr (cadr c))))))
              (and a (< (abs a) 1))))
          conds))

(define (si-partial body k lo n rules)
  (let loop ((i lo) (acc 0.0))
    (if (> i (+ lo n))
        acc
        (let ((v (si-num (simplify (si-fix-fact (subst (cons (list k i) rules) body))))))
          (and v (loop (+ i 1) (+ acc v)))))))

; одна сверка при значениях параметров rules: ok — совпало, bad — расхождение, skip — нет допустимых значений/не посчиталось
(define (si-validate-at body k lo result conds rules tol)
  (if (not (si-conds-hold? conds rules))
      'skip
      (let* ((n (if (si-has-fact? body k) 120 500))
             (want (si-num (subst rules result)))
             (got (and want (si-partial body k lo n rules))))
        (cond ((not (and got (< (abs got) 1e300))) 'skip)
              ((< (abs (- got want)) (* tol (+ 1 (abs want)))) 'ok)
              (else 'bad)))))

; #t — совпало на 1–2 наборах значений параметров, ни разу не разошлось; #f — иначе (в том числе нет допустимых значений)
(define (si-validate body k lo result conds tol)
  (let* ((ps (si-free-params body k))
         (cands (if (si-has-fact? body k) si-cands-fact si-cands-geo)))
    (let loop ((j 0) (oks 0))
      (cond ((>= oks 2) #t)
            ((>= j (if (null? ps) 1 (length cands))) (>= oks 1))
            (else
             (let ((v (si-validate-at body k lo result conds (if (null? ps) '() (si-assign ps j cands)) tol)))
               (cond ((equal? v 'bad) #f)
                     ((equal? v 'ok) (loop (+ j 1) (+ oks 1)))
                     (else (loop (+ j 1) oks)))))))))

(define (si-parse-factor-fact t k)
  (let ((st (si-parse-factors (si-factors t) k (list '() '() '() #f #f))))
    (and st (nth st 3))))

; ---------- запасной путь: конечная сумма и предел ----------

(define (si-bad-limit? v)
  (or (not v) (contains-sym? v 'limit) (contains-sym? v 'inf) (contains-sym? v '-inf)
      (contains-sym? v 'und) (contains-sym? v si-N) (contains-sym? v 'sum)))

(define (si-by-limit body k lo)
  (and (null? (si-free-params body k))
       (let ((F (sum-guard (lambda () (sum-symbolic body k lo si-N)))))
         (and F (not (contains-sym? F 'sum))
              (let ((L (sum-guard (lambda () (limit F si-N 'inf)))))
                (and (not (si-bad-limit? L)) (si-num L) (simplify L)))))))

; ---------- конечные суммы c·P(k)·r^k (стратегия каскада) ----------
; Σ_{k=lo}^{hi} P(k) r^k = P(θ) [(t^{hi+1} − t^lo)/(t − 1)] при t = r, θ = t d/dt (r ≠ 1, k-свободное; deg P >= 1);
; границы числовые (длинная сумма не раскрывается) или символьные

(define (si-finite-geom body k lo hi)
  (let ((st (si-parse-factors (si-factors (simplify body)) k (list '() '() '() #f #f))))
    (and st (not (nth st 3)) (not (nth st 4)) (pair? (nth st 1))
         (let* ((c (si-prod (nth st 0))) (r (si-prod (nth st 1)))
                (P (expand (si-prod (nth st 2)))))
           (and (x-free? r k) (not (equal? r 1)) (not (x-free? P k)) (<= (degree P k) 14)
                (let ((G0 (list '/ (list '- (list '^ si-t (list '+ hi 1)) (list '^ si-t lo)) (list '- si-t 1))))
                  (if (symbol? r)
                      (record-condition (list '/= (list '- r 1) 0) "знаменатель геометрической прогрессии не равен 1"))
                  (let loop ((cs (si-poly-coeffs P k)) (G G0) (acc '()))
                    (if (null? cs)
                        (simplify (list '* c (subst (list '= si-t r) (si-sum (reverse acc)))))
                        (loop (cdr cs) (si-theta G)
                              (if (equal? (car cs) 0) acc (cons (simplify (list '* (car cs) G)) acc)))))))))))

(sum-add-strategy si-finite-geom)

; ---------- вход ----------

(define (si-finite-part body k lo)
  (si-sum (map (lambda (i) (simplify (si-fix-fact (subst (list '= k i) body)))) (si-range 0 (- lo 1)))))

(define (sum-infinite body k lo hi)
  (and (equal? hi 'inf) (integer? lo) (>= lo 0) (<= lo 60)
       (begin
         (set! si-conds '())
         (let* ((e (simplify body))
                (z (sum-guard (lambda () (si-closed0 e k)))))
           (if z
               (let* ((conds si-conds)
                      (raw (simplify (list '- z (si-finite-part e k lo))))
                      (res (or (sum-guard (lambda () (together raw))) raw)))
                 (and (sum-guard (lambda () (si-validate e k lo res conds 0.000001)))
                      (begin
                        (for-each (lambda (c) (record-condition c "ряд сходится при |q| < 1")) conds)
                        res)))
               (let ((L (si-by-limit e k lo)))
                 (and L (sum-guard (lambda () (si-validate e k lo L '() 0.01))) L)))))))
