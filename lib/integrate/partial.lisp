; integrate/partial.lisp — INT.UNINT.3, ступень P: частичный ответ «по частям» с остатком строго проще и отделение берущейся части суммы.
;
; Ступень последняя в каскаде (после приёма по структуре и подстановки обратной функции): решённые ранее задачи не меняются.
;
; P (по частям). f = R(x)·H^p, H = a + b·T(w), T — единственная трансцендентная голова (log или обратная функция), p > 0 рациональное
;   (log или обратная функция в числителе/под корнем), R — произведение множителей без T. dv = R dx берётся «замкнуто»: v алгебраична
;   (без log/atan/спецфункций, без невычисленного интеграла). Остаток f₂ = v·u′, u = H^p: ∫f = u·v − ∫f₂. Константа в v подбирается
;   так, чтобы у v обнулялся полюс u′ (v − v(x₀), x₀ — корень знаменателя dH/dx): сокращается знаменатель остатка.
;   Мера «строго проще» (лексикографически, в коде ip-simpler?): (1) показатель головы |p₂| < |p|, где p₂ = p − 1;
;   при равенстве (p = 1/2: |−1/2| = 1/2) — (2) степень знаменателя алгебраической части dd(R₂) < dd(R); dd — сумма |q|·deg(B) по множителям
;   знаменателя вида B^q (B многочлен по x). Не прошёл меру — отказ (никакого «на глаз»).
;   Остаток f₂ отдаётся полному каскаду integrate (глубина ≤ 2, бюджет); ответ F = u·v − (результат). Берётся полностью — полный ответ;
;   остался интеграл — частичный (условия вложенного вызова, в том числе risch-nonelementary, переносятся). Принимается только после int-check
;   (u·v)′ = f + f₂ и численной проверки.
; P′ (часть суммы). Раскрытое f = Σ tᵢ; слагаемые без трансцендентной головы (алгебраические) интегрируются целиком, остальное — остаток.
;   Мера: число слагаемых остатка строго меньше числа слагаемых раскрытого f (есть берущаяся часть). Принимается после int-check берущейся части.
; Внутренние имена: ip-.
(module integrate)

(define ip-heads '(log asin acos atan acot asinh acosh atanh acoth asec acsc asech acsch))
(define ip-depth 0)
(define int-partial-time-limit 10)
(define ip-z '%ip-z)

(define (ip-find-heads e x)
  (cond ((not (op-expr? e)) '())
        ((and (= (length e) 2) (member? (car e) ip-heads) (not (x-free? (cadr e) x))) (list e))
        (else (int-dedupe (append-map (lambda (a) (ip-find-heads a x)) (cdr e))))))

(define (ip-factors e) (if (and (op-expr? e) (equal? (car e) '*)) (cdr e) (list e)))

; степень знаменателя алгебраической части: Σ q·deg(B) по множителям знаменателя B^q
(define (ip-dd e x)
  (let* ((g (try (together e) (lambda (er) e))) (d (try (denom g) (lambda (er) 1))))
    (foldl + 0 (map (lambda (f)
                      (cond ((x-free? f x) 0)
                            ((and (op-expr? f) (equal? (car f) '^) (= (length f) 3) (number? (caddr f)) (polynomial? (cadr f) x))
                             (* (int-pt-abs-rat (caddr f)) (degree (cadr f) x)))
                            ((polynomial? f x) (degree f x))
                            (else 100)))
                    (ip-factors d)))))
(define (int-pt-abs-rat q) (if (< q 0) (- 0 q) q))

; f → (node H p R a b) или #f
(define (ip-split f x)
  (let ((hs (ip-find-heads f x)))
    (and (= (length hs) 1)
         (ip-powers-only? (replace-expr f (car hs) ip-z) x)
         (let* ((node (car hs))
                (fs (ip-factors f)))
           (let* ((withs (filter (lambda (t) (int-has-sub? t node)) fs))
                  (others (filter (lambda (t) (not (int-has-sub? t node))) fs)))
             (and (= (length withs) 1)
                  (let* ((tm (car withs))
                         (pw (and (op-expr? tm) (equal? (car tm) '^) (= (length tm) 3) (number? (caddr tm)) (int-has-sub? (cadr tm) node)))
                         (H (if pw (cadr tm) tm)) (p (if pw (caddr tm) 1))
                         (Hz (replace-expr H node ip-z)))
                    (and (number? p) (> p 0)
                         (polynomial? Hz ip-z) (equal? (degree Hz ip-z) 1)
                         (x-free? (coeff Hz ip-z 1) x) (x-free? (coeff Hz ip-z 0) x)
                         (list node H p (simplify (cons '* (cons 1 others))))))))))))

; только + * − / и степени с показателем без x (в том числе символьным m): ни log, ни atan, ни спецфункций
(define (ip-powers-only? e x)
  (cond ((not (op-expr? e)) #t)
        ((x-free? e x) #t)
        ((member? (car e) '(+ * - /)) (every? (lambda (a) (ip-powers-only? a x)) (cdr e)))
        ((equal? (car e) '^) (and (= (length e) 3) (x-free? (caddr e) x) (ip-powers-only? (cadr e) x)))
        (else #f)))

(define (ip-algebraic-closed? v x)
  (and v (not (equal? v 'unknown)) (not (int-has-integrate? v)) (ip-powers-only? v x)))

; корни знаменателя dH: кандидаты x₀ для константы интегрирования v
(define (ip-pole-candidates dH x)
  (let* ((g (try (together dH) (lambda (er) dH))) (d (try (denom g) (lambda (er) 1))))
    (append (if (and (polynomial? d x) (equal? (try (simplify (subst (list (list x 0)) d)) (lambda (er) 1)) 0)) (list 0) '())
            (let ((fs (filter (lambda (f) (not (x-free? f x))) (ip-factors d))))
              (filter (lambda (r) r)
                      (map (lambda (f)
                             (let* ((b (if (and (op-expr? f) (equal? (car f) '^) (= (length f) 3)) (cadr f) f)) (s (int-slope b x)))
                               (and s (not (equal? (coeff b x 0) 0))
                                    (simplify (list '* -1 (coeff b x 0) (list '^ s -1))))))
                           fs))))))

(define (ip-finite-at? v x x0)
  (let ((val (try (simplify (subst (list (list x x0)) v)) (lambda (er) 'bad))))
    (and (not (equal? val 'bad)) (not (contains-sym? val 'unknown)) (not (ip-has-zero-pow? val)) val)))
(define (ip-has-zero-pow? e)
  (and (op-expr? e)
       (or (and (equal? (car e) '^) (= (length e) 3) (equal? (cadr e) 0) (number? (caddr e)) (< (caddr e) 0))
           (any? ip-has-zero-pow? (cdr e)))))

(define (ip-nested f2 x)
  (set! ip-depth (+ ip-depth 1))
  (let ((cc (unwind-protect
              (capture-conditions
               (lambda ()
                 (let ((rr (call-with-time-limit 3 (lambda () (int-guard-raw (lambda () (integrate f2 x)))))))
                   (and (pair? rr) (equal? (car rr) 'ok) (cadr rr)))))
              (set! ip-depth (- ip-depth 1)))))
    cc))

; (ip-parts f x) → ответ или #f
(define (ip-parts f x)
  (let ((sp (ip-split f x)))
    (and sp
         (let* ((node (car sp)) (H (cadr sp)) (p (caddr sp)) (R (nth sp 3))
                (vc (capture-conditions (lambda () (call-with-time-limit 3 (lambda () (int-guard-raw (lambda () (integrate R x))))))))
                (vr (car vc)) (v (and (pair? vr) (equal? (car vr) 'ok) (cadr vr))))
           (and (ip-algebraic-closed? v x)
                (let* ((dH (int-diff x H))
                       (u (simplify (list '^ H p)))
                       (du (simplify (list '* p (list '^ H (- p 1)) dH)))
                       (cands (cons 'none (ip-pole-candidates dH x)))
                       (best (ip-best-shift v du H p R x cands)))
                  (and best
                       (let* ((vv (car best)) (f2 (cadr best)) (uv (simplify (list '* u vv)))
                              (nc (ip-nested f2 x)) (r2 (car nc)) (rest (if r2 r2 (list 'integrate f2 x)))
                              (F (simplify (list '+ uv (list '* -1 rest)))))
                         (and (int-check uv (simplify (list '+ f f2)) x)
                              (not (equal? (simplify f2) 0))
                              (if (int-has-integrate? F)
                                  (he-num-ok? uv (simplify (list '+ f f2)) x)
                                  (he-accept F f x))
                              (begin
                                (for-each (lambda (c) (record-condition (car c) (cadr c))) (append (cadr vc) (cadr nc)))
                                F))))))))))

; сдвиг v − v(x₀) с наименьшей степенью знаменателя остатка; (v f₂) либо #f, если мера не выполнена ни для одного кандидата
(define (ip-best-shift v du H p R x cands)
  (let loop ((cs cands) (best #f))
    (if (null? cs)
        best
        (let* ((x0 (car cs))
               (vv (if (equal? x0 'none) v
                       (let ((val (ip-finite-at? v x x0))) (and val (simplify (list '+ v (list '* -1 val))))))))
          (if (not vv)
              (loop (cdr cs) best)
              (let* ((f2a (simplify (list '* vv du)))
                     (R2a (simplify (list '* f2a (list '^ H (- 1 p)))))
                     (R2 (try (together R2a) (lambda (er) R2a)))
                     (f2 (simplify (list '* R2 (list '^ H (- p 1)))))
                     (ok (and (not (contains-sym? R2 'integrate)) (ip-simpler? p R R2 x))))
                (loop (cdr cs)
                      (if (and ok (or (not best) (< (ip-dd R2 x) (caddr best))))
                          (list vv f2 (ip-dd R2 x))
                          best))))))))

; мера: (|p₂|, dd) лексикографически; p₂ = p − 1
(define (ip-simpler? p R R2 x)
  (let ((p2 (int-pt-abs-rat (- p 1))) (p1 (int-pt-abs-rat p)))
    (or (< p2 p1)
        (and (= p2 p1) (< (ip-dd R2 x) (ip-dd R x))))))

; ---------- P′: берущаяся часть суммы ----------
(define (ip-trans-term? t x) (not (int-algebraic-in? t x)))

(define (ip-split-sum f x)
  (let* ((ex (try (expand f) (lambda (er) f)))
         (terms (if (and (op-expr? ex) (equal? (car ex) '+)) (cdr ex) (list ex)))
         (free (filter (lambda (t) (and (not (ip-trans-term? t x)) (not (x-free? t x)))) terms))
         (rest (filter (lambda (t) (ip-trans-term? t x)) terms))
         (consts (filter (lambda (t) (x-free? t x)) terms)))
    (and (<= (length terms) 8) (pair? free) (pair? rest)
         (let* ((G (simplify (cons '+ free)))
                (cc (capture-conditions (lambda () (call-with-time-limit 4 (lambda () (int-guard-raw (lambda () (integrate G x))))))))
                (rr (car cc)) (r (and (pair? rr) (equal? (car rr) 'ok) (cadr rr))))
           (and r (not (equal? r 'unknown)) (not (int-has-integrate? r))
                (let* ((Hs (simplify (cons '+ (append rest consts))))
                       (F (simplify (list '+ r (list 'integrate Hs x)))))
                  (and (< (length (if (and (op-expr? Hs) (equal? (car Hs) '+)) (cdr Hs) (list Hs))) (length terms))
                       (int-check r G x) (he-num-ok? r G x)
                       (begin (for-each (lambda (c) (record-condition (car c) (cadr c))) (cadr cc)) F))))))))

(define (int-partial-fallback f0 x) (ip-fallback-n (int-norm f0) x))
(define (ip-fallback-n f x)
  (and (< ip-depth 2) (not (int-ne-proved? f x))
       (let ((r (with-step ('int-by-parts "Частичный ответ по частям" (int-form f x)
                            :comment "по частям: dv = R dx берётся алгебраически, остаток строго проще по мере (показатель головы, затем степень знаменателя); либо отделяется берущаяся часть суммы"
                            :after (lambda (v) (if v (int-p v) "")))
                  (let ((rr (call-with-time-limit
                             (let ((rem (int-task-remaining)))
                               (if (and rem (< rem int-partial-time-limit)) (max rem 1) int-partial-time-limit))
                             (lambda () (int-guard-raw (lambda () (or (ip-parts f x) (ip-split-sum f x))))))))
                    (and (pair? rr) (equal? (car rr) 'ok) (cadr rr))))))
         (and r (not (equal? r 'unknown)) r))))
