; integrate/invsub.lisp — INT.UNINT.3, ступень S: подстановка u = обратная функция линейного аргумента перед Ришем.
;
; f(x) содержит ровно одну обратную функцию T(w), T ∈ {asin acos atan acot asinh acosh atanh acoth asec acsc asech acsch},
; w = α + β·x (секущие — только w = β·x). Подстановка t = T(w): x = (Y(t) − α)/β, dx = Y′(t)/β dt, где Y — обратная к T
; (sin, cos, tan, cot, sinh, cosh, tanh, coth, sec, csc, sech, csch). Квадратные радикалы вида κ·(1 − w²), κ·(1 + w²), κ·(w² − 1)
; «естественны» для T: они равны κ·R(t)², R(t) — cos, sin, sec, … (главная ветвь), и радикал исчезает. Остальные степени x — целые.
; Если после подстановки остаётся x, символьная степень с t в основании или чужой радикал — отказ ступени (#f, ничего не записано).
; Дробные числовые степени с t в основании (INT.INVSUB.FRAC) — от одного линейного основания a + b·t: рационализация a + b·t = s^q
; (is-frac-form), форма по s сверяется с f численно (is-form-ok?), дальше тот же путь с переменной s вместо t.
; Затем risch-integrate по t (экспонента/tan-башня, алгебраики нет):
;   • доказано «неэлементарно» — подстановка обратима на области (x = (Y(t) − α)/β и t = T(w) элементарны), поэтому первообразная f
;     элементарна ⇔ первообразная g элементарна: форма f заносится в таблицу Риша (rs-ne-add!), integrate пишет risch-nonelementary;
;   • ответ — переводится обратно (S = sin t, C = cos t как алгебраические функции w) и принимается только после int-check и численной
;     проверки самого F по ИСХОДНОМУ f (he-accept);
;   • частичный ответ Риша F + c·∫R dt с доказанно неэлементарным R — тоже доказательство для всего g (сумма элементарной и
;     неэлементарной функций неэлементарна; Риш заносит в таблицу и R, и всю форму). Условия Риша (risch-generic: параметры
;     генерические) переносятся, доказательство остаётся условным, как и у самого Риша.
; Вызывается последней ступенью каскада integrate после приёма по структуре (int-invsub-fallback, api.lisp) — решённые ранее задачи не меняются.
; Внутренние имена: is-.
(module integrate)

(define is-t 'is-t)
(define is-y 'is-y)
; INT.INVSUB.FRAC.2: бюджет ступени — 8 с (Риш по s у сертификатов класса inv/Tfrac: 157 из 195 за ≤ 1 с, 181 за ≤ 8 с — ещё
; без выноса множителей, который ускоряет его в 1.3–3.6 раза),
; и после неё в бюджете задачи остаётся запас 4 с для ступеней каскада за ней (частичный ответ int-partial-fallback ≈ 3 с)
(define int-invsub-time-limit 8)
(define int-invsub-reserve 4)

; голова → (Y dY вид Q-радикала R-радикала): Y(t) = w, dY = Y′(t), вид: 1 − w² | 1 + w² | w² − 1, R(t)² = вид(Y(t))
(define (is-table h)
  (let ((t is-t))
    (cond ((equal? h 'asin)  (list (list 'sin t) (list 'cos t) 'one-minus (list 'cos t) #f))
          ((equal? h 'acos)  (list (list 'cos t) (list '* -1 (list 'sin t)) 'one-minus (list 'sin t) #f))
          ((equal? h 'atan)  (list (list 'tan t) (list '^ (list 'cos t) -2) 'one-plus (list '^ (list 'cos t) -1) #f))
          ((equal? h 'acot)  (list (list 'cot t) (list '* -1 (list '^ (list 'sin t) -2)) 'one-plus (list '^ (list 'sin t) -1) #f))
          ((equal? h 'asinh) (list (list 'sinh t) (list 'cosh t) 'one-plus (list 'cosh t) #t))
          ((equal? h 'acosh) (list (list 'cosh t) (list 'sinh t) 'minus-one (list 'sinh t) #t))
          ((equal? h 'atanh) (list (list 'tanh t) (list '^ (list 'cosh t) -2) 'one-minus (list '^ (list 'cosh t) -1) #t))
          ((equal? h 'acoth) (list (list 'coth t) (list '* -1 (list '^ (list 'sinh t) -2)) 'minus-one (list '^ (list 'sinh t) -1) #t))
          ((equal? h 'asec)  (list (list '^ (list 'cos t) -1) (list '* (list 'sin t) (list '^ (list 'cos t) -2)) 'minus-one (list 'tan t) #f))
          ((equal? h 'acsc)  (list (list '^ (list 'sin t) -1) (list '* -1 (list 'cos t) (list '^ (list 'sin t) -2)) 'minus-one (list 'cot t) #f))
          ((equal? h 'asech) (list (list '^ (list 'cosh t) -1) (list '* -1 (list 'sinh t) (list '^ (list 'cosh t) -2)) 'one-minus (list 'tanh t) #t))
          ((equal? h 'acsch) (list (list '^ (list 'sinh t) -1) (list '* -1 (list 'cosh t) (list '^ (list 'sinh t) -2)) 'one-plus (list 'coth t) #t))
          (else #f))))

; обратно: sin t и cos t (sinh, cosh) как алгебраические функции w (главная ветвь) → (S C)
(define (is-back-sc h w)
  (let ((m (list '^ (list '+ 1 (list '* -1 (list '^ w 2))) 1/2))     ; √(1 − w²)
        (p (list '^ (list '+ 1 (list '^ w 2)) 1/2))                 ; √(1 + w²)
        (q (list '^ (list '+ -1 (list '^ w 2)) 1/2)))               ; √(w² − 1)
    (cond ((equal? h 'asin)  (list w m))
          ((equal? h 'acos)  (list m w))
          ((equal? h 'atan)  (list (list '* w (list '^ p -1)) (list '^ p -1)))
          ((equal? h 'acot)  (list (list '^ p -1) (list '* w (list '^ p -1))))
          ((equal? h 'asinh) (list w p))
          ((equal? h 'acosh) (list q w))
          ((equal? h 'atanh) (list (list '* w (list '^ m -1)) (list '^ m -1)))
          ((equal? h 'acoth) (list (list '^ q -1) (list '* w (list '^ q -1))))
          ((equal? h 'asec)  (list (list '* q (list '^ w -1)) (list '^ w -1)))
          ((equal? h 'acsc)  (list (list '^ w -1) (list '* q (list '^ w -1))))
          ((equal? h 'asech) (list (list '* m (list '^ w -1)) (list '^ w -1)))
          ((equal? h 'acsch) (list (list '^ w -1) (list '* p (list '^ w -1))))
          (else #f))))

(define is-heads '(asin acos atan acot asinh acosh atanh acoth asec acsc asech acsch))

; узлы (h w) с головой из таблицы и x в аргументе (без повторов)
(define (is-find-heads e x)
  (cond ((not (op-expr? e)) '())
        ((and (= (length e) 2) (member? (car e) is-heads) (not (x-free? (cadr e) x))) (list e))
        (else (int-dedupe (append-map (lambda (a) (is-find-heads a x)) (cdr e))))))

(define (is-zero? e)
  (or (equal? e 0)
      (equal? (try (simplify (together e)) (lambda (er) e)) 0)
      (equal? (try (expand e) (lambda (er) e)) 0)))

(define is-fail #f)

; κ из многочлена By(y) = c0 + c1·y + c2·y² под вид радикала, либо #f
(define (is-kappa kind cs)
  (let ((c0 (nth cs 0)) (c1 (nth cs 1)) (c2 (nth cs 2)))
    (and (is-zero? c1)
         (cond ((equal? kind 'one-minus) (and (is-zero? (list '+ c2 c0)) c0))
               ((equal? kind 'one-plus)  (and (is-zero? (list '+ c2 (list '* -1 c0))) c0))
               (else                     (and (is-zero? (list '+ c0 c2)) c2))))))

; степень B^q с x в основании B, q = k/2 (нечётное k): κ^q·R(t)^(2q); иначе is-fail
(define (is-radical B q x al be tb)
  (let* ((By (expand (replace-expr B x (list '* (list '^ be -1) (list '+ is-y (list '* -1 al))))))
         ; коэффициенты — через производные в нуле (coeff не берёт степени c^-1 параметров)
         (d1 (and (polynomial? By is-y) (<= (degree By is-y) 2) (diff is-y By)))
         (d2 (and d1 (diff is-y d1)))
         (cs (and d1 (list (simplify (subst (list (list is-y 0)) By)) (simplify (subst (list (list is-y 0)) d1))
                           (simplify (list '* 1/2 (subst (list (list is-y 0)) d2))))))
         (k (and cs (number? q) (equal? (denom q) 2) (is-kappa (nth tb 2) cs))))
    (if (and k (not (and (number? k) (< k 0))) (not (equal? k 0)))
        (simplify (list '* (list '^ k q) (list '^ (nth tb 3) (* 2 q))))
        (begin (set! is-fail #t) B))))

(define (is-walk e x al be tb)
  (cond ((not (op-expr? e)) e)
        ((and (equal? (car e) '^) (= (length e) 3))
         (let ((B (cadr e)) (q (caddr e)))
           (cond ((and (integer? q) (not (contains-sym? q x))) (list '^ (is-walk B x al be tb) q))
                 ; дробная числовая степень с t в основании остаётся (её снимает рационализация is-frac-form), иначе — отказ
                 ((contains-sym? B is-t) (if (number? q) e (begin (set! is-fail #t) e)))
                 ((x-free? B x) (list '^ B (is-walk q x al be tb)))
                 (else (is-radical B q x al be tb)))))
        (else (cons (car e) (map (lambda (a) (is-walk a x al be tb)) (cdr e))))))

; f → (g h w al be): g(t) — подынтегральное после подстановки, h w — голова; либо #f (g без дробных степеней с t в основании)
(define (is-prepare f x)
  (let ((p (is-prepare-any f x)))
    (and p (not (is-bad-pow? (car p))) p)))

; то же, но g может содержать дробные числовые степени с t в основании (их снимает is-frac-form)
(define (is-prepare-any f x)
  (let ((hs (is-find-heads f x)))
    (and (= (length hs) 1)
         (let* ((node (car hs)) (h (car node)) (w (cadr node)) (tb (is-table h))
                (be (int-slope w x)) (al (and be (coeff w x 0))))
           (and be (not (contains-sym? be x)) (not (contains-sym? al x))
                (or (not (member? h '(asec acsc asech acsch))) (is-zero? al))
                (begin
                  (set! is-fail #f)
                  (let* ((f1 (replace-expr f node is-t))
                         (f2 (is-walk f1 x al be tb)))
                    (and (not is-fail)
                         (let* ((xt (list '* (list '^ be -1) (list '+ (nth tb 0) (list '* -1 al))))
                                (f3 (replace-expr f2 x xt))
                                (g (simplify (list '* f3 (nth tb 1) (list '^ be -1)))))
                           (and (not (contains-sym? g x)) (contains-sym? g is-t)
                                (list g h w al be)))))))))))

; дробная/символьная степень с t в основании — чужой для башни Риша элемент
(define (is-bad-pow? g)
  (and (op-expr? g)
       (or (and (equal? (car g) '^) (= (length g) 3) (contains-sym? (cadr g) is-t) (not (integer? (caddr g))))
           (any? is-bad-pow? (cdr g)))))

; ---------- рационализация дробных степеней t (шаг INT.INVSUB.FRAC) ----------
; Все дробные числовые степени с t в основании — от одного основания a + b·t (линейного по t, b ≠ 0): a + b·t = s^q, q — общий
; знаменатель показателей, (a + b·t)^(p/r) = s^(q·p/r), t = (s^q − a)/b, dt = q·s^(q−1)/b ds. Подстановка s = (a + b·t)^(1/q)
; обратима элементарно там, где a + b·t > 0 (t = (s^q − a)/b), поэтому довод корректности тот же, что у самой ступени S:
; первообразная g(t) элементарна ⇔ элементарна первообразная g_s(s).
(define is-s 'is-s)

; степени (основание показатель) с t в основании и нецелым показателем
(define (is-tpows e)
  (cond ((not (op-expr? e)) '())
        ((and (equal? (car e) '^) (= (length e) 3) (contains-sym? (cadr e) is-t) (not (integer? (caddr e))))
         (list (list (cadr e) (caddr e))))
        (else (append-map is-tpows (cdr e)))))

; g(t) → (g_s A B q) — подынтегральное по s и данные подстановки a + b·t = s^q; либо #f (дешёвые структурные проверки до Риша)
(define (is-frac-form g)
  (let* ((fp (is-tpows g)) (bases (int-dedupe (map car fp))))
    (and (pair? fp) (= (length bases) 1)
         (every? (lambda (pq) (number? (cadr pq))) fp)
         (let* ((bt (car bases))
                (q (foldl (lambda (acc pq) (lcm acc (denom (cadr pq)))) 1 fp))
                (A (simplify (subst (list (list is-t 0)) bt)))
                (B (simplify (diff is-t bt))))
           (and (integer? q) (> q 1) (not (contains-sym? B is-t)) (not (is-zero? B))
                (let* ((g1 (foldl (lambda (acc pq) (replace-expr acc (list '^ (car pq) (cadr pq)) (list '^ is-s (* q (cadr pq))))) g fp))
                       (g2 (replace-expr g1 is-t (list '* (list '^ B -1) (list '+ (list '^ is-s q) (list '* -1 A)))))
                       (gs (simplify (list '* g2 q (list '^ is-s (- q 1)) (list '^ B -1)))))
                  (and (not (contains-sym? gs is-t)) (list gs A B q))))))))

; точки проверки — значения аргумента w в области головы h (x = (w − α)/β)
(define is-w-in  '(1/10 -1/10 1/5 -1/5 3/10 -3/10 1/2 -1/2 7/10 -7/10 9/10 -9/10))
(define is-w-out '(6/5 -6/5 3/2 -3/2 2 -2 3 -3 5 -5 10 -10))
(define (is-w-points h)
  (cond ((member? h '(asin acos atanh asech)) is-w-in)
        ((member? h '(acosh acoth asec acsc)) is-w-out)
        (else (append is-w-in is-w-out))))

(define (is-real-cx v) (and v (< (abs (cdr v)) (* 0.000000001 (+ 1 (abs (car v))))) (< (abs (car v)) 1e300) (car v)))

; Проверка формы: g_s(S(x))·S′(x) = f(x), S(x) = (A + B·h(w))^(1/q), численно в точках области (обе стороны вещественны) при двух
; наборах параметров: в каждом ≥ 5 совпадений и ни одного расхождения. Иначе — #f (ступень отказывает: ни ответа, ни сертификата).
(define (is-form-ok? gs A B q f x h w al be)
  (let* ((S (list '^ (list '+ A (list '* B (list h w))) (list '^ q -1)))
         (G (list '* (replace-expr gs is-s S) (diff x S)))
         (ps (int-symbols (list '+ G f) x))
         (one (lambda (params)
                (let* ((vals (map2 list ps params)) (ok 0) (bad 0))
                  (for-each
                   (lambda (w0)
                     (let* ((pv (try (int-cx-at (list '* (list '+ w0 (list '* -1 al)) (list '^ be -1)) x 0 vals) (lambda (e) #f)))
                            (p (is-real-cx pv))
                            (a (and p (is-real-cx (int-cx-at G x p vals))))
                            (b (and p (is-real-cx (int-cx-at f x p vals)))))
                       (if (and a b)
                           (if (< (abs (- a b)) (* 0.0000001 (+ 1 (abs b)))) (set! ok (+ ok 1)) (set! bad (+ bad 1))))))
                   (is-w-points h))
                  (and (= bad 0) (>= ok 5))))))
    (and (one int-test-params) (one int-test-params-2))))

; ---------- обратный перевод ----------
(define (is-exp-mult a)
  (cond ((equal? a is-t) 1)
        ((and (op-expr? a) (equal? (car a) '*) (= (length a) 3) (integer? (cadr a)) (equal? (caddr a) is-t)) (cadr a))
        (else #f)))

(define (is-back e h w hyp)
  (let* ((sc (is-back-sc h w)) (S (car sc)) (C (cadr sc)) (head (list h w)))
    (let loop ((e e))
      (cond ((equal? e is-t) head)
            ((not (op-expr? e)) e)
            ((and (= (length e) 2) (equal? (cadr e) is-t) (member? (car e) '(sin cos tan cot sec csc sinh cosh tanh coth sech csch)))
             (let ((n (car e)))
               (cond ((member? n '(sin sinh)) S) ((member? n '(cos cosh)) C)
                     ((member? n '(tan tanh)) (list '* S (list '^ C -1)))
                     ((member? n '(cot coth)) (list '* C (list '^ S -1)))
                     ((member? n '(sec sech)) (list '^ C -1))
                     (else (list '^ S -1)))))
            ((and hyp (equal? (car e) 'exp) (= (length e) 2) (is-exp-mult (cadr e)))
             (list '^ (list '+ S C) (is-exp-mult (cadr e))))
            (else (cons (car e) (map loop (cdr e))))))))

(define (is-other-conditions cs)
  (filter (lambda (c) (not (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary)))) cs))

; разбор случаев по параметру (piecewise): берётся первая — общая — ветвь, её условие записывается
(define (is-generic-branch q)
  (if (and (pair? q) (equal? (car q) 'piecewise) (pair? (cadr q)))
      (let ((cl (car (cadr q))))
        (record-condition (car cl) "integrate: ответ для общего значения параметра (первая ветвь разбора случаев)")
        (cadr cl))
      q))

; ---------- ступень ----------
; (int-invsub f x) → первообразная F либо #f. Доказательство неэлементарности — тоже #f, но форма f занесена в таблицу Риша
; (integrate затем пишет risch-nonelementary). Частичный ответ Риша (F + c·∫R, R доказанно неэлементарен) — доказательство для g:
; сумма элементарной F и неэлементарного ∫R неэлементарна (rs-conclude-1 заносит в таблицу и R, и всю форму), поэтому он идёт как
; доказательство, а не как частичный ответ в x: остаток в x не «проще» (экспоненты по t разворачиваются в радикалы по w).
; Дробные степени с t в основании (INT.INVSUB.FRAC): рационализация is-frac-form (a + b·t = s^q) и тот же путь по s; форма по s
; сверяется с f численно (is-form-ok?) до Риша, ответ по s переводится в t (s = (a + b·t)^(1/q)), затем в x.
(define (int-invsub f x)
  (let* ((p0 (is-prepare-any f x))
         (fr (and p0 (is-bad-pow? (car p0))))
         (ff (and fr (is-frac-form (car p0))))
         (p (and p0 (or (not fr)
                        (and ff (is-form-ok? (car ff) (cadr ff) (caddr ff) (nth ff 3) f x (cadr p0) (caddr p0) (nth p0 3) (nth p0 4))))
                 p0)))
    (and p
         (let* ((v (if ff is-s is-t))
                ; g = K·g1, K без v: Риш по g1 (символьные множители a^-3·c^(1/2) замедляют его в 3–4 раза), ответ — K·∫g1;
                ; factor выносит и содержимое сумм: (c + c·sin²/cos²)³ → c³·cos⁻⁶
                (g0 (simplify (if ff (car ff) (car p))))
                (ks (risch::rs-const-split (try (factor g0) (lambda (e) g0)) v)) (K (car ks)) (g (cadr ks))
                (h (cadr p)) (w (caddr p)) (tb (is-table h))
                ; g без exp/log/тригонометрии по t (многочлен/рациональная функция): Риш не запускается — обычный каскад
                (cc (capture-conditions
                     (lambda ()
                       (if (risch::rs-has-kernel? g v)
                           (risch-integrate g v)
                           (let ((q (is-generic-branch (integrate g v))))
                             (and q (not (equal? q 'unknown)) (not (int-has-integrate? q)) q))))))
                (r (car cc)) (conds (is-other-conditions (cadr cc))))
           (cond ((and r (not (int-has-integrate? r)))
                  (let* ((r (list '* K r))
                         (rt (if ff
                                 (replace-expr r is-s (list '^ (list '+ (cadr ff) (list '* (caddr ff) is-t)) (list '^ (nth ff 3) -1)))
                                 r))
                         (F0 (simplify (is-back rt h w (nth tb 4)))) (F (he-accept F0 f x)))
                    (and F (begin (for-each (lambda (c) (record-condition (car c) (cadr c))) conds) F))))
                 ((risch::rs-ne-known? (simplify (int-norm g)) v)
                  (for-each (lambda (c) (record-condition (car c) (cadr c))) conds)
                  (risch::rs-ne-add! (int-norm f) x)
                  #f)
                 (else #f))))))

; каскад отдаёт сюда исходную форму (sqrt, sec, …): ступень работает с нормальной формой int-norm
(define (int-invsub-fallback f0 x) (is-fallback-n (int-norm f0) x))
(define (is-fallback-n f x)
  (and (not (int-ne-proved? f x))
       (let ((r (with-step ('int-substitution "Подстановка обратной функции" (int-form f x)
                            :comment "t = обратная функция линейного аргумента: x и радикалы выражаются через тригонометрические/гиперболические функции t, затем алгоритм Риша по t; ответ или доказательство переводится обратно"
                            :after (lambda (v) (if v (int-p v) "")))
                  (let* ((rem (int-task-remaining))
                         (lim (if rem (min int-invsub-time-limit (- rem int-invsub-reserve)) int-invsub-time-limit))
                         (rr (and (>= lim 1/2)
                                  (call-with-time-limit lim (lambda () (int-guard-raw (lambda () (int-invsub f x))))))))
                    (and (pair? rr) (equal? (car rr) 'ok) (cadr rr))))))
         (and r (not (equal? r 'unknown)) r))))
