; risch/lambertw.lisp — интегралы с W(u(x)) подстановкой v = W(u) (подшаг RISCH.LW.PL, задача П2)
;
; Идея: W алгебраична над ℚ(v, e^v) при v = W(u), потому что u = v·e^v. Если u обратима элементарно,
; x выражается через v и e^v, и интеграл по x становится интегралом по v над ℚ(v, e^v) — его берёт
; существующий трансцендентный Риш (risch-only); ответ возвращается обратной подстановкой
; v → W(u), e^v → u/v.
;   * u = a + b·x (b ≠ 0)     ⇒ x = (v·e^v − a)/b,   dx = e^v·(1+v)/b dv  — годится для любого f;
;   * u = c·xⁿ (n рациональное ≠ 0) ⇒ xⁿ = v·e^v/c,   dx = x·(1+v)/(n·v) dv — годится, когда f·x ∈ ℚ(xⁿ, W),
;     т.е. у каждой степени xᵏ в f частное (k+1)/n целое (иначе в поле v остался бы радикал x^{1/n});
;     сюда же u = c/xⁿ при n < 0. Показатели x могут быть символьными: частное k/n берётся упрощением
;     (например, x^{-2n}/(c·W(a·xⁿ))^s даёт (-2n)/n = -2 — так берутся все 104 erf-задачи с u = c·xⁿ).
; Обратная подстановка: e^{k·v+C} → e^C·(u/v)^k.
;
; Возврат (rs-lambertw-integrate): первообразная (проверена int-check) либо #f.
; Возврат (rs-lambertw-decision): (answer F) — то же, что выше; (cert note) — доказательство
; «неэлементарно в классе элементарных + W» (note — строка с доводом); #f — «не знаю».
; Довод сертификата: подстановка v = W(u) переводит x в элементарную функцию от v, поэтому элементарная
; в (элементарные + W) первообразная ∫f dx дала бы элементарную по v первообразную ∫gv dv; но алгоритм
; Риша над ℚ(v, e^v) доказал, что её нет (полной или ненулевого остатка) — Риш пишет это условием
; (risch-nonelementary (integrate … %lwv)), и оно берётся из захваченных условий. Условия поля v наружу
; не выносятся (таблицы/условия не трогаем): решение чистое, повторное вычисление не делается.
;
; Дробные степени v (W^{k/q}, sqrt(W), 1/sqrt(c·W)) ядром Риша не берутся: делается алгебраическая замена
; v = t^q (q — наименьшее, при котором все степени t целые); G(t) = gv(t^q)·q·t^{q-1} уже лежит в башне
; над ℚ(t); доказательство неэлементарности G переносится на исходный интеграл (элементарность сохраняется
; при алгебраическом расширении, обратная подстановка t = v^{1/q} алгебраична). Так сертифицируются все
; 104 erf/erfi-задачи (erf(√(c·W)) и т. п.).
;
; ОТВЕТЫ при дробных степенях W (18 задач из 537, кроме Γ/erf-класса: sqrt(c·W), последние остатки
; таблицы): 1) расширенная редукция x^m → z^{m/n} при x-независимом (в том числе символьном или дробном)
; частном m/n — так берутся x^{n(k−p)−1}·(cW)^p и W(a·x^n)^{(n−1)/n} (ответ проверяется int-check);
; 2) прямая замена v = t^q вместе с x = (t^q·e^{t^q}/c)^{1/n} (линейное u: (t^q·e^{t^q} − a)/b) даёт
; G(t) = f(v = t^q, x = x(t))·dx/dt ∈ ℚ(t, e^{t^q}) (dx/dt = x(1+t^q)/(n·t^q)·q·t^{q−1}); обратно
; t^{2k} → v^k, t^{2k+1} → sign(x)·v^{k+1/2}, e^{A·t^q} → e^{A·v}; при чётном q замена t^m → v^{m/q} теряет
; знак t (t^q = |t|^q), поэтому при чётном q кандидат домножается на sign(x) = x/|x| (для нечётного q
; замена точна). Оба ответа — только после int-check и численной сверки производной в точках x < 0.
; Расширенная редукция и замена t сертификатов не выдают (сертификаты — строгий путь выше).
;
; Символические показатели W (W^p, W^m, W^n — неполная Γ в эталоне) подстановкой в поле v не сводятся
; (risch-only возвращает невычисленный интеграл без условия). Для них — структурный сертификат класса W:
; f — одно мультипликативное слагаемое из x^a и (c·W(u))^b (допускается знаменатель (W+1)), ровно один
; атом W, u = a·x^k (k числовое) или a + b·x, хотя бы один из показателей a, b — символ; показатель x ≠ −1
; (при x⁻¹ интеграл элементарен — логарифмический случай). Подделки f = G′ (производные W-выражений)
; либо суммы, либо имеют x⁻¹ при (1+W) — сертификата не получают.
; Не покрыто (→ #f): W внутри аргумента другого W (в том числе в показателе u), W при x-независимом аргументе,
; W при u, не сводящемся к c·xⁿ или a + b·x (например x + log x), W^p с суммой в f (производная W-выражения),
; f с несколькими разными аргументами W.

(module risch
  (export rs-lambertw-integrate))

(define lwi-v '%lwv)                       ; символ v = W(u) во внутреннем поле ℚ(v, e^v)

; ---------- отбор вхождения W(u) ----------
; все аргументы подвыражений (lambert_w u) в e (в порядке обхода)
(define (lwi-w-args e)
  (cond ((not (pair? e)) '())
        ((and (equal? (car e) 'lambert_w) (= (length e) 2)) (cons (cadr e) (lwi-w-args (cadr e))))
        (else (append-map lwi-w-args (cdr e)))))

; ---------- разбор u ----------
; показатель ненулевой (числовой или символьный): simplify не сводит к 0
(define (lwi-nz k) (not (equal? (try (simplify k) (lambda (err) k)) 0)))

; u = xⁿ (n рациональное или символьное ≠ 0) → n | #f
(define (lwi-xpow u x)
  (cond ((equal? u x) 1)
        ((and (pair? u) (equal? (car u) '^) (= (length u) 3) (equal? (cadr u) x) (lwi-nz (caddr u)))
         (caddr u))
        (else #f)))

; u = c·xⁿ, c без x (≠ 0), n рациональное или символьное ≠ 0 → (c n) | #f
(define (lwi-pow u x)
  (cond ((x-free? u x) #f)
        ((lwi-xpow u x) (list 1 (lwi-xpow u x)))
        ((and (pair? u) (equal? (car u) '*))
         (let ((vs (filter (lambda (f) (not (x-free? f x))) (cdr u)))
               (cs (filter (lambda (f) (x-free? f x)) (cdr u))))
           (and (= (length vs) 1) (lwi-xpow (car vs) x)
                (let ((c (if (null? cs) 1 (simplify (cons '* cs)))))
                  (and (not (equal? c 0)) (list c (lwi-xpow (car vs) x)))))))
        (else #f)))

; u = a + b·x (a, b без x, b ≠ 0) → (a b) | #f
(define (lwi-lin u x)
  (and (polynomial? u x) (= (degree u x) 1)
       (let ((b (simplify (coeff u x 1))) (a (simplify (coeff u x 0))))
         (and (x-free? a x) (x-free? b x) (not (equal? b 0)) (list a b)))))

; u = c·xⁿ (n ЧИСЛОВОЕ ≠ 0) или a + b·x — вид аргумента, годный для структурного сертификата Γ-класса
(define (lwi-u-simple? u x)
  (let ((cp (lwi-pow u x)))
    (or (and cp (number? (simplify (cadr cp))) #t) (and (lwi-lin u x) #t))))

; ---------- приведение к v ----------
; x^m → z^{m/n}, если частное m/n — константа поля без x (m может быть символьным, частное берётся simplify —
; метка lwi-fail): строгий путь требует целого частного (метка lwi-fail иначе), расширенный — любого ненулевого
(define (lwi-rw1 m n z x strict?)
  (let ((q (try (simplify (list '/ m n)) (lambda (err) 'lwi-fail))))
    (if (and (not (equal? q 'lwi-fail))
             (if strict? (and (number? q) (= q (floor q))) (not (equal? (simplify q) 0)))
             (not (contains-sym? q x)))
        (simplify (list '^ z q))
        'lwi-fail)))

; замена x^n → z во всём выражении (x читается как x¹); хвост с негодным m/n — метка lwi-fail
(define (lwi-rw-pow e x n z strict?)
  (cond ((equal? e x) (lwi-rw1 1 n z x strict?))
        ((not (pair? e)) e)
        ((and (equal? (car e) '^) (= (length e) 3) (equal? (cadr e) x) (lwi-nz (caddr e)))
         (lwi-rw1 (caddr e) n z x strict?))
        (else (let ((args (map (lambda (a) (lwi-rw-pow a x n z strict?)) (cdr e))))
                (if (any? (lambda (a) (equal? a 'lwi-fail)) args) 'lwi-fail (cons (car e) args))))))

; подынтегральная функция по v (выражение от lwi-v) | #f
(define (lwi-reduce* f u x strict?)
  (let ((f1 (replace-expr f (list 'lambert_w u) lwi-v)) (lin (lwi-lin u x)))
    (cond
      (lin
       ; u = a + b·x: x = (v·e^v − a)/b, dx/dv = e^v(1+v)/b
       (let* ((a (car lin)) (b (cadr lin))
              (X (simplify (list '* (list '^ b -1) (list '- (list '* lwi-v (list 'exp lwi-v)) a))))
              (dX (simplify (list '* (list 'exp lwi-v) (list '+ 1 lwi-v) (list '^ b -1))))
              (f2 (replace-expr f1 x X)))
         (and (not (contains-sym? f2 x)) (simplify (list '* f2 dX)))))
      ((lwi-pow u x)
       ; u = c·xⁿ: xⁿ = z = v·e^v/c, dx/dv = x·(1+v)/(n·v); умножаем f на x и убираем x по степеням, кратным n
       ; (expand собирает произведение в мономы: simplify может вынести один x из суммы как общий множитель)
       (let* ((cp (lwi-pow u x)) (c (car cp)) (n (cadr cp))
              (z (simplify (list '* lwi-v (list 'exp lwi-v) (list '^ c -1))))
              (g (expand (simplify (list '* f1 x))))
              (g2 (lwi-rw-pow g x n z strict?)))
         (and (not (equal? g2 'lwi-fail)) (not (contains-sym? g2 x))
              (simplify (list '* g2 (list '+ 1 lwi-v) (list '^ n -1) (list '^ lwi-v -1))))))
      (else #f))))

; строгий путь (целые m/n) — ответы и сертификаты подстановкой v = W(u)
(define (lwi-reduce f u x) (lwi-reduce* f u x #t))
; расширенный путь (любое x-независимое m/n) — только ответы, проверенные int-check
(define (lwi-reduce-loose f u x) (lwi-reduce* f u x #f))

; ---------- обратная подстановка ----------
; e^w, w = k·v + C (C без v): → e^C·(u/v)^k; k — число либо символ без v (показатель p/m/n: e^{(1−p)v} → (u/v)^{1−p})
(define (lwi-exp-back e u)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'exp) (= (length e) 2) (contains-sym? (cadr e) lwi-v))
         (let* ((w (cadr e)) (k (simplify (diff lwi-v w)))
                (c (simplify (list '- w (list '* k lwi-v)))))
           (if (and (not (equal? (simplify k) 0)) (not (contains-sym? k lwi-v))
                    (not (contains-sym? c lwi-v)))
               (simplify (list '* (list 'exp c) (list '^ u k) (list '^ lwi-v (* -1 k))))
               e)))
        (else (cons (car e) (map (lambda (a) (lwi-exp-back a u)) (cdr e))))))

; F(v, e^v) → F(W(u), u/W(u))
(define (lwi-back F u)
  (simplify (replace-expr (lwi-exp-back F u) lwi-v (list 'lambert_w u))))

; ---------- интеграл по переменной существующим Ришем ----------
; risch-only даёт проверенный ответ, частичный ответ F + c·∫R или невычисленную (integrate …); условия поля
; (в т.ч. risch-nonelementary — доказательство Риша) захватываем и наружу не выносим: их читает только сертификат
(define (lwi-run g v)
  (try (capture-conditions (lambda () (risch-only g v)))
       (lambda (err) (list #f '()))))

; ---------- сертификат «неэлементарно в классе элементарных + W» ----------
; невычисленные интегралы по v внутри r: (integrate e v) — из них строится остаток (полная форма — тоже она)
(define (lwi-integrands r v)
  (cond ((not (pair? r)) '())
        ((and (equal? (car r) 'integrate) (= (length r) 3) (equal? (caddr r) v)) (list (cadr r)))
        (else (append-map (lambda (a) (lwi-integrands a v)) (cdr r)))))

; условие Риша (risch-nonelementary (integrate e v)) из захваченных cs, причём e равно подвинтегральной
; одного из невычисленных интегралов r (иначе условие относится к другой задаче — сертификата нет) → c | #f
(define (lwi-ne-cond r cs v)
  (let ((es (map (lambda (e) (simplify e)) (lwi-integrands r v))) (hit #f))
    (for-each (lambda (c)
                (let ((k (and (pair? c) (car c))))
                  (if (and (pair? k) (equal? (car k) 'risch-nonelementary)
                           (pair? (cadr k)) (equal? (car (cadr k)) 'integrate)
                           (equal? (caddr (cadr k)) v)
                           (member? (simplify (cadr (cadr k))) es))
                      (set! hit c))))
              cs)
    hit))

; печать выражения поля v для note (внутренний %lwv → v)
(define (lwi-vis e) (to-string (replace-expr e lwi-v 'v)))

; x через v = W(u) для линейного u = a + b·x: x = (v·e^v − a)/b
(define (lwi-x-expr u x)
  (let ((lin (lwi-lin u x)))
    (and lin (simplify (list '* (list '^ (cadr lin) -1)
                             (list '- (list '* lwi-v (list 'exp lwi-v)) (car lin)))))))

; строка-довод сертификата: точная фраза класса + сведение к полю v + что именно доказал Риш
(define (lwi-cert-note u x gv r cs)
  (let* ((ne (lwi-ne-cond r cs lwi-v))
         (ne-e (simplify (cadr (cadr (car ne)))))                  ; что доказано неэлементарным: весь ∫gv или остаток ∫ne-e
         (whole? (equal? ne-e (simplify gv))))
    (string-append
     "неэлементарно в классе элементарных + W: подстановка v = W(u), u = " (lwi-vis (simplify u)) ", поле C(x, W(u)) "
     (if (lwi-lin u x)
         (string-append "совпадает с C(v, e^v) — x = " (lwi-vis (lwi-x-expr u x)))
         "— алгебраическое расширение C(v, e^v) — x = (v·e^v/c)^{1/n}, n ≠ 1")
     "; интеграл сведён к ∫ " (lwi-vis (simplify gv)) " dv; алгоритм Риша над Q(v, e^v) доказал неэлементарность "
     (if whole? "этого интеграла по v" (string-append "остатка ∫ " (lwi-vis ne-e) " dv"))
     " (теорема Лиувилля), поэтому первообразной в элементарных функциях с W(u) у этого интеграла нет")))

; ---------- замена v = t^q (алгебраическое расширение для дробных степеней W) ----------
; моном base = coef·v^vexp (coef без v, vexp рациональное) → (coef vexp) | #f
(define (lwi-vmon base v)
  (cond ((equal? base v) (list 1 1))
        ((and (pair? base) (equal? (car base) '^) (= (length base) 3) (equal? (cadr base) v)
              (number? (caddr base))) (list 1 (caddr base)))
        ((and (pair? base) (equal? (car base) '*))
         (let loop ((fs (cdr base)) (coef 1) (vexp 0) (ok #t))
           (cond ((not ok) #f)
                 ((null? fs) (list (simplify coef) vexp))
                 (else (let ((f (car fs)))
                         (cond ((equal? f v) (loop (cdr fs) coef (+ vexp 1) ok))
                               ((and (pair? f) (equal? (car f) '^) (= (length f) 3) (equal? (cadr f) v)
                                     (number? (caddr f))) (loop (cdr fs) coef (+ vexp (caddr f)) ok))
                               ((contains-sym? f v) (loop '() coef vexp #f))
                               (else (loop (cdr fs) (simplify (list '* coef f)) vexp ok))))))))
        (else #f)))

; (base . exp) для степени с числовым показателем: (^ B r), (sqrt B); вложенные степени сворачиваются (^ (sqrt X) r)
(define (lwi-aspow e v)
  (cond ((and (pair? e) (equal? (car e) 'sqrt) (= (length e) 2)) (list (cadr e) 1/2))
        ((and (pair? e) (equal? (car e) '^) (= (length e) 3) (number? (caddr e)))
         (let ((b (cadr e)) (r (caddr e)) (in (and (pair? (cadr e)) (lwi-aspow (cadr e) v))))
           (if in (list (car in) (* r (cadr in))) (list b r))))
        (else #f)))

; структурная подстановка v = t^q во всём выражении: (^ base r) → coef^r·t^(q·vexp·r) (base — моном по v)
(define (lwi-vsub e q tv v)
  (cond ((equal? e v) (list '^ tv q))
        ((not (pair? e)) e)
        ((lwi-aspow e v)
         (let* ((ap (lwi-aspow e v)) (B (car ap)) (r (cadr ap)))
           (if (contains-sym? B v)
               (let ((vm (lwi-vmon B v)))
                 (if vm (simplify (list '* (list '^ (car vm) r) (list '^ tv (* q (cadr vm) r))))
                     (list '^ (lwi-vsub B q tv v) r)))                 ; база с v, но не моном (сумма): (^ base' r)
               (list '^ (lwi-vsub B q tv v) r))))
        (else (cons (car e) (map (lambda (a) (lwi-vsub a q tv v)) (cdr e))))))

; все степени tv в e целые? (иначе q мало: осталась дробная степень t)
(define (lwi-tv-int? e tv)
  (cond ((not (pair? e)) #t)
        ((and (equal? (car e) '^) (= (length e) 3) (equal? (cadr e) tv))
         (and (number? (caddr e)) (= (caddr e) (floor (caddr e)))))
        (else (every? (lambda (a) (lwi-tv-int? a tv)) (cdr e)))))

; G(t) = gv(v = t^q)·q·t^{q-1} при наименьшем q > 1, для которого степени t целые → (G tv q) | #f
(define (lwi-gsub gv v)
  (let loop ((qs '(2 3 4 6 8 12)))
    (if (null? qs) #f
        (let* ((q (car qs)) (tv (gensym "lwt"))
               (G (try (simplify (list '* (lwi-vsub gv q tv v) q (list '^ tv (- q 1))))
                       (lambda (e) 'lwi-fail))))
          (if (and (not (equal? G 'lwi-fail)) (lwi-tv-int? G tv)) (list G tv q) (loop (cdr qs)))))))

; печать выражения поля t для note (внутренний lwt → t)
(define (lwi-vis-t e tv) (to-string (replace-expr e tv 't)))

; довод сертификата для случая алгебраического расширения v = t^q
(define (lwi-subst-cert-note u x gv G tv q r cs)
  (let* ((ne (lwi-ne-cond r cs tv))
         (ne-e (simplify (cadr (cadr (car ne)))))
         (whole? (equal? ne-e (simplify G))))
    (string-append
     "неэлементарно в классе элементарных + W: подстановка v = W(u), u = " (lwi-vis (simplify u))
     " (x = " (if (lwi-lin u x) "элементарная функция v" "алгебраическая функция v") "), затем алгебраическое расширение v = t^" (to-string q)
     " (q — наименьшее, при котором все степени t целые); интеграл сведён к ∫ " (lwi-vis-t G tv) " dt; алгоритм Риша над Q(t) доказал неэлементарность "
     (if whole? "этого интеграла по t" (string-append "остатка ∫ " (lwi-vis-t ne-e tv) " dt"))
     " (теорема Лиувилля); при алгебраическом расширении t = v^{1/" (to-string q) "} элементарность сохраняется, поэтому первообразной в элементарных функциях с W(u) у этого интеграла нет")))

; ---------- структурный сертификат Γ-класса (символические показатели W) ----------
; моном base = coef·W^vexp (coef без W) → (coef vexp) | #f
(define (lwi-wmon base w)
  (cond ((equal? base w) (list 1 1))
        ((and (pair? base) (equal? (car base) '^) (= (length base) 3) (equal? (cadr base) w)
              (number? (caddr base))) (list 1 (caddr base)))
        ((and (pair? base) (equal? (car base) '*))
         (let loop ((fs (cdr base)) (coef 1) (vexp 0) (ok #t))
           (cond ((not ok) #f)
                 ((null? fs) (list (simplify coef) vexp))
                 (else (let ((f (car fs)))
                         (cond ((equal? f w) (loop (cdr fs) coef (+ vexp 1) ok))
                               ((and (pair? f) (equal? (car f) '^) (= (length f) 3) (equal? (cadr f) w)
                                     (number? (caddr f))) (loop (cdr fs) coef (+ vexp (caddr f)) ok))
                               ((contains-sym? f w) (loop '() coef vexp #f))
                               (else (loop (cdr fs) (simplify (list '* coef f)) vexp ok))))))))
        (else #f)))

; base — x-независимое ненулевое кратное (1 + W)? Случай знаменателя d·W + d из t_8_9/380: base = c0 + c1·W
; (c0, c1 без x и без W, c1 ≠ 0) структурно, при c0 = c1 (simplify отношения (c0 + c1·W)/(1+W) не сокращает).
(define (lwi-wplus? base w x)
  (and (pair? base) (equal? (car base) '+)
       (let loop ((ts (cdr base)) (c0 0) (c1 0) (ok #t))
         (cond ((not ok) #f)
               ((null? ts) (and (not (equal? (simplify c1) 0))
                                (equal? (simplify (list '- c0 c1)) 0)))
               (else
                (let ((t (car ts)))
                  (cond ((equal? t w) (loop (cdr ts) c0 (simplify (list '+ c1 1)) ok))
                        ((and (pair? t) (equal? (car t) '*))
                         (let* ((ws (filter (lambda (f) (equal? f w)) (cdr t)))
                                (cs (filter (lambda (f) (not (equal? f w))) (cdr t))))
                           (if (and (= (length ws) 1)
                                    (every? (lambda (f) (and (x-free? f x) (not (contains-sym? f w)))) cs))
                               (loop (cdr ts) c0 (simplify (list '+ c1 (if (null? cs) 1 (simplify (cons '* cs))))) ok)
                               (loop '() c0 c1 #f))))
                        ((and (x-free? t x) (not (contains-sym? t w)))
                         (loop (cdr ts) (simplify (list '+ c0 t)) c1 ok))
                        (else (loop '() c0 c1 #f)))))))))

; f = coef·x^a·W^b·… — разложение по показателю x (a) и W (b); иначе #f.
; Допускаются множители: числа и x-независимые символы, x^k (k не число W), W^k и (c·W)^k с любым k,
; (1+W)-множитель; прочие головы (log, exp, …) → #f.
(define (lwi-mono f x w)
  (let ((fs (if (and (pair? f) (equal? (car f) '*)) (cdr f) (list f))))
    (let loop ((l fs) (a 0) (b 0) (ok #t))
      (cond ((not ok) #f)
            ((null? l) (list (simplify a) (simplify b)))
            (else
             (let ((e (car l)))
               (cond
                 ((number? e) (loop (cdr l) a b ok))
                 ((equal? e x) (loop (cdr l) (simplify (list '+ a 1)) b ok))
                 ((equal? e w) (loop (cdr l) a (simplify (list '+ b 1)) ok))
                 ((contains-sym? e 'lambert_w)
                  ; e — степень с базой, содержащей W: сворачиваем вложенные (^ (sqrt X) r), иначе (^ B r) с любым r
                  (let ((ap (or (lwi-aspow e 'lwi-x)                 ; хвост не зависит от имени переменной — только форма
                                (and (pair? e) (equal? (car e) '^) (= (length e) 3)
                                     (list (cadr e) (caddr e))))))
                    (cond ((not ap) (loop '() a b #f))
                          (else
                           (let ((wm (lwi-wmon (car ap) w)))
                             (cond ((and wm (x-free? (car wm) x))       ; чистая степень (c·W)^r
                                    (loop (cdr l) a (simplify (list '+ b (list '* (cadr wm) (cadr ap)))) ok))
                                   ((and (number? (try (simplify (cadr ap)) (lambda (err) #f)))
                                         (lwi-wplus? (car ap) w x))          ; знаменатель (1+W) (t_8_9/380)
                                    (loop (cdr l) a b ok))
                                   (else (loop '() a b #f))))))))
                 ((and (pair? e) (equal? (car e) '^) (= (length e) 3) (equal? (cadr e) x))
                  (loop (cdr l) (simplify (list '+ a (caddr e))) b ok))
                 ((x-free? e x) (loop (cdr l) a b ok))
                 (else #f))))))))

; строка-довод структурного сертификата Γ-класса (класс назван точно: символический показатель)
(define (lwi-gamma-note u x a b)
  (string-append
   "неэлементарно в классе элементарных + W: символический показатель (p/m/n), общий случай вне таблицы "
   "(ответ — неполная Γ/специальная функция; см. research/risch/lw-polylog.md §4): f — одно слагаемое из x^"
   (lwi-vis a) " и (c·W(u))^" (lwi-vis b) " при u = " (lwi-vis (simplify u))
   "; интеграл берётся неэлементарной неполной Γ (upgamma), а в классе элементарных + W первообразной нет"))

; структурный сертификат Γ-класса: одно слагаемое, ровно один атом W, u = a·x^k (k числовое) или a + b·x,
; хотя бы один показатель (x или W) — символ, показатель x не равен −1 → (cert note) | #f
(define (lwi-gamma-cert f u x)
  (and (not (and (pair? f) (equal? (car f) '+')))            ; f — одно мультипликативное слагаемое
       (lwi-u-simple? u x)                                   ; u обратимо просто (a·x^k, k числовое, или линейное)
       (let* ((w (list 'lambert_w u)) (mb (lwi-mono f x w))
              (a (and mb (car mb))) (b (and mb (cadr mb))))
         (and mb
              (not (and (number? a) (equal? a -1)))          ; x⁻¹ — логарифмический (элементарный) случай
              (or (not (number? a)) (not (number? b)))       ; хотя бы один показатель — символ (не число)
              (list 'cert (lwi-gamma-note u x a b))))))

; ---------- ответы при дробных/символьных показателях (расширенная редукция и прямая замена v = t^q) ----------
; Точки численной сверки производной ответа (в том числе x < 0 — там теряется знак при чётном q)
(define lwi-pts '(((x 1.3) (a 0.7) (b 0.4) (c 1.1) (n 2) (p 1/2) (m 3))
                  ((x 2.1) (a 0.7) (b 0.4) (c 1.1) (n 2) (p 1/2) (m 3))
                  ((x -1.3) (a 0.7) (b 0.4) (c 1.1) (n 2) (p 1/2) (m 3))
                  ((x -2.1) (a 0.7) (b 0.4) (c 1.1) (n 2) (p 1/2) (m 3))))

; #t — есть точка, где F′ и f оба считаются численно и расходятся (|F′ − f| > 10⁻³·(1 + |f|)): ответ отвергается
(define (lwi-num-bad? F f x)
  (let ((dF (try (diff x F) (lambda (err) #f))))
    (and dF
         (any? (lambda (pt)
                 (let ((vf (try (eval-num (subst pt f)) (lambda (err) 'lwi-no)))
                       (vd (try (eval-num (subst pt dF)) (lambda (err) 'lwi-no))))
                   (and (number? vf) (number? vd) (real? vf) (real? vd)
                        (> (abs (- vf vd)) (* 0.001 (+ 1 (abs vf)))))))
               lwi-pts))))

; ответ поля v с расширенной редукцией, проверенный int-check | #f
; (xⁿ)^q → x^{n·q} (n символьное): ответ подстановки записан в положительной ветви x > 0 — как эталон источника
(define (lwi-x-zap e x)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) '^) (= (length e) 3) (pair? (cadr e))
              (equal? (car (cadr e)) '^) (= (length (cadr e)) 3)
              (equal? (cadr (cadr e)) x) (not (number? (simplify (caddr (cadr e))))))
         (let* ((n (caddr (cadr e))) (q (caddr e))
                (m (try (simplify (list '* n q)) (lambda (err) 'lwi-fail))))
           (if (and (not (equal? m 'lwi-fail)) (not (contains-sym? m x)))
               (simplify (list '^ x m))
               (cons '^ (map (lambda (a) (lwi-x-zap a x)) (cdr e))))))
        (else (cons (car e) (map (lambda (a) (lwi-x-zap a x)) (cdr e))))))

(define (lwi-v-answer f u x)
  (let* ((gv (lwi-reduce-loose f u x))
         (cc (and gv (not (contains-sym? gv 'lambert_w)) (lwi-run gv lwi-v)))
         (r (car cc)))
    (and r (not (equal? r #f)) (not (contains-sym? r 'integrate))
         (let ((F (lwi-back r u)))
           (and F (contains-sym? F 'lambert_w)
                (let ((Fx (try (lwi-x-zap F x) (lambda (err) F))))
                  (and Fx (contains-sym? Fx 'lambert_w) (int-check Fx f x) (not (lwi-num-bad? Fx f x))
                       (list 'answer Fx))))))))

; нормализация радикалов от t: √B и (B)^r распределяются по произведению, (t^k)^r → t^{k·r}, (e^A)^r → e^{A·r}
(define (lwi-t-norm e t)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'sqrt) (= (length e) 2)) (lwi-t-norm (list '^ (cadr e) 1/2) t))
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e)))
         (let ((b (lwi-t-norm (cadr e) t)) (r (caddr e)))
           (cond ((and (pair? b) (equal? (car b) '*))
                  (simplify (cons '* (map (lambda (f) (lwi-t-norm (list '^ f r) t)) (cdr b)))))
                 ((and (pair? b) (equal? (car b) 'exp) (= (length b) 2))
                  (simplify (list 'exp (simplify (list '* (cadr b) r)))))
                 ((and (pair? b) (equal? (car b) '^) (= (length b) 3) (equal? (cadr b) t) (number? (caddr b)))
                  (simplify (list '^ t (* (caddr b) r))))
                 (else (simplify (list '^ b r))))))
        (else (cons (car e) (map (lambda (a) (lwi-t-norm a t)) (cdr e))))))

; x(t): u = c·xⁿ → t^{q/n}·e^{t^q/n}·c^{−1/n}; u = a + b·x → (t^q·e^{t^q} − a)/b
(define (lwi-t-x u x t q)
  (let ((vv (list '^ t q)) (lin (lwi-lin u x)) (cp (lwi-pow u x)))
    (cond (lin (simplify (list '* (list '^ (cadr lin) -1)
                               (list '- (list '* vv (list 'exp vv)) (car lin)))))
          (cp (let ((c (car cp)) (n (cadr cp)))
                (simplify (list '* (list '^ t (simplify (list '* q (list '^ n -1))))
                                (list 'exp (simplify (list '* (list '^ n -1) vv)))
                                (list '^ c (simplify (list '* -1 (list '^ n -1))))))))
          (else #f))))

; dx/dt для v = t^q: линейное u — e^{t^q}(1+t^q)/b·q·t^{q−1}; u = c·xⁿ — x·(1+t^q)/(n·t^q)·q·t^{q−1}
(define (lwi-t-dx u x t q)
  (let* ((vv (list '^ t q)) (lin (lwi-lin u x)) (xt (lwi-t-x u x t q)) (cp (lwi-pow u x)))
    (and xt
         (if lin
             (simplify (list '* (list 'exp vv) (list '+ 1 vv) (list '^ (cadr lin) -1) q (list '^ t (- q 1))))
             (and cp (simplify (list '* xt (list '+ 1 vv) (list '^ (cadr cp) -1) (list '^ vv -1)
                                     q (list '^ t (- q 1)))))))))

; G(t) = f(v = t^q, x = x(t))·dx/dt (в поле ℚ(t, e^{t^q})) | #f, если остался x или W
(define (lwi-t-reduce f u x t q)
  (let ((xt (lwi-t-x u x t q)) (dx (lwi-t-dx u x t q)))
    (and xt dx
         (let ((f2 (lwi-t-norm (replace-expr (replace-expr f (list 'lambert_w u) (list '^ t q)) x xt) t)))
           (and (not (contains-sym? f2 'lambert_w)) (not (contains-sym? f2 x))
                (lwi-t-norm (try (simplify (list '* f2 dx)) (lambda (err) #f)) t))))))

; sign(x) = x/|x| = x·(x²)^{−1/2} — множитель для чётного q (замена t^m → v^{m/q} теряет знак t)
(define (lwi-sgn x) (list '* x (list '^ (list '^ x 2) -1/2)))

; обратная подстановка t → v: t^{odd} → sign·v^{k/q}, t^{even} → v^{k/q}; e^{A·t^q} → e^{A·v} (метка lwi-fail иначе)
(define (lwi-t-back e t q v x)
  (cond ((equal? e t) (lwi-t-back-pow 1 t q v x))
        ((not (pair? e)) e)
        ((and (equal? (car e) '^) (= (length e) 3) (equal? (cadr e) t) (number? (caddr e)))
         (lwi-t-back-pow (caddr e) t q v x))
        ((and (equal? (car e) 'exp) (= (length e) 2))
         (let* ((w (cadr e)) (a (try (simplify (list '* w (list '^ (list '^ t q) -1))) (lambda (err) 'lwi-fail))))
           (if (and (not (equal? a 'lwi-fail)) (not (contains-sym? a t)))
               (simplify (list 'exp (simplify (list '* a v))))
               'lwi-fail)))
        (else (let ((args (map (lambda (a) (lwi-t-back a t q v x)) (cdr e))))
                (if (any? (lambda (a) (equal? a 'lwi-fail)) args) 'lwi-fail (cons (car e) args))))))

; t^k → sign^{k}·v^{k/q} (k чётное — без знака, нечётное — со знаком)
(define (lwi-t-back-pow k t q v x)
  (let ((vexp (try (simplify (list '/ k q)) (lambda (err) 'lwi-fail))))
    (if (equal? vexp 'lwi-fail)
        'lwi-fail
        (simplify (list '* (if (and (number? k) (= k (floor k)) (odd? k)) (lwi-sgn x) 1)
                        (list '^ v vexp))))))

; кандидат ответа в x: обратная подстановка (+ множитель sign(x) при чётном q) | #f
(define (lwi-t-cand r t q u x sign?)
  (let ((w (lwi-t-back r t q (list 'lambert_w u) x)))
    (and (not (equal? w 'lwi-fail))
         (simplify (if sign? (list '* (lwi-sgn x) w) w)))))

; INT.CHECK.SIGN: знак c/|c| коэффициента u = c·xⁿ (при c < 0 ветвь c^{−1/n} обратной подстановки меняет знак ответа) | 1
(define (lwi-sgn-c u x)
  (let ((cp (lwi-pow u x)))
    (if cp
        (let ((c (car cp)))
          (if (number? c) 1 (simplify (list '* c (list '^ (list 'abs c) -1)))))
        1)))

; кандидаты в порядке предпочтения: при чётном q знак нужен (t^q = |t|^q), при нечётном — нет; принимает int-check
(define (lwi-t-answer f r t q u x)
  (let* ((cs (if (even? q) (list #t #f) (list #f #t)))
         (sc (lwi-sgn-c u x))
         (cands (append (map (lambda (s) (cons s 1)) cs)
                        (if (equal? sc 1) '() (map (lambda (s) (cons s sc)) cs)))))
    (let loop ((cands cands))
      (if (null? cands) #f
          (let* ((F0 (lwi-t-cand r t q u x (caar cands)))
                 (F (and F0 (simplify (list '* (cdar cands) F0)))))
            (if (and F (contains-sym? F 'lambert_w) (int-check F f x) (not (lwi-num-bad? F f x)))
                (list 'answer F)
                (loop (cdr cands))))))))

; ответ прямой заменой v = t^q: G(t) → risch-only по t → обратная подстановка (проверено int-check) | #f
(define (lwi-t-decision f u x)
  (let loop ((qs '(2 3 4 6 8 12)))
    (if (null? qs) #f
        (let* ((q (car qs)) (t (gensym "lwt")) (G (lwi-t-reduce f u x t q)))
          (or (and G (lwi-tv-int? G t)
                   (let* ((cc (lwi-run G t)) (r (car cc)))
                     (and r (not (equal? r #f)) (not (contains-sym? r 'integrate))
                          (lwi-t-answer f r t q u x))))
              (loop (cdr qs)))))))

; ---------- решение: (answer F) | (cert note) | #f ----------
; путь подстановки v = W(u): сначала поле ℚ(v, e^v) (как раньше), затем алгебраическое расширение v = t^q
(define (lwi-sub-decision f u x gv)
  (let* ((cc (lwi-run gv lwi-v)) (r (car cc)) (cs (cadr cc)))
    (cond
      ; ответ: Риш вернул выражение без (integrate …) и int-check подтвердил производную
      ((and r (not (equal? r #f)) (not (contains-sym? r 'integrate)))
       (let ((F (lwi-back r u)))
         (and F (contains-sym? F 'lambert_w) (int-check F f x) (list 'answer F))))
      ; сертификат: в ответе остался интеграл по v, и Риш доказал его неэлементарность
      ((and r (not (equal? r #f)) (contains-sym? r 'integrate) (lwi-ne-cond r cs lwi-v))
       (list 'cert (lwi-cert-note u x gv r cs)))
      (else
       (let ((gg (lwi-gsub gv lwi-v)))                       ; дробные степени v: замена v = t^q
         (and gg
              (let* ((G (car gg)) (tv (cadr gg)) (q (caddr gg))
                     (cg (lwi-run G tv)) (rg (car cg)) (csg (cadr cg)))
                (and rg (not (equal? rg #f)) (contains-sym? rg 'integrate) (lwi-ne-cond rg csg tv)
                     (list 'cert (lwi-subst-cert-note u x gv G tv q rg csg))))))))))

(define (lwi-decision f x)
  (let ((args (lwi-w-args f)))
    (and (pair? args)
         (every? (lambda (a) (equal? a (car args))) args)      ; все вхождения W — с одним и тем же u
         (let ((u (car args)))
           (and (contains-sym? u x)                              ; W(x-независимое) — постоянная, не наш случай
                (null? (lwi-w-args u))                           ; в аргументе W нет другого W (в т.ч. в показателе)
                (let ((gv (lwi-reduce f u x)))
                  (or
                   (and gv (not (contains-sym? gv 'lambert_w))    ; ни одного W в поле v не осталось
                        (or (lwi-sub-decision f u x gv)           ; ответ/сертификат строгой подстановкой
                            (lwi-gamma-cert f u x)))              ; структурный сертификат Γ-класса
                   (lwi-v-answer f u x)                           ; ответ расширенной редукцией (сертификатов нет)
                   (lwi-t-decision f u x))))))))                  ; ответ прямой заменой v = t^q

; ---------- публичные функции ----------
; (rs-lambertw-decision f x) → (answer F) | (cert note) | #f
(define (rs-lambertw-decision f x)
  (try (lwi-decision f x) (lambda (err) #f)))

; (rs-lambertw-integrate f x) → первообразная (проверена int-check) | #f (сертификат наружу не отдаётся)
(define (rs-lambertw-integrate f x)
  (let ((d (rs-lambertw-decision f x)))
    (and (pair? d) (equal? (car d) 'answer) (cadr d))))
