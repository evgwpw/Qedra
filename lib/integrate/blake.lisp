; integrate/blake.lisp — метод Блейка для псевдоэллиптических интегралов (шаг INT.ANSATZ.7)
;
; Источник метода и идея порта: S. Blake, «A Simple Method for Computing Some Pseudo-Elliptic Integrals in Terms of
; Elementary Functions», arXiv:2004.04910; референсная реализация автора — github.com/stblake/algebraic_integration
; (MIT, Copyright (c) 2020 stblake; текст лицензии — THIRD-PARTY-NOTICES.md). Здесь — не построчный перевод, а порт алгоритма на Lisp.
;
; Подынтегральное  f = R(x)·r(x)^(j/m),  r — многочлен степени N > 2 над ℚ, R рациональна, 0 < j < m. Ищется подстановка Лорана
; u = s(x)/x^k, при которой  r(x) = xᴱ·(a₂u² + a₀)  (m = 2: «квадратичное подкоренное»)  или  r(x) = xᴱ·u  (линейное: u = r/xᴱ, m | E),
; и рациональная R̃(u) с  R̃(u(x)) = R(x)·x^(E·j/m)/u′(x); тогда  ∫f dx = ∫R̃(u)·(a₂u² + a₀)^(j/m) du  — вызов integrate по u
; (подкоренное степени ≤ 2), обратная подстановка и int-check по исходному f.
;   Радикандная часть (полиномиальная система Блейка r = a₂s² + a₁s·x^k + a₀x^(2k)) решена без Грёбнера: сдвигом u на константу
;   a₁ = 0, тогда r − a₀x^(2k) = a₂s² — совершенный квадрат; s делит D = x·r′ − 2k·r (x·P′ − 2k·P при P = r − a₀x^(2k)), поэтому
;   s — монический делитель степени N/2 многочлена D (перебор по factor-list), a₂ = старший коэффициент r, a₀ — остаток;
;   k = N/2 — тот же поиск для обращённого многочлена. Рациональная часть: R̃ = a(u)/b(u) — линейная система по значениям в
;   рациональных точках (nullspace над ℚ); степень R̃ известна заранее: deg g / deg u.
;   BLAKE.3: после шаблонов lin/quad кандидаты `moeb` (инволюция ветвных точек σ, u = x + σ(x)) и `shift` (u = r/(x − x₀)ᴷ, x₀ — корень r,
;   K кратно m, K ≤ 2N) — см. раздел «BLAKE.3» ниже; общий решатель R̃ и проверка int-check те же.
;   BLAKE.POINTS: u = r/D(x)ᴷ с D любой степени (bk-pole-run: D из числителя дифференциала или произведение множителей r над
;   ℚ(параметры)), одночленные u = Πfᵢ^aᵢ (bk-mono-run), сокращение общего делителя показателей и m (gcdred), поправка ветви корня
;   при нечётном m (bk-branch-fix) — см. research/integration-suites/blake-points.md.
;   BLAKE.RATIO: радиканд-дробь z = P/Q — u = z/D₀ᵐ = r/(Q·D₀)ᵐ (bk-pole-run-e: цели T·E, E | r), ветвь ρ = f/g у кратных множителей при
;   нечётном m (bk-run-reduced), точки проверки знака — только там, где f вещественна (bk-sign-pts) — см. research/integration-suites/blake-ratio.md.
; Внутренние имена: bk-.
(module integrate
  (export int-blake int-blake-stats without-blake))

(define int-blake-enabled #t)
(define int-blake-time-limit 8)
(define bk-why #f)
(define bk-depth 0)
; глубина вложенного запуска Блейка, допустимая в данный момент: 0 — вложенность запрещена; 1 — внутри BLAKE.AUTO интеграл по u
; фактор-кривой разрешено брать самим Блейком (состояние рекурсии, не переключатель поведения)
(define bk-nest 0)
(define bk-info '())

(define (int-blake-stats) (list bk-why bk-info))
(define (without-blake thunk)
  (let ((old int-blake-enabled))
    (set! int-blake-enabled #f)
    (unwind-protect (thunk) (set! int-blake-enabled old))))

(define (bk-fail! why) (set! bk-why why) #f)
(define (bk-rat? v) (or (integer? v) (equal? (type-of v) 'rational)))

; ---------- многочлены как списки коэффициентов по возрастанию степеней (рациональные числа) ----------
; BLAKE.2: коэффициенты — числа или рациональные функции параметров (символы, не равные x); bk-n приводит к общему знаменателю,
; bk-zero? — точная проверка нуля (для чисел — обычная)
(define (bk-n v) (if (number? v) v (together v)))
(define (bk-zero? v) (if (number? v) (= v 0) (equal? (together v) 0)))
(define (bk-trim a)
  (let loop ((r (reverse a)))
    (cond ((null? r) '())
          ((bk-zero? (car r)) (loop (cdr r)))
          (else (reverse r)))))
(define (bk-deg a) (- (length (bk-trim a)) 1))
(define (bk-padd a b)
  (cond ((null? a) b) ((null? b) a)
        (else (cons (bk-n (+ (car a) (car b))) (bk-padd (cdr a) (cdr b))))))
(define (bk-pscale c a) (map (lambda (v) (bk-n (* c v))) a))
(define (bk-pmul a b)
  (if (null? a) '()
      (bk-padd (bk-pscale (car a) b) (cons 0 (bk-pmul (cdr a) b)))))
(define (bk-peval a v) (bk-n (foldl (lambda (acc c) (+ (* acc v) c)) 0 (reverse a))))
(define (bk-pder a)
  (if (or (null? a) (null? (cdr a))) '()
      (let loop ((l (cdr a)) (i 1) (acc '()))
        (if (null? l) (reverse acc) (loop (cdr l) (+ i 1) (cons (bk-n (* i (car l))) acc))))))
(define (bk-lc a) (let ((t (bk-trim a))) (if (null? t) 0 (car (reverse t)))))
(define (bk-poly-expr cs x) (coefficients->poly cs x))
(define (bk-coefs e x) (coefficients (expand e) x))

; ---------- разбор: f = R(x)·r(x)^(j/m) ----------
; BLAKE.2: символы кроме x — параметры (коэффициенты из ℚ(параметры)); pi, %i и подобные константы — тоже символы: они
; отсекаются отказом ступени (int-check/численная проверка), а не воротами
(define (bk-ratl? e x)
  (cond ((number? e) #t)
        ((symbol? e) #t)
        ((and (op-expr? e) (member? (car e) '(+ *))) (every? (lambda (u) (bk-ratl? u x)) (cdr e)))
        ((and (op-expr? e) (equal? (car e) '^) (integer? (nth e 2))) (bk-ratl? (nth e 1) x))
        (else #f)))
(define (bk-polyq? e x) (and (bk-ratl? e x) (polynomial? e x)))

; (множители-рациональные . радикалы), радикалы — ((основание . показатель) …); #f — не разобрать
(define (bk-flatten e x)
  (cond ((and (op-expr? e) (equal? (car e) '*))
         (let loop ((l (cdr e)) (rat '()) (rad '()))
           (if (null? l) (cons rat rad)
               (let ((p (bk-flatten (car l) x)))
                 (and p (loop (cdr l) (append rat (car p)) (append rad (cdr p))))))))
        ((and (op-expr? e) (equal? (car e) '^) (bk-rat? (nth e 2)) (not (integer? (nth e 2))))
         (cond ((not (and (bk-ratl? (nth e 1) x) (contains-sym? (nth e 1) x))) #f)
               ((bk-polyq? (nth e 1) x) (cons '() (list (cons (nth e 1) (nth e 2)))))
               (else (bk-flatten-ratio (nth e 1) (nth e 2) x))))
        ((bk-ratl? e x) (cons (list e) '()))
        (else #f)))

; BLAKE.PQ. Радиканд — рациональная дробь P/Q, показатель a/m (m > 1): (P/Q)^(a/m) = (P·Q^(m−1))^(a/m) / Q^a — радикал над многочленом,
; Q^(−a) — рациональный множитель. Равенство верно при Q > 0 (и при нечётном m); при чётном m и нечётном a для Q < 0 левая часть
; = (Q/|Q|)^a·правая: Q записывается в bk-pq-sfs, bk-normalize добавляет его к знаковым множителям (s = Q/|Q|, как BLAKE.SQUAREFREE).
(define bk-pq-sfs '())
(define (bk-flatten-ratio b ex x)
  (let* ((tg (together b)) (pp (numer tg)) (qq (denom tg)) (m (denom ex)) (a (numer ex)))
    (and (bk-polyq? pp x) (bk-polyq? qq x) (contains-sym? qq x)
         ; ответ со знаком (abs) — только на верхнем уровне: вложенные ступени (башни, подстановки, эвристики) проверяют внутренний
         ; интеграл формальной производной и ответ с abs отвергают, потеряв прежний путь (замер 300 взятых: 1603, 2101, 1153)
         (not (and (even? m) (odd? a) (> (+ nb-depth su-depth he-depth) 0)))
         (begin
           (if (and (even? m) (odd? a) (not (member? qq bk-pq-sfs))) (set! bk-pq-sfs (append bk-pq-sfs (list qq))))
           (cons (list (list '^ qq (- a)))
                 (list (cons (expand (list '* pp (list '^ qq (- m 1)))) ex)))))))

; результат: (R r m j N) — R выражение (рациональная часть), r — многочлен-выражение, m, j, N
; (sqrt B) → (^ B 1/2): math-eval и результаты упрощения пишут корень головой sqrt
(define (bk-has-sqrt? e)
  (and (pair? e) (or (equal? (car e) 'sqrt) (any? bk-has-sqrt? (cdr e)))))
(define (bk-unsqrt e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'sqrt) (= (length e) 2)) (list '^ (bk-unsqrt (nth e 1)) 1/2))
        (else (cons (car e) (map bk-unsqrt (cdr e))))))

; BLAKE.POINTS: причина отказа «parameters» для вложенных радикалов (корень под корнем) была ложной — это не параметры, а башня радикалов
(define (bk-radical? e)
  (and (pair? e) (or (equal? (car e) 'sqrt) (and (equal? (car e) '^) (= (length e) 3) (not (integer? (nth e 2)))))))
(define (bk-has-rad? e) (and (pair? e) (or (bk-radical? e) (any? bk-has-rad? (cdr e)))))
(define (bk-nested-rad? e)
  (and (pair? e) (or (and (bk-radical? e) (bk-has-rad? (nth e 1))) (any? bk-nested-rad? (cdr e)))))

(define (bk-parse f0 x) (bk-parse* f0 x #f))
; ok-sign: #t — радиканд с нечётным выносимым множителем при чётном m разбирается с пометкой signed (знак множителя вернёт bk-run-signed)
(define (bk-parse* f0 x ok-sign)
  (let* ((f (if (bk-has-sqrt? f0) (simplify (bk-unsqrt f0)) f0))
         (p (begin (set! bk-pq-sfs '()) (bk-flatten f x))))
    (cond ((not p) (bk-fail! (cond ((bk-nested-rad? f) 'nested-radical)
                                   ((pair? (int-symbols f x)) 'parameters)
                                   (else 'not-single-radical))))
          ((null? (cdr p)) (bk-fail! 'no-radical))
          (else
           (let* ((base (car (car (cdr p)))) (bexp (expand base)))
             (if (not (every? (lambda (rr) (equal? (expand (car rr)) bexp)) (cdr p)))
                 (bk-fail! 'several-radicals)
                 (let* ((q (apply + (map cdr (cdr p))))
                        (cs (bk-coefs bexp x)))
                   (cond ((not (every? (lambda (c) (bk-ratl? c x)) cs)) (bk-fail! 'parameters))
                         ((integer? q) (bk-fail! 'integer-power))
                         (else (bk-normalize (cons '* (car p)) bexp q x ok-sign))))))))))

; BLAKE.SQUAREFREE. r = Πfᵢ^kᵢ, чётное m: (fᵢ^(m·t))^(n/m) = |fᵢ|^(t·n); при нечётном tᵢ·n знак fᵢ нельзя потерять. Вынос по формальному
; fᵢ^(tᵢ·n) верен с точностью до множителя s = Π(fᵢ/|fᵢ|) по таким fᵢ (s = ±1, постоянен на промежутках знакопостоянства fᵢ):
; f_истинное = s·f_формальное, на каждом промежутке ∫f_истинное = s·F, F — первообразная формального. Множитель x — прежний путь.
(define (bk-sign-factors fs rr n m x)
  (if (odd? m) '()
      (map car (filter (lambda (fk) (not (equal? fk #f)))
                       (map2 (lambda (fk cc) (and (not (equal? (car fk) x)) (odd? (quotient (* n (- (cadr fk) cc)) m)) fk)) fs rr)))))

; знаковые множители: кратные множители радиканда (SQUAREFREE) и знаменатель дроби-радиканда (BLAKE.PQ)
(define (bk-all-sfs fs rr n m x)
  (append (bk-sign-factors fs rr n m x) (if (odd? m) '() bk-pq-sfs)))

(define (bk-normalize rat0 bexp q x ok-sign)
  (let* ((m (denom q)) (n (numer q))
         (fl (factor-list bexp))
         (c (car fl)) (fs (cdr fl))
         (rr (map (lambda (fk) (modulo (cadr fk) m)) fs))
         ; r = c·Πfᵢ^(kᵢ mod m); оставшееся Πfᵢ^(n·(kᵢ − cᵢ)/m) — рациональная часть
         (rest (cons '* (map2 (lambda (fk cc) (list '^ (car fk) (quotient (* n (- (cadr fk) cc)) m))) fs rr)))
         (r (expand (cons '* (cons c (map2 (lambda (fk cc) (list '^ (car fk) cc)) fs rr)))))
         (nn (bk-deg (bk-coefs r x)))
         (j (modulo n m))
         (fl2 (floor (/ n m)))
         (rat (simplify (list '* rat0 rest (list '^ r fl2))))
         ; BLAKE.POINTS: общий делитель g показателей множителей и m (r = B^g, B = Πfᵢ^(kᵢ/g)): r^(n/m) = B^(n/(m/g)) с точностью до
         ; кусочно-постоянного множителя; ответ — ρ·F̂ (ρ = r^q/B^q′, как в эталонах), F̂ — интеграл упрощённого радикала
         (gg (foldl gcd m (map cadr fs)))
         (bred (and (> gg 1) (> (quotient m gg) 1) (equal? c 1)
                    (cons '* (map (lambda (fk) (list '^ (car fk) (quotient (cadr fk) gg))) fs)))))
    (cond ((and ok-sign bred)
           (let ((q2 (/ n (quotient m gg))))
             (list 'gcdred (list '* (list '^ bexp q) (list '^ bred (- q2)))
                   (list '* rat0 (list '^ bred q2)))))
          ; знак: при чётном m вынос fᵢ^(n·(kᵢ−cᵢ)/m) из-под корня верен только если этот показатель чётен — иначе теряется |fᵢ|
          ; (пилот c1b8d62: ∫√((5x+3)²) давал 5x²/2 + 3x — неверно при x < −3/5); множитель x — отдельный путь (x/|x|)·F̂ с численной проверкой
          ((and (not ok-sign) (pair? (bk-all-sfs fs rr n m x)))
           (bk-fail! 'sign))
          ((<= nn 2)
           ; радикал после сокращения кратных множителей — квадратный (1/√(x⁴+4x+3) = 1/((x+1)·√(x²−2x+3))): интеграл упрощённой формы
           (if (or (not (= fl2 0)) (any? (lambda (d) (not (= d 0))) (map2 (lambda (fk cc) (- (cadr fk) cc)) fs rr)))
               (bk-signed (bk-all-sfs fs rr n m x) (list 'reduced (list '* rat (list '^ r (/ j m))) m))
               (bk-fail! 'degree-le-2)))
          (else (bk-signed (bk-all-sfs fs rr n m x) (list rat r m j nn))))))

(define (bk-signed sfs inner) (if (null? sfs) inner (list 'signed sfs inner)))

; ---------- квадратичное подкоренное (m = 2): r = a₂·s² + a₀·x^(2k) ----------
; все наборы ((s a2 a0)) для степени k, 0 ≤ k < h, N = 2h; s монический степени h, a₂ = lc(r)
(define (bk-sq-sets rc k)
  (let* ((n (bk-deg rc)) (h (quotient n 2)))
    (if (or (odd? n) (< n 4)) '()
        (let* ((xr1 (cons 0 (bk-pder rc)))
               (dd (bk-trim (bk-padd xr1 (bk-pscale (* -2 k) rc)))))
          (if (null? dd) '()
              (let* ((fl (factor-list (bk-poly-expr dd 'x)))
                     ; множители над ℚ(параметры): чисто параметрические (степень 0 по x) — константы, в делители не входят
                     (fs (map (lambda (fk) (cons (let ((cc (bk-coefs (car fk) 'x))) (bk-pscale (/ 1 (bk-lc cc)) cc)) (cadr fk)))
                              (filter (lambda (fk) (> (bk-deg (bk-coefs (car fk) 'x)) 0)) (cdr fl))))
                     (a2 (bk-lc rc))
                     (res '()))
                (for-each (lambda (cur)
                            (let* ((s2 (bk-pmul cur cur))
                                   (tt (bk-trim (bk-padd rc (bk-pscale (- a2) s2)))))
                              (if (and (pair? tt) (= (bk-deg tt) (* 2 k))
                                       (every? bk-zero? (reverse (cdr (reverse tt)))))
                                  (set! res (cons (list cur a2 (car (reverse tt))) res)))))
                          (bk-divisors fs h))
                res))))))

; все произведения степеней из fs = ((многочлен . кратность) …) суммарной степени ровно h
(define (bk-divisors fs h)
  (let pick ((l fs) (cur '(1)) (dg 0))
    (cond ((= dg h) (list cur))
          ((> dg h) '())
          ((null? l) '())
          (else
           (let ((fp (car (car l))) (mu (cdr (car l))))
             (let mult ((i 0) (c cur) (d dg) (acc '()))
               (if (> i mu)
                   acc
                   (mult (+ i 1) (bk-pmul c fp) (+ d (bk-deg fp))
                         (append acc (pick (cdr l) c d))))))))))

; ---------- рациональная часть: R̃(u(x)) = g(x) ----------
(define bk-pts '(2 3 -2 5 -3 7 4 -4 6 -5 8 9 -6 10 11 -7 12 13 -8 14 15 -9 16 17 18 19 20 21 22 23 24 25))

(define (bk-ratf e x)
  (let* ((t (together e)))
    (cons (bk-coefs (numer t) x) (bk-coefs (denom t) x))))

; BLAKE.2: с параметрами сперва та же система при числовых значениях параметров (два набора, дёшево): нет решения при общих
; значениях — нет и над ℚ(параметры); решение есть — оно показывает, какие из 2(ρ+1) неизвестных ненулевые, и символьная система
; (nullspace над выражениями растёт быстро) решается только по этим столбцам. Ложного ответа это не даёт: итог проверяет int-check.
(define (bk-spec-cs cs rules) (map (lambda (c) (if (number? c) c (bk-n (subst rules c)))) cs))
(define (bk-support sol)
  (let ((v (append (car sol) (cadr sol))))
    (filter (lambda (j) (not (bk-zero? (nth v j)))) (range (length v)))))
(define (bk-solve-rational u g)
  (let* ((all (append (car u) (cdr u) (car g) (cdr g)))
         (ps (int-symbols (cons '+ (filter (lambda (c) (not (number? c))) all)) 'x)))
    (if (null? ps)
        (bk-solve-core u g #f #f)
        (let* ((spec (lambda (vs)
                       (let ((rules (map2 list ps (take (append vs vs vs) (length ps)))))
                         (bk-solve-core (cons (bk-spec-cs (car u) rules) (bk-spec-cs (cdr u) rules))
                                        (cons (bk-spec-cs (car g) rules) (bk-spec-cs (cdr g) rules))
                                        #f 'pick))))
               (s1 (spec (car bk-par-sets))))
          (and s1
               (let* ((s2 (spec (cadr bk-par-sets)))
                      (cols (sort (if s2 (bk-union (bk-support s1) (bk-support s2)) (bk-support s1)) <)))
                 ; точки x для символьных строк — те, что дали независимые строки при числах (ранг n − 1: ядро одномерно)
                 (let* ((rr (map (lambda (pr) (map (lambda (j) (nth (cdr pr) j)) cols)) (caddr s1)))
                        (sel (map (lambda (i) (car (nth (caddr s1) i))) (bk-pick-rows rr (length cols)))))
                   (bk-solve-core u g cols sel))))))))

; независимые строки среди rows (в порядке поступления): список индексов
(define (bk-pick-rows rows nc)
  (let loop ((l rows) (i 0) (cur '()) (dim nc) (acc '()))
    (if (null? l) (reverse acc)
        (let* ((cand (cons (car l) cur)) (d (length (nullspace cand))))
          (if (< d dim)
              (loop (cdr l) (+ i 1) cand d (cons i acc))
              (loop (cdr l) (+ i 1) cur dim acc))))))

(define (bk-union a b) (append a (filter (lambda (v) (not (member? v a))) b)))

; u = (un . ud), g = (gn . gd) — пары списков коэффициентов; ответ (a b) — коэффициенты a(u), b(u) по возрастанию, или #f;
; cols — номера неизвестных (0..2ρ+1; a — первые ρ+1), которые могут быть ненулевыми, #f — все
; sel — список точек x для строк (#f — подряд из bk-pts, пока не наберётся n + 4); 'pick — как #f, но третий элемент ответа —
; точки независимых строк (для символьного прохода)
(define (bk-solve-core u g cols0 sel)
  (let* ((eu (max (bk-deg (car u)) (bk-deg (cdr u))))
         (dg (max (bk-deg (car g)) (bk-deg (cdr g)))))
    (cond ((<= eu 0) #f)
          ((not (= (modulo dg eu) 0)) (bk-fail! 'degree-mismatch))
          (else
           (let* ((rho (quotient dg eu)) (nun (* 2 (+ rho 1)))
                  (cols (if cols0 cols0 (range nun))) (nc (length cols)))
             (let loop ((pts (if (pair? sel) sel bk-pts)) (rows '()) (us '()) (xs '()))
               (cond
                 ((if (pair? sel) (and (null? pts) (pair? rows))
                      (and (>= (length rows) (+ nc 4)) (>= (length us) (+ rho 4))))
                  (let ((ns (nullspace (reverse rows))))
                    (if (null? ns) (bk-fail! 'no-rational)
                        (let* ((v0 (car ns))
                               (v (map (lambda (j) (let ((p (bk-index-of j cols))) (if p (nth v0 p) 0))) (range nun)))
                               (a (map bk-n (take v (+ rho 1)))) (b (map bk-n (drop v (+ rho 1))))
                               (pr (if (equal? sel 'pick) (map2 cons (reverse xs) (reverse rows)) '())))
                          (list a b pr)))))
                 ((null? pts) (bk-fail! 'few-points))
                 (else
                  (let* ((xv (car pts))
                         (ud (bk-peval (cdr u) xv)) (gd (bk-peval (cdr g) xv)))
                    (if (or (bk-zero? ud) (bk-zero? gd))
                        (loop (cdr pts) rows us xs)
                        (let* ((uv (bk-n (/ (bk-peval (car u) xv) ud)))
                               (gv (bk-n (/ (bk-peval (car g) xv) gd)))
                               (pw (let pl ((i 0) (cur 1) (acc '()))
                                     (if (> i rho) (reverse acc) (pl (+ i 1) (bk-n (* cur uv)) (cons cur acc)))))
                               (row (map (lambda (j) (if (<= j rho) (nth pw j) (bk-n (* -1 gv (nth pw (- j rho 1)))))) cols)))
                          (loop (cdr pts) (cons row rows) (if (member? uv us) us (cons uv us)) (cons xv xs)))))))))))))

(define (bk-index-of v l)
  (let loop ((l l) (i 0))
    (cond ((null? l) #f) ((equal? (car l) v) i) (else (loop (cdr l) (+ i 1))))))

; ---------- обратная подстановка ----------
; (^ B q) с B = rad(u) (u-форма) → r^q·x^(−E·q) при E·q целом; u → u(x)
; xs — x или |x| (вариант для x < 0: √(xᴱ·q(u)) = |x|^(E/2)·√q)
(define (bk-back e us ux rad r ee xs)
  (cond ((equal? e us) ux)
        ((not (pair? e)) e)
        ((and (equal? (car e) '^) (bk-rat? (nth e 2)) (not (integer? (nth e 2)))
              (equal? (expand (nth e 1)) rad)
              (integer? (* ee (nth e 2))))
         (list '* (list '^ r (nth e 2)) (list '^ xs (- (* ee (nth e 2))))))
        ((and (equal? (car e) 'sqrt) (= (length e) 2) (equal? (expand (nth e 1)) rad) (integer? (/ ee 2)))
         (list '* (list '^ r 1/2) (list '^ xs (- (/ ee 2)))))
        (else (cons (car e) (map (lambda (v) (bk-back v us ux rad r ee xs)) (cdr e))))))

; численная проверка самой F (центральная разность, int-F-point-verdict) в 8 точках обеих полуосей: ни одной «bad/gross», ≥ 5 «ok»
; (точки, где f не вещественна, дают skip)
(define bk-check-pts '(3/10 71/100 137/100 5/2 -3/10 -71/100 -7/5 -5/2))
; параметры (BLAKE.2): два набора значений (различные простые доли — вырождения a = b, d = 0 не попадают); «bad/gross» ни в одном,
; ≥ 5 «ok» в сумме
(define bk-par-sets '((2 3 5 7 11 13 17 19) (7/3 5/2 11/4 13/5 17/6 19/7 23/8 29/9)))
; BLAKE.PQ.SIGN (пилот r252, t_1_1_4_2/411: 1/√((a−b x⁵)/x³)): множитель знака Q/|Q| дроби-радиканда верен не при всех знаках параметров
; (наборы bk-par-sets — только положительные; ответ зеркален при x < 0, a, b < 0). Ответ с таким множителем обязан пройти и int-check
; (все знаки параметров, INT.CHECK.SIGN.3).
(define (bk-numeric-ok? F f x)
  (and (bk-numeric-ok-at? F f x bk-check-pts)
       (or (null? bk-pq-sfs) (int-check F f x))))
(define (bk-numeric-ok-at? F f x pts)
  (let* ((ps (int-symbols (list '+ F f) x))
         (sets (if (null? ps) '(()) (map (lambda (vs) (map2 list ps (take (append vs vs vs) (length ps)))) bk-par-sets)))
         (rs (append-map (lambda (vals)
                           (map (lambda (p) (try (int-F-point-verdict F f x p vals) (lambda (e) 'skip))) pts))
                         sets)))
    (and (null? (filter (lambda (r) (or (equal? r 'bad) (equal? r 'gross))) rs))
         (>= (length (filter (lambda (r) (equal? r 'ok)) rs)) 5))))

; BLAKE.SQUAREFREE: точки проверки по обе стороны корней знаковых множителей sfs — сетка k/4 + 1/17 (k = −40…40, не корни), группы по
; набору знаков (sfs при первом наборе параметров), от каждого набора — до 3 точек; до 14 наборов
; BLAKE.RATIO: узкая область подынтегрального (радиканд-дробь (1−2x²)/(1+2x²) вещественна лишь при |x| < 0,71) — сетка сперва сужается до
; точек, где f вещественна (иначе три точки каждой группы знаков лежат вне области и проверка получает одни 'skip)
(define (bk-sign-pts sfs x &rest fo)
  (let* ((ps (int-symbols (cons '+ sfs) x))
         (rules (map2 list ps (take (append (car bk-par-sets) (car bk-par-sets) (car bk-par-sets)) (length ps))))
         (grid0 (map (lambda (k) (+ (/ (- k 40) 4) 1/17)) (range 81)))
         (rg (if (null? fo) '()
                 (let ((fps (int-symbols (car fo) x)))
                   (try (int-real-points-p (list (car fo)) x grid0 (take (append (car bk-par-sets) (car bk-par-sets) (car bk-par-sets)) (length fps)))
                        (lambda (e) '())))))
         (grid (if (>= (length rg) 6) rg grid0))
         (sg (lambda (p) (map (lambda (fk) (let ((v (try (bk-n (subst (cons (list x p) rules) fk)) (lambda (e) 0)))) (if (number? v) (if (< v 0) -1 1) 0))) sfs)))
         (groups '()))
    (for-each (lambda (p)
                (let* ((s (sg p)) (g (assoc s groups)))
                  (if g
                      (if (< (length (cdr g)) 3) (set! groups (map (lambda (h) (if (equal? (car h) s) (append h (list p)) h)) groups)))
                      (if (< (length groups) 14) (set! groups (append groups (list (list s p))))))))
              grid)
    (append bk-check-pts (append-map cdr groups))))

; BLAKE.2: ответ с параметрами верен при общих значениях: параметрические знаменатели (основания отрицательных степеней без x)
; не должны обращаться в 0 — условия записываются, как у остальных параметрических ответов
(define (bk-param-denoms e x)
  (cond ((not (pair? e)) '())
        ((and (equal? (car e) '^) (= (length e) 3) (number? (nth e 2)) (< (nth e 2) 0)
              (pair? (nth e 1)) (not (contains-sym? (nth e 1) x)))
         (cons (nth e 1) (bk-param-denoms (nth e 1) x)))
        (else (append-map (lambda (v) (bk-param-denoms v x)) (cdr e)))))
(define (bk-note-conds! F x)
  (let loop ((l (bk-param-denoms F x)) (seen '()))
    (if (pair? l)
        (let ((b (simplify (car l))))
          (if (member? b seen)
              (loop (cdr l) seen)
              (begin
                (record-condition (list '/= b 0) "метод Блейка: ответ верен при общих значениях параметров (знаменатель не обращается в 0)")
                (loop (cdr l) (cons b seen))))))))

(define bk-trace #f)
(define bk-t0 0)
(define (bk-log tag v)
  (if bk-trace (begin (display tag) (display " ") (display (quotient (- (clock-us) bk-t0) 1000)) (display "ms ") (display v) (newline))))

(define (bk-try-sub f x rat r m j us ux rad-u ee info)
  ; ux — выражение u(x), rad-u — подкоренное в u (раскрытое), ee — показатель знаменателя: r = xᴱ·rad(u)
  (let* ((up (diff x ux))
         (g (together (list '* rat (list '^ x (/ (* ee j) m)) (list '^ up -1))))
         (uf (bk-ratf ux x))
         (gf (bk-ratf g x))
         (sol (begin (bk-log 'try info) (and (not (= (bk-deg (car gf)) -1)) (bk-solve-rational uf gf)))))
    (bk-log 'solved sol)
    (and sol
         (let* ((a (car sol)) (b (cadr sol))
                (ru (together (list '/ (bk-poly-expr a us) (bk-poly-expr b us))))
                (integrand (list '* ru (list '^ rad-u (/ j m))))
                (iu (try (int-blake-recurse integrand us) (lambda (e) #f))))
           (bk-log 'u-integral iu)
           (cond ((not iu) (bk-fail! 'u-integral-fails))
                 (else
                  (let* ((F0 (bk-back iu us ux (expand rad-u) r ee x))
                         (F (try (simplify F0) (lambda (e) F0))))
                    (bk-log 'back F)
                    (set! bk-info info)
                    (cond ((int-check F f x) (bk-note-conds! F x) F)
                          ; m = 2, E/2 нечётно: ответ x > 0 неверен при x < 0 (√(xᴱ q) = |x|^(E/2)·√q, F′ = −f при x < 0);
                          ; F̃ = (x/|x|)·F̂, F̂ — с |x| вместо x в обратной подстановке: верно на обеих полуосях
                          ((and (= m 2) (even? ee) (odd? (quotient ee 2)))
                           (let* ((G0 (list '* (list '* x (list '^ (list 'abs x) -1))
                                            (bk-back iu us ux (expand rad-u) r ee (list 'abs x))))
                                  (G (try (simplify G0) (lambda (e) G0))))
                             (bk-log 'signed G)
                             ; формальная производная от abs — sign (int-check не судит), поэтому численная проверка самого F
                             (if (bk-numeric-ok? G f x) (begin (bk-note-conds! G x) G) (bk-fail! 'check-fails))))
                          (else (bk-fail! 'check-fails))))))))))

(define (int-blake-recurse integrand us)
  (set! bk-depth (+ bk-depth 1))
  (let ((r (unwind-protect
             (let ((v (if (and (= bk-depth 1) (= bk-nest 1))
                          ; внутри BLAKE.AUTO интеграл по u (фактор-кривая): сперва сам Блейк (дёшево), затем каскад; всё — в половине
                          ; бюджета метода (4 с из 8)
                          (let ((w (int-call-with-budget
                                    (/ int-blake-time-limit 2)
                                    (lambda ()
                                        (or (let ((b (int-call-with-budget (/ int-blake-time-limit 4) (lambda () (try (int-blake integrand us) (lambda (e) #f))))))
                                              (and (pair? b) (equal? (car b) 'ok) (cadr b)))
                                            (integrate integrand us))))))
                            (and (pair? w) (equal? (car w) 'ok) (cadr w)))
                          (integrate integrand us))))
               (and v (not (equal? v 'unknown)) (not (int-has-integrate? v)) v))
             (set! bk-depth (- bk-depth 1)))))
    r))

; ---------- BLAKE.3: вычисляемые инволюции ветвных точек ----------
; Источник: S. Blake, arXiv:2604.27806 (обобщение алгоритма Гурса), Гурса 1887. Дробно-линейная инволюция σ(x) = (ax + b)/(cx − a)
; переставляет ветвные точки (корни r и ∞ при N не кратном m) парами; её инвариант u = x + σ(x) = (cx² + b)/(cx − a)
; (при c = 0 — u = x(ax + b)) понижает степень: r = κ·w(x)^m·ρ(u(x)), w — рациональная функция, ρ — рациональная функция u.
; Тогда ∫ R(x)·r^(j/m) dx = ∫ R̃(u)·ρ̂(u)^(j/m) du, ρ̂ = κρ, а R̃(u(x)) = R(x)·w^j/u′ ищется тем же решателем bk-solve-rational
; (отказ degree-mismatch/no-rational — дифференциал не инвариантен относительно σ). Шаблон u = s/xᵏ — частный случай σ = c/x.
; σ ищется БЕЗ корней: каждая орбита ветвных точек даёт линейное условие a·S + b − c·P = 0 на (a, b, c) (S, P — сумма и произведение
; пары: два рациональных корня, корни неприводимого квадратного множителя; ∞ ↔ X: a = cX; неподвижная точка φ: 2φ·a + b − φ²·c = 0);
; два условия на непересекающихся орбитах определяют σ (векторное произведение); неподвижные точки — квадратный множитель, пропорциональный
; c·x² − 2a·x − b. Разложение r = κ·w^m·ρ(u) строится по классам неприводимых множителей (стабильный f = V^k·P(u), пара f·σf, фиксированный
; f² = V^k·P(u), множитель (x − a/c) ↔ ∞), показатели при множителях — в таблице net: все должны делиться на m. Ответ проверяет int-check.
(define (bk-ppow p n) (if (= n 0) '(1) (bk-pmul p (bk-ppow p (- n 1)))))
(define (bk-monic p)
  (let ((t (bk-trim p)))
    (if (null? t) '() (bk-pscale (bk-n (/ 1 (bk-lc t))) t))))
(define (bk-peq? a b) (null? (bk-trim (bk-padd a (bk-pscale -1 b)))))
(define (bk-coef p i) (if (< i (length p)) (nth p i) 0))
; остаток от деления многочленов
(define (bk-prem a0 b0)
  (let ((b (bk-trim b0)))
    (let loop ((a (bk-trim a0)))
      (if (< (bk-deg a) (bk-deg b)) a
          (let* ((sh (- (bk-deg a) (bk-deg b)))
                 (q (bk-n (/ (bk-lc a) (bk-lc b))))
                 (sub (append (map (lambda (i) 0) (range sh)) (bk-pscale q b))))
            (loop (bk-trim (bk-padd a (bk-pscale -1 sub)))))))))
; f^σ(x) = D(x)^d·f(σ(x)) = Σ fᵢ·(ax + b)ⁱ·(cx − a)^(d−i)
(define (bk-sigma-poly f a b c)
  (let* ((d (bk-deg f)) (al (bk-trim (list b a))) (dl (bk-trim (list (bk-n (- a)) c))))
    (foldl (lambda (acc i)
             (bk-padd acc (bk-pscale (nth f i) (bk-pmul (bk-ppow al i) (bk-ppow dl (- d i))))))
           '() (range (+ d 1)))))
; f = Σ pⱼ·Uʲ·V^(k−j) — коэффициенты P (степень k) или #f
(define (bk-pencil f k ul vl)
  (let* ((basis (map (lambda (j) (bk-pmul (bk-ppow ul j) (bk-ppow vl (- k j)))) (range (+ k 1))))
         (rows (map (lambda (i) (append (map (lambda (bj) (bk-coef bj i)) basis) (list (bk-n (* -1 (bk-coef f i))))))
                    (range (+ (* 2 k) 1))))
         (ns (nullspace rows)))
    (and (= (length ns) 1)
         (let* ((v (car ns)) (tt (nth v (+ k 1))))
           (and (not (bk-zero? tt))
                (map (lambda (j) (bk-n (/ (nth v j) tt))) (range (+ k 1))))))))

(define (bk-cross3 u v)
  (let ((x1 (nth u 0)) (y1 (nth u 1)) (z1 (nth u 2)) (x2 (nth v 0)) (y2 (nth v 1)) (z2 (nth v 2)))
    (map bk-n (list (- (* y1 z2) (* z1 y2)) (- (* z1 x2) (* x1 z2)) (- (* x1 y2) (* y1 x2))))))
(define (bk-sig-norm s)
  (let* ((a (nth s 0)) (b (nth s 1)) (c (nth s 2))
         (d (cond ((not (bk-zero? c)) c) ((not (bk-zero? a)) a) (else b))))
    (map (lambda (v) (bk-n (/ v d))) s)))
(define (bk-pairvec x y)
  (cond ((equal? x 'inf) (list 1 0 (bk-n (- y))))
        ((equal? y 'inf) (list 1 0 (bk-n (- x))))
        (else (list (bk-n (+ x y)) 1 (bk-n (- (* x y)))))))
(define (bk-fixvec x)
  (if (equal? x 'inf) (list 0 0 1) (list (bk-n (* 2 x)) 1 (bk-n (- (* x x))))))

; кандидаты σ = (a b c) по множителям fl = ((монический многочлен . кратность) …), N = nn
(define (bk-moeb-sigmas fl m nn)
  (let* ((einf (modulo (- nn) m))
         (pts (append
               (filter (lambda (p) p)
                       (map (lambda (fe) (and (= (bk-deg (car fe)) 1) (cons (bk-n (- (car (car fe)))) (cdr fe)))) fl))
               (if (= einf 0) '() (list (cons 'inf einf)))))
         (np (length pts))
         (quads (filter (lambda (fe) (= (bk-deg (car fe)) 2)) fl))
         (pc (let loop1 ((i 0) (acc '()))
               (if (>= i np) acc
                   (loop1 (+ i 1)
                          (let loop2 ((j (+ i 1)) (acc acc))
                            (if (>= j np) acc
                                (loop2 (+ j 1)
                                       (if (= (modulo (cdr (nth pts i)) m) (modulo (cdr (nth pts j)) m))
                                           (cons (cons (bk-pairvec (car (nth pts i)) (car (nth pts j))) (list i j)) acc)
                                           acc))))))))
         (fc (map (lambda (i) (cons (bk-fixvec (car (nth pts i))) (list i))) (range np)))
         (qc (map (lambda (q)
                    (let ((f (car (nth quads q))))
                      (cons (list (bk-n (- (nth f 1))) 1 (bk-n (- (car f)))) (list (+ 100 q)))))
                  (range (length quads))))
         (conds (append pc fc qc))
         (nc (length conds))
         (raw (append
               (map (lambda (fe) (let ((f (car fe))) (list (bk-n (/ (- (nth f 1)) 2)) (bk-n (- (car f))) 1))) quads)
               (let loop1 ((i 0) (acc '()))
                 (if (>= i nc) acc
                     (loop1 (+ i 1)
                            (let loop2 ((j (+ i 1)) (acc acc))
                              (if (>= j nc) acc
                                  (loop2 (+ j 1)
                                         (if (any? (lambda (u) (member? u (cdr (nth conds j)))) (cdr (nth conds i)))
                                             acc
                                             (cons (bk-cross3 (car (nth conds i)) (car (nth conds j))) acc))))))))))
         (good (filter (lambda (s)
                         (and (not (every? bk-zero? s))
                              (not (bk-zero? (+ (* (nth s 0) (nth s 0)) (* (nth s 1) (nth s 2)))))))
                       raw)))
    (let loop ((l good) (acc '()))
      (if (null? l) (reverse acc)
          (let ((s (bk-sig-norm (car l))))
            (loop (cdr l) (if (member? s acc) acc (cons s acc))))))))

(define (bk-find-fac l p) (cond ((null? l) #f) ((bk-peq? (car (car l)) p) (car l)) (else (bk-find-fac (cdr l) p))))
(define (bk-net-add tb f d)
  (cond ((null? tb) (list (cons f d)))
        ((bk-peq? (car (car tb)) f) (cons (cons (car (car tb)) (+ (cdr (car tb)) d)) (cdr tb)))
        (else (cons (car tb) (bk-net-add (cdr tb) f d)))))

; разложение r = κ·w^m·ρ(u) для σ: (w ρ̂ U V) — выражения w(x), ρ̂(us), многочлены U, V (списки), или #f
(define (bk-moeb-build rc fl m sg x us)
  (let* ((a (nth sg 0)) (b (nth sg 1)) (c (nth sg 2))
         (c0 (bk-zero? c))
         (dl (bk-trim (list (bk-n (- a)) c)))
         (ul (if c0 (bk-pmul '(0 1) (bk-trim (list b a))) (bk-trim (list b 0 c))))
         (vl (if c0 '(1) dl))
         (dm (and (not c0) (bk-monic dl)))
         (fx (bk-trim (list (bk-n (- b)) (bk-n (* -2 a)) c))))
    (let loop ((todo fl) (parts '()))
      (if (null? todo)
          (bk-moeb-finish rc fl m parts vl dm x us ul)
          (let* ((f (car (car todo))) (e (cdr (car todo))) (d (bk-deg f)) (rest (cdr todo)))
            (cond
              ((and dm (= d 1) (bk-peq? f dm)) (loop rest parts))
              ((null? (bk-prem fx f))
               (if (and (even? m) (odd? e)) #f
                   (let* ((s (if (odd? e) 1 0)) (n (/ (- e (* m s)) 2))
                          (pn (bk-pmul f f)) (pp (bk-pencil pn d ul vl)))
                     (and pp (loop rest (cons (list pp n d (list (cons f 2))) parts))))))
              (else
               (let ((fs (bk-monic (bk-sigma-poly f a b c))))
                 (cond
                   ((bk-peq? fs f)
                    (and (even? d)
                         (let ((pp (bk-pencil f (quotient d 2) ul vl)))
                           (and pp (loop rest (cons (list pp e (quotient d 2) (list (cons f 1))) parts))))))
                   (else
                    (let ((g (bk-find-fac rest fs)))
                      (and g
                           (= (modulo e m) (modulo (cdr g) m))
                           (let* ((pn (bk-pmul f (car g))) (pp (bk-pencil pn d ul vl)))
                             (and pp (loop (filter (lambda (h) (not (bk-peq? (car h) (car g)))) rest)
                                           (cons (list pp e d (list (cons f 1) (cons (car g) 1))) parts))))))))))))))))

(define (bk-moeb-finish rc fl m parts vl dm x us ul)
  (let* ((kk (foldl (lambda (acc p) (+ acc (* (nth p 1) (nth p 2)))) 0 parts))
         (net1 (foldl (lambda (tb p)
                        (foldl (lambda (tb2 fm) (bk-net-add tb2 (car fm) (* -1 (nth p 1) (cdr fm)))) tb (nth p 3)))
                      (map (lambda (fe) (cons (car fe) (cdr fe))) fl) parts))
         (net (if dm (bk-net-add net1 dm kk) net1)))
    (and (every? (lambda (fe) (= (modulo (cdr fe) m) 0)) net)
         (let* ((kap (bk-n (* (bk-lc rc) (^ (bk-lc vl) kk))))
                (wx (cons '* (map (lambda (fe) (list '^ (bk-poly-expr (car fe) x) (quotient (cdr fe) m)))
                                  (filter (lambda (fe) (not (= (cdr fe) 0))) net))))
                (rho (together (cons '* (cons kap (map (lambda (p) (list '^ (bk-poly-expr (car p) us) (nth p 1))) parts)))))
                ; контроль тождества r = w^m·ρ̂(u) в точке x₀ (точная арифметика)
                (x0 17/5)
                (u0 (bk-n (/ (bk-peval ul x0) (bk-peval vl x0))))
                (lhs (bk-peval rc x0))
                (rhs (bk-n (* (^ (subst (list (list x x0)) wx) m) (subst (list (list us u0)) rho)))))
           (and (bk-zero? (- lhs rhs))
                (list wx rho ul vl))))))

(define (bk-back-g e us ux rho r m wx)
  (cond ((equal? e us) ux)
        ((not (pair? e)) e)
        ((and (equal? (car e) '^) (= (length e) 3) (bk-rat? (nth e 2)) (not (integer? (nth e 2)))
              (integer? (* m (nth e 2))) (contains-sym? (nth e 1) us)
              (bk-zero? (list '+ (nth e 1) (list '* -1 rho))))
         (list '* (list '^ r (nth e 2)) (list '^ wx (- (* m (nth e 2))))))
        ((and (equal? (car e) 'sqrt) (= (length e) 2) (even? m) (contains-sym? (nth e 1) us)
              (bk-zero? (list '+ (nth e 1) (list '* -1 rho))))
         (list '* (list '^ r 1/2) (list '^ wx (- (/ m 2)))))
        (else (cons (car e) (map (lambda (v) (bk-back-g v us ux rho r m wx)) (cdr e))))))

; степень R̃ (число неизвестных линейной системы 2(ρ+1)) ограничена: у больших систем рациональная арифметика не укладывается в бюджет
(define bk-moeb-max-rho 6)
; с параметрами символьный nullspace растёт быстро (ρ = 5: минуты, прервать нельзя) — у найденных ответов ρ ≤ 3
(define bk-moeb-max-rho-par 3)
; бюджет всех кандидатов BLAKE.3 (σ и сдвиги) — 3/4 бюджета метода (6 с из 8; растёт вместе с int-blake-time-limit в тестах);
; проверяется между кандидатами
(define bk-moeb-t0 0)
(define (bk-moeb-over?) (> (- (clock-us) bk-moeb-t0) (* 750000 int-blake-time-limit)))

(define bk-moeb-rho 0)
(define (bk-moeb-solve uf gf)
  (let ((eu (max (bk-deg (car uf)) (bk-deg (cdr uf))))
        (dg (max (bk-deg (car gf)) (bk-deg (cdr gf)))))
    (cond ((<= eu 0) #f)
          ((= (bk-deg (car gf)) -1) #f)
          ((not (= (modulo dg eu) 0)) (bk-fail! 'degree-mismatch))
          ((> (quotient dg eu)
              (if (any? (lambda (c) (not (number? c))) (append (car uf) (cdr uf) (car gf) (cdr gf)))
                  bk-moeb-max-rho-par bk-moeb-max-rho))
           (bk-fail! 'degree-mismatch))
          (else (set! bk-moeb-rho (quotient dg eu)) (bk-solve-rational uf gf)))))

(define (bk-try-moeb f x rat r m j us ux wx rho info)
  (let* ((up (diff x ux))
         (g (together (list '* rat (list '^ wx j) (list '^ up -1))))
         (uf (bk-ratf ux x))
         (gf (bk-ratf g x))
         (sol (begin (bk-log 'try info) (bk-log 'w-rho-u (list wx rho ux)) (bk-log 'g g)
                     (bk-moeb-solve uf gf))))
    (bk-log 'solved sol)
    (and sol
         (let* ((a (car sol)) (b (cadr sol))
                (ru (together (list '/ (bk-poly-expr a us) (bk-poly-expr b us))))
                (integrand (list '* ru (list '^ rho (/ j m))))
                (iu (try (int-blake-recurse integrand us) (lambda (e) #f))))
           (bk-log 'u-integral iu)
           (cond ((not iu) (bk-fail! 'u-integral-fails))
                 (else
                  (let* ((F0 (bk-back-g iu us ux rho r m wx))
                         (F (try (simplify F0) (lambda (e) F0))))
                    (bk-log 'back F)
                    (set! bk-info (append info (list 'rho bk-moeb-rho)))
                    (cond ((int-check F f x) (bk-note-conds! F x) F)
                          ; чётное m: √(w^m·ρ̂) = |w|^(m/2)·√ρ̂ — вариант с |w| и знаком (w/|w|)^j
                          ((even? m)
                           (let* ((G0 (list '* (list '^ (list '* wx (list '^ (list 'abs wx) -1)) j)
                                            (bk-back-g iu us ux rho r m (list 'abs wx))))
                                  (G (try (simplify G0) (lambda (e) G0))))
                             (bk-log 'signed G)
                             (if (bk-numeric-ok? G f x) (begin (bk-note-conds! G x) G) (bk-fail! 'check-fails))))
                          (else (bk-branch-fix f x rat r m j F))))))))))

; BLAKE.POINTS: нечётное m — формальная форма f₀ = R·r^(j/m) (вынос Πfᵢ^kᵢ из-под корня) отличается от f на постоянный на промежутках
; множитель ρ = f/f₀ (корень из единицы: ((x²−1)⁻³·u)^(1/3) ≠ (x²−1)⁻¹·u^(1/3) там, где основание отрицательно); F′ = f₀, поэтому ответ ρ·F, итог —
; тот же int-check по исходному f (ложного ответа это не добавляет: производная ρ·F сверяется с f)
(define (bk-branch-fix f x rat r m j F)
  (if (odd? m)
      (let ((G (list '* (list '/ f (list '* rat (list '^ r (/ j m)))) F)))
        (if (int-check G f x) (begin (bk-note-conds! G x) G) (bk-fail! 'check-fails)))
      (bk-fail! 'check-fails)))

(define (bk-moeb-run f x rat r m j nn us)
  (let* ((rc (bk-coefs r x))
         (fl (map (lambda (fk) (cons (bk-monic (bk-coefs (car fk) x)) (cadr fk)))
                  (filter (lambda (fk) (> (bk-deg (bk-coefs (car fk) x)) 0)) (cdr (factor-list r)))))
         (ss (begin (set! bk-moeb-t0 (clock-us)) (bk-moeb-sigmas fl m nn))))
    (bk-log 'sigmas ss)
    (or (let sloop ((l ss))
          (and (pair? l)
               (not (bk-moeb-over?))
               (or (let ((bd (bk-moeb-build rc fl m (car l) x us)))
                     (and bd
                          (let ((ux (together (list '/ (bk-poly-expr (nth bd 2) x) (bk-poly-expr (nth bd 3) x)))))
                            (bk-try-moeb f x rat r m j us ux (car bd) (cadr bd) (list 'moeb (car l))))))
                   (sloop (cdr l)))))
        (bk-shift-run f x rat r m j nn us fl)
        (bk-mono-run f x rat r m j nn us fl))))

; ---------- BLAKE.POINTS: u = r/D(x)ᴷ с многочленом D любой степени (ветвные точки и полюса — корни D) ----------
; Обобщение сдвига (D = x − x₀): r = D^K·u, w = D^(K/m), K кратно m; решатель R̃(u), u-интеграл и int-check — как у bk-try-moeb. D ищется
;  (а) как произведение степеней неприводимых множителей r (над ℚ(параметры) множители не обязаны быть линейными: r = P³·Q,
;      u = P³/Q³ при D = Q; корни множителей — символьные функции параметров, численных корней не нужно);
;  (б) из числителя T подынтегральной рациональной части (с точностью до множителя E, делящего числитель): у u = r/Dᴷ
;      u′ = (r′D − K·D′·r)/D^(K+1), и числитель дифференциала — r′D − K·D′·r, поэтому D — решение ЛИНЕЙНОЙ однородной системы
;      r′D − K·D′·r − λT = 0 (неизвестные: коэффициенты D степени deg T − N + 1 и λ); nullspace над ℚ(параметры). Так берутся
;      знаменатели вида c·Dᴷ + d·r (ответ atan(√d·r^(1/m)/(√c·D^(K/m)))), где D не делит r и не есть множитель знаменателя.
; Ничего из этого не доказательство: кандидат только предлагается, ответ принимает int-check.
; одночленные u = Πfᵢ^aᵢ по неприводимым множителям r = Πfᵢ^kᵢ (0 < kᵢ < m): r = w^m·u^e, e взаимно просто с m, aᵢ ≡ e⁻¹·kᵢ (mod m) в симметричных
; вычетах, w = Πfᵢ^((kᵢ − e·aᵢ)/m); радикал u-интеграла — u^(e·j/m), обратная подстановка — просто u → u(x) (int-check судит ветвь)
; (пример: r = P³·Q, m = 4: e = 3, u = P/Q, радикал u³ → u^(3/4) = (P/Q)^(3/4))
(define (bk-sym-res v m) (let ((s (modulo v m))) (if (> (* 2 s) m) (- s m) s)))
(define (bk-try-mono f x rat r m j us ux wx ee info)
  (let* ((up (diff x ux))
         (g (together (list '* rat (list '^ wx j) (list '^ up -1))))
         (uf (bk-ratf ux x))
         (gf (bk-ratf g x))
         (sol (begin (bk-log 'try info) (bk-log 'w-u (list wx ux)) (bk-moeb-solve uf gf))))
    (bk-log 'solved sol)
    (and sol
         (let* ((a (car sol)) (b (cadr sol))
                (ru (together (list '/ (bk-poly-expr a us) (bk-poly-expr b us))))
                (integrand (list '* ru (list '^ us (/ (* ee j) m))))
                (iu (try (int-blake-recurse integrand us) (lambda (e) #f))))
           (bk-log 'u-integral iu)
           (cond ((not iu) (bk-fail! 'u-integral-fails))
                 (else
                  (let* ((F0 (subst (list (list us ux)) iu))
                         (F (try (simplify F0) (lambda (e) F0))))
                    (bk-log 'back F)
                    (set! bk-info (append info (list 'rho bk-moeb-rho)))
                    (cond ((int-check F f x) (bk-note-conds! F x) F)
                          ; нечётное m: F′ = f₀·(r·w^(−m))^(−j/m)·u^(e·j/m) — ещё один постоянный на промежутках множитель (ветви корня)
                          ((odd? m)
                           (let ((G (list '* (list '/ f (list '* rat (list '^ r (/ j m))))
                                          (list '/ (list '^ (list '* r (list '^ wx (- m))) (/ j m)) (list '^ ux (/ (* ee j) m)))
                                          F)))
                             (if (int-check G f x) (begin (bk-note-conds! G x) G) (bk-fail! 'check-fails))))
                          (else (bk-fail! 'check-fails))))))))))

(define (bk-mono-run f x rat r m j nn us fl)
  (let eloop ((ee 2))
    (and (< ee m)
         (not (bk-moeb-over?))
         (or (and (= (gcd ee m) 1)
                  (let* ((ie (let il ((i 1)) (if (= (modulo (* ee i) m) 1) i (il (+ i 1)))))
                         (as (map (lambda (fe) (bk-sym-res (* ie (cdr fe)) m)) fl)))
                    (and (any? (lambda (a) (not (= a 0))) as)
                         (every? (lambda (a) (<= (abs a) 2)) as)
                         (let* ((fx (map (lambda (fe) (bk-poly-expr (car fe) x)) fl))
                                (ux (together (cons '* (map2 (lambda (fp a) (list '^ fp a)) fx as))))
                                (wx (cons '* (map2 (lambda (fp fa) (list '^ fp (/ (- (cdr (car fa)) (* ee (cdr fa))) m)))
                                                   fx (map2 cons fl as)))))
                           (bk-try-mono f x rat r m j us ux wx ee (list 'mono ee as))))))
             (eloop (+ ee 1))))))

(define (bk-try-D f x rat r m j us dc kk info)
  (let* ((dx (bk-poly-expr dc x))
         (ux (together (list '* r (list '^ dx (- kk)))))
         (wx (list '^ dx (/ kk m))))
    (bk-try-moeb f x rat r m j us ux wx us info)))

; все Π fᵢ^eᵢ (0 ≤ eᵢ ≤ кратности), не степень одного множителя и не весь r: списки коэффициентов
(define (bk-pole-ds-factors fl)
  (let loop ((l fl) (cur '(1)) (used 0) (nl 0) (full 0))
    (if (null? l)
        (if (and (or (> used 1) (> nl 0)) (< full (length fl))) (list cur) '())
        (let ((fp (car (car l))) (mu (cdr (car l))))
          (let mult ((i 0) (c cur) (acc '()))
            (if (> i mu) acc
                (mult (+ i 1) (bk-pmul c fp)
                      (append acc (loop (cdr l) c (if (> i 0) (+ used 1) used)
                                        (if (and (> i 0) (> (bk-deg fp) 1)) (+ nl 1) nl)
                                        (if (= i mu) (+ full 1) full))))))))))

; числители-цели T: n = c·Πgᵢ^eᵢ без части множителей (все 0 ≤ e′ᵢ ≤ eᵢ); ≤ 12 штук, не менее степени r
(define (bk-pole-targets rat x nrdeg)
  (let* ((nt (numer (together rat)))
         (fl (factor-list nt))
         (gs (map (lambda (fk) (cons (bk-coefs (car fk) x) (cadr fk)))
                  (filter (lambda (fk) (> (bk-deg (bk-coefs (car fk) x)) 0)) (cdr fl))))
         (all (let loop ((l gs) (cur '(1)))
                (if (null? l) (list cur)
                    (let ((g (car (car l))) (e (cdr (car l))))
                      (let mult ((i 0) (c cur) (acc '()))
                        (if (> i e) acc
                            (mult (+ i 1) (bk-pmul c g) (append acc (loop (cdr l) c))))))))))
    (let ((ok (filter (lambda (t) (>= (bk-deg t) (- nrdeg 1))) (sort all (lambda (a b) (> (bk-deg a) (bk-deg b)))))))
      (if (> (length ok) 12) (take ok 12) ok))))

; BLAKE.RATIO: радиканд-дробь z = P/Q = r/Qᵐ (r = P·Qᵐ⁻¹): ответы эталонов — функции v = D₀/z^(1/m), т. е. u = z/D₀ᵐ = r/(Q·D₀)ᵐ с D₀ вне r
; (610: atanh((x−1)/√z), D₀ = x − 1; 2063: ∛z/(x−1)). Это u = r/Dᴷ с K = m, D = E·D₀, E — делитель r (степень Q): числитель дифференциала
; r′D − K·D′·r делится на Q^(m−1) = E, а множитель числителя подынтегрального, не делящий du, в цель не входит. Поэтому цели
; T·E: T — произведения любых множителей числителя подынтегрального (в том числе малой степени) и знаменателя (115: du ∝ (2x−1)·T, полюс
; R̃ — прообраз нуля du), E — произведения неприводимых множителей r в полной кратности (степень ≤ N, до 15 штук, меньшей степени первыми);
; D₀ — из той же линейной системы (bk-pole-solve); K = m и 2m, K·deg D ≤ 3N. С параметрами сперва та же система при числовых значениях
; (нет решения при общих значениях — нет и над ℚ(параметры)): иначе невзятые параметрические задачи платили бы секунды за пустой перебор.
; Только предлагает D: ответ принимает int-check (bk-try-D → bk-try-moeb).
(define (bk-divisors-all fl)
  (let loop ((l fl) (cur '(1)))
    (if (null? l) (list cur)
        (let ((g (car (car l))) (mu (cdr (car l))))
          (let mult ((i 0) (c cur) (acc '()))
            (if (> i mu) acc
                (mult (+ i 1) (bk-pmul c g) (append acc (loop (cdr l) c)))))))))
; степени D для цели степени dg: dg − N + 1, либо N/K при сокращении старших членов r′D и K·D′·r (dg = N + N/K − 2); K·deg D ≤ 3N
(define (bk-pole-dds dg nn kk)
  (filter (lambda (dd) (and (>= dd 1) (<= (* kk dd) (* 3 nn))))
          (append (list (+ 1 (- dg nn)))
                  (if (and (= (modulo nn kk) 0) (= dg (- (+ nn (quotient nn kk)) 2)) (not (= (+ 1 (- dg nn)) (quotient nn kk))))
                      (list (quotient nn kk)) '()))))
(define (bk-pole-run-e f x rat r m j nn us fl rc rpd)
  (let* ((tg (together rat))
         (rdeg (map (lambda (fk) (car fk)) fl))
         ; множители числителя (с кратностями) и знаменателя подынтегрального (кроме множителей r, кратность 1): полюса R̃ — прообразы
         ; нулей du, поэтому в числитель du могут входить и знаменательные множители (115: du ∝ (2x − 1)·T)
         (gn (map (lambda (fk) (cons (bk-coefs (car fk) x) (cadr fk)))
                  (filter (lambda (fk) (> (bk-deg (bk-coefs (car fk) x)) 0)) (cdr (factor-list (numer tg))))))
         (gd (map (lambda (fk) (cons (bk-coefs (car fk) x) 1))
                  (filter (lambda (fk) (and (> (bk-deg (bk-coefs (car fk) x)) 0)
                                            (not (member? (bk-monic (bk-coefs (car fk) x)) rdeg))))
                          (cdr (factor-list (denom tg))))))
         (tsa (if (> (length (append gn gd)) 8) (bk-divisors-all gn) (bk-divisors-all (append gn gd))))
         ; E — произведения неприводимых множителей r в полной кратности (знаменатель Q дроби-радиканда: r = P·Qᵐ⁻¹), степень ≤ N
         (es (let ((s (sort (filter (lambda (e) (and (> (bk-deg e) 0) (<= (bk-deg e) nn)))
                                    (let loop ((l fl) (cur '(1)))
                                      (if (null? l) (list cur)
                                          (append (loop (cdr l) cur)
                                                  (loop (cdr l) (let pw ((i 0) (c cur)) (if (= i (cdr (car l))) c (pw (+ i 1) (bk-pmul c (car (car l)))))))))))
                            (lambda (a b) (< (bk-deg a) (bk-deg b))))))
               (if (> (length s) 15) (take s 15) s)))
         (ps (int-symbols (cons '+ (filter (lambda (c) (not (number? c))) (append rc (apply append tsa) (apply append es)))) 'x))
         (rules (map2 list ps (take (append (car bk-par-sets) (car bk-par-sets) (car bk-par-sets)) (length ps))))
         (spec (lambda (p) (bk-spec-cs p rules))))
    (let kloop ((kk m))
      (and (<= kk (* 2 m))
           (or (let eloop ((el es))
                 (and (pair? el)
                      (not (bk-moeb-over?))
                      (or (let tloop ((tl (filter (lambda (t) (pair? (bk-pole-dds (+ (bk-deg t) (bk-deg (car el))) nn kk))) tsa)))
                            (and (pair? tl)
                                 (not (bk-moeb-over?))
                                 (or (let ()
                                       (let dloop ((dds (bk-pole-dds (+ (bk-deg (car tl)) (bk-deg (car el))) nn kk)))
                                         (and (pair? dds)
                                              (or (and
                                                   ; с параметрами: сперва та же система при числовых значениях (дёшево); нет решения при общих
                                                   ; значениях — нет и над ℚ(параметры) (как bk-solve-rational)
                                                   (or (null? ps)
                                                       (try (bk-pole-solve (spec rc) (spec rpd) (bk-pmul (spec (car tl)) (spec (car el))) kk (car dds))
                                                            (lambda (e) #f)))
                                                   (let ((dc (try (bk-pole-solve rc rpd (bk-pmul (car tl) (car el)) kk (car dds)) (lambda (e) #f))))
                                                     (bk-log 'pole-e (list kk (car dds) dc))
                                                     (and dc (bk-try-D f x rat r m j us dc kk (list 'pole-e kk dc)))))
                                                  (dloop (cdr dds))))))
                                     (tloop (cdr tl)))))
                          (eloop (cdr el)))))
               (kloop (+ kk m)))))))

; D степени dd из r′D − K·D′·r = λT; #f, если ядро не одномерно или D вырожден
(define (bk-pole-solve rc rpd T kk dd)
  (let* ((cols (map (lambda (i)
                      (let ((mono (append (map (lambda (k) 0) (range i)) (list 1)))
                            (dmono (if (= i 0) '() (append (map (lambda (k) 0) (range (- i 1))) (list i)))))
                        (bk-padd (bk-pmul rpd mono) (bk-pscale (- kk) (bk-pmul dmono rc)))))
                    (range (+ dd 1))))
         (nr (+ 1 (max (bk-deg T) (apply max (map bk-deg cols)))))
         (rows (map (lambda (p)
                      (append (map (lambda (cl) (if (< p (length cl)) (nth cl p) 0)) cols)
                              (list (if (< p (length T)) (bk-n (* -1 (nth T p))) 0))))
                    (range nr)))
         (ns (nullspace rows)))
    (and (pair? ns) (null? (cdr ns))
         (let* ((v (car ns)) (dc (map bk-n (take v (+ dd 1)))))
           (and (= (bk-deg dc) dd) (not (bk-zero? (nth v (+ dd 1))))
                (let ((lc (bk-lc dc))) (map (lambda (c) (bk-n (/ c lc))) dc)))))))

(define (bk-pole-run f x rat r m j nn us)
  (let* ((fl (map (lambda (fk) (cons (bk-monic (bk-coefs (car fk) x)) (cadr fk)))
                  (filter (lambda (fk) (> (bk-deg (bk-coefs (car fk) x)) 0)) (cdr (factor-list r)))))
         (t0 (set! bk-moeb-t0 (clock-us)))
         (rc (bk-coefs r x)) (rpd (bk-pder rc))
         (ds (bk-pole-ds-factors fl))
         (ts (try (bk-pole-targets rat x nn) (lambda (e) '()))))
    (or
     (let kloop ((kk m))
      (and (<= kk (* 3 nn))
           (not (bk-moeb-over?))
           (or (let tloop ((l ts))
                 (and (pair? l)
                      (not (bk-moeb-over?))
                      ; степень D: общая (deg T − N + 1) либо при N = K·deg D старшие члены r′D и K·D′·r сокращаются (deg T = N − 1)
                      (or (let dloop2 ((dds (let ((d1 (+ 1 (- (bk-deg (car l)) nn))))
                                              (append (if (>= d1 1) (list d1) '())
                                                      (if (and (= (bk-deg (car l)) (- nn 1)) (= (modulo nn kk) 0)
                                                               (not (= d1 (quotient nn kk))))
                                                          (list (quotient nn kk)) '())))))
                            (and (pair? dds)
                                 (or (let ((dd (car dds)))
                                       (and (>= dd 1) (<= (* kk dd) (* 2 nn))
                                            (let ((dc (try (bk-pole-solve rc rpd (car l) kk dd) (lambda (e) #f))))
                                              (bk-log 'pole-num (list kk dd dc))
                                              (and dc (bk-try-D f x rat r m j us dc kk (list 'pole-num kk dc))))))
                                     (dloop2 (cdr dds)))))
                          (tloop (cdr l)))))
               (let dloop ((l ds))
                 (and (pair? l)
                      (not (bk-moeb-over?))
                      (or (and (<= (* kk (bk-deg (car l))) (* 2 nn)) (<= (bk-deg (car l)) 4)
                               (bk-try-D f x rat r m j us (car l) kk (list 'pole-fac kk (car l))))
                          (dloop (cdr l)))))
               (kloop (+ kk m)))))
     (and (not (bk-moeb-over?)) (bk-pole-run-e f x rat r m j nn us fl rc rpd)))))

; u = r/(x − x₀)^K с x₀ — рациональный корень r либо 0 (BLAKE.LOGPART.2: x₀ = 0, не корень r, при K > N: эталон 2807 — y⁴ = x³ + 1,
; ответ — функции от y/x, u = r/x⁴, K = 4 > N = 3) и K кратным m, K ≤ 3N (шаблон Блейка u = r/xᴷ сдвинут в ветвную точку и не ограничен
; K ≤ N: эталон 568 — z = y/(x − a)², K = 4 при N = 3; эталон 2317 — y/x³ при x⁸ в знаменателе, K = 9 = 3N); r = w^m·u, w = (x − x₀)^(K/m)
(define (bk-shift-run f x rat r m j nn us fl)
  (let ((roots (let ((rs (filter (lambda (p) p)
                                 (map (lambda (fe) (and (= (bk-deg (car fe)) 1) (bk-n (- (car (car fe)))))) fl))))
                 (if (member? 0 rs) rs (append rs (list 0))))))
    (let rloop ((rs roots))
      (and (pair? rs)
           (or (let ((x0 (car rs)))
                 (let kloop ((kk m))
                   (and (<= kk (* 3 nn))
                        (not (bk-moeb-over?))
                        (or (and (not (and (bk-zero? x0) (<= kk nn)))
                                 (let* ((base (if (bk-zero? x0) x (list '+ x (list '* -1 x0))))
                                        (ux (together (list '* r (list '^ base (- kk)))))
                                        (wx (list '^ base (/ kk m))))
                                   (bk-try-moeb f x rat r m j us ux wx us (list 'shift x0 kk))))
                            (kloop (+ kk m))))))
               (rloop (cdr rs)))))))

; ---------- BLAKE.AUTO: автоморфизмы ветвного множества любого порядка ----------
; Источник: S. Blake, arXiv:2604.27806 (обобщение алгоритма Гурса): дифференциал, инвариантный относительно подъёма автоморфизма σ
; ветвного множества, спускается на фактор по группе ⟨σ⟩. BLAKE.3 (bk-moeb-*) ищет только инволюции, заданные рациональными корнями и
; квадратичными множителями r, поэтому пропускает σ, для которых все множители r неприводимы степени ≥ 3 (σ = −x, 1/x, −1/x у x⁶+1,
; x⁴−6x²+1 и т. п.), а также порядки 3, 4, … Здесь ветвное множество B (корни r и ∞ при N не кратном m, класс — показатель при корне mod m)
; считается ЧИСЛЕННО (nroots), все дробно-линейные σ, сохраняющие B с классами, находятся перебором образов трёх опорных точек; группа ⟨σ⟩
; (или все рациональные σ вместе) даёт инвариант u: t^n при рациональных неподвижных точках (t = (x−p)/(x−q); так берутся и повороты над
; ℚ(ζ), группа устойчива относительно Галуа) либо Σ g(x)^k по группе g с рациональной матрицей. Дальнейшее ТОЧНО: разложение r = κ·w^m·ρ(u)
; (показатели ρ из условий e ≡ s·ε (mod m) по слоям, s — кратность ветвления из результантов), решатель R̃(u) и int-check — как у BLAKE.3
; (bk-try-moeb). Численная часть только предлагает кандидатов: неверный σ даёт отказ на точных шагах, не ложный ответ.
(define bkc0 (cons 0.0 0.0))
(define bkc1 (cons 1.0 0.0))
(define (bkc+ a b) (cons (+ (car a) (car b)) (+ (cdr a) (cdr b))))
(define (bkc- a b) (cons (- (car a) (car b)) (- (cdr a) (cdr b))))
(define (bkc* a b) (cons (- (* (car a) (car b)) (* (cdr a) (cdr b))) (+ (* (car a) (cdr b)) (* (cdr a) (car b)))))
(define (bkc/ a b)
  (let ((d (+ (* (car b) (car b)) (* (cdr b) (cdr b)))))
    (cons (/ (+ (* (car a) (car b)) (* (cdr a) (cdr b))) d) (/ (- (* (cdr a) (car b)) (* (car a) (cdr b))) d))))
(define (bkc-abs a) (sqrt (+ (* (car a) (car a)) (* (cdr a) (cdr a)))))
(define (bkc-sqrt a)
  (let* ((r (bkc-abs a)) (re (sqrt (max 0.0 (/ (+ r (car a)) 2.0)))) (im (sqrt (max 0.0 (/ (- r (car a)) 2.0)))))
    (cons re (if (< (cdr a) 0.0) (- im) im))))
; nroots печатает комплексные числа выражениями (+ a (* b %i))
(define (bkc-parse e)
  (cond ((number? e) (cons (* 1.0 e) 0.0))
        ((equal? e '%i) (cons 0.0 1.0))
        ((and (pair? e) (equal? (car e) '+))
         (foldl (lambda (acc t) (let ((v (bkc-parse t))) (and acc v (bkc+ acc v)))) bkc0 (cdr e)))
        ((and (pair? e) (equal? (car e) '*))
         (foldl (lambda (acc t) (let ((v (bkc-parse t))) (and acc v (bkc* acc v)))) bkc1 (cdr e)))
        (else #f)))
; вещественное число → рациональное со знаменателем ≤ 200 или #f
(define (bk-ratz v)
  (let loop ((den 1))
    (if (> den 200) #f
        (let* ((s (* v den)) (p (round s)))
          (if (< (abs (- s p)) (* 2e-7 den)) (/ p den) (loop (+ den 1)))))))

; точки B: ((z . класс) …), z — комплексная пара или 'inf; #f, если нет числовых корней
(define (bka-points fl einf)
  (let loop ((l fl) (acc '()))
    (if (null? l)
        (let ((r (reverse acc))) (if (= einf 0) r (append r (list (cons 'inf einf)))))
        (let* ((cs (car (car l))))
          (and (every? number? cs)
               (let ((rs (map bkc-parse (nroots (bk-poly-expr cs 'bk-z) 'bk-z))))
                 (and (every? (lambda (z) z) rs)
                      (loop (cdr l) (append (reverse (map (lambda (z) (cons z (cdr (car l)))) rs)) acc)))))))))

(define (bka-mm A B)
  (list (bkc+ (bkc* (nth A 0) (nth B 0)) (bkc* (nth A 1) (nth B 2)))
        (bkc+ (bkc* (nth A 0) (nth B 1)) (bkc* (nth A 1) (nth B 3)))
        (bkc+ (bkc* (nth A 2) (nth B 0)) (bkc* (nth A 3) (nth B 2)))
        (bkc+ (bkc* (nth A 2) (nth B 1)) (bkc* (nth A 3) (nth B 3)))))
(define (bka-adj A) (list (nth A 3) (bkc- bkc0 (nth A 1)) (bkc- bkc0 (nth A 2)) (nth A 0)))
(define (bka-norm A)
  (let ((mx (foldl (lambda (acc e) (max acc (bkc-abs e))) 0.0 A)))
    (map (lambda (e) (cons (/ (car e) mx) (/ (cdr e) mx))) A)))
(define (bka-apply M z)
  (let ((a (nth M 0)) (b (nth M 1)) (c (nth M 2)) (d (nth M 3)))
    (if (equal? z 'inf)
        (if (< (bkc-abs c) 1e-9) 'inf (bkc/ a c))
        (let ((den (bkc+ (bkc* c z) d)))
          (if (< (bkc-abs den) 1e-9) 'inf (bkc/ (bkc+ (bkc* a z) b) den))))))
; матрица, переводящая p₁ → 0, p₂ → ∞, p₃ → 1
(define (bka-std p)
  (let ((p1 (nth p 0)) (p2 (nth p 1)) (p3 (nth p 2)))
    (cond ((equal? p1 'inf) (list bkc0 (bkc- p3 p2) bkc1 (bkc- bkc0 p2)))
          ((equal? p2 'inf) (list bkc1 (bkc- bkc0 p1) bkc0 (bkc- p3 p1)))
          ((equal? p3 'inf) (list bkc1 (bkc- bkc0 p1) bkc1 (bkc- bkc0 p2)))
          (else (list (bkc- p2 p3) (bkc* (bkc- bkc0 p1) (bkc- p2 p3))
                      (bkc- p1 p3) (bkc* (bkc- bkc0 p2) (bkc- p1 p3)))))))
(define (bka-from-three p q) (bka-norm (bka-mm (bka-adj (bka-std q)) (bka-std p))))
; номер точки pts, совпадающей с z, или #f
(define (bka-find pts z)
  (let loop ((i 0) (l pts))
    (cond ((null? l) #f)
          ((let ((p (car (car l))))
             (if (or (equal? p 'inf) (equal? z 'inf))
                 (and (equal? p 'inf) (equal? z 'inf))
                 (< (bkc-abs (bkc- p z)) (* 1e-6 (+ 1.0 (bkc-abs p)))))) i)
          (else (loop (+ i 1) (cdr l))))))
(define (bka-preserves? M pts)
  (every? (lambda (p)
            (let ((i (bka-find pts (bka-apply M (car p)))))
              (and i (equal? (cdr (nth pts i)) (cdr p)))))
          pts))
(define (bka-key M pts base)
  (map (lambda (b) (bka-find pts (bka-apply M (car (nth pts b))))) base))
(define (bka-triples c1 c2 c3)
  (append-map (lambda (a)
                (append-map (lambda (b)
                              (if (= a b) '()
                                  (append-map (lambda (c) (if (or (= c a) (= c b)) '() (list (list a b c)))) c3)))
                            c2))
              c1))
; (base . элементы) — все σ с классами: ((ключ . матрица) …), включая тождество; ключ — номера образов опорных точек
(define (bka-all pts)
  (let* ((n (length pts)) (cls (map cdr pts))
         (cnt (lambda (c) (length (filter (lambda (d) (equal? d c)) cls))))
         (order (sort (range n) (lambda (i j) (< (cnt (nth cls i)) (cnt (nth cls j))))))
         (base (take order 3))
         (bp (map (lambda (b) (car (nth pts b))) base))
         (cand (map (lambda (b) (filter (lambda (i) (equal? (nth cls i) (nth cls b))) (range n))) base)))
    (cons base
          (let loop ((ts (bka-triples (nth cand 0) (nth cand 1) (nth cand 2))) (acc '()))
            (cond ((null? ts) (reverse acc))
                  ((bk-auto-over?) (reverse acc))
                  (else
                   (let ((M (bka-from-three bp (map (lambda (i) (car (nth pts i))) (car ts)))))
                     (loop (cdr ts) (if (bka-preserves? M pts) (cons (cons (car ts) M) acc) acc)))))))))
; степени M^1 … M^(k−1), M^k = id (k ≤ 30), или #f
(define (bka-cyc M pts base)
  (let loop ((Mp M) (acc '()) (i 0))
    (cond ((> i 30) #f)
          ((equal? (bka-key Mp pts base) base) (reverse acc))
          (else (loop (bka-norm (bka-mm Mp M)) (cons Mp acc) (+ i 1))))))
; неподвижные точки M: c z² + (d − a) z − b = 0
(define (bka-fixed M)
  (let ((a (nth M 0)) (b (nth M 1)) (c (nth M 2)) (d (nth M 3)))
    (if (< (bkc-abs c) 1e-9)
        (and (> (bkc-abs (bkc- d a)) 1e-9) (list 'inf (bkc/ b (bkc- d a))))
        (let* ((dd (bkc- d a))
               (sq (bkc-sqrt (bkc+ (bkc* dd dd) (bkc* (cons 4.0 0.0) (bkc* b c)))))
               (c2 (bkc* (cons 2.0 0.0) c)))
          (list (bkc/ (bkc+ (bkc- bkc0 dd) sq) c2) (bkc/ (bkc- (bkc- bkc0 dd) sq) c2))))))
(define (bka-ratpt z)
  (cond ((equal? z 'inf) 'inf)
        ((< (abs (cdr z)) (* 1e-7 (+ 1.0 (abs (car z))))) (bk-ratz (car z)))
        (else #f)))
; точная рациональная матрица (a b c d), нормированная первым ненулевым элементом, или #f
(define (bka-qmat M)
  (let* ((big (foldl (lambda (acc e) (if (> (bkc-abs e) (bkc-abs acc)) e acc)) bkc0 M))
         (nm (map (lambda (e) (bkc/ e big)) M))
         (qs (map (lambda (e) (and (< (abs (cdr e)) 1e-7) (bk-ratz (car e)))) nm)))
    (and (every? (lambda (v) (not (equal? v #f))) qs)
         (let ((f (car (filter (lambda (v) (not (= v 0))) qs))))
           (map (lambda (v) (/ v f)) qs)))))
(define (bkq-mm A B)
  (list (+ (* (nth A 0) (nth B 0)) (* (nth A 1) (nth B 2))) (+ (* (nth A 0) (nth B 1)) (* (nth A 1) (nth B 3)))
        (+ (* (nth A 2) (nth B 0)) (* (nth A 3) (nth B 2))) (+ (* (nth A 2) (nth B 1)) (* (nth A 3) (nth B 3)))))
(define (bkq-norm A) (let ((f (car (filter (lambda (v) (not (= v 0))) A)))) (map (lambda (v) (/ v f)) A)))

; инвариант группы поворотов вокруг рациональных p, q (∞ допускается): u = ((x − p)/(x − q))^n
(define (bka-u-rot p q n x)
  (cond ((equal? q 'inf) (list '^ (list '+ x (- p)) n))
        ((equal? p 'inf) (list '^ (list '+ x (- q)) (- n)))
        (else (list '/ (list '^ (list '+ x (- p)) n) (list '^ (list '+ x (- q)) n)))))
; инвариант группы G (точные матрицы, с тождеством): u = Σ g(x)^k наименьшей степени k, при которой deg u = |G|
(define (bka-u-sum G x n)
  (let loop ((k 1))
    (and (<= k (* 2 n))
         (let* ((ux (together (cons '+ (map (lambda (g)
                                              (list '^ (list '/ (list '+ (list '* (nth g 0) x) (nth g 1))
                                                             (list '+ (list '* (nth g 2) x) (nth g 3))) k))
                                            G))))
                (uf (bk-ratf ux x)))
           (if (= (max (bk-deg (car uf)) (bk-deg (cdr uf))) n) ux (loop (+ k 1)))))))

; ---- точное разложение r = κ·w^m·ρ(u) для u = U/V степени n ----
(define (bka-add-entry groups g s e)
  (cond ((null? groups) (list (cons g (list (cons s e)))))
        ((bk-peq? (car (car groups)) g) (cons (cons (car (car groups)) (append (cdr (car groups)) (list (cons s e)))) (cdr groups)))
        (else (cons (car groups) (bka-add-entry (cdr groups) g s e)))))
(define (bka-exp-of fl v)
  (let ((h (bk-find-fac fl v))) (if h (cdr h) 0)))
; (w ρ̂) или #f
(define (bka-decompose r rc fl m einf ul vl n x us)
  (let* ((ex (bk-poly-expr ul x)) (vx (bk-poly-expr vl x))
         (pen (list '- ex (list '* us vx)))
         (ents (let loop ((l fl) (groups '()))
                 (if (null? l) groups
                     (if (and (> (bk-deg vl) 0) (null? (bk-prem vl (car (car l)))))
                         ; корни f — над u = ∞ (f делит V): слой над ∞ проверяется ниже по множителям V
                         (loop (cdr l) groups)
                     (let* ((f (car (car l))) (e (cdr (car l)))
                            (gs (filter (lambda (q) (> (bk-deg (bk-coefs (car q) us)) 0))
                                        (cdr (factor-list (resultant (bk-poly-expr f x) pen x))))))
                       (and (= (length gs) 1)
                            (let* ((g (bk-monic (bk-coefs (car (car gs)) us)))
                                   (gg (cdr (factor-list (resultant (bk-poly-expr g us) pen us))))
                                   (hit (filter (lambda (q) (bk-peq? (bk-monic (bk-coefs (car q) x)) f)) gg)))
                              (and (= (length hit) 1)
                                   (loop (cdr l) (bka-add-entry groups g (cadr (car hit)) e))))))))))
         (du (bk-deg ul)) (dv (bk-deg vl))
         (ents2 (and ents
                     (if (= einf 0) ents
                         (cond ((> du dv) ents)
                               (else
                                (let* ((beta (if (= du dv) (bk-n (/ (bk-lc ul) (bk-lc vl))) 0))
                                       (pn (bk-padd ul (bk-pscale (bk-n (- beta)) vl))))
                                  (bka-add-entry ents (list (bk-n (- beta)) 1) (- n (bk-deg pn)) einf)))))))
         (eps (and ents2
                   (map (lambda (grp)
                          (let loop ((k 0))
                            (cond ((>= k m) #f)
                                  ((every? (lambda (p) (= 0 (modulo (- (cdr p) (* (car p) k)) m))) (cdr grp)) k)
                                  (else (loop (+ k 1))))))
                        ents2))))
    (and eps (every? (lambda (k) (not (equal? k #f))) eps)
         (let* ((dd (foldl (lambda (acc pr) (+ acc (* (cdr pr) (bk-deg (car (car pr)))))) 0 (map2 cons ents2 eps)))
                (vf (if (< dv 1) '() (cdr (factor-list vx)))))
           (and (every? (lambda (q)
                          (let ((v (bk-monic (bk-coefs (car q) x))))
                            (and (> (bk-deg v) 0)
                                 (= 0 (modulo (+ (bka-exp-of fl v) (* (cadr q) dd)) m)))))
                        (filter (lambda (q) (> (bk-deg (bk-coefs (car q) x)) 0)) vf))
                (or (<= du dv) (= 0 (modulo (+ einf (* (- du dv) dd)) m)))
                (let* ((rho0 (cons '* (map2 (lambda (grp k) (list '^ (bk-poly-expr (car grp) us) k))
                                            ents2 eps)))
                       (ux (together (list '/ ex vx)))
                       (wsq (together (list '/ r (subst (list (list us ux)) rho0))))
                       (nf (factor-list (numer wsq))) (df (factor-list (denom wsq)))
                       (net (foldl (lambda (tb q) (bk-net-add tb (bk-monic (bk-coefs (car q) x)) (cadr q)))
                                   (foldl (lambda (tb q) (bk-net-add tb (bk-monic (bk-coefs (car q) x)) (- (cadr q))))
                                          '() (filter (lambda (q) (> (bk-deg (bk-coefs (car q) x)) 0)) (cdr df)))
                                   (filter (lambda (q) (> (bk-deg (bk-coefs (car q) x)) 0)) (cdr nf))))
                       (kap (/ (car nf) (car df))))
                  (and (number? kap) (not (= kap 0))
                       (every? (lambda (fe) (= (modulo (cdr fe) m) 0)) net)
                       (let* ((wx (cons '* (map (lambda (fe) (list '^ (bk-poly-expr (car fe) x) (quotient (cdr fe) m)))
                                                (filter (lambda (fe) (not (= (cdr fe) 0))) net))))
                              (rho (together (list '* kap rho0)))
                              (x0 17/5)
                              (u0 (bk-n (/ (bk-peval ul x0) (bk-peval vl x0))))
                              (rhs (bk-n (* (^ (subst (list (list x x0)) wx) m) (subst (list (list us u0)) rho)))))
                         (and (bk-zero? (- (bk-peval rc x0) rhs))
                              (list wx rho ux))))))))))

; кандидаты-группы: ((n вид данные) …) по убыванию порядка; вид rot — (p q), sum — точные матрицы с тождеством
(define (bka-groups pts base els)
  (let* ((idk base)
         (nonid (filter (lambda (e) (not (equal? (car e) idk))) els))
         (qid (list 1 0 0 1))
         (cycs (let loop ((l nonid) (seen '()) (acc '()))
                 (if (null? l) (reverse acc)
                     (let* ((e (car l)) (cy (bka-cyc (cdr e) pts base)))
                       (if (not cy) (loop (cdr l) seen acc)
                           (let* ((n (+ 1 (length cy)))
                                  (sid (sort (map (lambda (M) (let ((k (bka-key M pts base))) (+ (* 10000 (nth k 0)) (* 100 (nth k 1)) (nth k 2))))
                                                  cy) <)))
                             (if (member? sid seen) (loop (cdr l) seen acc)
                                 (let* ((fx (bka-fixed (cdr e)))
                                        (fp (and fx (map bka-ratpt fx)))
                                        (qm (bka-qmat (cdr e)))
                                        (cand
                                         (cond ((and fp (every? (lambda (v) (not (equal? v #f))) fp))
                                                (list n 'rot fp))
                                               (qm (list n 'sum (let pl ((k 1) (Mq qm) (acc2 (list qid)))
                                                                  (if (>= k n) (reverse acc2)
                                                                      (pl (+ k 1) (bkq-norm (bkq-mm Mq qm)) (cons Mq acc2))))))
                                               (else #f))))
                                   (loop (cdr l) (cons sid seen) (if cand (cons cand acc) acc))))))))))
         (rats (filter (lambda (q) q) (map (lambda (e) (bka-qmat (cdr e))) nonid)))
         (full (if (>= (length rats) 3) (list (list (+ 1 (length rats)) 'sum (cons qid rats))) '())))
    (sort (append cycs full) (lambda (a b) (> (car a) (car b))))))

(define bk-auto-t0 0)
(define (bk-auto-over?) (> (- (clock-us) bk-auto-t0) (* 375000 int-blake-time-limit)))
(define bk-auto-max-pts 16)

(define (bk-auto-run f x rat r m j nn us)
  (cond
    ((> bk-depth 0) #f)
    (else
     (set! bk-auto-t0 (clock-us))
     (let* ((rc (bk-coefs r x))
            (fl (map (lambda (fk) (cons (bk-monic (bk-coefs (car fk) x)) (cadr fk)))
                     (filter (lambda (fk) (> (bk-deg (bk-coefs (car fk) x)) 0)) (cdr (factor-list r)))))
            (einf (modulo (- nn) m))
            (pts (and (<= (foldl (lambda (acc fe) (+ acc (bk-deg (car fe)))) 0 fl) bk-auto-max-pts)
                      (bka-points fl einf))))
       (cond
         ((or (not pts) (< (length pts) 3) (> (length pts) bk-auto-max-pts)) (bk-fail! 'auto-points))
         (else
          (let* ((all (bka-all pts)) (base (car all)) (els (cdr all)))
            (bk-log 'auto-group (length els))
            (cond
              ((< (length els) 2) (bk-fail! 'no-automorphism))
              (else
               (let ((gs (bka-groups pts base els)))
                 (bk-log 'auto-groups (map (lambda (g) (list (car g) (cadr g))) gs))
                 (let gloop ((l gs))
                   (and (pair? l)
                        (not (bk-auto-over?))
                        (or (let* ((g (car l)) (n (car g))
                                   (ux (if (equal? (cadr g) 'rot)
                                           (bka-u-rot (car (nth g 2)) (cadr (nth g 2)) n x)
                                           (bka-u-sum (nth g 2) x n)))
                                   (uf (and ux (bk-ratf ux x)))
                                   (ok (and uf (= (max (bk-deg (car uf)) (bk-deg (cdr uf))) n)))
                                   (dc (and ok (bka-decompose r rc fl m einf (car uf) (cdr uf) n x us))))
                              (bk-log 'auto-try (list n (cadr g) ux dc))
                              (and dc
                                   (let ((old bk-nest))
                                     (set! bk-nest 1)
                                     (unwind-protect
                                       (bk-try-moeb f x rat r m j us (nth dc 2) (car dc) (cadr dc) (list 'auto (cadr g) n))
                                       (set! bk-nest old)))))
                            (gloop (cdr l)))))))))))))))

; ---------- главная функция ----------
(define (bk-candidates r m nn x)
  ; список (вид параметры …)
  (let* ((rc (bk-coefs r x)) (h (quotient nn 2)))
    (append
     ; линейное: u = r/x^K, m | K, K ≤ N
     (let loop ((kk m) (acc '()))
       (if (> kk nn) (reverse acc) (loop (+ kk m) (cons (list 'lin kk) acc))))
     (if (and (= m 2) (even? nn))
         (append
          (let loop ((k 0) (acc '()))
            (if (>= k h) (reverse acc) (loop (+ k 1) (cons (list 'quad k) acc))))
          (list (list 'quad-rev)))
         '())
     ; BLAKE.3: инволюции ветвных точек (после прежних дешёвых кандидатов)
     (list (list 'moeb))
     ; BLAKE.AUTO: автоморфизмы любого порядка (численный поиск, точная проверка)
     (list (list 'auto))
     ; BLAKE.POINTS: u = r/D^K с произвольным D (после дешёвых и численных путей: не меняет прежние отказы и порядок ответов)
     (list (list 'pole)))))

; BLAKE.RATIO: нечётное m — формальная форма g (вынос Πfᵢ^kᵢ из-под корня) отличается от f на постоянный на промежутках множитель ρ = f/g
; (корень из единицы: ((3x−2)³(3x+1))^(−1/3) ≠ (3x−2)⁻¹(3x+1)^(−1/3) там, где основания отрицательны; эталоны 561, 2490, 2350 пишут ρ),
; ответ ρ·F, итог — тот же int-check по исходному f (как bk-branch-fix)
(define (bk-run-reduced f x g m)
  (set! bk-why 'reduced-fails)
  (let ((iu (try (int-blake-recurse g x) (lambda (e) #f))))
    (and iu (let ((F (try (simplify iu) (lambda (e) iu))))
              (set! bk-info '(reduced))
              (cond ((int-check F f x) F)
                    ((and (odd? m) (not (equal? f g)))
                     (let ((G (list '* (list '/ f g) F)))
                       (if (int-check G f x) (begin (bk-note-conds! G x) G) (bk-fail! 'check-fails))))
                    (else (bk-fail! 'check-fails)))))))

; BLAKE.SQUAREFREE: радиканд с кратными множителями при чётном m. p = (signed sfs inner): ядро решает формальную f′ (множители
; без |·|), ответ s·F, s = Π fᵢ/|fᵢ| (квадратный множитель без вещественных корней — константа ±1); итог проверяется численно по
; исходной f в точках по обе стороны корней sfs (ответ без знака отвергается: там F′ = −f)
(define (bk-sign-expr fk x)
  (let ((cs (bk-coefs fk x)))
    (if (and (= (length cs) 3) (every? bk-rat? cs) (< (- (* (nth cs 1) (nth cs 1)) (* 4 (nth cs 0) (nth cs 2))) 0))
        (if (< (nth cs 2) 0) -1 1)
        (list '* fk (list '^ (list 'abs fk) -1)))))
(define (bk-run-signed f x sfs inner)
  (let* ((fp (if (equal? (car inner) 'reduced) (cadr inner) (list '* (car inner) (list '^ (cadr inner) (/ (nth inner 3) (nth inner 2))))))
         (F (bk-run-parsed fp x inner)))
    (and F
         (let* ((G0 (list '* (cons '* (map (lambda (fk) (bk-sign-expr fk x)) sfs)) F))
                (G (try (simplify G0) (lambda (e) G0))))
           (bk-log 'signed-sq G)
           (if (and (bk-numeric-ok-at? G f x (bk-sign-pts sfs x f))
                    (or (null? bk-pq-sfs) (int-check G f x)))          ; BLAKE.PQ.SIGN: см. bk-numeric-ok?
               (begin (bk-note-conds! G x) G)
               (bk-fail! 'check-fails))))))

(define (bk-run f x)
  (let ((p (bk-parse* f x #t)))
    (cond ((and p (equal? (car p) 'signed))
           (bk-run-signed f x (cadr p) (caddr p)))
          ((and p (equal? (car p) 'gcdred)) (bk-run-gcdred f x (cadr p) (caddr p)))
          (else (bk-run-parsed f x p)))))

; BLAKE.POINTS: общий делитель показателей — интеграл упрощённого радикала fp, ответ ρ·F̂; ρ постоянна на промежутках, итог — int-check по f
(define (bk-run-gcdred f x rho fp)
  (let ((F (or (bk-run fp x)
               ; упрощённый радикал квадратный — не область Блейка, берёт каскад
               (and (equal? bk-why 'degree-le-2)
                    (let ((iu (try (int-blake-recurse fp x) (lambda (e) #f))))
                      (and iu (try (simplify iu) (lambda (e) iu))))))))
    (and F
         (let ((G (list '* rho F)))
           (bk-log 'gcdred G)
           (if (int-check G f x) (begin (bk-note-conds! G x) G) (bk-fail! 'check-fails))))))

(define (bk-run-parsed f x p)
  (begin
    (if (and p (equal? (car p) 'reduced))
        (bk-run-reduced f x (cadr p) (caddr p))
    (and p
         (let* ((rat (car p)) (r (cadr p)) (m (nth p 2)) (j (nth p 3)) (nn (nth p 4))
                (rc (bk-coefs r x)) (us 'bk-u)
                (cands (bk-candidates r m nn x)))
           (set! bk-why 'no-substitution)
           (let loop ((cs cands))
             (if (null? cs) #f
                 (let* ((c (car cs))
                        (res
                         (cond
                           ((equal? (car c) 'lin)
                            (let* ((kk (cadr c))
                                   (ux (together (list '* r (list '^ x (- kk))))))
                              (bk-try-sub f x rat r m j us ux us kk (list 'lin kk))))
                           ((equal? (car c) 'quad)
                            (let ((k (cadr c)))
                              (let sloop ((sets (bk-sq-sets rc k)))
                                (and (pair? sets)
                                     (or (let* ((s (car (car sets))) (a2 (cadr (car sets))) (a0 (nth (car sets) 2))
                                                (ux (together (list '* (bk-poly-expr s x) (list '^ x (- k)))))
                                                (rad (expand (list '+ (list '* a2 (list '^ us 2)) a0))))
                                           (bk-try-sub f x rat r m j us ux rad (* 2 k) (list 'quad k)))
                                         (sloop (cdr sets)))))))
                           ((equal? (car c) 'moeb) (bk-moeb-run f x rat r m j nn us))
                           ((equal? (car c) 'auto) (bk-auto-run f x rat r m j nn us))
                           ; отказ pole-кандидатов причину прежних путей не затирает (int-blake-stats — «почему не взяли»)
                           ((equal? (car c) 'pole)
                            (let ((w bk-why))
                              (or (bk-pole-run f x rat r m j nn us)
                                  (begin (set! bk-why w) #f))))
                           (else
                            ; k = N/2: обращённый многочлен
                            (let* ((rev (reverse rc)) (sets (bk-sq-sets rev 0)))
                              (let sloop ((sets sets))
                                (and (pair? sets)
                                     (or (let* ((s (car (car sets))) (a2 (cadr (car sets))) (a0 (nth (car sets) 2))
                                                (ux (bk-poly-expr s (list '^ x -1)))
                                                (rad (expand (list '+ (list '* a2 (list '^ us 2)) a0))))
                                           (bk-try-sub f x rat r m j us (simplify ux) rad nn (list 'quad-rev)))
                                         (sloop (cdr sets))))))))))
                   (or res (loop (cdr cs)))))))))))

; (int-blake f x) → F (F′ = f, int-check) или #f; причина отказа — (int-blake-stats)
(define (int-blake f x)
  (set! bk-why #f) (set! bk-info '()) (set! bk-t0 (clock-us))
  (if (> bk-depth bk-nest)
      (bk-fail! 'nested)
      (let ((r (int-call-with-budget int-blake-time-limit
                                     (lambda () (try (bk-run f x) (lambda (e) (bk-fail! 'error) #f))))))
        (cond ((and (pair? r) (equal? (car r) 'ok))
               (if (cadr r) (begin (set! bk-why #f) (cadr r)) #f))
              (else (bk-fail! 'timeout))))))

; дёшево: подынтегральное разбирается как R(x)·r(x)^(j/m) (без запуска поиска); внутри самого Блейка — нет
(define (bk-applicable? f x)
  (and (<= bk-depth bk-nest)
       (try (and (bk-parse* f x #t) #t) (lambda (e) #f))))
