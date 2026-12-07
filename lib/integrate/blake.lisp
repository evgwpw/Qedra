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
; Внутренние имена: bk-.
(module integrate
  (export int-blake int-blake-stats without-blake))

(define int-blake-enabled #t)
(define int-blake-time-limit 8)
(define bk-why #f)
(define bk-depth 0)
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
         (and (bk-polyq? (nth e 1) x) (contains-sym? (nth e 1) x) (cons '() (list (cons (nth e 1) (nth e 2))))))
        ((bk-ratl? e x) (cons (list e) '()))
        (else #f)))

; результат: (R r m j N) — R выражение (рациональная часть), r — многочлен-выражение, m, j, N
; (sqrt B) → (^ B 1/2): math-eval и результаты упрощения пишут корень головой sqrt
(define (bk-has-sqrt? e)
  (and (pair? e) (or (equal? (car e) 'sqrt) (any? bk-has-sqrt? (cdr e)))))
(define (bk-unsqrt e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'sqrt) (= (length e) 2)) (list '^ (bk-unsqrt (nth e 1)) 1/2))
        (else (cons (car e) (map bk-unsqrt (cdr e))))))

(define (bk-parse f0 x)
  (let* ((f (if (bk-has-sqrt? f0) (simplify (bk-unsqrt f0)) f0))
         (p (bk-flatten f x)))
    (cond ((not p) (bk-fail! (if (pair? (int-symbols f x)) 'parameters 'not-single-radical)))
          ((null? (cdr p)) (bk-fail! 'no-radical))
          (else
           (let* ((base (car (car (cdr p)))) (bexp (expand base)))
             (if (not (every? (lambda (rr) (equal? (expand (car rr)) bexp)) (cdr p)))
                 (bk-fail! 'several-radicals)
                 (let* ((q (apply + (map cdr (cdr p))))
                        (cs (bk-coefs bexp x)))
                   (cond ((not (every? (lambda (c) (bk-ratl? c x)) cs)) (bk-fail! 'parameters))
                         ((integer? q) (bk-fail! 'integer-power))
                         (else (bk-normalize (cons '* (car p)) bexp q x))))))))))

(define (bk-normalize rat0 bexp q x)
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
         (rat (simplify (list '* rat0 rest (list '^ r fl2)))))
    (cond ; знак: при чётном m вынос fᵢ^(n·(kᵢ−cᵢ)/m) из-под корня верен только если этот показатель чётен — иначе теряется |fᵢ|
          ; (пилот c1b8d62: ∫√((5x+3)²) давал 5x²/2 + 3x — неверно при x < −3/5); множитель x — отдельный путь (x/|x|)·F̂ с численной проверкой
          ((and (even? m)
                (any? (lambda (b) b) (map2 (lambda (fk cc) (and (not (equal? (car fk) x)) (odd? (quotient (* n (- (cadr fk) cc)) m)))) fs rr)))
           (bk-fail! 'sign))
          ((<= nn 2)
           ; радикал после сокращения кратных множителей — квадратный (1/√(x⁴+4x+3) = 1/((x+1)·√(x²−2x+3))): интеграл упрощённой формы
           (if (or (not (= fl2 0)) (any? (lambda (d) (not (= d 0))) (map2 (lambda (fk cc) (- (cadr fk) cc)) fs rr)))
               (list 'reduced (list '* rat (list '^ r (/ j m))))
               (bk-fail! 'degree-le-2)))
          (else (list rat r m j nn)))))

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
(define (bk-numeric-ok? F f x)
  (let* ((ps (int-symbols (list '+ F f) x))
         (sets (if (null? ps) '(()) (map (lambda (vs) (map2 list ps (take (append vs vs vs) (length ps)))) bk-par-sets)))
         (rs (append-map (lambda (vals)
                           (map (lambda (p) (try (int-F-point-verdict F f x p vals) (lambda (e) 'skip))) bk-check-pts))
                         sets)))
    (and (null? (filter (lambda (r) (or (equal? r 'bad) (equal? r 'gross))) rs))
         (>= (length (filter (lambda (r) (equal? r 'ok)) rs)) 5))))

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
             (let ((v (integrate integrand us)))
               (and v (not (equal? v 'unknown)) (not (int-has-integrate? v)) v))
             (set! bk-depth (- bk-depth 1)))))
    r))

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
         '()))))

(define (bk-run-reduced f x g)
  (set! bk-why 'reduced-fails)
  (let ((iu (try (int-blake-recurse g x) (lambda (e) #f))))
    (and iu (let ((F (try (simplify iu) (lambda (e) iu))))
              (set! bk-info '(reduced))
              (if (int-check F f x) F (bk-fail! 'check-fails))))))

(define (bk-run f x)
  (let ((p (bk-parse f x)))
    (if (and p (equal? (car p) 'reduced))
        (bk-run-reduced f x (cadr p))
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
  (if (> bk-depth 0)
      (bk-fail! 'nested)
      (let ((r (call-with-time-limit int-blake-time-limit
                                     (lambda () (try (bk-run f x) (lambda (e) (bk-fail! 'error) #f))))))
        (cond ((and (pair? r) (equal? (car r) 'ok))
               (if (cadr r) (begin (set! bk-why #f) (cadr r)) #f))
              (else (bk-fail! 'timeout))))))

; дёшево: подынтегральное разбирается как R(x)·r(x)^(j/m) (без запуска поиска); внутри самого Блейка — нет
(define (bk-applicable? f x)
  (and (= bk-depth 0)
       (try (and (bk-parse f x) #t) (lambda (e) #f))))
