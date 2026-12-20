; integrate/trigalg.lisp — RISCH.ALG.TRIG, маршрут 1: подстановка θ = tg(w/2) для тригонометрических
; дробных степеней (класс trig/Tfrac: √cos(a+bx), (a+b·sec(c+dx))^(4/3), cos^(4/3)/√(a+b·cos)).
;
; Применимость: все тригонометрические головы (sin cos tan cot sec csc) имеют один и тот же линейный
; аргумент w = c + d·x (d ≠ 0), x больше нигде не встречается, прочие головы — только + − * / ^ sqrt,
; и есть хотя бы одна дробная степень (иначе это не класс trig/Tfrac). Подстановка θ = tg(w/2):
; sin w = 2θ/(1+θ²), cos w = (1−θ²)/(1+θ²), sec w = (1+θ²)/(1−θ²), dw = 2 dθ/(1+θ²),
; dx = 2 dθ/(d(1+θ²)); подынтегральное становится алгебраической функцией над ℚ(θ) и приводится к
; одному радикалу: coef(θ)·(P(θ))^(1/q), P — многочлен, q — НОК знаменателей степеней (2 или 3 → 2, 3, 6).
; Дальше — алгебраический Эрмит (algebraic.lisp) и проверка остатка:
;   • остаток H = 0 — ответ G (обратная подстановка, int-check);
;   • H голоморфен в конечных точках (вычетов нет) и H ≠ 0: если H = dG с G, регулярной в конечных точках
;     (G = Σ p_i(θ) w_i, p_i — многочлены, целый базис w_i = y^i/d_i), — ответ G; если такой G нет,
;     дифференциал H dθ голоморфен в конечных точках, не имеет вычетов (в т.ч. на ∞) и не точен ⇒
;     первообразной в элементарных функциях нет (Лиувилль–Трагер): форма заносится в таблицу Риша;
;   • у H есть конечные полюсы (вычеты) или проверка не прошла — #f (честное unknown).
; Параметры: алгебраический Эрмит и проверка точности работают над ℚ(параметры), но полиномиальные
; примитивы ядра требуют числовых коэффициентов; поэтому для формы с параметрами берётся невырожденная
; числовая специализация параметров (различные простые > 1). Неэлементарность на специализации означает
; неэлементарность параметрической формы (подстановка констант переводит элементарную первообразную в
; элементарную; специализация выбрана так, чтобы знаменатели не обращались в нуль).
; Внутренние имена: tg-.

(module integrate)

(define int-trigalg-time-limit 12)
(define tg-v '%tg-t)
(define tg-y 'y)

; ---------- применимость ----------

(define (tg-trig-head? h) (member? h '(sin cos tan cot sec csc)))

(define (tg-trig-nodes e)
  (cond ((not (pair? e)) '())
        ((and (tg-trig-head? (car e)) (= (length e) 2)) (list e))
        (else (append-map tg-trig-nodes (cdr e)))))

; аргумент линейный по x и не константа: (c . d) с d ≠ 0 и x-свободным d
(define (tg-linear-slope w x)
  (let ((d (try (simplify (diff x w)) (lambda (e) #f))))
    (and d (x-free? d x) (not (equal? (simplify d) 0))
         (let ((d2 (try (simplify (diff x d)) (lambda (e) 1))))
           (and d2 (equal? d2 0) d)))))

; x не встречается вне аргументов тригонометрических голов
(define (tg-x-outside? e x)
  (cond ((equal? e x) #t)
        ((not (pair? e)) #f)
        ((tg-trig-head? (car e)) #f)
        (else (any? (lambda (a) (tg-x-outside? a x)) (cdr e)))))

; допустимый «алгебраический каркас»: + − * / ^ sqrt и тригонометрические головы
(define (tg-frame? e)
  (cond ((not (pair? e)) #t)
        ((tg-trig-head? (car e)) #t)
        ((member? (car e) '(+ - * / ^ sqrt)) (every? tg-frame? (cdr e)))
        (else #f)))

; все показатели степеней — числовые (символьный показатель — не наш класс, сразу #f)
(define (tg-exponents-numeric? e)
  (cond ((not (pair? e)) #t)
        ((and (equal? (car e) '^) (= (length e) 3))
         (and (number? (caddr e)) (tg-exponents-numeric? (cadr e))))
        (else (every? tg-exponents-numeric? (cdr e)))))

; есть дробная числовая степень (или sqrt)
(define (tg-has-frac? e)
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) 'sqrt) (= (length e) 2)) #t)
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e))
              (not (integer? (caddr e)))) #t)
        (else (any? tg-has-frac? (cdr e)))))

; (аргумент w . наклон d) | #f
(define (tg-trig-arg e x)
  (and (tg-frame? e)
       (tg-exponents-numeric? e)
       (tg-has-frac? e)
       (let ((nodes (tg-trig-nodes e)))
         (and (pair? nodes)
              (let ((w (cadr (car nodes)))
                    (d (tg-linear-slope (cadr (car nodes)) x)))
                (and d
                     (not (tg-x-outside? e x))
                     (every? (lambda (nd)
                               (equal? (try (simplify (list '- (cadr nd) w)) (lambda (e) 'err)) 0))
                             nodes)
                     (cons w d)))))))

; ---------- подстановка θ = tg(w/2) и приведение к одному радикалу ----------

(define (tg-trig-subst e v)
  (cond ((not (pair? e)) e)
        ((and (tg-trig-head? (car e)) (= (length e) 2))
         (let ((h (car e)))
           (cond ((equal? h 'sin) (list '/ (list '* 2 v) (list '+ 1 (list '^ v 2))))
                 ((equal? h 'cos) (list '/ (list '- 1 (list '^ v 2)) (list '+ 1 (list '^ v 2))))
                 ((equal? h 'tan) (list '/ (list '* 2 v) (list '- 1 (list '^ v 2))))
                 ((equal? h 'cot) (list '/ (list '- 1 (list '^ v 2)) (list '* 2 v)))
                 ((equal? h 'sec) (list '/ (list '+ 1 (list '^ v 2)) (list '- 1 (list '^ v 2))))
                 (else (list '/ (list '+ 1 (list '^ v 2)) (list '* 2 v))))))
        ((and (equal? (car e) 'sqrt) (= (length e) 2))
         (list '^ (tg-trig-subst (cadr e) v) 1/2))
        (else (cons (car e) (map (lambda (a) (tg-trig-subst a v)) (cdr e))))))

(define (tg-frac-dens e)
  (cond ((not (pair? e)) '())
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e))
              (not (integer? (caddr e))))
         (cons (denom (caddr e)) (tg-frac-dens (cadr e))))
        (else (append-map tg-frac-dens (cdr e)))))

(define (tg-lcm-list l)
  (if (null? l) 1 (foldl (lambda (a b) (lcm a b)) (car l) (cdr l))))

(define (tg-rat-split c)
  (let ((u (try (together c) (lambda (e) #f))))
    (if (not u)
        #f
        (let ((n (try (expand (numer u)) (lambda (e) #f)))
              (d (try (expand (denom u)) (lambda (e) #f))))
          (if (and n d) (cons n d) #f)))))

(define (tg-canon f) (try (expand f) (lambda (e) f)))

(define (tg-floor-div a b)
  (let ((m (floor (/ a b)))) (list m (- a (* b m)))))

; остаток factor^r под q-м корнем; числовые множители канонизируются (1 отбрасывается)
(define (tg-fmap-residual cf fc r)
  (if (= r 0)
      (cons cf #f)
      (if (number? fc)
          (let ((val (try (simplify (list '^ fc r)) (lambda (e) #f))))
            (cond ((and (number? val) (= val 1)) (cons cf #f))
                  ((number? val) (cons cf (cons val 1)))
                  (else (cons cf (cons fc r)))))
          (cons cf (cons fc r)))))

; rep = (coef . fmap), fmap = ((factor . exp) ...), 1 ≤ exp < q; выражение: coef·(∏ factor^exp)^(1/q)
(define (tg-fmap-add fmap f e q coef)
  (let ((fc (tg-canon f)))
    (let loop ((l fmap) (acc '()) (cf coef) (found #f))
      (cond ((null? l)
             (if found
                 (cons cf acc)
                 (let* ((pr (tg-floor-div e q)) (m (car pr)) (r (cadr pr))
                        (c1 (if (= m 0) cf (list '* cf (list '^ fc m))))
                        (rr (tg-fmap-residual c1 fc r)))
                   (cons (car rr) (if (cdr rr) (append acc (list (cdr rr))) acc)))))
            ((equal? (car (car l)) fc)
             (let* ((ee (+ (cdr (car l)) e))
                    (pr (tg-floor-div ee q)) (m (car pr)) (r (cadr pr))
                    (c1 (if (= m 0) cf (list '* cf (list '^ fc m))))
                    (rr (tg-fmap-residual c1 fc r)))
               (loop (cdr l) (if (cdr rr) (append acc (list (cdr rr))) acc) (car rr) #t)))
            (else (loop (cdr l) (append acc (list (car l))) cf found))))))

(define (tg-fmap-merge fm l q coef)
  (if (null? l)
      (cons coef fm)
      (let* ((pr (tg-fmap-add fm (car (car l)) (cdr (car l)) q coef)))
        (tg-fmap-merge (cdr pr) (cdr l) q (car pr)))))

(define (tg-rep-mul a b q)
  (tg-fmap-merge (cdr a) (cdr b) q (list '* (car a) (car b))))

; X^(K/q) для многочлена X (числовое или символьное разложение X на множители)
(define (tg-pow-poly X K q)
  (let* ((E (try (expand X) (lambda (er) X)))
         (fl (try (factor-list E) (lambda (er) #f))))
    (if (not fl)
        (tg-fmap-add '() E K q 1)
        (let* ((cont (car fl))
               (fs (append (if (equal? cont 1) '() (list (list cont 1))) (cdr fl))))
          (let loop ((l fs) (fm '()) (coef 1))
            (if (null? l)
                (cons coef fm)
                (let* ((f (car (car l))) (e (cadr (car l)))
                       (r (tg-fmap-add fm f (* e K) q coef)))
                  (loop (cdr l) (cdr r) (car r)))))))))

(define (tg-fmap-sort fm)
  (if (or (null? fm) (null? (cdr fm)))
      fm
      (sort fm (lambda (a b) (string<? (to-string (car a)) (to-string (car b)))))))

(define (tg-rep e v q)
  (cond ((not (pair? e)) (cons e '()))
        ((equal? (car e) '+)
         (let ((rs (map (lambda (a) (tg-rep a v q)) (cdr e))))
           (if (any? (lambda (r) (not r)) rs)
               #f
               (if (every? (lambda (r) (null? (cdr r))) rs)
                   (cons (cons '+ (map car rs)) '())
                   (let ((fm (tg-fmap-sort (cdr (car rs)))))
                     (if (every? (lambda (r) (equal? (tg-fmap-sort (cdr r)) fm)) rs)
                         (cons (cons '+ (map car rs)) fm)
                         #f))))))
        ((equal? (car e) '-)
         (if (= (length e) 2)
             (tg-rep (list '* -1 (cadr e)) v q)
             (tg-rep (cons '+ (cons (cadr e) (map (lambda (a) (list '* -1 a)) (cddr e)))) v q)))
        ((equal? (car e) '*)
         (foldl (lambda (acc a)
                  (let ((rb (and acc (tg-rep a v q))))
                    (and rb (tg-rep-mul acc rb q))))
                (cons 1 '()) (cdr e)))
        ((and (equal? (car e) '/) (= (length e) 3))
         (let ((a (tg-rep (cadr e) v q))
               (b (tg-rep (caddr e) v q)))
           (and a b (let ((ib (tg-rep-pow b -1 v q)))
                      (and ib (tg-rep-mul a ib q))))))
        ((and (equal? (car e) '^) (= (length e) 3))
         (let ((b (tg-rep (cadr e) v q)) (p (caddr e)))
           (and b (number? p) (tg-rep-pow b p v q))))
        (else #f)))

(define (tg-rep-pow b p v q)
  (let ((c (car b)) (fm (cdr b)))
    (cond ((integer? p)
           (let* ((c1 (if (or (equal? c 1) (= p 1)) c (list '^ c p)))
                  (pr (tg-fmap-merge '() (map (lambda (fe) (cons (car fe) (* (cdr fe) p))) fm)
                                     q c1)))
             pr))
          ((and (number? p) (not (integer? p)))
           (if (pair? fm)
               #f
               (let ((sp (tg-rat-split c)))
                 (if (not sp) #f
                     (let* ((N (car sp)) (D (cdr sp))
                            (K (* (numer p) (quotient q (denom p))))
                            (a (tg-pow-poly N K q))
                            (b (tg-pow-poly D (- K) q)))
                       (tg-rep-mul a b q))))))
          (else #f))))

(define (tg-build-P fm)
  (if (null? fm)
      1
      (expand (cons '* (map (lambda (fe) (list '^ (car fe) (cdr fe))) fm)))))

; (rat coef) | (alg coef P k q fm) | #f
(define (tg-prepare e slope v)
  (let* ((es (tg-trig-subst e v))
         (q0 (tg-lcm-list (tg-frac-dens es)))
         (with-dx (list '* es (list '/ 2 (list '* slope (list '+ 1 (list '^ v 2))))))
         (rep (try (tg-rep with-dx v q0) (lambda (er) #f))))
    (if (not rep)
        #f
        (let ((coef (car rep)) (fm (cdr rep)))
          (if (null? fm)
              (list 'rat (try (simplify (together coef)) (lambda (er) coef)))
              (let* ((g (foldl (lambda (acc fe) (gcd acc (cdr fe))) q0 fm))
                     (q (/ q0 g))
                     (fm1 (if (= g 1) fm (map (lambda (fe) (cons (car fe) (/ (cdr fe) g))) fm))))
                (list 'alg (try (simplify (together coef)) (lambda (er) coef))
                      (tg-build-P fm1) 1 q fm1)))))))

(define (tg-to-expr prep)
  (let ((coef (cadr prep)) (P (caddr prep)) (k (nth prep 3)) (q (nth prep 4)))
    (list '* coef (list '^ P (/ k q)))))

; ---------- числовая специализация параметров ----------

(define (tg-primes)
  '(2 3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71
    73 79 83 89 97 101 103 107 109 113 127 131 137 139 149 151 157 163 167 173))

(define (tg-params e)
  (let* ((vs (try (variables e) (lambda (er) '())))
         (ps (filter (lambda (s)
                       (and (not (equal? s tg-v))
                            (not (equal? s tg-y))
                            (not (member? s '(%i pi e)))))
                     vs)))
    (if (null? ps)
        '()
        (sort ps (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))))

(define (tg-param-list prep)
  (let ((ps (append (tg-params (cadr prep)) (tg-params (caddr prep)))))
    (foldl (lambda (acc s) (if (member? s acc) acc (append acc (list s)))) '() ps)))

; k-я независимая специализация: блок различных простых (блоки не пересекаются)
(define (tg-subst-pairs ps off)
  (let* ((pool (tg-primes))
         (n (length ps)))
    (map2 (lambda (s i)
            (let ((idx (+ (* off n) i)))
              (list s (if (< idx (length pool)) (nth pool idx) (+ 200 idx)))))
          ps (range n))))

; род кривой y^q = P по fm = ((factor . exp) ...)
(define (tg-genus-of fm x q)
  (let ((R 0) (dtot 0))
    (for-each (lambda (fe)
                (let* ((d (try (degree (expand (car fe)) x) (lambda (e) 0)))
                       (dd (if (and (integer? d) (> d 0)) d 0))
                       (e (cdr fe)))
                  (set! dtot (+ dtot (* e dd)))
                  (set! R (+ R (* dd (- q (gcd q e)))))))
              fm)
    (set! R (+ R (- q (gcd q dtot))))
    (quotient (+ (* 2 (- 1 q)) R) 2)))

(define (tg-poly-const-nonzero? p x)
  (and (not (equal? (try (simplify (expand p)) (lambda (e) 'err)) 'err))
       (not (equal? (try (simplify (expand p)) (lambda (e) 'err)) 0))
       (= (tg-poly-deg p x) 0)))

(define (tg-pairwise-coprime? specs x)
  (cond ((or (null? specs) (null? (cdr specs))) #t)
        (else
         (let ((f (car (car specs))))
           (and (every? (lambda (s)
                          (tg-poly-const-nonzero?
                           (try (poly-gcd f (car s)) (lambda (e) 0)) x))
                        (cdr specs))
                (tg-pairwise-coprime? (cdr specs) x))))))

; (а) специализация сохраняет структуру P(θ): степень, бесквадратность и попарную взаимную
; простоту факторов, число/кратности точек ветвления и род; коэффициенты и знаменатель не вырождены.
(define (tg-spec-structure-valid? prep pairs)
  (let* ((coef0 (cadr prep))
         (P0 (caddr prep))
         (q (nth prep 4))
         (fm0 (nth prep 5))
         (coef (try (subst pairs coef0) (lambda (e) 'tg-err)))
         (P (try (expand (subst pairs P0)) (lambda (e) 'tg-err)))
         (dP0 (try (degree (expand P0) tg-v) (lambda (e) -1)))
         (dP (try (degree P tg-v) (lambda (e) -1))))
    (and (not (equal? coef 'tg-err))
         (not (equal? P 'tg-err))
         (null? (tg-params coef))
         (null? (tg-params P))
         (integer? dP0)
         (integer? dP)
         (= dP0 dP)
         (let ((sp (try (together coef) (lambda (e) #f))))
           (and sp
                (not (equal? (try (expand (denom sp)) (lambda (e) 0)) 0))))
         (let loop ((l fm0) (specs '()) (ok #t))
           (if (or (not ok) (null? l))
               (and ok
                    (equal? (tg-genus-of fm0 tg-v q)
                            (tg-genus-of specs tg-v q))
                    (tg-pairwise-coprime? specs tg-v))
               (let* ((f0 (car (car l)))
                      (e (cdr (car l)))
                      (dg (tg-poly-deg f0 tg-v))
                      (fs (try (expand (subst pairs f0)) (lambda (er) 'tg-err))))
                 (cond ((or (equal? fs 'tg-err) (< dg 0))
                        (loop (cdr l) specs #f))
                       ((= dg 0)
                        (loop (cdr l) specs
                              (and ok (tg-poly-const-nonzero? fs tg-v))))
                       (else
                        (let ((ds (tg-poly-deg fs tg-v))
                              (gd (try (poly-gcd fs (diff tg-v fs)) (lambda (er) 'err))))
                          (if (and (= ds dg)
                                   (not (equal? gd 'err))
                                   (tg-poly-const-nonzero? gd tg-v))
                              (loop (cdr l) (append specs (list (cons fs e))) ok)
                              (loop (cdr l) specs #f)))))))))))

; (list g P) для k-й специализации; #f — вырожденная структура (берётся следующая)
(define (tg-specialize prep off)
  (let* ((coef (cadr prep))
         (P (caddr prep))
         (q (nth prep 4))
         (ps (tg-param-list prep)))
    (if (null? ps)
        (list (list '* coef (list '^ (expand P) (/ 1 q))) (expand P))
        (let ((q3 (and (= q 3) (tg-q3-specialize prep off))))
          (if q3
              q3
              (let ((pairs (tg-subst-pairs ps off)))
                (if (not (tg-spec-structure-valid? prep pairs))
                    #f
                    (let ((coef2 (try (subst pairs coef) (lambda (e) #f)))
                          (P2 (try (expand (subst pairs P)) (lambda (e) #f))))
                      (and coef2 P2
                           (list (list '* coef2 (list '^ P2 (/ 1 q))) P2))))))))))

; ---------- точность остатка: H = dG, G регулярна в конечных точках ----------

(define (tg-poly-deg p x)
  (let ((d (try (degree (expand p) x) (lambda (e) -1))))
    (if (integer? d) d -1)))

(define (tg-poly-coeffs p x n)
  (map (lambda (k) (try (coeff (expand p) x k) (lambda (e) 0))) (range n)))

; один компонент i: D·E·p' + D·M_i·p = b_i·E; → многочлен p(θ) | #f | 'err
(define (tg-solve-component b Mi D E x)
  (let* ((A (alg-pmul D E))
         (B (alg-pmul D Mi))
         (R (alg-pmul b E))
         (dR (tg-poly-deg R x)))
    (if (< dR 0)
        0
        (let* ((dmax (+ dR 2))
               (nunk (+ dmax 1))
               (degA (tg-poly-deg A x))
               (degB (tg-poly-deg B x))
               (maxdeg (+ nunk (max degA degB) 1))
               (ca (tg-poly-coeffs A x (+ maxdeg 2)))
               (cb (tg-poly-coeffs B x (+ maxdeg 2)))
               (cr (tg-poly-coeffs R x (+ maxdeg 2))))
          (let loop-r ((r 0) (rows '()) (rhs '()))
            (if (>= r maxdeg)
                (let ((sol (try (alg-solve rows rhs) (lambda (e) 'err))))
                  (cond ((equal? sol 'err) 'err)
                        ((not sol) #f)
                        (else
                         (cons '+ (map2 (lambda (c j)
                                          (if (= c 0) 0 (list '* c (list '^ x j))))
                                        sol (range nunk))))))
                (let ((bi (if (< r (length cr)) (nth cr r) 0)))
                  (let loop-j ((j 0) (row '()))
                    (if (>= j nunk)
                        (loop-r (+ r 1) (append rows (list row)) (append rhs (list bi)))
                        (let ((v 0))
                          (when (> j 0)
                            (let ((idx (+ (- r j) 1)))
                              (when (and (>= idx 0) (< idx (length ca)))
                                (set! v (+ v (* j (nth ca idx)))))))
                          (when (and (>= (- r j) 0) (< (- r j) (length cb)))
                            (set! v (+ v (nth cb (- r j)))))
                          (loop-j (+ j 1) (append row (list v)))))))))))))

; G = Σ p_i(x) w_i, w_i = y^i/d_i, w_i'/w_i = M_i/E, H = (Σ b_i w_i)/D.
(define (tg-exact-solve H P n x)
  (let ((nfw (alg-nf-w H P n x)))
    (if (not nfw)
        #f
        (let* ((bw (car nfw))
               (D (cdr nfw))
               (info (alg-basis-info P n x))
               (ds (car info))
               (Q (cadr info))
               (E (caddr info))
               (Pp (diff x P))
               (Ms (map (lambda (i)
                          (let ((d (nth ds i)))
                            (if (= i 0)
                                0
                                (alg-pmul
                                 (expand (list '- (list '* i Pp d)
                                               (list '* n P (diff x d))))
                                 (alg-pquo Q d x)))))
                        (range n))))
          (let loop ((i 0) (gs '()))
            (if (>= i n)
                (let ((G (try (simplify (cons '+ gs)) (lambda (e) #f))))
                  (if (not G)
                      #f
                      (let ((chk (try (alg-der-e G P n x) (lambda (e) #f))))
                        (if (and chk
                                 (equal? (try (simplify (together (list '- chk H)))
                                              (lambda (e) 'err)) 0))
                            G
                            #f))))
                (let ((p (try (tg-solve-component (nth bw i) (nth Ms i) D E x)
                              (lambda (e) 'err))))
                  (if (or (equal? p 'err) (equal? p #f))
                      #f
                      (let ((gi (list '* p (list '/ (list '^ tg-y i) (nth ds i)))))
                        (loop (+ i 1) (if (equal? p 0) gs (cons gi gs))))))))))))

; ---------- обратная подстановка ответа ----------

(define (tg-swap P theta)
  (subst (list (list tg-v theta)) P))

(define (tg-back G P n w x)
  ; y — радикал P(θ)^(1/n); θ -> tg(w/2)
  (let* ((theta (list 'tan (list '/ w 2)))
         (Pth (tg-swap P theta)))
    (subst (list (list tg-y (list '^ Pth (/ 1 n)))
                 (list tg-v theta))
           G)))

(define (tg-answer G P n w x f)
  (let ((F0 (try (tg-back G P n w x) (lambda (e) #f))))
    (and F0 (he-accept F0 f x))))

; ---------- ступень ----------

; результат алгебраического Риша по одной специализации:
; (answer G P n) | 'tg-none | 'tg-unknown
(define (tg-alg-eval g Pn q)
  (let ((sr (try (alg-single-radical g) (lambda (e) #f))))
    (if (not (and sr (polynomial? (car sr) tg-v) (> (cadr sr) 1)))
        'tg-unknown
        (let* ((P (car sr))
               (n (cadr sr))
               (A (try (alg-rad-subst g P n) (lambda (e) #f)))
               (R (and A (try (alg-hermite-reduce A P n tg-v) (lambda (e) #f)))))
          (if (not R)
              'tg-unknown
              (let ((G0 (simplify (car R)))
                    (H (simplify (cadr R))))
                (cond
                 ((equal? H 0) (list 'answer G0 P n))
                 ((equal? (try (alg-holo-finite? H P n tg-v) (lambda (e) 'err)) #t)
                  (let ((ex (try (tg-exact-solve H P n tg-v) (lambda (e) 'err))))
                    (cond ((equal? ex 'err) 'tg-unknown)
                          ((equal? ex 'unknown) 'tg-unknown)
                          ((equal? ex #f) 'tg-none)
                          (else
                           (list 'answer
                                 (try (simplify (list '+ G0 ex)) (lambda (e) (list '+ G0 ex)))
                                 P n)))))
                 (else
                  ; конечные полюсы: q=3 — свой путь (гиперэллиптическая модель, Кантор над K),
                  ; затем прежняя логарифмическая часть Трагера (hypn3 для n=3, gv для n=2)
                  (let ((q3 (if (= n 3)
                                (try (tg-q3-eval H P) (lambda (e) 'unknown))
                                'unknown)))
                    (cond
                      ((equal? q3 'tg-none) 'tg-none)
                      (else
                       (let ((lg (cond ((= n 3)
                                        (try (hypn3-log-part H P tg-v) (lambda (e) 'unknown)))
                                       ((= n 2)
                                        (try (gv-log-part H (expand (list '- (list '^ tg-y 2) P)) tg-v tg-y)
                                             (lambda (e) 'unknown)))
                                       (else 'unknown))))
                         (cond ((equal? lg 'nonelementary) 'tg-none)
                               ((and (list? lg) (equal? (car lg) 'logs))
                                (list 'answer
                                      (simplify (list '+ G0 (if (= n 3)
                                                                (hypn3-logs->expr 0 lg)
                                                                (gv-logs->expr 0 lg))))
                                      P n))
                               (else 'tg-unknown))))))))))))))

(define (tg-finish prep w x f)
  (let* ((q (nth prep 4))
         (no-params? (null? (tg-param-list prep)))
         (P0 (expand (caddr prep))))
    (if no-params?
        (let ((sp (tg-specialize prep 0)))
          (if (not sp)
              #f
              (let ((res (tg-alg-eval (car sp) (cadr sp) q)))
                (cond ((equal? res 'tg-none) 'tg%none)
                      ((and (pair? res) (equal? (car res) 'answer))
                       (tg-answer (cadr res) P0 q w x f))
                      (else #f)))))
        ; (б) сертификат параметрической формы — только если две независимые специализации
        ; сохраняют структуру и обе дают «не точна»; иначе #f
        (let loop ((off 0) (none-count 0))
          (cond ((>= none-count 2) 'tg%none)
                ((>= off 6) #f)
                (else
                 (let ((sp (tg-specialize prep off)))
                   (if (not sp)
                       (loop (+ off 1) none-count)
                       (let ((res (tg-alg-eval (car sp) (cadr sp) q)))
                         (cond ((equal? res 'tg-none)
                                (loop (+ off 1) (+ none-count 1)))
                               ((and (pair? res) (equal? (car res) 'answer))
                                #f)
                               (else
                                (if (= none-count 0)
                                    #f
                                    (loop (+ off 1) none-count)))))))))))))

(define (int-trigalg f x)
  (let ((ad (tg-trig-arg f x)))
    (and ad
         (let* ((w (car ad))
                (slope (cdr ad))
                (prep (tg-prepare f slope tg-v)))
           (and prep
                (equal? (car prep) 'alg)
                (tg-finish prep w x f))))))

(define (int-trigalg-fallback f0 x)
  ; дешёвая проверка структуры ДО int-norm и условий: символьный показатель, x вне тригонометрии,
  ; чужие головы (exp/log/гиперболика) — сразу #f, без входа в шаг и без траты бюджета
  (and (tg-trig-arg f0 x)
       (let ((f (int-norm f0)))
         (and (not (int-ne-proved? f x))
              (tg-trig-arg f x)
              (let ((r (with-step ('int-substitution "Подстановка θ = tg(w/2)"
                                   (int-form f x)
                                   :comment "тригонометрические головы одного линейного аргумента: θ = tg(w/2), подынтегральное — алгебраическая функция над ℚ(θ); алгебраический Эрмит и проверка вычетов/точности остатка"
                                   :after (lambda (v) (if v (int-p v) "")))
                         (let ((rr (call-with-time-limit
                                    (let ((rem (int-task-remaining)))
                                      (if (and rem (< rem int-trigalg-time-limit))
                                          (max rem 1) int-trigalg-time-limit))
                                    (lambda () (int-guard-raw (lambda () (int-trigalg f x)))))))
                           (and (pair? rr) (equal? (car rr) 'ok) (cadr rr))))))
                (cond ((equal? r 'tg%none)
                       (risch::rs-ne-add! (int-norm f) x)
                       #f)
                      ((and r (not (equal? r 'unknown)) (not (int-has-integrate? r))) r)
                      (else #f)))))))

; ---------- RISCH.MIXED: множитель/рациональная часть от x × алгебраическая тригонометрия/гиперболика ----------

(define int-mixed-time-limit 12)

; прогон ступени: mxm-analyze (две независимые специализации) → nonelementary | answer (int-check) | unknown
(define (int-mixed-run f0 f x)
  (let* ((r (try (mxm-analyze f x) (lambda (e) #f)))
         (st (and r (mxm-status r))))
    (cond
      ((not r) 'unknown)
      ((equal? st 'nonelementary) 'nonelementary)
      ((equal? st 'answer)
       (or (try (mxm-checked-answer r f0 x) (lambda (e) #f))
           (try (mxm-checked-answer r f x) (lambda (e) #f))
           'unknown))
      (else 'unknown))))

(define (int-mixed-fallback f0 x)
  ; дешёвая проверка структуры до int-norm; чистая тригонометрия без x снаружи — не этот класс
  (and (mxm-trig-arg f0 x)
       (let ((f (int-norm f0)))
         (and (not (int-ne-proved? f x))
              (mxm-trig-arg f x)
              (let ((r (with-step ('int-substitution "Подстановка θ = tg(w/2) или th(w/2) (смешанный случай: множитель x)"
                                   (int-form f x)
                                   :comment "тригонометрические/гиперболические головы одного линейного аргумента и множитель от x: поле K(t), t = x — логарифмический моном над кривой y^q = P(θ); Эрмит по t, Ротштейн–Трагер по t над K и ограниченное интегрирование в K"
                                   :after (lambda (v) (if v (int-p v) "")))
                         (let ((rr (call-with-time-limit
                                    (let ((rem (int-task-remaining)))
                                      (if (and rem (< rem int-mixed-time-limit))
                                          (max rem 1) int-mixed-time-limit))
                                    (lambda () (int-guard-raw (lambda () (int-mixed-run f0 f x)))))))
                           (and (pair? rr) (equal? (car rr) 'ok) (cadr rr))))))
                (cond ((equal? r 'nonelementary)
                       (risch::rs-ne-add! (int-norm f) x)
                       #f)
                      ((and r (not (equal? r 'unknown)) (not (int-has-integrate? r))) r)
                      (else #f)))))))
