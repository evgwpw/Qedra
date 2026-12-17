; integrate/trigq3-solve.lisp — RISCH.ALG.TRIG.2.6: общий путь q=3 для семейств A–D.
; Ступень int-trigalg после Эрмита получает H dθ на кривой y³ = P(θ), P чётный степени 6.
; Если P = Q(θ²), Q(u) = κ·(u − r2)²·(u − r1) (один двойной и один простой корень — все A–D),
; то замена s = y/(u − r2), u = θ² даёт гиперэллиптическую модель
;   v = θ·(s³ − κ),   v² = (s³ − κ)·(s³·r2 − κ·r1).
; Квадратичный твист w = i·v: w² = −v² = Pw(s); при P(i) = c³ (c ∈ ℚ) точки θ = ±i
; переходят в s_k = s0·ζ₃^k, w = ±w0 (s0 = c/(−1 − r2), w0 = s0³ − κ), все в K = ℚ(√−3).
; Вычеты r_k = −i·A·ζ₃^k; их дивизор δ = −i·A·(E0 + ζ E1 + ζ² E2), E_k = 2(P_k^+ − ∞).
; В разложении по σ: ζ ↦ ζ² ненулевая σ-анти-симметричная компонента E1 − E2 = 2(P_1^+ − P_2^+)
; должна быть не кручением в J(K), иначе δ не может быть K-кратным главного дивизора
; (это даёт сертификат nonelementary); проверка — Кантор над K по паре Мамфорда.
; Если рационального корня у Pw нет или проверка не дала не-кручения — 'unknown.
;
; Законность сертификата по специализации (ответ куратора 2026-12-17): элементарность ⇔
; дивизор вычетов — кручение; у общей формы с кручением кручение сохраняется в хорошей
; специализации (структура кривой та же, tg-spec-structure-valid?), поэтому не-кручение
; в хорошей специализации ⇒ не-кручение (неэлементарность) общей формы. Берутся две
; независимые специализации: A–D — a=r³, b−a=1 (цели -(17+u), -(55+u) и -(129+u), -(251+u)),
; S — пифагоровы (a,b) с (c,d); структура P при этом сохраняется.

(module integrate
  (export tg-q3-specialize tg-q3-eval tq3-rat-cbrt))

; ---------- точный рациональный кубический корень ----------

; целый кубический корень floor(n^(1/3)) для n ≥ 0 (двоичный поиск)
(define (tq3-icbrt n)
  (if (< n 2)
      n
      (let loop ((lo 0) (hi (+ 1 n)))
        (if (<= hi (+ lo 1))
            lo
            (let ((mid (quotient (+ lo hi) 2)))
              (if (<= (* mid mid mid) n)
                  (loop mid hi)
                  (loop lo mid)))))))

; рациональный кубический корень r числа q (r³ = q) или #f
(define (tq3-rat-cbrt q)
  (if (not (and (number? q) (not (equal? q 0))))
      #f
      (let* ((s (if (< q 0) -1 1))
             (aq (abs q))
             (nn (numer aq))
             (dd (denom aq))
             (rn (tq3-icbrt nn))
             (rd (tq3-icbrt dd)))
        (if (and (= (* rn rn rn) nn) (= (* rd rd rd) dd))
            (* s (/ rn rd))
            #f))))

; ---------- K = ℚ(√−3): пары (a b) = a + b·√−3 ----------

(define tq3-dk -3)

; рациональное c → пара
(define (tq3-kp-rat c) (list c 0))

; сумма пар
(define (tq3-kp-add x y) (list (+ (car x) (car y)) (+ (cadr x) (cadr y))))

; разность пар
(define (tq3-kp-sub x y) (list (- (car x) (car y)) (- (cadr x) (cadr y))))

; произведение пар (a+b√d)(c+e√d) = ac + d·be + (ae+bc)√d
(define (tq3-kp-mul x y)
  (list (+ (* (car x) (car y)) (* tq3-dk (cadr x) (cadr y)))
        (+ (* (car x) (cadr y)) (* (cadr x) (car y)))))

; обратная пара (a+b√d)⁻¹ = (a−b√d)/(a²−d·b²); #f при нулевой норме
(define (tq3-kp-inv x)
  (let ((nm (- (* (car x) (car x)) (* tq3-dk (cadr x) (cadr x)))))
    (if (= nm 0) #f (list (/ (car x) nm) (/ (- (cadr x)) nm)))))

; частное пар
(define (tq3-kp-div x y)
  (let ((iy (tq3-kp-inv y)))
    (and iy (tq3-kp-mul x iy))))

; степень пары (n ≥ 0)
(define (tq3-kp-pow x n)
  (let loop ((k 0) (r '(1 0)))
    (if (= k n) r (loop (+ k 1) (tq3-kp-mul r x)))))

; ζ₃ = (−1 + √−3)/2 в K
(define (tq3-zeta-pair) '(-1/2 1/2))

; нулевая ли пара
(define (tq3-kp-zero? x) (and (= (car x) 0) (= (cadr x) 0)))

; ---------- линейное решение для коэффициентов фактора fm0 ----------

; коэффициент при θ^0 и θ^2 чётного квадратичного фактора f от θ (tg-v)
(define (tq3-even-factor-coeffs f)
  (let* ((c0 (try (simplify (subst (list (list tg-v 0)) f)) (lambda (e) #f)))
         (f1 (try (simplify (subst (list (list tg-v 1)) f)) (lambda (e) #f))))
    (if (or (not c0) (not f1))
        #f
        (let ((c2 (try (simplify (list '- f1 c0)) (lambda (e) #f))))
          (and c2 (list c0 c2))))))

; линейное выражение e по переменным ps (длины 2): #f, если не линейно
(define (tq3-linear-form e ps)
  (let* ((p (car ps)) (q (cadr ps))
         (c (try (simplify (subst (list (list p 0) (list q 0)) e)) (lambda (er) #f)))
         (cp (try (simplify (diff p e)) (lambda (er) #f)))
         (cq (try (simplify (diff q e)) (lambda (er) #f))))
    (if (or (not c) (not cp) (not cq)
            (not (equal? (try (simplify (diff p cp)) (lambda (er) 1)) 0))
            (not (equal? (try (simplify (diff q cp)) (lambda (er) 1)) 0))
            (not (equal? (try (simplify (diff p cq)) (lambda (er) 1)) 0))
            (not (equal? (try (simplify (diff q cq)) (lambda (er) 1)) 0)))
        #f
        (let* ((lin (simplify (list '+ c (list '* cp p) (list '* cq q))))
               (df (try (simplify (together (list '- e lin))) (lambda (er) 1))))
          (and (equal? df 0) (list c cp cq))))))

; решить систему из двух линейных форм (L0 L2) = (t0 t2) по двум переменным ps
; L = (свободный_член коэффициент_при_p коэффициент_при_q)
(define (tq3-solve-2 ps l0 l2 t0 t2)
  (let* ((c00 (car l0)) (c0p (cadr l0)) (c0q (caddr l0))
         (c20 (car l2)) (c2p (cadr l2)) (c2q (caddr l2))
         (det (- (* c0p c2q) (* c0q c2p)))
         (rh0 (- t0 c00))
         (rh2 (- t2 c20)))
    (if (= det 0)
        #f
        (let ((vp (/ (- (* rh0 c2q) (* c0q rh2)) det))
              (vq (/ (- (* c0p rh2) (* rh0 c2p)) det)))
          (list (list (car ps) vp) (list (cadr ps) vq))))))

; параметры выражения, кроме θ и y
(define (tq3-params-of e) (tg-params e))

; подобрать пары (имя . значение) для чётных квадратичных факторов fm0 под цель
; -(K+θ²); Ks — список целевых K по числу факторов; остальные параметры — из пула
(define (tq3-geom-pairs fm0 Ks rest-ps off)
  (let* ((quads (filter (lambda (fe)
                          (let ((f (car fe)))
                            (and (= (try (degree (expand f) tg-v) (lambda (e) -1)) 2)
                                 (null? (tg-params (try (simplify (list '- f (subst (list (list tg-v (list '* -1 tg-v))) f))) (lambda (e) 1))))
                                 (let ((vs (tg-params f)))
                                   (and (= (length vs) 2))))))
                        fm0)))
    (if (or (null? quads) (not (= (length quads) (length Ks))))
        #f
        (let loop ((qs quads) (ks Ks) (pairs '()) (ok #t))
          (if (or (not ok) (null? qs))
              (if (not ok)
                  #f
                  (let* ((gps (map car pairs))
                         (rps (filter (lambda (s) (not (member? s gps))) rest-ps))
                         (pool (tg-primes))
                         (off2 (+ (* off (length rps)) 7)))
                    (append (reverse pairs)
                            (map2 (lambda (s i)
                                    (let ((idx (+ off2 i)))
                                      (list s (if (< idx (length pool)) (nth pool idx) (+ 200 idx)))))
                                  rps (range (length rps))))))
              (let* ((f (car (car qs))) (K (car ks))
                     (cf (tq3-even-factor-coeffs f))
                     (ps (tg-params f)))
                (if (or (not cf) (not (= (length ps) 2)))
                    (loop (cdr qs) (cdr ks) pairs #f)
                    (let* ((l0 (tq3-linear-form (car cf) ps))
                           (l2 (tq3-linear-form (cadr cf) ps)))
                      (if (or (not l0) (not l2))
                          (loop (cdr qs) (cdr ks) pairs #f)
                          (let ((sp (tq3-solve-2 ps l0 l2 (- K) -1)))
                            (if sp
                                (loop (cdr qs) (cdr ks) (append pairs sp) ok)
                                (loop (cdr qs) (cdr ks) pairs #f))))))))))))

; семейство A–D узнаётся по fm0: все неквадратичные/не (θ±1) факторы — чётные квадратики
(define (tq3-even-family? prep)
  (let* ((fm0 (nth prep 5))
         (bad (filter (lambda (fe)
                        (let ((f (car fe)))
                          (let ((d (try (degree (expand f) tg-v) (lambda (e) -1))))
                            (cond ((or (not (integer? d)) (< d 0)) #t)
                                  ((= d 0) #f)
                                  ((and (= d 1) (member? f (list (list '+ -1 tg-v) (list '+ 1 tg-v)))) #f)
                                  ((= d 2)
                                   (or (not (null? (tg-params (try (simplify (list '- f (subst (list (list tg-v (list '* -1 tg-v))) f))) (lambda (e) 1)))))
                                       (not (= (length (tg-params f)) 2))))
                                  (else #t)))))
                      fm0)))
    (null? bad)))

; палиндромное семейство S: в fm0 есть квадратичный фактор с θ-членом и двумя параметрами
(define (tq3-s-factor prep)
  (let loop ((fs (nth prep 5)) (res #f))
    (if (or res (null? fs))
        res
        (let* ((f (car (car fs)))
               (d (try (degree (expand f) tg-v) (lambda (e) -1)))
               (ps (tg-params f)))
          (if (and (= d 2) (= (length ps) 2)
                   (not (null? (tg-params (try (simplify (list '- f (subst (list (list tg-v (list '* -1 tg-v))) f))) (lambda (e) 1))))))
              (loop (cdr fs) f)
              (loop (cdr fs) #f))))))

; специализация S: P-фактор c+2dθ+cθ² → (c c1) из цели, (a,b) — пифагорова пара,
; f — параметр, делящий знаменатель coef (наклон аргумента)
(define (tq3-s-pairs prep off)
  (let* ((f (tq3-s-factor prep))
         (ps (tg-params f)))
    (if (not (and f (= (length ps) 2)))
        #f
        (let* ((c0 (try (simplify (subst (list (list tg-v 0)) f)) (lambda (e) #f)))
               (c1 (try (simplify (subst (list (list tg-v 0)) (diff tg-v f))) (lambda (e) #f)))
               (l0 (and c0 (tq3-linear-form c0 ps)))
               (l1 (and c1 (tq3-linear-form c1 ps)))
               (ct (if (= off 0) 4 9))
               (c1t (if (= off 0) 10 34))
               (sp (and l0 l1 (tq3-solve-2 ps l0 l1 ct c1t))))
          (if (not sp)
              #f
              (let* ((allps (tg-param-list prep))
                     (comp (filter (lambda (s) (not (member? s ps))) allps))
                     (den (try (denom (together (cadr prep))) (lambda (e) #f)))
                     (slope (and den
                                 (let loop ((cs comp))
                                   (if (null? cs) #f
                                       (let ((z (try (simplify (subst (list (list (car cs) 0)) den)) (lambda (e) 1))))
                                         (if (equal? z 0) (car cs) (loop (cdr cs))))))))
                     (abps (filter (lambda (s) (not (equal? s slope))) comp))
                     (ab (if (= off 0) '(3 5) '(8 17)))
                     (fv (if (= off 0) 5 7)))
                (if (or (not slope) (not (= (length abps) 2)))
                    #f
                    (append sp
                            (list (list (car abps) (car ab)) (list (cadr abps) (cadr ab)))
                            (list (list slope fv))))))))))

; специализация q=3: A–D (чётные P) или S (палиндромные); вернуть (g P) или #f
(define (tg-q3-specialize prep off)
  (if (not (= (nth prep 4) 3))
      #f
      (let* ((coef (cadr prep)) (P (caddr prep))
             (pairs (cond ((tq3-even-family? prep)
                           (let* ((fm0 (nth prep 5))
                                  (ps (tg-param-list prep))
                                  (quads (filter (lambda (fe)
                                                   (let ((f (car fe)))
                                                     (and (= (try (degree (expand f) tg-v) (lambda (e) -1)) 2)
                                                          (null? (tg-params (try (simplify (list '- f (subst (list (list tg-v (list '* -1 tg-v))) f))) (lambda (e) 1))))
                                                          (= (length (tg-params f)) 2))))
                                                 fm0))
                                  (nq (length quads))
                                  (Ks (cond ((= nq 1) (if (= off 0) '(17) '(55)))
                                            ((= nq 2) (if (= off 0) '(17 55) '(129 251)))
                                            (else '()))))
                             (and (pair? Ks) (tq3-geom-pairs fm0 Ks ps off))))
                          ((tq3-s-factor prep) (tq3-s-pairs prep off))
                          (else #f))))
        (if (not pairs)
            #f
            (if (not (tg-spec-structure-valid? prep pairs))
                #f
                (let ((coef2 (try (subst pairs coef) (lambda (e) #f)))
                      (P2 (try (expand (subst pairs P)) (lambda (e) #f))))
                  (and coef2 P2
                       (list (list '* coef2 (list '^ P2 1/3)) P2))))))))

; ---------- модель и точки для H, P ----------

; коэффициенты Q(u) = P(θ), u = θ² (только чётные степени θ); #f, если P не чётен/не степени 6
(define (tq3-Q-coeffs P)
  (let ((pl (try (ib-poly-parse P tg-v) (lambda (e) #f))))
    (if (or (not (pair? pl)) (not (= (length pl) 7)))
        #f
        (let ((odd (filter (lambda (i) (not (= (nth pl i) 0))) '(1 3 5))))
          (if (pair? odd)
              #f
              (list (nth pl 0) (nth pl 2) (nth pl 4) (nth pl 6)))))))

; разложить Q(u) = κ(u−r2)²(u−r1): вернуть (κ r2 r1) или #f
(define (tq3-Q-double-root Qc)
  (let ((q (ib-p-trim Qc)))
    (if (not (= (ib-p-deg q) 3))
        #f
        (let* ((dq (dv-p-deriv q))
               (gg (try (car (ib-p-egcd q dq)) (lambda (e) #f))))
          (if (or (not gg) (not (= (ib-p-deg gg) 1)))
              #f
              (let* ((c0 (car gg))
                     (c1 (cadr gg))
                     (r2 (/ (- c0) c1))
                     (lin (list (- r2) 1))
                     (dv1 (try (ib-p-divmod q lin) (lambda (e) #f))))
                (if (or (not dv1) (not (ib-p-zero? (cadr dv1))))
                    #f
                    (let* ((q1 (car dv1))
                           (dv2 (try (ib-p-divmod q1 lin) (lambda (e) #f))))
                      (if (or (not dv2) (not (ib-p-zero? (cadr dv2))))
                          #f
                          (let* ((q2 (car dv2))
                                 (a0 (car q2))
                                 (a1 (cadr q2)))
                            (if (or (not (= (ib-p-deg q2) 1)) (= a1 0))
                                #f
                                (list (nth q 3) r2 (/ (- a0) a1)))))))))))))

; умножение 4-кортежа (a b c d) = (a+bi)+(c+di)ζ на ζ: (A+Bζ)ζ = −B + (A−B)ζ
(define (tq3-el4-mul-zeta e)
  (list (- (nth e 2)) (- (nth e 3))
        (- (nth e 0) (nth e 2)) (- (nth e 1) (nth e 3))))

; вычеты r_k соответствуют ζ^k·r0 (порядок k=0,1,2) или #f; возвращает A (r0=(0,-A,0,0))
(define (tq3-residues-pattern ri)
  (if (or (not (pair? ri)) (not (= (length ri) 3)))
      #f
      (let ((r0 (car ri)))
        (if (or (not (list? r0)) (not (= (length r0) 4))
                (not (= (nth r0 0) 0)) (not (= (nth r0 2) 0))
                (not (= (nth r0 3) 0)) (= (nth r0 1) 0))
            #f
            (let loop ((ks '(0 1 2)) (cur r0) (ok #t))
              (if (or (not ok) (null? ks))
                  (if ok (- (nth r0 1)) #f)
                  (let ((rk (nth ri (car ks))))
                    (loop (cdr ks) (tq3-el4-mul-zeta cur)
                          (and (equal? rk cur))))))))))

; ---------- редукция пары Мамфорда над K по модулю простого p (√d ↦ s) ----------

; элемент K-пары (a b) → 𝔽_p: a + b·s mod p; #f при знаменателе, кратном p
(define (tq3-kp-mod-p x p s)
  (try (modulo (+ (cn-in p (car x)) (* (cn-in p (cadr x)) s)) p) (lambda (e) #f)))

; пара Мамфорда (u v) над K → (u v) над 𝔽_p или #f
(define (tq3-mumford-mod-p D p s)
  (let ((u (map (lambda (c) (tq3-kp-mod-p c p s)) (car D)))
        (v (map (lambda (c) (tq3-kp-mod-p c p s)) (cadr D))))
    (if (or (member? #f u) (member? #f v))
        #f
        (try (list (cn-trim u) (cn-trim v)) (lambda (e) #f)))))

; (p m s bads) — как cn-k-first-order, но для пары Мамфорда D над K
(define (tq3-k-first-order P x C D d B)
  (let loop ((p 3) (tried 0) (bads '()))
    (cond ((or (> p 200) (>= tried cn-k-primes)) (if (null? bads) #f (list 'none-small (reverse bads))))
          ((not (and (not (= 0 (modulo d p))) (= 1 (jacobi d p)) (equal? (hyp-good-prime? P x p) #t)))
           (loop (next-prime p) tried bads))
          (else
           (let* ((s (sqrtmod (modulo d p) p))
                  (Cp (try (cantor-curve-mod-p C p) (lambda (e) #f)))
                  (Dp (and Cp (tq3-mumford-mod-p D p s))))
             (cond
               ((not (and Cp Dp)) (loop (next-prime p) tried bads))
               (B (let ((BD (try (cn-mul-raw Cp B Dp) (lambda (e) #f))))
                    (cond ((not BD) (loop (next-prime p) tried bads))
                          ((not (cn-zero-raw? BD)) (list 'bound p s))
                          (else (list p (cn-ord-from-multiple Cp Dp B) s '())))))
               (else
                (let ((m (try (cantor-order-upto Cp Dp cn-k-search) (lambda (e) #f))))
                  (if m
                      (list p m s (reverse bads))
                      (loop (next-prime p) (+ tried 1) (cons (list p s) bads)))))))))))

; проверить m·D ≠ 0 по модулю других расщеплённых хороших q (не-кручение) или 'unknown
(define (tq3-k-other-primes P x C D d p m)
  (let loop ((q (next-prime p)) (cnt 0))
    (cond
      ((or (>= cnt cn-check-primes) (> q 300)) 'unknown)
      ((not (and (not (= 0 (modulo d q))) (= 1 (jacobi d q))
                 (equal? (hyp-good-prime? P x q) #t)))
       (loop (next-prime q) cnt))
      (else
       (let* ((sq (sqrtmod (modulo d q) q))
              (Cq (try (cantor-curve-mod-p C q) (lambda (e) #f)))
              (Dq (and Cq (tq3-mumford-mod-p D q sq))))
         (if (not (and Cq Dq))
             (loop (next-prime q) cnt)
             (let ((mq (try (cn-mul-raw Cq m Dq) (lambda (e) #f))))
               (if (and mq (not (cn-zero-raw? mq)))
                   'non-torsion
                   (loop (next-prime q) (+ cnt 1))))))))))

; проверка не-кручения пары Мамфорда D над K = ℚ(√d) (аналог cn-torsion-core-k)
(define (tq3-torsion-mumford-k P x D d)
  (let* ((C (try (cantor-curve P x) (lambda (e) #f)))   ; базовая кривая над ℚ для редукций
         (CK (try (cn-curve-k P x d) (lambda (e) #f)))  ; кривая над K для точной проверки
         (g (cn-genus-odd P x))
         (po (and C CK (>= g 2) (tq3-k-first-order P x C D d #f))))
    (cond
      ((or (not po) (equal? (car po) 'none-small) (equal? (car po) 'bound)) 'unknown)
      ((pair? (nth po 3)) 'non-torsion)
      (else
       (let* ((p (nth po 0)) (m (nth po 1)) (oth (tq3-k-other-primes P x C D d p m)))
         (cond
           ((equal? oth 'non-torsion) 'non-torsion)
           ((> (* m g) cn-k-exact-work) 'unknown)
           (else
            (let ((mD (try (cn-mul-raw CK m D) (lambda (e) #f))))
              (cond ((not mD) 'unknown)
                    ((cn-zero-raw? mD) 'torsion)
                    (else 'non-torsion))))))))))

; ---------- главная проверка q=3 для H, P ----------

; модель степени 5, точки K и проверка не-кручения компоненты E1 − E2
(define (tq3-model-check Pw sr s0 w0)
  (let* ((Pw_expr (ib-poly->expr Pw 's))
         (P5_expr (try
                   (simplify (expand (list '* (list '^ 'z 6)
                                          (subst (list (list 's (list '+ sr (list '/ 1 'z)))) Pw_expr))))
                   (lambda (e) #f)))
         (pl (and P5_expr (try (ib-poly-parse P5_expr 'z) (lambda (e) #f))))
         (CK (and pl (= (length pl) 6)
                  (try (cn-curve-k P5_expr 'z tq3-dk) (lambda (e) #f)))))
    (if (not CK)
        'unknown
        (let* ((zeta (tq3-zeta-pair))
               (E (lambda (k)
                    (let* ((sk (tq3-kp-mul (tq3-kp-rat s0) (tq3-kp-pow zeta k)))
                           (zk (tq3-kp-inv (tq3-kp-sub sk (tq3-kp-rat sr))))
                           (Wk (and zk (tq3-kp-mul (tq3-kp-rat w0) (tq3-kp-pow zk 3)))))
                      (and zk Wk
                           (let ((pk (list (list (list (- (car zk)) (- (cadr zk))) '(1 0))
                                           (list Wk))))
                             (cn-add-raw CK pk pk))))))
               (E1 (E 1))
               (E2 (E 2)))
          (if (or (not E1) (not E2))
              'unknown
              (let ((D (cn-add-raw CK E1 (cn-neg-raw CK E2))))
                (let ((res (try (tq3-torsion-mumford-k P5_expr 'z D tq3-dk)
                                (lambda (e) 'unknown))))
                  (cond ((equal? res 'non-torsion) 'tg-none)
                        ((equal? res 'torsion) 'torsion)
                        (else 'unknown)))))))))

; ---------- палиндромное семейство S: вычеты в рациональных полюсах и Кантор ----------

; разбор H = N/D (через together)
(define (tq3-nd H)
  (let ((u (try (together H) (lambda (e) #f))))
    (and u (cons (try (expand (numer u)) (lambda (e) (numer u)))
                 (try (expand (denom u)) (lambda (e) (denom u)))))))

; значение многочлена от θ (список коэффициентов по возрастанию) в рациональной точке r
(define (tq3-peval-rat cs r)
  (let loop ((rest (reverse cs)) (acc 0))
    (if (null? rest) acc (loop (cdr rest) (+ (* acc r) (car rest))))))

; значение многочлена от y (рациональные коэффициенты) в элементе K
(define (tq3-peval-k cs x)
  (let loop ((rest (reverse cs)) (acc '(0 0)))
    (if (null? rest) acc
        (loop (cdr rest) (tq3-kp-add (tq3-kp-mul acc x) (tq3-kp-rat (car rest)))))))

; вычеты H dθ при θ = r (рациональная точка) по ветвям y_k = c·ζ^k, c³=P(r)
(define (tq3-res-rational N D dDx dDy Pprime P r)
  (let* ((pp (try (ib-poly-parse (expand P) tg-v) (lambda (e) #f)))
         (Pr (and pp (tq3-peval-rat pp r)))
         (c (and Pr (tq3-rat-cbrt Pr)))
         (Nr (and c (try (ib-poly-parse (expand (subst (list (list tg-v r)) N)) 'y) (lambda (e) #f))))
         (Dxr (and c (try (ib-poly-parse (expand (subst (list (list tg-v r)) dDx)) 'y) (lambda (e) #f))))
         (Dyr (and c (try (ib-poly-parse (expand (subst (list (list tg-v r)) dDy)) 'y) (lambda (e) #f))))
         (Ppr (and c (try (ib-poly-parse (expand (subst (list (list tg-v r)) Pprime)) 'y) (lambda (e) #f))))
         (Ppr0 (and Ppr (car Ppr))))
    (if (or (not c) (not Nr) (not Dxr) (not Dyr) (not Ppr0))
        'unknown
        (let ((zeta (tq3-zeta-pair)))
          (let loop ((ks '(0 1 2)) (acc '()))
            (if (null? ks)
                (reverse acc)
                (let* ((yk (tq3-kp-mul (tq3-kp-rat c) (tq3-kp-pow zeta (car ks))))
                       (Nu (tq3-peval-k Nr yk))
                       (Dx (tq3-peval-k Dxr yk))
                       (Dy (tq3-peval-k Dyr yk))
                       (yk2 (tq3-kp-mul yk yk))
                       (den (list (* 3 (car yk2)) (* 3 (cadr yk2))))
                       (iv (tq3-kp-inv den)))
                  (if (not iv)
                      'unknown
                      (let* ((yp (tq3-kp-mul (tq3-kp-rat Ppr0) iv))
                             (der (tq3-kp-add Dx (tq3-kp-mul Dy yp)))
                             (id (if (tq3-kp-zero? der) #f (tq3-kp-inv der))))
                        (if (not id)
                            'unknown
                            (loop (cdr ks) (cons (tq3-kp-mul Nu id) acc))))))))))))

; настоящие простые линейные полюсы: линейные множители знаменателя, взаимно простые с P
(define (tq3-genuine-linear-roots D P)
  (let ((fs (try (factor-list (expand D)) (lambda (e) #f))))
    (if (not (pair? fs))
        'unknown
        (let loop ((l fs) (prts '()))
          (if (null? l)
              prts
              (let ((pe (car l)))
                (if (and (pair? pe) (= (length pe) 2) (integer? (cadr pe)) (= (cadr pe) 1))
                    (let* ((f (car pe))
                           (pl (try (ib-poly-parse f tg-v) (lambda (e) #f))))
                      (if (and pl (= (length pl) 2) (not (= (cadr pl) 0))
                               (let ((g (try (poly-gcd f P) (lambda (e) 'err))))
                                 (and (not (equal? g 'err))
                                      (= 0 (try (degree (expand g) tg-v) (lambda (e) -1))))))
                          (loop (cdr l) (cons (/ (- (car pl)) (cadr pl)) prts))
                          (loop (cdr l) prts)))
                    (loop (cdr l) prts))))))))

; коэффициенты P = (c+2dθ+cθ²)(1+θ²)²: вернуть (c . d) или #f
(define (tq3-s-coeffs P)
  (let ((pl (try (ib-poly-parse P tg-v) (lambda (e) #f))))
    (if (or (not (pair? pl)) (not (= (length pl) 7)))
        #f
        (if (and (= (nth pl 0) (nth pl 6))
                 (= (nth pl 1) (nth pl 5))
                 (= (nth pl 2) (nth pl 4))
                 (= (nth pl 2) (* 3 (nth pl 0)))
                 (= (nth pl 3) (* 2 (nth pl 1))))
            (cons (nth pl 0) (/ (nth pl 1) 2))
            #f))))

; НОК знаменателей рациональных весов
(define (tq3-lcm-denoms ws)
  (foldl (lambda (acc w)
           (let ((d (denom w)))
             (if (= acc 0) d (quotient (* acc d) (gcd acc d)))))
         0 ws))

; точка модели S (в нечётной модели z) для полюса r и ветви k; 'unknown или пара Мамфорда
(define (tq3-s-point P sr dP r k zeta pp)
  (let* ((Pr (tq3-peval-rat pp r))
         (cr (tq3-rat-cbrt Pr)))
    (if (not cr)
        'unknown
        (let* ((s0 (/ cr (+ (* r r) 1)))
               (V0 (/ (* dP (- (* r r) 1)) (+ (* r r) 1)))
               (sk (tq3-kp-mul (tq3-kp-rat s0) (tq3-kp-pow zeta k)))
               (zk (tq3-kp-inv (tq3-kp-sub sk (tq3-kp-rat sr))))
               (Wk (and zk (tq3-kp-mul (tq3-kp-rat V0) (tq3-kp-pow zk 3)))))
          (if (not (and zk Wk))
              'unknown
              (list (list (list (- (car zk)) (- (cadr zk))) '(1 0)) (list Wk)))))))

; список 6 точек модели S (2 полюса × 3 ветви) или 'unknown
(define (tq3-s-points P sr dP prts)
  (let ((pp (try (ib-poly-parse (expand P) tg-v) (lambda (e) #f)))
        (zeta (tq3-zeta-pair)))
    (if (not pp)
        'unknown
        (let loop ((rs prts) (acc '()))
          (if (null? rs)
              (reverse acc)
              (let loopk ((ks '(0 1 2)) (a acc))
                (if (null? ks)
                    (loop (cdr rs) a)
                    (let ((pt (tq3-s-point P sr dP (car rs) (car ks) zeta pp)))
                      (if (equal? pt 'unknown)
                          'unknown
                          (loopk (cdr ks) (cons pt a)))))))))))

; проверить одну ℚ-компоненту весов w на точках points: 'zero | 'tg-none | 'torsion | 'unknown
(define (tq3-s-check-comp CK P5_e points w)
  (if (every? (lambda (x) (= x 0)) w)
      'zero
      (let ((m (tq3-lcm-denoms w)))
        (if (= m 0)
            'unknown
            (let ((ns (map (lambda (x) (* x m)) w)))
              (if (or (not (every? integer? ns)) (not (= (apply + ns) 0)))
                  'unknown
                  ; сокращаем общий целый множитель: класс дивизора с точностью до кратного
                  (let* ((gg (foldl (lambda (a x) (if (= x 0) a (gcd a (abs x)))) 0 ns))
                         (ns1 (if (> gg 1) (map (lambda (x) (quotient x gg)) ns) ns))
                         (Dmu (foldl (lambda (acc pr)
                                       (if (= (cdr pr) 0) acc
                                           (cn-add-raw CK acc (cn-mul-raw CK (cdr pr) (car pr)))))
                                     (cn-zero-of (cn-p CK))
                                     (map2 cons points ns1))))
                    (if (cn-zero-raw? Dmu)
                        'zero
                        (let ((tr (try (tq3-torsion-mumford-k P5_e 'z Dmu tq3-dk)
                                       (lambda (e) 'unknown))))
                          (cond ((equal? tr 'non-torsion) 'tg-none)
                                ((equal? tr 'torsion) 'torsion)
                                (else 'unknown)))))))))))

; проверка S: 'tg-none (неэлементарно), 'torsion или 'unknown
(define (tg-q3-s-eval H P)
  (let* ((nd (tq3-nd H))
         (sd (tq3-s-coeffs P)))
    (if (or (not nd) (not sd))
        'unknown
        (let* ((N (car nd)) (D (cdr nd))
               (cP (car sd)) (dP (cdr sd))
               (prts (try (tq3-genuine-linear-roots D P) (lambda (e) 'unknown)))
               (dDx (try (diff tg-v D) (lambda (e) #f)))
               (dDy (try (diff 'y D) (lambda (e) #f)))
               (Pprime (try (diff tg-v P) (lambda (e) #f))))
          (if (or (not (pair? prts)) (not (= (length prts) 2)) (not (and dDx dDy Pprime)))
              'unknown
              (let ((res (map (lambda (r) (tq3-res-rational N D dDx dDy Pprime P r)) prts)))
                (if (or (equal? res 'unknown) (member? 'unknown res))
                    'unknown
                    ; M_s(s) = (d²−c²) + 2c·s³ − s⁶
                    (let* ((Ms (list (- (* dP dP) (* cP cP)) 0 0 (* 2 cP) 0 0 -1))
                           (sr (or (tq3-rat-cbrt (+ cP dP)) (tq3-rat-cbrt (- cP dP)))))
                      (if (not sr)
                          'unknown
                          (let* ((Ms_e (ib-poly->expr Ms 's))
                                 (P5_e (try
                                        (simplify (expand (list '* (list '^ 'z 6)
                                                               (subst (list (list 's (list '+ sr (list '/ 1 'z)))) Ms_e))))
                                        (lambda (e) #f)))
                                 (pl (and P5_e (try (ib-poly-parse P5_e 'z) (lambda (e) #f))))
                                 (CK (and pl (= (length pl) 6)
                                          (try (cn-curve-k P5_e 'z tq3-dk) (lambda (e) #f)))))
                            (if (not CK)
                                'unknown
                                (let* ((points (tq3-s-points P sr dP prts))
                                       (resflat (apply append res)))
                                  (if (or (equal? points 'unknown) (member? 'unknown (map car points)))
                                      'unknown
                                      (let* ((w0 (map (lambda (rr) (+ (car rr) (cadr rr))) resflat))
                                             (w1 (map (lambda (rr) (* 2 (cadr rr))) resflat)))
                                        (if (or (not (= (apply + w0) 0)) (not (= (apply + w1) 0)))
                                            'unknown
                                            (let ((r0 (tq3-s-check-comp CK P5_e points w0))
                                                  (r1 (tq3-s-check-comp CK P5_e points w1)))
                                              (cond ((or (equal? r0 'tg-none) (equal? r1 'tg-none)) 'tg-none)
                                                    ((or (equal? r0 'torsion) (equal? r1 'torsion)) 'torsion)
                                                    ((and (equal? r0 'zero) (equal? r1 'zero)) 'torsion)
                                                    (else 'unknown))))))))))))))))))

; вернуть 'tg-none (доказано неэлементарно), 'torsion (кручение — нужны logs) или 'unknown
(define (tg-q3-eval H P)
  (let* ((Qc (tq3-Q-coeffs P)))
    (if (not Qc)
        (tg-q3-s-eval H P)
        (let ((dr (try (tq3-Q-double-root Qc) (lambda (e) #f))))
          (if (not dr)
              'unknown
              (let* ((kappa (car dr)) (r2 (cadr dr)) (r1 (caddr dr))
                     (P_i (let loop ((cs (reverse Qc)) (acc 0))
                            (if (null? cs) acc (loop (cdr cs) (+ (* acc -1) (car cs))))))
                     (c (tq3-rat-cbrt P_i))
                     (ri (try (tq3-residues-i H P tg-v) (lambda (e) 'unknown))))
                (cond
                  ((or (not c) (= (+ 1 r2) 0)) 'unknown)
                  ((or (equal? ri 'unknown) (not (pair? ri))) 'unknown)
                  (else
                   (let ((A (tq3-residues-pattern ri)))
                     (if (not A)
                         'unknown
                         (let* ((s0 (/ c (- (- 1) r2)))   ; s0 = c/(−1 − r2)
                                (R (* s0 s0 s0))
                                (w0 (- R kappa))
                                ; рациональный корень Pw: s³ = κ или s³ = κ·r1/r2
                                (sr1 (tq3-rat-cbrt kappa))
                                (sr2 (if (and (not sr1) (not (= r2 0)))
                                         (tq3-rat-cbrt (/ (* kappa r1) r2))
                                         #f))
                                (sr (or sr1 sr2)))
                           (if (not sr)
                               'unknown
                               (let ((Pw (list (- (* kappa kappa r1)) 0 0
                                               (* kappa (+ r1 r2)) 0 0 (- r2))))
                                 (tq3-model-check Pw sr s0 w0))))))))))))))
