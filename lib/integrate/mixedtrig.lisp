; mixedtrig.lisp — RISCH.MIXED: производственная подготовка смешанной задачи
; «множитель от x × алгебраическая функция тригонометрии/гиперболики» (класс trig-x / hyp-x).
;
; Перенесено из исследовательского зонда research/risch/mixed-m3-zond.lisp с префиксом mxm-:
; подстановка θ = tg(w/2) (тригонометрия) или θ = th(w/2) (гиперболика), x → t = mxl-t,
; умножение на dx/dθ, разделение на t-часть и θ-часть, приведение θ-части к одному радикалу
; coef(θ)·y (y^q = P(θ)), затем высоты M1–M3 из mixedlog.lisp: Эрмит по t, критерий вычетов
; Ротштейна–Трагера, многочленная часть по t (ограниченное интегрирование в K).
;
; Строгость: разбор идёт на двух независимых числовых специализациях параметров (пулы простых
; off=0 и off=10). Статус 'nonelementary ставится только при совпадении статусов обеих
; специализаций; при расхождении — 'unknown. 'outside — когда радикал/коэффициент P или kc
; зависит от t (задача 4.7.7/916: подкоренное x³ + 3 sin(a+bx) не является кривой над K).
; Встройка в каскад — int-mixed-fallback в trigalg.lisp (rs-ne-add!, int-guard, таблица условий);
; здесь эти побочные действия не выполняются.
; Внутренние имена: mxm-.

(module integrate)

; ---------- применимость (дешёвая проверка до int-norm) ----------

(define (mxm-trig-head? h) (member? h '(sin cos tan cot sec csc)))
(define (mxm-hyp-head? h) (member? h '(sinh cosh tanh coth sech csch)))
(define (mxm-head? h) (or (mxm-trig-head? h) (mxm-hyp-head? h)))

; каркас: + − * / ^ sqrt и тригонометрические/гиперболические головы; чужие головы (exp/log/…) → #f
(define (mxm-frame? e)
  (cond ((not (pair? e)) #t)
        ((mxm-head? (car e)) (and (= (length e) 2) (mxm-frame? (cadr e))))
        ((member? (car e) '(+ - * / ^ sqrt)) (every? mxm-frame? (cdr e)))
        (else #f)))

; показатели степеней числовые (символьный показатель — не наш класс)
(define (mxm-exponents-numeric? e)
  (cond ((not (pair? e)) #t)
        ((and (equal? (car e) '^) (= (length e) 3))
         (and (number? (caddr e)) (mxm-exponents-numeric? (cadr e))))
        (else (every? mxm-exponents-numeric? (cdr e)))))

; головы sin/cos/… (унарные) в выражении
(define (mxm-nodes e)
  (cond ((not (pair? e)) '())
        ((and (mxm-head? (car e)) (= (length e) 2)) (list e))
        (else (append-map mxm-nodes (cdr e)))))

; x встречается вне аргументов тригонометрии/гиперболики (множитель уровня t есть)
(define (mxm-x-outside? e x)
  (cond ((equal? e x) #t)
        ((not (pair? e)) #f)
        ((mxm-head? (car e)) #f)
        (else (any? (lambda (a) (mxm-x-outside? a x)) (cdr e)))))

; (mxm-trig-arg e x) → #t/#f: применима ли смешанная модель K(t).
; Нужны: допустимый каркас (только + − * / ^ sqrt и тригонометрические/гиперболические
; головы, чужие головы exp/log — #f), хотя бы одна тригонометрическая ИЛИ гиперболическая
; голова (все одного типа) с одним и тем же линейным аргументом w = c + d·x (d ≠ 0),
; x встречается вне этих голов (множитель уровня t). Чистая тригонометрия без x снаружи — #f.
(define (mxm-trig-arg e x)
  (and (mxm-frame? e)
       (mxm-exponents-numeric? e)
       (mxm-x-outside? e x)
       (let ((nodes (mxm-nodes e)))
         (and (pair? nodes)
              (let* ((w (cadr (car nodes)))
                     (d (tg-linear-slope w x))
                     (trig? (any? (lambda (nd) (mxm-trig-head? (car nd))) nodes))
                     (hyp? (any? (lambda (nd) (mxm-hyp-head? (car nd))) nodes)))
                (and d
                     (not (and trig? hyp?))
                     (every? (lambda (nd)
                               (and (= (length nd) 2)
                                    (equal? (try (simplify (list '- (cadr nd) w))
                                                 (lambda (er) 'err))
                                            0)))
                             nodes)))))))

; ---------- параметры, специализация, подстановка θ = tg(w/2) / th(w/2) ----------

; все символы выражения, кроме голов (как в зонде)
(define (mxm-syms e acc)
  (cond ((symbol? e) (if (member? e acc) acc (cons e acc)))
        ((pair? e) (let loop ((l (cdr e)) (a acc))
                     (if (null? l) a (loop (cdr l) (mxm-syms (car l) a)))))
        (else acc)))

; пул простых для числовой специализации параметров (два независимых блока: off=0 и off=10)
(define (mxm-primes)
  '(2 3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71
    73 79 83 89 97 101 103 107 109 113 127 131 137 139 149 151 157 163 167 173
    179 181 191 193 197 199 211 223 227 229))

; параметры выражения: все символы, кроме x, %i, pi, e (сортированы по имени)
(define (mxm-params e x)
  (let ((ps (filter (lambda (s)
                      (and (not (equal? s x))
                           (not (member? s '(%i pi e)))))
                    (mxm-syms e '()))))
    (if (null? ps)
        '()
        (sort ps (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))))

; пары (символ . простое) для специализации off: блоки простых не пересекаются
(define (mxm-subst-pairs ps off)
  (let ((pool (mxm-primes))
        (n (length ps)))
    (map2 (lambda (s i)
            (let ((idx (+ (* off n) i)))
              (list s (if (< idx (length pool)) (nth pool idx) (+ 200 idx)))))
          ps (range n))))

; замена голов и x → t; y — радикал P(θ)^(1/q), θ — переменная tg-v
(define (mxm-subst-all e x v kind)
  (cond ((not (pair? e))
         (cond ((equal? e x) mxl-t) (else e)))
        ((and (mxm-trig-head? (car e)) (= (length e) 2))
         (let ((h (car e)))
           (cond ((equal? h 'sin) (list '/ (list '* 2 v) (list '+ 1 (list '^ v 2))))
                 ((equal? h 'cos) (list '/ (list '- 1 (list '^ v 2)) (list '+ 1 (list '^ v 2))))
                 ((equal? h 'tan) (list '/ (list '* 2 v) (list '- 1 (list '^ v 2))))
                 ((equal? h 'cot) (list '/ (list '- 1 (list '^ v 2)) (list '* 2 v)))
                 ((equal? h 'sec) (list '/ (list '+ 1 (list '^ v 2)) (list '- 1 (list '^ v 2))))
                 (else (list '/ (list '+ 1 (list '^ v 2)) (list '* 2 v))))))
        ((and (mxm-hyp-head? (car e)) (= (length e) 2))
         (let ((h (car e)))
           (cond ((equal? h 'sinh) (list '/ (list '* 2 v) (list '- 1 (list '^ v 2))))
                 ((equal? h 'cosh) (list '/ (list '+ 1 (list '^ v 2)) (list '- 1 (list '^ v 2))))
                 ((equal? h 'tanh) (list '/ (list '* 2 v) (list '+ 1 (list '^ v 2))))
                 ((equal? h 'coth) (list '/ (list '+ 1 (list '^ v 2)) (list '* 2 v)))
                 ((equal? h 'sech) (list '/ (list '- 1 (list '^ v 2)) (list '+ 1 (list '^ v 2))))
                 (else (list '/ (list '- 1 (list '^ v 2)) (list '* 2 v))))))
        ((and (equal? (car e) 'sqrt) (= (length e) 2))
         (list '^ (mxm-subst-all (cadr e) x v kind) 1/2))
        (else (cons (car e) (map (lambda (a) (mxm-subst-all a x v kind)) (cdr e))))))

; разделение выражения на t-часть и θ-часть (как в зонде): (tpart . thpart)
(define (mxm-split-t e theta)
  (cond ((not (pair? e)) (if (equal? e theta) (cons 1 e) (cons e 1)))
        ((equal? (car e) '*)
         (foldl (lambda (acc a)
                  (let ((sa (mxm-split-t a theta)))
                    (cons (simplify (list '* (car acc) (car sa)))
                          (simplify (list '* (cdr acc) (cdr sa))))))
                (cons 1 1) (cdr e)))
        ((and (equal? (car e) '/) (= (length e) 3))
         (let ((sa (mxm-split-t (cadr e) theta))
               (sb (mxm-split-t (caddr e) theta)))
           (cons (simplify (list '/ (car sa) (car sb)))
                 (simplify (list '/ (cdr sa) (cdr sb))))))
        ((or (equal? (car e) '^) (equal? (car e) 'sqrt))
         (if (contains-sym? e theta) (cons 1 e) (cons e 1)))
        ((and (equal? (car e) '-) (= (length e) 2))
         (let ((sa (mxm-split-t (cadr e) theta)))
           (cons (simplify (list '- (car sa))) (simplify (list '- (cdr sa))))))
        (else (if (contains-sym? e theta) (cons 1 e) (cons e 1)))))

; ---------- структура результата (alist) ----------

(define (mxm-mk status reason fields)
  (append (list (cons 'status status) (cons 'reason reason)) fields))

; поле результата по ключу (или #f)
(define (mxm-get r k)
  (if (and (pair? r) (list? r))
      (let ((p (assoc k r))) (if p (cdr p) #f))
      #f))

(define (mxm-status r) (mxm-get r 'status))

; ---------- разбор на одной специализации параметров ----------

; ветка «нет полюса по t»: многочленная часть mxl-poly-part и проверка её производной
(define (mxm-poly-branch base2 Nt kc Dp)
  (let* ((Nt2 (map mxl-knorm Nt))
         (Np2 (mxl-pscale Nt2 kc))
         (lc (car (mxl-pnorm Dp)))
         (inv (mxl-kinv lc))
         (Npoly (and inv (mxl-pscale Np2 inv)))
         (res (and Npoly
                   (try (mxl-poly-part Npoly)
                        (lambda (er) (list 'err (error-message er)))))))
    (cond
      ((and (pair? res) (equal? (car res) 'answer))
       (let ((Gp (nth res 1)))
         (if (and (list? Gp)
                  (mxl-pzero? (mxl-psub (mxl-pder-total Gp) Npoly)))
             (mxm-mk 'answer 'poly-answer (append base2 (list (cons 'Gpoly Gp))))
             (mxm-mk 'unknown 'poly-check-failed base2))))
      ((and (pair? res) (equal? (car res) 'nonelementary))
       (mxm-mk 'nonelementary 'poly-nonelementary base2))
      (else
       (mxm-mk 'unknown 'poly-unknown (append base2 (list (cons 'poly res))))))))

; ветка «полюс по t»: Эрмит по t и критерий вычетов Ротштейна–Трагера
(define (mxm-hermite-branch base2 Np Dp)
  (let ((R (try (mxl-hermite-t Np Dp)
                (lambda (er) (list 'err (error-message er))))))
    (if (or (not R) (and (pair? R) (equal? (car R) 'err)))
        (mxm-mk 'unknown 'hermite-fail base2)
        (let* ((H (cdr R))
               (hn (mxl-rfnum H))
               (hd (mxl-rfden H))
               (cl (try (mxl-rt-classify hn hd)
                        (lambda (er) (list 'err (error-message er))))))
          (cond
            ((and (pair? cl) (equal? (car cl) 'nonelementary))
             (mxm-mk 'nonelementary 'residue-nonconst
                     (append base2 (list (cons 'cl cl)))))
            ((and (pair? cl) (equal? (car cl) 'constant))
             (mxm-mk 'unknown 'residue-constant
                     (append base2 (list (cons 'cl cl)))))
            (else
             (mxm-mk 'unknown 'classify-unknown
                     (append base2 (list (cons 'cl cl))))))))))

; (mxm-analyze-off f x off) → alist:
;   status: 'nonelementary | 'answer | 'outside | 'unknown
;   reason: символ причины; kind, theta, w, slope, P, q, kc, Gpoly, pairs, …
(define (mxm-analyze-off f x off)
  (let* ((ps (mxm-params f x))
         (pairs (mxm-subst-pairs ps off))
         (fs (try (subst pairs f) (lambda (err) #f))))
    (if (not fs)
        (mxm-mk 'unknown 'subst-error
                (list (cons 'off off) (cons 'pairs pairs) (cons 'x x)))
        (let* ((nodes (mxm-nodes fs))
               (kind (and (pair? nodes)
                          (if (any? (lambda (nd) (mxm-trig-head? (car nd))) nodes)
                              'trig 'hyp)))
               (w (if (pair? nodes) (cadr (car nodes)) #f))
               (d (and w (try (tg-linear-slope w x) (lambda (err) #f)))))
          (if (not (and kind w d))
              (mxm-mk 'unknown 'bad-arg
                      (list (cons 'off off) (cons 'pairs pairs) (cons 'x x)))
              (let ((base (list (cons 'off off)
                                (cons 'pairs pairs)
                                (cons 'x x)
                                (cons 'f f)
                                (cons 'kind kind)
                                (cons 'theta tg-v)
                                (cons 'w w)
                                (cons 'slope d)
                                (cons 'yvar mxl-y)
                                (cons 'tvar mxl-t))))
                (try
                 (let* ((sub (mxm-subst-all fs x tg-v kind))
                        (g (if (equal? kind 'trig)
                               (list '+ 1 (list '^ tg-v 2))
                               (list '- 1 (list '^ tg-v 2))))
                        (dxth (simplify (list '/ 2 (list '* d g))))
                        (full (simplify (list '* sub dxth)))
                        (sp (mxm-split-t full tg-v))
                        (tpart (car sp))
                        (thpart (cdr sp))
                        (q (tg-lcm-list (tg-frac-dens thpart)))
                        (rep (and (> q 1)
                                  (try (tg-rep thpart tg-v q) (lambda (er) #f)))))
                   (if (not rep)
                       (mxm-mk 'unknown 'no-rep (append base (list (cons 'q q))))
                       (let* ((coef (car rep))
                              (fm (cdr rep))
                              (P (tg-build-P fm))
                              (tp (simplify (list '/ 2 (list '* d g))))
                              (ini (mxl-init P q tg-v tp))
                              (kc (mxl-knorm (list '* coef 'y)))
                              (u (try (together tpart) (lambda (er) #f)))
                              (Nt (and u (try (ib-poly-parse (expand (numer u)) mxl-t)
                                              (lambda (er) #f))))
                              (Dt (and u (try (ib-poly-parse (expand (denom u)) mxl-t)
                                              (lambda (er) #f))))
                              (Np (and Nt kc (mxl-pscale (map mxl-knorm Nt) kc)))
                              (Dp (and Dt (map mxl-knorm Dt))))
                         (if (or (not P) (not kc) (not Np) (not Dp))
                             (mxm-mk 'unknown 'build-fail
                                     (append base (list (cons 'P P) (cons 'q q)
                                                        (cons 'kc kc))))
                             (let ((base2 (append base
                                                  (list (cons 'P P) (cons 'q q)
                                                        (cons 'kc kc) (cons 'tp tp)))))
                               (cond
                                 ; радикал или коэффициент зависят от t — не кривая над K (916)
                                 ((or (contains-sym? P mxl-t) (contains-sym? kc mxl-t))
                                  (mxm-mk 'outside 't-in-radical base2))
                                 ; знаменатель по t постоянный — только многочленная часть по t (M3)
                                 ((<= (mxl-pdeg Dp) 0)
                                  (mxm-poly-branch base2 Nt kc Dp))
                                 ; полюс по t: Эрмит по t и критерий вычетов
                                 (else
                                  (mxm-hermite-branch base2 Np Dp))))))))
                 (lambda (err)
                   (mxm-mk 'unknown 'error
                           (append base (list (cons 'error-message (error-message err)))))))))))))

; ---------- две независимые специализации и сведение статусов ----------

(define (mxm-analyze-both e x)
  (let* ((r0 (try (mxm-analyze-off e x 0)
                  (lambda (err) (mxm-mk 'unknown 'error '()))))
         (r1 (try (mxm-analyze-off e x 10)
                  (lambda (err) (mxm-mk 'unknown 'error '()))))
         (s0 (mxm-get r0 'status))
         (s1 (mxm-get r1 'status)))
    (if (not (equal? s0 s1))
        (mxm-mk 'unknown 'spec-mismatch
                (list (cons 'status0 s0) (cons 'status1 s1)
                      (cons 'off0 r0) (cons 'off1 r1)))
        (mxm-mk s0 (mxm-get r0 'reason)
                (list (cons 'status0 s0)
                      (cons 'status1 s1)
                      (cons 'off0 r0)
                      (cons 'off1 r1)
                      (cons 'kind (mxm-get r0 'kind))
                      (cons 'theta (mxm-get r0 'theta))
                      (cons 'w (mxm-get r0 'w))
                      (cons 'slope (mxm-get r0 'slope))
                      (cons 'P (mxm-get r0 'P))
                      (cons 'q (mxm-get r0 'q))
                      (cons 'kc (mxm-get r0 'kc))
                      (cons 'Gpoly (mxm-get r0 'Gpoly))
                      (cons 'pairs (mxm-get r0 'pairs))
                      (cons 'x (mxm-get r0 'x))
                      (cons 'f (mxm-get r0 'f))
                      (cons 'yvar (mxm-get r0 'yvar))
                      (cons 'tvar (mxm-get r0 'tvar)))))))

; (mxm-analyze e x) → структура (alist) по двум специализациям off=0 и off=10;
; состояние поля mixedlog (mxl-P и др.) после разбора восстанавливается.
(define (mxm-analyze e x)
  (if (not (mxm-trig-arg e x))
      (mxm-mk 'unknown 'not-applicable (list (cons 'x x)))
      (let ((old-P mxl-P) (old-n mxl-n) (old-x mxl-x)
            (old-y mxl-y) (old-t mxl-t) (old-tp mxl-tp))
        (unwind-protect
         (mxm-analyze-both e x)
         (set! mxl-P old-P)
         (set! mxl-n old-n)
         (set! mxl-x old-x)
         (set! mxl-y old-y)
         (set! mxl-t old-t)
         (set! mxl-tp old-tp)))))

; ---------- обратная подстановка и вердикт ----------

; (mxm-back-subst-sign r s) — обратная подстановка с выбором знака ветви радикала s = 1 | -1
(define (mxm-back-subst-sign r s)
  (let ((st (mxm-get r 'status))
        (pairs (mxm-get r 'pairs)))
    (if (or (not (equal? st 'answer)) (not (null? pairs)))
        #f
        (let* ((Gpoly (mxm-get r 'Gpoly))
               (P (mxm-get r 'P))
               (q (mxm-get r 'q))
               (kind (mxm-get r 'kind))
               (w (mxm-get r 'w))
               (th (mxm-get r 'theta))
               (x (mxm-get r 'x))
               (yvar (mxm-get r 'yvar))
               (tvar (mxm-get r 'tvar))
               (thx (list (if (equal? kind 'trig) 'tan 'tanh) (list '/ w 2)))
               (Pth (try (subst (list (list th thx)) P) (lambda (er) P)))
               (root (list '^ Pth (/ 1 q)))
               (yback (if (= s 1) root (list '- root)))
               (G0 (mxl-p->expr Gpoly tvar))
               (G1 (try (subst (list (list th thx)) G0) (lambda (er) #f)))
               (G2 (and G1 (try (subst (list (list yvar yback)) G1) (lambda (er) #f))))
               (G3 (and G2 (try (subst (list (list tvar x)) G2) (lambda (er) #f)))))
          (and G3 (try (simplify G3) (lambda (er) G3)))))))

; (mxm-back-subst r) → выражение от x | #f. Если в r есть исходные f и x, выбирается ветвь
; радикала (±√P при q = 2), прошедшая int-check; иначе возвращается основная ветвь.
(define (mxm-back-subst r)
  (let* ((a1 (try (mxm-back-subst-sign r 1) (lambda (er) #f)))
         (f (mxm-get r 'f))
         (x (mxm-get r 'x)))
    (if (and a1 f x (try (int-check a1 f x) (lambda (er) #f)))
        a1
        (let ((a2 (try (mxm-back-subst-sign r -1) (lambda (er) #f))))
          (if (and a2 f x (try (int-check a2 f x) (lambda (er) #f)))
              a2
              a1)))))

; ответ, проверенный int-check по исходному e; при q = 2 знак ветви радикала может не совпасть
; с ветвью tg-rep (коэффициент формального y), тогда пробуется вторая ветвь −√P
(define (mxm-checked-answer r e x)
  (and r
       (equal? (mxm-get r 'status) 'answer)
       (let loop ((sgns (list 1 -1)))
         (if (null? sgns)
             #f
             (let ((ans (try (mxm-back-subst-sign r (car sgns)) (lambda (er) #f))))
               (if (and ans (try (int-check ans e x) (lambda (er) #f)))
                   ans
                   (loop (cdr sgns))))))))

; (mxm-verdict e x) → 'nonelementary | 'answer | 'unknown.
; 'nonelementary — только при совпавших статусах двух специализаций; 'answer — только если
; обратная подстановка получена и прошла int-check по исходному e (иначе unknown);
; outside и расхождение специализаций — unknown.
(define (mxm-verdict e x)
  (let* ((r (try (mxm-analyze e x) (lambda (err) #f)))
         (st (and r (mxm-get r 'status))))
    (cond
      ((not r) 'unknown)
      ((equal? st 'nonelementary) 'nonelementary)
      ((equal? st 'answer)
       (if (mxm-checked-answer r e x) 'answer 'unknown))
      (else 'unknown))))

; (mxm-answer e x) → выражение первообразной от x (проверено int-check) | #f
(define (mxm-answer e x)
  (let* ((r (try (mxm-analyze e x) (lambda (err) #f))))
    (if r
        (mxm-checked-answer r e x)
        #f)))
