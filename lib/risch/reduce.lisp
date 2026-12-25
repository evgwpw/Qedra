; risch/reduce.lisp — нормальная/специальная части, редукция Эрмита, логарифмическая часть (ЛРТ) над башней: подшаг 21k.3
;
; Источники — Бронштейн, Symbolic Integration I, гл. 5–6 (Эрмит, логарифмическая часть: MONOTOOL/INTHERTR/monomialIntegrate1).
; Представление — field.lisp: башня, многочлен K[θ] — список коэффициентов (старшая степень первой), θ — верхний моном башни tw.
; ДРОБЬ из K(θ) — пара (числитель знаменатель) из двух многочленов K[θ]. Вызовы из драйвера (21k.4): rs-hermite, rs-residue-integral.
; Только трансцендентные exp/log-уровни; для tan/нестандартных Dθ работает всё, кроме правила «специальных множителей нет» (оно общее: p | Dp).
;
; ---------- Определения ----------
; p ∈ K[θ] нормален, если НОД(p, Dp) = 1, и специален, если p | Dp (D — производная башни, rs-deriv-poly). Для exp специальны
; степени θ (с константой), для log — только константы из K. Знаменатель d = dn·ds: dn нормален, ds специален.
; f = a/d = P + an/dn + as/ds (rs-canonical). Эрмит применяется только к an/dn; P + as/ds идёт в остаток r.
;
; ---------- Эрмит (Мак, линейный) ----------
; dn = U·Vᵐ (V — бесквадратный множитель наибольшей кратности m ≥ 2, U взаимно прост с V): ищем B, C: B·(U·DV) + C·V = A/(1−m),
; deg B < deg V; тогда A/(U Vᵐ) = D(B/Vᵐ⁻¹) + ((1−m)·C − U·DB)/(U Vᵐ⁻¹). Условие НОД(U·DV, V) = 1 — нормальность V.
;
; ---------- ЛРТ ----------
; h = a/d, d бесквадратен и нормален, deg a < deg d. R(z) = res_θ(d, a − z·Dd) ∈ K[z] (z — символ rs-z, K — нижняя башня).
; R = c·∏Rᵢ^i (бесквадратное разложение по z); Qᵢ = НОД(Rᵢ, κ(Rᵢ)), κ(Σ aⱼzʲ) = Σ (Daⱼ)zʲ — множитель с КОНСТАНТНЫМИ корнями.
; Для Qᵢ — член ПРС Sᵢ степени i (кратность Rᵢ), сделанный унитарным по θ с коэффициентами по модулю Qᵢ. Тогда
;   ∫ h = Σᵢ Σ_{Qᵢ(α)=0} α·log Sᵢ(α, θ) + ∫ (h − D(Σ …)),  остаток — многочлен/ноль, если ВСЕ корни R константы.
; Флаг «элементарно»: Rᵢ = Qᵢ для всех i, т. е. R | κ(R); иначе (теорема Лиувилля, проект §1 п. 3) ∫ h неэлементарен.

(module risch)

(define rs-z '%rsz)                                                  ; переменная вычетов

; ---------- общее: степень, произведение, дроби ----------
(define (rs-pow p n) (if (= n 0) (list 1) (rs-mul p (rs-pow p (- n 1)))))
(define (rs-prod-factors fs) (foldl (lambda (acc fm) (rs-mul acc (rs-pow (car fm) (cadr fm)))) (list 1) fs))
(define (rs-top-theta tw) (if (rs-top tw) (rs-level-theta (rs-top tw)) (rs-tower-x tw)))   ; база (21k.7a): «моном» x

(define (rs-frac-add f g)
  (list (rs-add (rs-mul (car f) (cadr g)) (rs-mul (car g) (cadr f))) (rs-mul (cadr f) (cadr g))))
; сократить на НОД, знаменатель унитарен
(define (rs-frac-cancel f)
  (let* ((g (rs-gcd (car f) (cadr f))) (n (rs-quo (car f) g)) (d (rs-quo (cadr f) g)) (c (rs-inv (car d))))
    (list (rs-scale n c) (rs-scale d c))))
(define (rs-frac-expr tw f)
  (let ((th (rs-top-theta tw)))
    (simplify (list '* (rs-to-expr (car f) th) (list '^ (rs-to-expr (cadr f) th) -1)))))

; ---------- нормальная и специальная части ----------
(define (rs-special? tw f) (null? (rs-rem (rs-deriv-poly tw f) f)))   ; f | Df

; (rs-splitfactor-sqf tw p) → (lc нормальные специальные): p = lc·∏fᵐ, списки ((f m) …), fᵢ унитарные бесквадратные
(define (rs-splitfactor-sqf tw p)
  (let* ((sf (rs-sqfree p)) (fs (cdr sf)))
    (list (car sf)
          (filter (lambda (fm) (not (rs-special? tw (car fm)))) fs)
          (filter (lambda (fm) (rs-special? tw (car fm))) fs))))

; (rs-splitfactor tw p) → (pn ps): p = pn·ps, pn нормален (несёт старший коэффициент), ps специален унитарен
(define (rs-splitfactor tw p)
  (if (null? p)
      (list '() (list 1))
      (let ((r (rs-splitfactor-sqf tw p)))
        (list (rs-scale (rs-prod-factors (cadr r)) (car r)) (rs-prod-factors (caddr r))))))

; (rs-canonical tw a d) → (P (an dn) (as ds)): a/d = P + an/dn + as/ds, dn нормален, ds специален, deg an < deg dn, deg as < deg ds
(define (rs-canonical tw a d)
  (let* ((qr (rs-divmod a d)) (sp (rs-splitfactor tw d)) (dn (car sp)) (ds (cadr sp))
         (e (rs-diophantine ds dn (cadr qr))))                         ; s·ds + t·dn = r, deg s < deg dn
    (list (car qr) (list (car e) dn) (list (cadr e) ds))))

; ---------- редукция Эрмита ----------
; (INT.UNINT.2e) НОД(U·DV, V) ≠ 1 — не исключение: «не знаю» с причиной (условие risch-unknown,
; rs-ne-reason-last для журнала попыток), вызывающий получает #f.
(define (rs-hermite-normal tw a d g)                                 ; d унитарен и нормален, deg a < deg d, g — накопленная дробь
  (let* ((fs (cdr (rs-sqfree d))))
    (if (or (null? fs) (< (cadr (last fs)) 2))
        (list g (list a d))
        (let* ((fm (last fs)) (V (car fm)) (m (cadr fm)) (U (rs-quo d (rs-pow V m))) (dV (rs-deriv-poly tw V))
               (sol (rs-diophantine (rs-mul U dV) V (rs-scale a (rs-inv (- 1 m))))))
          (if (not sol)
              (begin
                (set! rs-ne-reason-last "Эрмит — знаменатель не нормален (НОД(U·DV, V) ≠ 1)")
                (rs-unknown "Эрмит — знаменатель не нормален (НОД(U·DV, V) ≠ 1)" (list U dV V)))
              (let* ((B (car sol)) (C (cadr sol)) (Vm (rs-pow V (- m 1))))
                (rs-hermite-normal tw
                                   (rs-sub (rs-scale C (- 1 m)) (rs-mul U (rs-deriv-poly tw B)))
                                   (rs-mul U Vm)
                                   (rs-frac-add g (list B Vm)))))))))

; (rs-hermite tw a d) → (g h r) — три дроби: a/d = Dg + h + r; знаменатель h унитарен, бесквадратен и нормален,
; r = P + as/ds (многочлен + специальная часть). d ≠ 0.
(define (rs-hermite tw a d)
  (let* ((cr (rs-canonical tw a d)) (nf (cadr cr)) (sf (caddr cr)) (dn (cadr nf)) (c (rs-inv (car dn)))
         (res (rs-hermite-normal tw (rs-scale (car nf) c) (rs-scale dn c) (list '() (list 1)))))
    (if (not res)
        #f
        (let* ((h (cadr res)) (qr (rs-divmod (car h) (cadr h)))      ; для Dθ степени ≥ 2 (tan) в h может появиться многочлен
               (p (rs-add (car cr) (car qr))))
          (list (rs-frac-cancel (car res))
                (rs-frac-cancel (list (cadr qr) (cadr h)))
                (rs-frac-cancel (list (rs-add (rs-mul p (cadr sf)) (car sf)) (cadr sf))))))))

; ---------- Лазар — Риобу — Трагер ----------
(define (rs-kappa lower p) (rs-trim (map (lambda (c) (rs-deriv lower c)) p)))

; ST.3д: данные последней резольвенты для шага журнала — (R(z) ((множитель кратность deg Q deg f) …)) или '()
(define rs-lrt-last '())

; коэффициенты члена ПРС (выражения от z) → многочлены от z по модулю Q
(define (rs-mod-q m Q) (map (lambda (c) (rs-rem (rs-from-expr c rs-z) Q)) m))

; унитарный по θ член ПРС по модулю Q: S = M / lc(M) в K[z]/(Q); #f, если lc необратим по модулю Q
(define (rs-reduce-member m Q)
  (let* ((zs (rs-mod-q m Q)) (e (rs-gcdex (car zs) Q)))
    (and (= (rs-deg (caddr e)) 0)
         (map (lambda (c) (rs-to-expr (rs-rem (rs-mul c (car e)) Q) rs-z)) zs))))

; RISCH.RESULTANT: корни Q — константы c ∈ K (все множители Q линейны по z): S_c = НОД(d, a − c·Dd) считается прямо над K[θ]
; (Бронштейн, «Symbolic Integration I», теорема 5.6.1 и ЛРТ 5.6: Sᵢ = gcd(d, a − cᵢ·Dd)), без ПРС над K[z]; m — кратность множителя в R
; (deg S_c обязан равняться m). Результат — унитарный S ∈ (K[z]/(Q))[θ] (склейка S_c интерполяцией Лагранжа по корням: Σ S_c·Π_{c'≠c}(z − c')/(c − c'),
; вид пары (Q S) тот же, что у пути ПРС) или #f (есть нелинейный множитель, НОД другой степени — прежний путь).
(define (rs-lagrange-weight cs c)                                        ; Π_{c'≠c} (z − c')/(c − c') как выражение от z
  (cons '* (map (lambda (c2) (list '* (list '+ rs-z (list '* -1 c2)) (list '^ (list '+ c (list '* -1 c2)) -1)))
                (filter (lambda (c2) (not (equal? c2 c))) cs))))
(define (rs-lrt-linear-S d b Q m)
  (let ((fl (try (cdr (factor-list (rs-to-expr Q rs-z))) (lambda (err) #f))))
    (and fl (pair? fl)
         (every? (lambda (fm) (equal? (degree (car fm) rs-z) 1)) fl)
         (let* ((cs (map (lambda (fm) (rs-nf (list '* -1 (coeff (car fm) rs-z 0) (list '^ (coeff (car fm) rs-z 1) -1)))) fl))
                (Ss (map (lambda (c) (rs-gcd d (rs-trim (map (lambda (e) (rs-nf (rs-subst-z e c))) b)))) cs)))
           (and (every? (lambda (S) (= (rs-deg S) m)) Ss)
                (if (null? (cdr cs))
                    (car Ss)
                    (let ((ws (map (lambda (c) (rs-lagrange-weight cs c)) cs)))
                      (map (lambda (i) (rs-nf (cons '+ (map2 (lambda (S w) (list '* (nth S i) w)) Ss ws))))
                           (range (+ m 1))))))))))

; пары (Q S) по бесквадратным множителям R: (list-of-(Q S) элементарно?) или #f
(define (rs-lrt-entries tw d b prs fs lower)
  (if (null? fs)
      (list '() #t)
      (let* ((f (car (car fs))) (m (cadr (car fs))) (Q (rs-gcd f (rs-kappa lower f)))
             (rest (rs-lrt-entries tw d b prs (cdr fs) lower)))
        (cond ((not rest) #f)
              ((< (rs-deg Q) 1) (list (car rest) #f))
              (else
               (let* ((lin (and (not (= m (rs-deg d))) (rs-lrt-linear-S d b Q m)))
                      (mem (and (not lin) (if (= m (rs-deg d)) (rs-monic d) (rs-prs-member (if (pair? prs) prs (prs)) m))))
                      (S (or lin (and mem (if (= m (rs-deg d)) mem (rs-reduce-member mem Q))))))
                 (cond ((not S) (rs-unknown "ЛРТ: нет члена ПРС нужной степени или старший коэффициент необратим по модулю Q" (list m Q)))
                       (else (list (cons (list Q S) (car rest))
                                   (and (cadr rest) (= (rs-deg Q) (rs-deg f))))))))))))

; Точный результант res_θ(a, b) по Евклиду в K(z)[θ]: res(a, b) = (−1)^{deg a·deg b}·lc(b)^{deg a − deg r}·res(b, r), r = a mod b.
; (21k.5) Нужен вместо члена ПРС степени 0: при deg b = deg a (exp-уровень: deg D d = deg d) ПРС дефектна и её последний член —
; не результант (∫ −2/(e^{2x}+1): член 2 − 2z вместо 4(z − 1)², кратность корня теряется).
(define (rs-resultant a b)
  (cond ((or (null? a) (null? b)) 0)
        ((= (rs-deg b) 0) (rs-nf (list '^ (car b) (rs-deg a))))
        ((= (rs-deg a) 0) (rs-nf (list '^ (car a) (rs-deg b))))
        (else
         (let ((r (rs-rem a b)) (da (rs-deg a)) (db (rs-deg b)))
           (if (null? r)
               0
               (rs-nf (list '* (if (= (remainder (* da db) 2) 1) -1 1) (list '^ (car b) (- da (rs-deg r))) (rs-resultant b r))))))))

; RISCH.RESULTANT: R(z) = res_θ(d, b(z)) по значениям z (Кох-Коэн: вычисление–интерполяция; Бронштейн, «Symbolic Integration I», §5.6 и
; гл. 1 — результант как многочлен по параметру). b линейна по z, d унитарен степени n ⇒ deg_z R ≤ n: n+1 значений z = 0, 1, 2, …, в каждом
; Евклид над K без z (коэффициенты — рациональные функции двух переменных, а не трёх). Значение z, на котором падает θ-степень b, пропускается
; (результант по формальной степени отличался бы множителем). Ньютон по разделённым разностям; ответ — выражение от z.
(define (rs-subst-poly p z0) (rs-trim (map (lambda (e) (rs-nf (rs-subst-z e z0))) p)))
(define (rs-resultant-points d b n z0 acc)                               ; n точек, начиная с z0 → ((z . значение) …)
  (if (<= n 0)
      (reverse acc)
      (let ((bc (rs-subst-poly b z0)))
        (if (and (pair? bc) (= (rs-deg bc) (rs-deg b)))
            (rs-resultant-points d b (- n 1) (+ z0 1) (cons (cons z0 (rs-resultant d bc)) acc))
            (rs-resultant-points d b n (+ z0 1) acc)))))
; Лагранж по целым узлам: Lᵢ(z) = Πⱼ≠ᵢ (z − xⱼ)/(xᵢ − xⱼ) — коэффициенты числа, поэтому на коэффициент результанта приходится один together
; (а не O(n²) сложений/умножений над выражениями, как в форме Ньютона: 8689 — 2,5 с на сборку).
(define (rs-poly-times-z-minus p r)                                      ; p — числа по убыванию степени; p·(z − r)
  (map2 + (append p '(0)) (cons 0 (map (lambda (c) (* -1 r c)) p))))
(define (rs-lagrange-basis xs xi)                                        ; Lᵢ как числа по убыванию степени
  (let loop ((rest xs) (p (list 1)) (den 1))
    (cond ((null? rest) (map (lambda (c) (/ c den)) p))
          ((= (car rest) xi) (loop (cdr rest) p den))
          (else (loop (cdr rest) (rs-poly-times-z-minus p (car rest)) (* den (- xi (car rest))))))))
(define (rs-interpolate xs ys)                                           ; многочлен K[z] (список по убыванию степени) по значениям ys в узлах xs
  (let ((ls (map (lambda (xi) (rs-lagrange-basis xs xi)) xs)))
    (rs-trim (map (lambda (k) (rs-nf (cons '+ (map2 (lambda (y l) (list '* y (nth l k))) ys ls))))
                  (range (length xs))))))
(define (rs-resultant-interp d b)
  (let ((pts (rs-resultant-points d b (+ (rs-deg d) 1) 0 '())))
    (if (< (length pts) 2)
        (rs-resultant d b)
        (rs-to-expr (rs-interpolate (map car pts) (map cdr pts)) rs-z))))
; Евклид в K(z)[θ] быстрее, пока нет разбухания коэффициентов по z (3 с-переменных выражения), и многократно дороже на башнях с
; константными ядрами (hebisch/7783: Евклид ≈ 10 с, по значениям ≈ 3 с; 1034, 8689: Евклид ≈ 1 с, по значениям 3–8 с). Сначала Евклид
; с детерминированным бюджетом работы (Евклид на 1034 — 12 млн, 8689 — 5 млн, 7783 — 156 млн), исчерпан — вычисление по значениям; обе
; ветви точны, порог — не математический, а соотношение стоимости двух способов.
; CERT.DROP: со ЧИСЛОВЫМИ ядрами в d или b (log 3, exp 25 — те башни, ради которых порог введён) бюджет прежний, 24 млн. Без них (параметры a, c, e1
; — не ядра) Евклид дешевле по значениям, пока нет разбухания: sech/coth/csch(c+dx)/((a+b sinh(c+dx))(e1+fx)) — Евклид 31, 56 и 70 млн, а по значениям
; дороже и прерывается бюджетом ступени; при 24 млн каждый из трёх вызовов за задачу тратил их впустую, и сертификат неэлементарности за 20 с
; терялся (r253 → r254, 17 задач). Там бюджет 96 млн (4 номинальные секунды).
(define rs-resultant-direct-work 96000000)
(define rs-resultant-direct-work-const 24000000)
; числовое ядро: константа ветви %bcN (log(c·x) → log x + константа; hebisch/7783), каноническая exp-константа %ceN / %rsE (exp 25;
; hebisch/6316) либо log/exp (E^) от рационального числа где-либо внутри выражения / списка коэффициентов. %rsz — переменная резольвенты, не ядро.
(define (rs-const-sym? s)
  (and (symbol? s)
       (let ((n (symbol->string s)))
         (or (and (>= (string-length n) 3) (member? (substring n 0 3) '("%bc" "%ce")))
             (and (>= (string-length n) 4) (equal? (substring n 0 4) "%rsE"))))))
(define (rs-const-kernel? e)
  (cond ((symbol? e) (rs-const-sym? e))
        ((pair? e)
         (or (and (member? (car e) '(log exp)) (pair? (cdr e)) (null? (cddr e)) (rational-number? (cadr e)))
             (and (equal? (car e) '^) (equal? (cadr e) 'E) (pair? (cddr e)) (rational-number? (caddr e)))
             (any? rs-const-kernel? e)))
        (else #f)))
; Результат Евклида принимается только многочленным по z: у hebisch/5219 (θ₁ и exp 9 в коэффициентах) together не сокращает частное, остаётся
; (многочлен)·(многочлен)⁻¹ с z в знаменателе — rs-from-expr отказывает; интерполяция даёт многочлен.
; CERT.DROP: за одну задачу резольвента нужна трём ступеням (предпроверка, проход INT.ORDER, int-risch), и каждая начинала с нуля — отказ
; Евклида по бюджету повторялся трижды. Память последних 8 вызовов (d, b → значение, либо interp: Евклид уже отказал — сразу по значениям);
; запись делается только по завершённому вычислению (прерванное бюджетом объемлющей ступени ничего не запоминает; «Евклид отказал» —
; только если исчерпан именно бюджет Евклида, а не объемлющий). Функция чистая по (d, b), поэтому запись верна и для другой задачи.
(define rs-resultant-memo '())
(define (rs-resultant-memo-put! d b v)
  (set! rs-resultant-memo (cons (cons (cons d b) v) (take rs-resultant-memo (min 7 (length rs-resultant-memo))))))
(define (rs-resultant-z d b)
  (let ((hit (assoc (cons d b) rs-resultant-memo)))
    (if (and hit (not (equal? (cdr hit) 'interp)))
        (cdr hit)
        (let* ((w0 (work-count))
               (lim (if (rs-const-kernel? (list d b)) rs-resultant-direct-work-const rs-resultant-direct-work))
               (r (if hit #f (call-with-work-limit #f lim (lambda () (rs-resultant d b)))))
               (euclid-ok (and r (equal? (car r) 'ok) (not (contains-sym? (denom (cadr r)) rs-z)))))
          (if euclid-ok
              (begin (rs-resultant-memo-put! d b (cadr r)) (cadr r))
              (begin
                (if (and r (or (equal? (car r) 'ok) (>= (- (work-count) w0) lim)))
                    (rs-resultant-memo-put! d b 'interp))
                (let ((v (rs-resultant-interp d b)))
                  (rs-resultant-memo-put! d b v)
                  v)))))))

; (rs-residue-reduce tw a d) → ((( Q S) …) элементарно?) | #f
; d унитарен/бесквадратен/нормален; многочленная часть a div d отбрасывается (её интегрирует драйвер). Q — многочлен от z (список
; коэффициентов в K, унитарный), S — унитарный многочлен K[θ] (список выражений от z, коэффициенты по модулю Q). Пусто — вычетов нет.
(define (rs-residue-reduce tw a d)
  (let ((a1 (rs-rem a d)))
    (if (or (null? a1) (< (rs-deg d) 1))
        (begin (set! rs-lrt-last '()) (list '() #t))
        (let* ((lower (rs-lower tw)) (Dd (rs-deriv-poly tw d))
               (b (rs-sub a1 (rs-scale Dd rs-z)))
               ; TO.DEEP: ПРС нужна лишь для множителя резольвенты кратности ≠ deg d (при единственном вычете m = deg d, S = d);
               ; считается по требованию и один раз (hebisch/1353, 7783: единственный лог, ПРС 15–26 с была не нужна)
               (prs-memo #f)
               (prs (lambda () (if (not prs-memo) (set! prs-memo (list (rs-prs d b)))) (car prs-memo)))
               (res (rs-resultant-z d b)))
          (if (rs-zero? res)
              (begin (set! rs-lrt-last '()) (rs-unknown "ЛРТ: результант равен нулю" d))
              (let* ((R (rs-monic (rs-from-expr res rs-z))) (sf (rs-sqfree R)))
                ; ST.3д: резольвента и постоянство корней по множителям (Q = НОД(Rᵢ, κ(Rᵢ)))
                (set! rs-lrt-last
                      (list (rs-to-expr R rs-z)
                            (map (lambda (fm)
                                   (list (car fm) (cadr fm)
                                         (rs-deg (rs-gcd (car fm) (rs-kappa lower (car fm))))
                                         (rs-deg (car fm))))
                                 (cdr sf))))
                (rs-lrt-entries tw d b prs (cdr sf) lower)))))))

; ---------- сборка ответа ----------
; Σ_{Q(z)=0} z·log S(z, θ) для одной пары: линейные множители Q над ℚ(параметры) — явные a·log S(a, θ); остальное — root-sum по tv
(define (rs-subst-z e c) (replace-expr e rs-z c))
(define (rs-linear-log tw S c)
  (list '* c (list 'log (rs-to-expr (map (lambda (e) (rs-nf (rs-subst-z e c))) S) (rs-top-theta tw)))))
(define (rs-rootsum-log tw S Qe tv)
  (root-sum tv Qe (list '* tv (list 'log (rs-subst-z (rs-to-expr S (rs-top-theta tw)) tv)))))

; (21k.5′) Q = a·z² + b с b/a = c² > 0 (корни ±ic), S = S₀ + z·S₁ (S₀, S₁ ∈ K[θ]): Σ z·log S = ic·(log(S₀ + icS₁) − log(S₀ − icS₁)) =
; −2c·atan(c·S₁/S₀) с точностью до константы. Так ∫ atan(eˣ)·eˣ/(1 + e^{2x}) получает atan(eˣ) вместо root-sum, который
; многочленная часть приняла бы за логарифм чужого аргумента. #f — не подходит (остаётся root-sum).
(define (rs-z-part e k)                                              ; коэффициент при z^k выражения e, многочленного по z (знаменатель без z), или #f
  (let* ((tg (together e)) (d (denom tg)))
    (and (not (contains-sym? d rs-z)) (rs-nf (list '* (coeff (numer tg) rs-z k) (list '^ d -1))))))
(define (rs-quad-atan tw S f tv)
  (let ((a2 (coeff f tv 2)) (a1 (coeff f tv 1)) (a0 (coeff f tv 0)))
    (and (equal? (degree f tv) 2) (rs-zero? a1)
         (let ((k (rs-nf (list '* a0 (list '^ a2 -1)))))
           (and (rational-number? k) (> k 0)
                (let* ((c (simplify (list '^ k 1/2))) (th (rs-top-theta tw))
                       (s0 (map (lambda (e) (rs-z-part e 0)) S)) (s1 (map (lambda (e) (rs-z-part e 1)) S)))
                  (and (every? (lambda (e) e) s0) (every? (lambda (e) e) s1) (not (every? rs-zero? s1))
                       (not (every? rs-zero? s0))
                       (simplify (list '* -2 c (list 'atan (rs-nf (list '* c (rs-to-expr s1 th) (list '^ (rs-to-expr s0 th) -1)))))))))))))
(define (rs-entry-terms tw entry tv)
  (let* ((Q (car entry)) (S (cadr entry)) (Qe (rs-to-expr Q tv)))
    (if (= (rs-deg Q) 1)
        (list (rs-linear-log tw S (rs-nf (list '* -1 (cadr Q)))))
        (let ((fl (try (cdr (factor-list Qe)) (lambda (err) (list (list Qe 1))))))
          (map (lambda (fm)
                 (let ((f (car fm)))
                   (if (equal? (degree f tv) 1)
                       (rs-linear-log tw S (rs-nf (list '* -1 (coeff f tv 0) (list '^ (coeff f tv 1) -1))))
                       (or (rs-quad-atan tw S f tv) (rs-rootsum-log tw S f tv)))))
               fl)))))

; (rs-log-part tw entries tv) → выражение от θ (без обратной подстановки)
(define (rs-log-part tw entries tv)
  (simplify (cons '+ (apply append (map (lambda (en) (rs-entry-terms tw en tv)) entries)))))

; (rs-residue-integral tw a d tv table) → (F элементарно?) | #f: логарифмическая часть ∫ a/d, обратная подстановка по table (tower.lisp)
(define (rs-residue-integral tw a d tv table)
  (let ((r (rs-residue-reduce tw a d)))
    (and r (list (rs-back-subst (rs-log-part tw (car r) tv) table) (cadr r)))))
