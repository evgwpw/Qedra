; dg-np.lisp — тесты шага DG.2.2: формализм Ньюмена — Пенроуза (lib/np.lisp).
; Соглашения: сигнатура (−, +, +, +), l·n = −1, m·m̄ = 1, Ψ0 = C(l,m,l,m), …, Ψ2 = C(l,m,m̄,n) = −m/r³ у Шварцшильда.
; Три дороги к Ψ: свёртка тензора Вейля, спиновые коэффициенты + уравнения NP (np-psi-from-spin), для реперной тетрады — связность Картана.

(define dn-f '(+ 1 (* -2 m (^ r -1))))
(define dn-g (list (list (list '* -1 dn-f) 0 0 0) (list 0 (list '^ dn-f -1) 0 0)
                   (list 0 0 '(^ r 2) 0) (list 0 0 0 '(* (^ r 2) (^ (sin th) 2)))))
(define dn-xs '(t r th ph))
; Киннерсли: l = (1/f, 1, 0, 0), n = (1, −f, 0, 0)/2, m = (0, 0, 1, i/sin θ)/(√2 r)
(define dn-l (list (list '^ dn-f -1) 1 0 0))
(define dn-n (list 1/2 (list '* -1/2 dn-f) 0 0))
(define dn-m (list 0 0 '(* (^ 2 -1/2) (^ r -1)) '(* %i (^ 2 -1/2) (^ r -1) (^ (sin th) -1))))
(define dn-t (make-np-tetrad dn-g dn-xs dn-l dn-n dn-m))

(define dn-fq '(+ 1 (* -2 m (^ r -1)) (* q q (^ r -2))))
(define dn-gq (list (list (list '* -1 dn-fq) 0 0 0) (list 0 (list '^ dn-fq -1) 0 0)
                    (list 0 0 '(^ r 2) 0) (list 0 0 0 '(* (^ r 2) (^ (sin th) 2)))))
(define dn-lq (list (list '^ dn-fq -1) 1 0 0))
(define dn-nq (list 1/2 (list '* -1/2 dn-fq) 0 0))
(define dn-tq (make-np-tetrad dn-gq dn-xs dn-lq dn-nq dn-m))

(define (dn-zero? e) (equal? (np-zero-status e) 'zero))
(define (dn=? a b) (dn-zero? (list '+ a (list '* -1 b))))
(define (dn-all-zero? l) (every? dn-zero? l))
(define (dn-msg thunk) (try (begin (thunk) "") (lambda (e) (error-message e))))
(define (dn-sp t k) (np-spin (np-spin-coefficients t) k))

; ---------- тетрада ----------

(deftest "np: ненормированная тетрада — ошибка и #f (l удвоена; m не изотропна; l·n = +1)"
  (let ((l2 (map (lambda (x) (list '* 2 x)) dn-l))
        (m2 (list 0 0 '(^ r -1) '(* %i (^ r -1) (^ (sin th) -1)))))
    (assert-equal (np-tetrad-check dn-g dn-xs l2 dn-n dn-m) #f)
    (assert-equal (np-tetrad-check dn-g dn-xs dn-l dn-n m2) #f)
    (assert-equal (np-tetrad-check dn-g dn-xs dn-l (map (lambda (x) (list '* -1 x)) dn-n) dn-m) #f)
    (assert-equal (np-tetrad-check dn-g dn-xs dn-l dn-n dn-m) #t)
    (assert-true (string-contains? (dn-msg (lambda () (make-np-tetrad dn-g dn-xs l2 dn-n dn-m))) "не нормирована"))
    (assert-true (np-tetrad? dn-t))
    (assert-equal (length (np-tetrad-vectors dn-t)) 4)))

(deftest "np-conj: сопряжение при вещественных символах"
  (assert-equal (np-conj '(+ a (* %i b))) '(+ a (* -1 %i b)))
  (assert-equal (np-conj 5) 5)
  (assert-equal (np-conj '%i) '(* -1 %i))
  (assert-true (dn=? (np-conj '(* (+ 1 %i) (+ 1 (* 2 %i)))) '(* (+ 1 (* -1 %i)) (+ 1 (* -2 %i))))))

; ---------- Шварцшильд ----------

(deftest "np: Шварцшильд (Киннерсли) — спиновые коэффициенты: ρ = −1/r, μ = −f/(2r), γ = m/(2r²), β = −α = cot θ/(2√2 r), остальные 0"
  (let ((sp (np-spin-coefficients dn-t)))
    (assert-true (every? (lambda (k) (equal? (np-spin sp k) 0)) '(kappa sigma tau nu lambda pi epsilon)))
    (assert-true (dn=? (np-spin sp 'rho) '(* -1 (^ r -1))))
    (assert-true (dn=? (np-spin sp 'mu) (list '* -1/2 dn-f '(^ r -1))))
    (assert-true (dn=? (np-spin sp 'gamma) '(* 1/2 m (^ r -2))))
    (assert-true (dn=? (np-spin sp 'beta) '(* 1/2 (^ 2 -1/2) (cos th) (^ (sin th) -1) (^ r -1))))
    (assert-true (dn=? (np-spin sp 'alpha) '(* -1/2 (^ 2 -1/2) (cos th) (^ (sin th) -1) (^ r -1))))))

(deftest "np: Шварцшильд — Ψ0..Ψ4 = (0, 0, −m/r³, 0, 0), Φ = 0, Λ = 0, I = 3Ψ2², J = −Ψ2³, I³ = 27J², тип D"
  (let* ((psi (np-weyl-scalars dn-t)) (iv (np-invariants psi)))
    (assert-true (dn-all-zero? (list (nth psi 0) (nth psi 1) (nth psi 3) (nth psi 4))))
    (assert-true (dn=? (nth psi 2) '(* -1 m (^ r -3))))
    (assert-true (dn-all-zero? (append-map (lambda (r) r) (np-ricci-scalars dn-t))))
    (assert-true (dn-zero? (np-lambda dn-t)))
    (assert-true (dn=? (car iv) '(* 3 (^ m 2) (^ r -6))))
    (assert-true (dn=? (cadr iv) '(* (^ m 3) (^ r -9))))
    (assert-true (dn-zero? (list '+ (list '^ (car iv) 3) (list '* -27 (list '^ (cadr iv) 2)))))
    (assert-equal (np-petrov-type psi) 'D)
    (assert-equal (np-petrov dn-t) 'D)))

(deftest "np: Шварцшильд — перекрёстные сертификаты: Ψ из уравнений NP = свёртка Вейля, все остатки NP — ноль, C² = 16 I"
  (let ((psi (np-weyl-scalars dn-t)) (psi2 (np-psi-from-spin dn-t)))
    (assert-true (every? (lambda (p) (dn=? (car p) (cdr p))) (map2 cons psi psi2)))
    (assert-true (every? (lambda (p) (dn-zero? (cdr p))) (np-residuals dn-t)))
    (assert-true (np-check dn-t))
    (assert-true (dn=? (weyl-square dn-g dn-xs) (list '* 16 (car (np-invariants psi)))))
    (assert-true (np-psi-check dn-t psi))))

(deftest "np: подделки → #f (знак Ψ2, Ψ4 вместо Ψ2, неверные ρ и π)"
  (assert-equal (np-psi-check dn-t (list 0 0 '(* m (^ r -3)) 0 0)) #f)
  (assert-equal (np-psi-check dn-t (list 0 0 0 0 '(* -1 m (^ r -3)))) #f)
  (assert-equal (np-psi-check dn-t (list 0 0 '(* -1 m (^ r -3)) 0 0)) #t)
  (let ((good (np-spin-coefficients dn-t)))
    (assert-equal (np-spin-check dn-t good) #t)
    (assert-equal (np-spin-check dn-t (map (lambda (p) (if (equal? (car p) 'rho) (cons 'rho '(^ r -1)) p)) good)) #f)
    (assert-equal (np-spin-check dn-t (map (lambda (p) (if (equal? (car p) 'pi) (cons 'pi 'm) p)) good)) #f)
    (assert-equal (np-spin-check dn-t (cdr good)) #f)))

(deftest "np: Шварцшильд — реперная тетрада (стандартная комбинация) и вторая дорога через связность Картана"
  (let* ((rows (list (list '(^ (+ 1 (* -2 m (^ r -1))) 1/2) 0 0 0) (list 0 '(^ (+ 1 (* -2 m (^ r -1))) -1/2) 0 0)
                     (list 0 0 'r 0) (list 0 0 0 '(* r (sin th)))))
         (cf (make-coframe dn-g dn-xs rows)) (tt (np-tetrad-from-coframe cf)) (psi (np-weyl-scalars tt)))
    (assert-true (np-tetrad? tt))
    ; Ψ — те же (Ψ2 не меняется при бусте), спиновые коэффициенты координатной дороги = дороге через ω Картана
    (assert-true (dn-all-zero? (list (nth psi 0) (nth psi 1) (nth psi 3) (nth psi 4))))
    (assert-true (dn=? (nth psi 2) '(* -1 m (^ r -3))))
    (assert-true (np-spin-check tt (np-spin-from-cartan cf)))
    (assert-true (np-check tt))
    (assert-equal (np-petrov tt) 'D)
    ; подделка: коэффициенты картановской дороги от репера с другим знаком у e^3 (l, n те же, m ↔ m̄): ρ, μ вещественны, α ↔ β
    (let ((al (np-spin-from-cartan cf)))
      (assert-equal (np-spin-check tt (map (lambda (p) (if (equal? (car p) 'alpha) (cons 'alpha (np-spin al 'beta)) p)) al)) #f))
    ; репер не лоренцев (e0 не времениподобный) — ошибка
    (assert-true (string-contains? (dn-msg (lambda () (np-tetrad-from-coframe (make-coframe '((1 0 0 0) (0 1 0 0) (0 0 1 0) (0 0 0 1)) '(a b c d) '((1 0 0 0) (0 1 0 0) (0 0 1 0) (0 0 0 1))))))
                           "сигнатуры"))))

; ---------- Райсснер — Нордстрём ----------

(deftest "np: Райсснер — Нордстрём — Ψ2 = −(m r − q²)/r⁴, Φ11 = q²/(2r⁴), прочие Φ и Λ = 0, тип D, уравнения NP"
  (let ((psi (np-weyl-scalars dn-tq)) (phi (np-ricci-scalars dn-tq)))
    (assert-true (dn-all-zero? (list (nth psi 0) (nth psi 1) (nth psi 3) (nth psi 4))))
    (assert-true (dn=? (nth psi 2) '(* -1 (+ (* m r) (* -1 (^ q 2))) (^ r -4))))
    (assert-true (dn=? (nth (nth phi 1) 1) '(* 1/2 (^ q 2) (^ r -4))))
    (assert-true (dn-all-zero? (list (nth (nth phi 0) 0) (nth (nth phi 0) 1) (nth (nth phi 0) 2) (nth (nth phi 1) 0) (nth (nth phi 1) 2)
                                     (nth (nth phi 2) 0) (nth (nth phi 2) 1) (nth (nth phi 2) 2))))
    (assert-true (dn-zero? (np-lambda dn-tq)))
    (assert-equal (np-petrov-type psi) 'D)
    (assert-true (np-check dn-tq))
    (assert-true (dn=? (weyl-square dn-gq dn-xs) (list '* 16 (car (np-invariants psi)))))
    ; подделка: Ψ2 Шварцшильда вместо Райсснера — Нордстрёма
    (assert-equal (np-psi-check dn-tq (list 0 0 '(* -1 m (^ r -3)) 0 0)) #f)))

; ---------- плоская волна, Минковский, FRW, де Ситтер ----------

(define dn-gp (list (list '(- (^ x 2) (^ y 2)) 1 0 0) '(1 0 0 0) '(0 0 1 0) '(0 0 0 1)))
(define dn-tp (make-np-tetrad dn-gp '(u v x y) '(0 1 0 0) (list -1 '(* 1/2 (- (^ x 2) (^ y 2))) 0 0) '(0 0 (^ 2 -1/2) (* %i (^ 2 -1/2)))))

(deftest "np: pp-волна ds² = (x² − y²)du² + 2 du dv + dx² + dy² — только Ψ4 = −1, тип N, I = J = 0, Φ = 0"
  (let ((psi (np-weyl-scalars dn-tp)))
    (assert-true (dn-all-zero? (list (nth psi 0) (nth psi 1) (nth psi 2) (nth psi 3))))
    (assert-true (dn=? (nth psi 4) -1))
    (assert-equal (np-invariants psi) '(0 0))
    (assert-equal (np-petrov-type psi) 'N)
    (assert-true (dn-all-zero? (append-map (lambda (r) r) (np-ricci-scalars dn-tp))))
    (assert-true (np-check dn-tp))
    (assert-equal (np-psi-check dn-tp (list 0 0 0 0 1)) #f)))

(deftest "np: Минковский (репер) — все Ψ и Φ равны 0, тип O, сертификаты"
  (let* ((cf (coframe-diagonal '((-1 0 0 0) (0 1 0 0) (0 0 1 0) (0 0 0 1)) '(t x y z) '(-1 1 1 1)))
         (tt (np-tetrad-from-coframe cf)))
    (assert-equal (np-weyl-scalars tt) '(0 0 0 0 0))
    (assert-equal (np-petrov tt) 'O)
    (assert-true (dn-zero? (np-lambda tt)))
    (assert-true (np-check tt))
    (assert-true (np-spin-check tt (np-spin-from-cartan cf)))))

(deftest "np: FRW (a(t)) — Ψ = 0, тип O, Φ00 = Φ22 ≠ 0; де Ситтер — Λ = h²/2, Φ = 0; уравнения NP с Φ и Λ"
  (let* ((cf (coframe-diagonal '((-1 0 0 0) (0 (^ (a t) 2) 0 0) (0 0 (^ (a t) 2) 0) (0 0 0 (^ (a t) 2))) '(t x y z) '(-1 1 1 1)))
         (tt (np-tetrad-from-coframe cf)) (phi (np-ricci-scalars tt))
         (cd (coframe-diagonal '((-1 0 0 0) (0 (exp (* 2 h t)) 0 0) (0 0 (exp (* 2 h t)) 0) (0 0 0 (exp (* 2 h t)))) '(t x y z) '(-1 1 1 1)))
         (td (np-tetrad-from-coframe cd)))
    (assert-equal (np-weyl-scalars tt) '(0 0 0 0 0))
    (assert-equal (np-petrov tt) 'O)
    (assert-true (not (dn-zero? (nth (nth phi 0) 0))))
    (assert-true (dn=? (nth (nth phi 0) 0) (nth (nth phi 2) 2)))
    (assert-true (np-check tt))
    (assert-true (np-spin-check tt (np-spin-from-cartan cf)))
    (assert-true (dn=? (np-lambda td) '(* 1/2 (^ h 2))))
    (assert-true (dn-all-zero? (append-map (lambda (r) r) (np-ricci-scalars td))))
    (assert-equal (np-weyl-scalars td) '(0 0 0 0 0))
    (assert-true (np-check td))))

; ---------- вращение тетрады, тип Петрова ----------

; нулевое вращение вокруг l с комплексным параметром a = k + i q: m → m + a l, n → n + ā m + a m̄ + |a|² l
(define dn-mb (cadddr (np-tetrad-vectors dn-t)))
(define dn-a '(+ k (* %i q)))
(define dn-ab '(+ k (* -1 %i q)))
(define dn-m2 (map2 (lambda (u v) (simplify (list '+ u (list '* dn-a v)))) dn-m dn-l))
(define dn-n2 (map2 (lambda (u v) (simplify (list '+ u v)))
                    (map2 (lambda (nn mm) (list '+ nn (list '* dn-ab mm))) dn-n dn-m)
                    (map2 (lambda (mmb ll) (list '+ (list '* dn-a mmb) (list '* dn-a dn-ab ll))) dn-mb dn-l)))

(deftest "np: нулевое вращение Шварцшильда вокруг l — Ψ3 = 3āΨ2, Ψ4 = 6ā²Ψ2 (Ψ1 = 0 = Ψ0), тип всё равно D, уравнения NP, I и J те же"
  (let* ((t2 (make-np-tetrad dn-g dn-xs dn-l dn-n2 dn-m2)) (psi (np-weyl-scalars t2)) (psi0 (np-weyl-scalars dn-t)))
    (assert-true (dn-all-zero? (list (nth psi 0) (nth psi 1))))
    (assert-true (dn=? (nth psi 2) (nth psi0 2)))
    (assert-true (dn=? (nth psi 3) (list '* 3 dn-ab (nth psi0 2))))
    (assert-true (dn=? (nth psi 4) (list '* 6 dn-ab dn-ab (nth psi0 2))))
    (assert-true (dn=? (car (np-invariants psi)) (car (np-invariants psi0))))
    (assert-true (dn=? (cadr (np-invariants psi)) (cadr (np-invariants psi0))))
    (assert-equal (np-petrov-type psi) 'D)
    (assert-true (np-check t2))
    ; спиновые коэффициенты у вращённой тетрады другие (ν ≠ 0), а перепутанные m ↔ m̄ → #f
    (assert-true (not (dn-zero? (dn-sp t2 'nu))))
    (let ((tsw (make-np-tetrad dn-g dn-xs dn-l dn-n2 (map np-conj dn-m2))))
      (assert-equal (np-spin-check t2 (np-spin-coefficients tsw)) #f)
      (assert-equal (np-spin-check t2 (np-spin-coefficients t2)) #t))))

(deftest "np-petrov-type: канонические Ψ — I, II, III, D, N, O; D в неглавной тетраде; символьные Ψ"
  (assert-equal (np-petrov-type '(1 0 0 0 1)) 'I)
  (assert-equal (np-petrov-type '(1 2 3 4 6)) 'I)
  (assert-equal (np-petrov-type '(0 0 1 0 1)) 'II)
  (assert-equal (np-petrov-type '(0 1 1 0 0)) 'II)
  (assert-equal (np-petrov-type '(0 0 0 1 0)) 'III)
  (assert-equal (np-petrov-type '(0 0 0 1 1)) 'III)
  (assert-equal (np-petrov-type '(1 1 0 0 0)) 'III)
  (assert-equal (np-petrov-type '(0 0 0 0 1)) 'N)
  (assert-equal (np-petrov-type '(0 0 0 0 0)) 'O)
  (assert-equal (np-petrov-type '(0 0 1 0 0)) 'D)
  (assert-equal (np-petrov-type '(0 0 1 3 6)) 'D)
  (assert-equal (np-petrov-type '(6 3 1 0 0)) 'D)
  (assert-equal (np-petrov-type '(0 0 p 0 0)) 'D)
  (assert-equal (np-invariants '(1 0 0 0 1)) '(1 0))
  (assert-equal (np-invariants '(0 0 1 0 0)) '(3 -1)))

(deftest "np-zero-status: zero | numeric | nonzero (символьно не сводимое, но ноль в пробных точках)"
  (assert-equal (np-zero-status '(+ x (* -1 x))) 'zero)
  (assert-equal (np-zero-status '(+ x 1)) 'nonzero)
  (assert-equal (np-zero-status '(+ (^ (+ (^ x 2) (* 2 x) 1) 1/2) (* -1 (+ x 1)))) 'numeric)
  (assert-equal (np-zero-status '(* %i (+ x 1))) 'nonzero))

; ---------- Керр (Киннерсли), x = cos θ ----------

(define dn-sg '(+ (^ r 2) (* (^ a 2) (^ x 2))))
(define dn-dl '(+ (^ r 2) (* -2 m r) (^ a 2)))
(define dn-s2 '(+ 1 (* -1 (^ x 2))))
(define dn-s '(^ (+ 1 (* -1 (^ x 2))) 1/2))
(define dn-kg00 (list '+ -1 (list '* 2 'm 'r (list '^ dn-sg -1))))
(define dn-kg03 (list '* -2 'm 'a 'r dn-s2 (list '^ dn-sg -1)))
(define dn-kg33 (list '* dn-s2 (list '+ '(^ r 2) '(^ a 2) (list '* 2 'm '(^ a 2) 'r dn-s2 (list '^ dn-sg -1)))))
(define dn-gk (list (list dn-kg00 0 0 dn-kg03) (list 0 (list '* dn-sg (list '^ dn-dl -1)) 0 0)
                    (list 0 0 (list '* dn-sg (list '^ dn-s2 -1)) 0) (list dn-kg03 0 0 dn-kg33)))
(define dn-kxs '(t r x ph))
(define dn-kl (list (list '* '(+ (^ r 2) (^ a 2)) (list '^ dn-dl -1)) 1 0 (list '* 'a (list '^ dn-dl -1))))
(define dn-kn (list (list '* 1/2 '(+ (^ r 2) (^ a 2)) (list '^ dn-sg -1)) (list '* -1/2 dn-dl (list '^ dn-sg -1)) 0
                    (list '* 1/2 'a (list '^ dn-sg -1))))
(define dn-krho '(^ (+ r (* %i a x)) -1))
(define dn-km (list (list '* '%i 'a dn-s '(^ 2 -1/2) dn-krho) 0 (list '* -1 dn-s '(^ 2 -1/2) dn-krho)
                    (list '* '%i (list '^ dn-s -1) '(^ 2 -1/2) dn-krho)))

(deftest "np: Керр (Киннерсли, x = cos θ) — Ψ0 = Ψ1 = Ψ3 = Ψ4 = 0, Ψ2 = −m/(r − i a x)³, ρ = −1/(r − i a x), тип D, I³ = 27J²"
  (let* ((kt (make-np-tetrad dn-gk dn-kxs dn-kl dn-kn dn-km)) (psi (np-weyl-scalars kt)) (iv (np-invariants psi)))
    (assert-true (dn-all-zero? (list (nth psi 0) (nth psi 1) (nth psi 3) (nth psi 4))))
    (assert-true (dn=? (nth psi 2) '(* -1 m (^ (+ r (* -1 %i a x)) -3))))
    (assert-true (dn=? (dn-sp kt 'rho) '(* -1 (^ (+ r (* -1 %i a x)) -1))))
    (assert-true (dn-all-zero? (list (dn-sp kt 'kappa) (dn-sp kt 'sigma) (dn-sp kt 'nu) (dn-sp kt 'lambda) (dn-sp kt 'epsilon))))
    (assert-true (dn-zero? (list '+ (list '^ (car iv) 3) (list '* -27 (list '^ (cadr iv) 2)))))
    (assert-equal (np-petrov-type psi) 'D)
    ; подделка: Ψ2 сопряжённый (r + i a x)
    (assert-equal (np-psi-check kt (list 0 0 '(* -1 m (^ (+ r (* %i a x)) -3)) 0 0)) #f)))

(deftest "np: Керр — все уравнения NP по спиновым коэффициентам (Ψ из NP = свёртка Вейля, остатки 0), нормировка"
  (let ((kt (make-np-tetrad dn-gk dn-kxs dn-kl dn-kn dn-km)))
    (assert-true (np-check kt))))
