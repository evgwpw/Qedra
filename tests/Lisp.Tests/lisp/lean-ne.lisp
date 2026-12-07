; LEAN.NE.8/9: генератор отрицательных сертификатов — разбор формы и текст .lean.
; family = 1 (e^(x^2)), −1 (e^(−x^2)).

; ---------- разбор формы: f = A·e^(±x²)/(b·x + c) ----------

(deftest "lean-ne: e^(x^2)/(x+1) — A = 1, полюс x = -1"
  (assert-equal (lean-ne-shape '(/ (exp (^ x 2)) (+ x 1)) 'x) (list 'ok 1 -1 1)))

(deftest "lean-ne: 2·e^(x^2)/(3x-5) — A = 2/3, полюс x = 5/3"
  (assert-equal (lean-ne-shape '(* 2 (exp (^ x 2)) (^ (- (* 3 x) 5) -1)) 'x)
                (list 'ok 2/3 5/3 1)))

(deftest "lean-ne: 3·e^(x^2)/(2x+4) — A = 3/2, полюс x = -2"
  (assert-equal (lean-ne-shape '(* 3 (exp (^ x 2)) (/ 1 (+ (* 2 x) 4))) 'x)
                (list 'ok 3/2 -2 1)))

(deftest "lean-ne: знак числителя и линейная форма в другом порядке"
  (assert-equal (lean-ne-shape '(- (/ (exp (^ x 2)) (- x 1))) 'x) (list 'ok -1 1 1)))

; ---------- класс erf: e^(−x²) ----------

(deftest "lean-ne: e^(-x^2)/(x+1) — семейство -1"
  (assert-equal (lean-ne-shape '(/ (exp (- (^ x 2))) (+ x 1)) 'x) (list 'ok 1 -1 -1)))

(deftest "lean-ne: exp(-1 * x^2) — тоже семейство -1"
  (assert-equal (lean-ne-shape '(* 2 (exp (* -1 (^ x 2))) (^ (- x 3) -1)) 'x)
                (list 'ok 2 3 -1)))

; ---------- форма вне класса: причина, а не молчание ----------

(deftest "lean-ne: чужой показатель — unsupported"
  (let ((r1 (lean-ne-shape '(/ (exp (^ x 3)) (+ x 1)) 'x))
        (r2 (lean-ne-shape '(/ (exp (* 2 (^ x 2))) (+ x 1)) 'x)))
    (assert-equal (car r1) 'unsupported)
    (assert-true (string-contains? (cadr r1) "с полюсом"))
    (assert-equal (car r2) 'unsupported)))

(deftest "lean-ne: двойной полюс — unsupported"
  (let ((r (lean-ne-shape '(/ (exp (^ x 2)) (^ (+ x 1) 2)) 'x)))
    (assert-equal (car r) 'unsupported)
    (assert-equal (cadr r) "кратность полюса больше 1")))

(deftest "lean-ne: два простых полюса — unsupported"
  (let ((r (lean-ne-shape '(* (exp (^ x 2)) (^ (+ x 1) -1) (^ (- x 2) -1)) 'x)))
    (assert-equal (car r) 'unsupported)
    (assert-equal (cadr r) "произведение двух полюсов")))

(deftest "lean-ne: непонятный множитель не пропускается молча"
  (let ((r (lean-ne-shape '(* (sin x) (exp (^ x 2)) (^ (+ x 1) -1)) 'x)))
    (assert-equal (car r) 'unsupported)
    (assert-true (string-contains? (cadr r) "непонятный множитель"))))

(deftest "lean-ne: без экспоненты — unsupported"
  (let ((r (lean-ne-shape '(/ 1 (+ x 1)) 'x)))
    (assert-equal (car r) 'unsupported)
    (assert-equal (cadr r) "нет множителя e^(x^2) или e^(-x^2)")))

(deftest "lean-ne: нулевое подынтегральное — unsupported"
  (let ((r (lean-ne-shape '(* 0 (exp (^ x 2)) (^ (+ x 1) -1)) 'x)))
    (assert-equal (car r) 'unsupported)
    (assert-equal (cadr r) "нулевое подынтегральное")))

; ---------- текст .lean ----------

(deftest "lean-ne: сертификат e^(x^2) — импорт ExpRatInv, общая теорема, аксиомы"
  (let ((s (lean-ne-certificate '(/ (exp (^ x 2)) (+ x 1)) 'x "cert_one")))
    (assert-true (string? s))
    (assert-true (string-contains? s "import SpivakCalculus.ExpRatInv"))
    (assert-true (string-contains? s "theorem cert_one"))
    (assert-true (string-contains? s
      "exp_rat_simple_pole_not_elementary ℚ (1 : ℚ) (by norm_num) (-1 : ℚ) K hK"))
    (assert-true (string-contains? s "#print axioms cert_one"))
    (assert-true (string-contains? s "end Spivak.ExpSq.Gauss"))))

(deftest "lean-ne: сертификат e^(-x^2) — импорт ExpMinusSq и теорема семейства erf"
  (let ((s (lean-ne-certificate '(/ (exp (- (^ x 2))) (+ x 1)) 'x "cert_erf")))
    (assert-true (string? s))
    (assert-true (string-contains? s "import SpivakCalculus.ExpMinusSq"))
    (assert-true (string-contains? s "namespace Spivak.ExpNegSq.Gauss"))
    (assert-true (string-contains? s
      "exp_neg_sq_simple_pole_not_elementary ℚ (1 : ℚ) (by norm_num) (-1 : ℚ) K hK"))
    (assert-true (string-contains? s "#print axioms cert_erf"))))

(deftest "lean-ne: дробные A и a попадают в текст как числа ℚ"
  (let ((s (lean-ne-certificate '(* 2 (exp (^ x 2)) (^ (- (* 3 x) 5) -1)) 'x "cert_frac")))
    (assert-true (string? s))
    (assert-true (string-contains? s "((2 : ℚ) / (3 : ℚ))"))
    (assert-true (string-contains? s "((5 : ℚ) / (3 : ℚ))"))
    (assert-true (string-contains? s "theorem cert_frac"))))

(deftest "lean-ne: в тексте нет sorry/admit/axiom-объявлений"
  (let ((s (lean-ne-certificate '(/ (exp (^ x 2)) (+ x 1)) 'x "cert_clean")))
    (assert-true (not (string-contains? s "sorry")))
    (assert-true (not (string-contains? s "admit")))
    (assert-true (not (string-contains? s "axiom ")))))

(deftest "lean-ne: по умолчанию имя теоремы nonelementary"
  (let ((s (lean-ne-certificate '(/ (exp (^ x 2)) (+ x 1)) 'x)))
    (assert-true (string? s))
    (assert-true (string-contains? s "theorem nonelementary"))))

; ---------- DOMAIN.15: класс без полюса A·e^(±x²) ----------

(deftest "lean-ne: e^(x^2) без полюса — класс θ (A = 1, a = none)"
  (assert-equal (lean-ne-shape '(exp (^ x 2)) 'x) (list 'ok 1 'none 1)))

(deftest "lean-ne: e^(-x^2) без полюса — семейство erf"
  (assert-equal (lean-ne-shape '(exp (- (^ x 2))) 'x) (list 'ok 1 'none -1)))

(deftest "lean-ne: коэффициент A ≠ 1 без полюса — unsupported"
  (let ((r (lean-ne-certificate '(* 2 (exp (^ x 2))) 'x "cert_a2")))
    (assert-equal (car r) 'unsupported)
    (assert-true (string-contains? (cadr r) "A = 1"))))

(deftest "lean-ne: сертификат без полюса — exp_sq_not_elementary и нет RatFunc"
  (let ((s (lean-ne-certificate '(exp (^ x 2)) 'x "cert_exp")))
    (assert-true (string-contains? s "import SpivakCalculus.ExpSq"))
    (assert-true (string-contains? s "exp_sq_not_elementary ℚ K hK"))
    (assert-true (not (string-contains? s "RatFunc")))
    (assert-true (string-contains? s "полюса нет"))))

; ---------- DOMAIN.16: класс r-полином (P(x)·e^(±x²), сведение к остатку c) ----------

(deftest "lean-ne: (x^8+x^6+x^4)·e^(-x^2) — полиномиальный r, остаток 147/16"
  (let ((sh (lean-ne-shape '(* (+ (^ x 8) (^ x 6) (^ x 4)) (exp (- (^ x 2)))) 'x)))
    (assert-equal (car sh) 'ok)
    (assert-equal (cadr sh) 'poly)
    (assert-equal (caddr sh) -1)
    (assert-equal (nth sh 4) 147/16)
    (assert-equal (nth sh 5) '(0 0 0 0 1 0 1 0 1))))

(deftest "lean-ne: x·e^(-x^2) — остаток 0, первообразная элементарна (без сертификата)"
  (let ((r (lean-ne-certificate '(* x (exp (- (^ x 2)))) 'x "poly_elem")))
    (assert-equal (car r) 'unsupported)
    (assert-true (string-contains? (cadr r) "остаток 0"))))

(deftest "lean-ne: полиномиальный r вместе с полюсом — unsupported"
  (let ((r (lean-ne-certificate '(* (+ (^ x 4) 1) (exp (^ x 2)) (^ (+ x 1) -1)) 'x "poly_pole")))
    (assert-equal (car r) 'unsupported)
    (assert-true (string-contains? (cadr r) "полюс"))))

(deftest "lean-ne: сертификат r-полинома e^(-x^2) — обёртка neg_two_X и ExpMinusSq"
  (let ((s (lean-ne-certificate '(* (+ (^ x 8) (^ x 6) (^ x 4)) (exp (- (^ x 2)))) 'x "poly_neg")))
    (assert-true (string? s))
    (assert-true (string-contains? s "import SpivakCalculus.ExpMinusSq"))
    (assert-true (string-contains? s "Spivak.NeGen.ratFunc_no_solution_neg_two_X"))
    (assert-true (string-contains? s "exp_neg_sq_rat_not_elementary"))
    (assert-true (string-contains? s "остаток c = 147/16"))))

(deftest "lean-ne: сертификат r-полинома e^(x^2) — обёртка two_X и ExpRat"
  (let ((s (lean-ne-certificate '(* (+ (^ x 4) (^ x 2) 1) (exp (^ x 2))) 'x "poly_pos")))
    (assert-true (string? s))
    (assert-true (string-contains? s "import SpivakCalculus.ExpRat"))
    (assert-true (string-contains? s "Spivak.NeGen.ratFunc_no_solution_two_X"))
    (assert-true (string-contains? s "exp_rat_not_elementary"))
    (assert-true (string-contains? s "остаток c = 5/4"))))

; ---------- DOMAIN.17: класс e^(±x^k), k ≥ 3 (остаток степени < deg b) ----------

(deftest "lean-ne: x^5·e^(-x^4) — класс expk, Q = -x²/4, остаток x/2"
  (let ((sh (lean-ne-shape '(* (^ x 5) (exp (- (^ x 4)))) 'x)))
    (assert-equal (car sh) 'ok)
    (assert-equal (cadr sh) 'expk)
    (assert-equal (caddr sh) 4)
    (assert-equal (cadddr sh) -1)
    (assert-equal (nth sh 4) '(0 0 -1/4))
    (assert-equal (nth sh 5) '(0 1/2))))

(deftest "lean-ne: x^3·e^(-x^4) — остаток 0, первообразная элементарна"
  (let ((r (lean-ne-certificate '(* (^ x 3) (exp (- (^ x 4)))) 'x "e0")))
    (assert-equal (car r) 'unsupported)
    (assert-true (string-contains? (cadr r) "остаток 0"))))

(deftest "lean-ne: e^(±x^3) пока не поддержан"
  (let ((r (lean-ne-certificate '(* (^ x 2) (exp (^ x 3))) 'x "e3")))
    (assert-equal (car r) 'unsupported)
    (assert-true (string-contains? (cadr r) "e^(±x^3)"))))

(deftest "lean-ne: сертификат e^(-x^4) — модуль ExpNegQuartic и обёртка neg_four_cube_X"
  (let ((s (lean-ne-certificate '(* (^ x 5) (exp (- (^ x 4)))) 'x "q4")))
    (assert-true (string? s))
    (assert-true (string-contains? s "import SpivakCalculus.ExpNegQuartic"))
    (assert-true (string-contains? s "ratFunc_no_solution_neg_four_cube_X"))
    (assert-true (string-contains? s "exp_neg_quartic_rat_not_elementary"))))

; ---------- DOMAIN.18: параметрический квадратичный показатель e^(c2·x² + c1·x + c0) ----------

(deftest "lean-ne: e^((a+bx)(c+dx)) — c2 = b·d, c1 = a·d + b·c, P = 1"
  (assert-equal (lean-ne-shape '(exp (+ (* a c) (* a d x) (* b c x) (* b d (^ x 2)))) 'x)
                (list 'ok 'quad '(* b d) '(+ (* a d) (* b c)) '(1)))
  ; нераскрытая форма того же показателя
  (assert-equal (lean-ne-shape '(exp (* (+ a (* b x)) (+ c (* d x)))) 'x)
                (list 'ok 'quad '(* b d) '(+ (* a d) (* b c)) '(1))))

(deftest "lean-ne: сертификат e^((a+bx)(c+dx)) — поле k, гипотеза bd ≠ 0, модуль ExpQuadParam"
  (let ((s (lean-ne-certificate '(exp (+ (* a c) (* a d x) (* b c x) (* b d (^ x 2))))
                                'x "cert_param")))
    (assert-true (string? s))
    (assert-true (string-contains? s "import SpivakCalculus.ExpQuadParam"))
    (assert-true (string-contains? s "(k : Type*) [Field k] [CharZero k]"))
    (assert-true (string-contains? s "(h2 : (b * d)"))
    (assert-true (string-contains? s "Gauss k (b * d) ((a * d) + (b * c))"))
    (assert-true (string-contains? s "exp_quad_param_not_elementary k (b * d) ((a * d) + (b * c)) h2 K hK"))))

(deftest "lean-ne: e^(2x^2) — числовой c2, сертификат над ℚ без параметров"
  (assert-equal (lean-ne-shape '(exp (* 2 (^ x 2))) 'x) (list 'ok 'quad 2 0 '(1)))
  (let ((s (lean-ne-certificate '(exp (* 2 (^ x 2))) 'x "cert_two")))
    (assert-true (string? s))
    (assert-true (string-contains? s "Gauss ℚ (2 : ℚ) (0 : ℚ)"))
    (assert-true (string-contains? s "(by norm_num) K hK"))))

; ---------- DOMAIN.19: полиномиальный множитель P(x)·e^(quad) ----------

(deftest "lean-ne: x·e^((a+bx)(c+dx)) — P = x, псевдоделение d = 2bd, r = -(ad+bc)"
  (let ((sh (lean-ne-shape '(* x (exp (+ (* a c) (* a d x) (* b c x) (* b d (^ x 2))))) 'x)))
    (assert-equal (lean-ne-shape '(* x (exp (* 2 (^ x 2)))) 'x) (list 'ok 'quad 2 0 '(0 1)))
    (assert-equal (car sh) 'ok)
    (assert-equal (nth sh 4) '(0 1)))
  (let ((s (lean-ne-certificate '(* x (exp (+ (* a c) (* a d x) (* b c x) (* b d (^ x 2)))))
                                'x "cert_poly")))
    (assert-true (string? s))
    (assert-true (string-contains? s "exp_quad_param_poly_not_elementary"))
    (assert-true (string-contains? s "(hd : ((2 : k) * (b * d))"))
    (assert-true (string-contains? s "(hr : (-((a * d) + (b * c))) ≠ 0)"))
    (assert-true (string-contains? s "(algebraMap k[X] (RatFunc k) ((C (1 : k) * X ^ 1)))"))))

(deftest "lean-ne: числовой множитель 2·e^(2x^2) — теперь сертификат, а не отказ"
  (let ((s (lean-ne-certificate '(* 2 (exp (* 2 (^ x 2)))) 'x "cert_c2a")))
    (assert-true (string? s))
    (assert-true (string-contains? s "exp_quad_param_poly_not_elementary ℚ"))
    (assert-true (string-contains? s "(C (2 : ℚ))) (0 : ℚ[X]) (1 : ℚ) (2 : ℚ)"))))

(deftest "lean-ne: x·e^(2x^2) — остаток 0, первообразная элементарна"
  (let ((r (lean-ne-certificate '(* x (exp (* 2 (^ x 2)))) 'x "c2p")))
    (assert-equal (car r) 'unsupported)
    (assert-true (string-contains? (cadr r) "остаток 0"))))

(deftest "lean-ne: линейный показатель и третья степень — не квадратичная ветка"
  (assert-equal (car (lean-ne-shape '(exp (* 5 x)) 'x)) 'unsupported)
  (assert-equal (car (lean-ne-shape '(exp (* 2 (^ x 3))) 'x)) 'unsupported))

