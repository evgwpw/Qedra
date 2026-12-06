; LEAN.KERNEL.3: генератор связей (rels) и коэффициентов для ядра (lib/lean/rel.lisp).
; Случай 112-й теоремы: (x·sqrt(x²−1))' против (2x²−1)/sqrt(x²−1) — тождество держится
; только по модулю связи s² = x²−1, коэффициент «с множителем» равен 1.

(deftest "lean-rel: 112 — связь s^2 = x^2-1, множитель s, коэффициент 1"
  (let ((r (lean-rel-certificate '(* x (sqrt (- (^ x 2) 1)))
                                 '(/ (- (* 2 (^ x 2)) 1) (sqrt (- (^ x 2) 1)))
                                 'x)))
    (assert-equal (list '(- (^ x 2) 1)) (car r))
    (assert-equal (list 'a1) (cadr r))
    (assert-equal 'a1 (caddr r))
    (assert-equal (list 1) (cadddr r))))

(deftest "lean-rel: без корня связей нет, разность уже ноль"
  (let ((r (lean-rel-certificate '(^ x 2) '(* 2 x) 'x)))
    (assert-equal '() (car r))
    (assert-equal '() (cadr r))
    (assert-equal (cadddr r) '())))

(deftest "lean-rel: неверная первообразная — разложение не находится"
  (let ((r (lean-rel-certificate '(* x (sqrt (- (^ x 2) 1))) '(^ x 2) 'x)))
    (assert-equal 'unsupported (car r))))

(deftest "lean-rel: литерал тройки для 112 — множитель s, связь s^2 = x^2-1, коэффициент 1"
  (assert-equal
    (lean-rel-lean '(* x (sqrt (- (^ x 2) 1)))
                   '(/ (- (* 2 (^ x 2)) 1) (sqrt (- (^ x 2) 1)))
                   'x)
    (string-append
      "m := [(1, [((.sqrt (.sub (.powNat (.var 0) 2) (.lit 1))), 1)])]\n"
      "ws := [({ lhs := .powNat (.sqrt (.sub (.powNat (.var 0) 2) (.lit 1))) 2, "
      "rhs := (.sub (.powNat (.var 0) 2) (.lit 1)) }, [(1, [])])]")))

; Без скобок и аскрипции Lean читает `.lit 1/2` как деление всего терма `.lit 1` на 2
; (`HDiv AExpr ℕ ?m`) и не выводит тип `.lit` — 27 строк пилота падали именно на этом.
(deftest "lean-rel: дробный литерал — со скобками и аскрипцией ℚ"
  (assert-equal (lean-rel-kernel '(* 1/2 (^ x 2)) 'x 'x)
                "#eval checkIntegral (.mul (.lit (1/2 : ℚ)) (.powNat (.var 0) 2)) (.var 0) 0")
  (assert-equal (lean-rel-kernel '(* -7/3 x) '-7/3 'x)
                "#eval checkIntegral (.mul (.lit (-7/3 : ℚ)) (.var 0)) (.lit (-7/3 : ℚ)) 0")
  (assert-equal (lean-rel-kernel '(* 3 (^ x 2)) 'x 'x)
                "#eval checkIntegral (.mul (.lit 3) (.powNat (.var 0) 2)) (.var 0) 0"))

; ln — та же натуральная экспонента обратная функция, что log (diff даёт x^-1 у обоих);
; ответы CAS пишут её как ln, поэтому без перевода терялось 255 задач из 567.
(deftest "lean-rel: ln печатается как .log"
  (assert-equal (lean-rel-kernel '(ln x) '(/ 1 x) 'x)
                "#eval checkIntegral (.log (.var 0)) (.div (.lit 1) (.var 0)) 0")
  (assert-equal (lean-rel-kernel '(ln (^ x 2)) 'x 'x)
                "#eval checkIntegral (.log (.powNat (.var 0) 2)) (.var 0) 0"))

; sin/cos добавлены в AExpr ядра (шаг LEAN.KERNEL.8); остальная тригонометрия — нет.
(deftest "lean-rel: sin и cos печатаются своими атомами"
  (assert-equal (lean-rel-kernel '(cos x) '(* -1 (sin x)) 'x)
                "#eval checkIntegral (.cos (.var 0)) (.mul (.lit (-1 : ℚ)) (.sin (.var 0))) 0")
  (assert-equal (lean-rel-kernel '(sin (^ x 2)) '(* 2 x (cos (^ x 2))) 'x)
                "#eval checkIntegral (.sin (.powNat (.var 0) 2)) (.mul (.lit 2) (.mul (.var 0) (.cos (.powNat (.var 0) 2)))) 0")
  (assert-equal (lean-rel-kernel '(* 1/2 (sin (^ x 2))) '(cos (^ x 2)) 'x)
                "#eval checkIntegral (.mul (.lit (1/2 : ℚ)) (.sin (.powNat (.var 0) 2))) (.cos (.powNat (.var 0) 2)) 0"))

; обратные тригонометрические (шаг LEAN.KERNEL.9); с шага LEAN.KERNEL.17 при корнях
; в производной печатается rel-проверка со связями, а не плоский счёт.
(deftest "lean-rel: atan печатается плоской проверкой, asin и acos — со связями"
  (assert-equal (lean-rel-kernel '(atan x) '(/ 1 (+ 1 (^ x 2))) 'x)
                "#eval checkIntegral (.atan (.var 0)) (.div (.lit 1) (.add (.lit 1) (.powNat (.var 0) 2))) 0")
  (assert-equal (lean-rel-kernel '(asin x) '(/ 1 (sqrt (- 1 (^ x 2)))) 'x)
                "#eval checkIntegralRatRel [((.sqrt (.add (.lit 1) (.var 0))), [(1, []), (1, [((.var 0), 1)])]), ((.sqrt (.add (.lit 1) (.mul (.lit (-1 : ℚ)) (.var 0)))), [(1, []), (-1, [((.var 0), 1)])]), ((.sqrt (.add (.lit 1) (.mul (.lit (-1 : ℚ)) (.powNat (.var 0) 2)))), [(1, []), (-1, [((.var 0), 2)])])] 4 0 (.asin (.var 0)) (.div (.lit 1) (.sqrt (.add (.lit 1) (.mul (.lit (-1 : ℚ)) (.powNat (.var 0) 2)))))")
  (assert-equal (lean-rel-kernel '(acos x) '(/ -1 (sqrt (- 1 (^ x 2)))) 'x)
                "#eval checkIntegralRatRel [((.sqrt (.add (.lit 1) (.var 0))), [(1, []), (1, [((.var 0), 1)])]), ((.sqrt (.add (.lit 1) (.mul (.lit (-1 : ℚ)) (.var 0)))), [(1, []), (-1, [((.var 0), 1)])]), ((.sqrt (.add (.lit 1) (.mul (.lit (-1 : ℚ)) (.powNat (.var 0) 2)))), [(1, []), (-1, [((.var 0), 2)])])] 4 0 (.acos (.var 0)) (.div (.lit (-1 : ℚ)) (.sqrt (.add (.lit 1) (.mul (.lit (-1 : ℚ)) (.powNat (.var 0) 2)))))"))

; Обратные гиперболические печатаются через log/sqrt: своих конструкторов в AExpr нет,
; производная сводится рациональной нормализацией (проверено research/lean/kernel-invhyp-checks.lean).
(deftest "lean-rel: atanh печатается через log, asinh и acosh — со связями по корню"
  (assert-equal (lean-rel-kernel '(atanh x) '(/ 1 (- 1 (^ x 2))) 'x)
                "#eval checkIntegral (.mul (.lit (1/2 : ℚ)) (.log (.div (.add (.lit 1) (.var 0)) (.sub (.lit 1) (.var 0))))) (.div (.lit 1) (.sub (.lit 1) (.powNat (.var 0) 2))) 0")
  (assert-equal (lean-rel-kernel '(asinh x) '(/ 1 (sqrt (+ (^ x 2) 1))) 'x)
                "#eval checkIntegralRatRel [((.sqrt (.add (.lit 1) (.powNat (.var 0) 2))), [(1, []), (1, [((.var 0), 2)])])] 4 0 (.log (.add (.var 0) (.sqrt (.add (.powNat (.var 0) 2) (.lit 1))))) (.div (.lit 1) (.sqrt (.add (.lit 1) (.powNat (.var 0) 2))))")
  (assert-equal (lean-rel-kernel '(acosh x) '(/ 1 (sqrt (- (^ x 2) 1))) 'x)
                "#eval checkIntegralRatRel [((.sqrt (.add (.lit (-1 : ℚ)) (.var 0))), [(-1, []), (1, [((.var 0), 1)])]), ((.sqrt (.add (.lit 1) (.var 0))), [(1, []), (1, [((.var 0), 1)])]), ((.sqrt (.add (.lit (-1 : ℚ)) (.powNat (.var 0) 2))), [(-1, []), (1, [((.var 0), 2)])])] 4 0 (.log (.add (.var 0) (.sqrt (.sub (.powNat (.var 0) 2) (.lit 1))))) (.div (.lit 1) (.sqrt (.add (.lit (-1 : ℚ)) (.powNat (.var 0) 2))))"))

; int_0049 каталога 50: редукция s² = x²−1 нужна, плоский счёт даёт false.
; Печатаются обе формы атома (`-1+x²` из diff и `x²−1` из ответа): canon ядра их не смешивает.
(deftest "lean-rel: int_0049 — rel-проверка с двумя печатными формами атома"
  (assert-equal (lean-rel-kernel '(atan (sqrt (- (^ x 2) 1)))
                                 '(/ 1 (* x (sqrt (- (^ x 2) 1)))) 'x)
                "#eval checkIntegralRatRel [((.sqrt (.add (.lit (-1 : ℚ)) (.powNat (.var 0) 2))), [(-1, []), (1, [((.var 0), 2)])])] 4 0 (.atan (.sqrt (.add (.lit (-1 : ℚ)) (.powNat (.var 0) 2)))) (.div (.lit 1) (.mul (.var 0) (.sqrt (.add (.lit (-1 : ℚ)) (.powNat (.var 0) 2)))))"))

; Радиканда с делением в Poly ядра не выражается (знаменатель связи был бы ≠ 1) — остаётся плоский счёт.
(deftest "lean-rel: радиканда с делением — плоская проверка без связей"
  (assert-equal (lean-rel-kernel '(atan (sqrt (/ 1 x))) '(/ 1 (+ (^ x 2) 1)) 'x)
                "#eval checkIntegral (.atan (.sqrt (.div (.lit 1) (.powNat (.var 0) 1)))) (.div (.lit 1) (.add (.powNat (.var 0) 2) (.lit 1))) 0"))

; Гиперболические печатаются через exp: cosh u = (e^u+e^−u)/2, sinh u = (e^u−e^−u)/2, tanh — их отношение.
; Литерал -1 обязательно в скобках с типом: `(.lit -1)` Lean читает как вычитание (та же ловушка, что 1/2).
(deftest "lean-rel: tanh печатается через exp, минус — со скобками и типом"
  (assert-equal (lean-rel-kernel '(tanh x) '(/ 1 (^ (cosh x) 2)) 'x)
                (string-append
                  "#eval checkIntegral (.div (.sub (.exp (.var 0)) (.exp (.mul (.lit (-1 : ℚ)) (.var 0)))) "
                  "(.add (.exp (.var 0)) (.exp (.mul (.lit (-1 : ℚ)) (.var 0))))) "
                  "(.div (.lit 1) (.powNat (.mul (.lit (1/2 : ℚ)) (.add (.exp (.var 0)) "
                  "(.exp (.mul (.lit (-1 : ℚ)) (.var 0))))) 2)) 0")))


; Эллиптический интеграл первого рода (шаг LEAN.ELLIPTIC.WIRE): ядро знает (.ellipticF амплитуда k)
; при рациональном модуле; модуль-выражение и elliptic_e остаются вне грамматики AExpr.
(deftest "lean-rel: elliptic-f печатается как (.ellipticF ...) с рациональным модулем"
  (assert-equal (lean-rel-kernel '(elliptic-f x 1/2) '(/ 1 (sqrt (- 1 (* 1/4 (^ (sin x) 2))))) 'x)
                "#eval checkIntegral (.ellipticF (.var 0) (1/2 : ℚ)) (.div (.lit 1) (.sqrt (.add (.lit 1) (.mul (.lit (-1/4 : ℚ)) (.powNat (.sin (.var 0)) 2))))) 0"))

(deftest "lean-rel: elliptic-f с символьным модулем и elliptic_e — вне грамматики"
  (assert-equal (lean-rel-kernel '(elliptic-f x k) '(/ 1 (sqrt (- 1 (* (^ k 2) (^ (sin x) 2))))) 'x)
                "unsupported: выражение вне грамматики AExpr")
  (assert-equal (lean-rel-kernel '(elliptic-e x 1/2) '(/ 1 (sqrt (- 1 (* 1/4 (^ (sin x) 2))))) 'x)
                "unsupported: выражение вне грамматики AExpr"))

; Параметры ответа (шаг LEAN.PARAMS): свободные буквы печатаются (.var 1), (.var 2), …
; Переменная интегрирования остаётся (.var 0); %i параметром не считается.
(deftest "lean-rel: параметры ответа печатаются как .var 1 и .var 2"
  (assert-equal (lean-rel-kernel '(+ (* 1/2 a (^ x 2)) (* b x)) '(+ (* a x) b) 'x)
                (string-append
                  "#eval checkIntegral (.add (.mul (.lit (1/2 : ℚ)) (.mul (.var 1) (.powNat (.var 0) 2))) "
                  "(.mul (.var 2) (.var 0))) (.add (.mul (.var 1) (.var 0)) (.var 2)) 0")))

(deftest "lean-rel: параметр в аргументе sin — тот же .var 1 в обеих частях"
  (assert-equal (lean-rel-kernel '(* (sin (* a x)) 1) '(* a (cos (* a x))) 'x)
                (string-append
                  "#eval checkIntegral (.mul (.sin (.mul (.var 1) (.var 0))) (.lit 1)) "
                  "(.mul (.var 1) (.cos (.mul (.var 1) (.var 0)))) 0")))

(deftest "lean-rel: %i параметром не считается — вне грамматики"
  (assert-equal (lean-rel-kernel '(* %i x) '%i 'x)
                "unsupported: выражение вне грамматики AExpr"))

; Разложение дробной степени (шаг LEAN.RPOW.NORM): x^(p/q) = (x^(1/q))^p;
; с шага LEAN.RPOWATOM при q ≥ 3 печатается связь общего вида s^q = x.
(deftest "lean-rel: x^(4/3) раскладывается в (x^(1/3))^4"
  (assert-equal (lean-rel-kernel '(/ (^ x 4/3) 4/3) '(^ x 1/3) 'x)
                "#eval checkIntegralRatRelN [((.rpow (.var 0) (1/3 : ℚ)), 3, [(1, [((.var 0), 1)])])] 8 0 (.div (.powNat (.rpow (.var 0) (1/3 : ℚ)) 4) (.lit (4/3 : ℚ))) (.rpow (.var 0) (1/3 : ℚ))"))

(deftest "lean-rel: x^(13/2) раскладывается в x^6·√x"
  (assert-equal (lean-rel-kernel '(* 2/13 (^ x 13/2)) '(^ x 11/2) 'x)
                (string-append
                  "#eval checkIntegral (.mul (.lit (2/13 : ℚ)) (.mul (.powNat (.var 0) 6) "
                  "(.sqrt (.var 0)))) (.mul (.powNat (.var 0) 5) (.sqrt (.var 0))) 0")))

(deftest "lean-rel: отрицательная дробная степень — обратная величина разложения"
  (assert-equal (lean-rel-kernel '(/ (^ x (- 0 2/3)) (- 0 2/3)) '(^ x (- 0 5/3)) 'x)
                "#eval checkIntegralRatRelN [((.rpow (.var 0) (1/3 : ℚ)), 3, [(1, [((.var 0), 1)])])] 8 0 (.div (.div (.lit 1) (.powNat (.rpow (.var 0) (1/3 : ℚ)) 2)) (.sub (.lit 0) (.lit (2/3 : ℚ)))) (.div (.lit 1) (.powNat (.rpow (.var 0) (1/3 : ℚ)) 5))"))

; tan/cot/coth раскрываются отношением (шаг LEAN.TRIG): в AExpr их нет,
; домен даёт Conds деления.
(deftest "lean-rel: tan печатается как sin/cos"
  (assert-equal (lean-rel-kernel '(- (log (cos x))) '(tan x) 'x)
                "#eval checkIntegral (.sub (.lit 0) (.log (.cos (.var 0)))) (.div (.sin (.var 0)) (.cos (.var 0))) 0"))

(deftest "lean-rel: cot печатается как cos/sin"
  (assert-equal (lean-rel-kernel '(log (sin x)) '(cot x) 'x)
                "#eval checkIntegral (.log (.sin (.var 0))) (.div (.cos (.var 0)) (.sin (.var 0))) 0"))

; Мнимая функция ошибок (шаг LEAN.ERFI): голова erfi и константа π — конструкторы ядра;
; производная erfi содержит √π, поэтому π печатается отдельным атомом (.pi).
(deftest "lean-rel: erfi печатается как (.erfi ...), π — как (.pi)"
  (assert-equal (lean-rel-kernel '(- (* x (erfi x)) (/ (exp (^ x 2)) (sqrt pi))) '(erfi x) 'x)
                (string-append
                  "#eval checkIntegral (.sub (.mul (.var 0) (.erfi (.var 0))) "
                  "(.div (.exp (.powNat (.var 0) 2)) (.sqrt (.pi)))) (.erfi (.var 0)) 0")))

(deftest "lean-rel: π в ответе — константа (.pi), а не параметр"
  (assert-equal (lean-rel-kernel '(* pi x) 'pi 'x)
                "#eval checkIntegral (.mul (.pi) (.var 0)) (.pi) 0"))

; Параметры в радиканде (шаг LEAN.PARAMREL): атомы .var k допустимы в P, поэтому
; связь s² = a+bx² строится, и деление на корень редуцируется, а не уходит в checkIntegral.
(deftest "lean-rel: связь с параметром в радиканде"
  (assert-equal (lean-rel-kernel '(/ (sqrt (+ a (* b (^ x 2)))) b) '(/ x (sqrt (+ a (* b (^ x 2))))) 'x)
                "#eval checkIntegralRatRel [((.sqrt (.add (.var 1) (.mul (.var 2) (.powNat (.var 0) 2)))), [(1, [((.var 1), 1)]), (1, [((.var 0), 2), ((.var 2), 1)])])] 4 0 (.div (.sqrt (.add (.var 1) (.mul (.var 2) (.powNat (.var 0) 2)))) (.var 2)) (.div (.var 0) (.sqrt (.add (.var 1) (.mul (.var 2) (.powNat (.var 0) 2)))))"))

(deftest "lean-rel: постоянный корень √c рядом с параметрической радикандой"
  (assert-equal (lean-rel-kernel '(/ (sqrt (+ a (* b (^ x 2)))) (* b (sqrt c)))
                                 '(/ x (* (sqrt c) (sqrt (+ a (* b (^ x 2)))))) 'x)
                "#eval checkIntegralRatRel [((.sqrt (.add (.var 1) (.mul (.var 2) (.powNat (.var 0) 2)))), [(1, [((.var 1), 1)]), (1, [((.var 0), 2), ((.var 2), 1)])]), ((.sqrt (.var 3)), [(1, [((.var 3), 1)])])] 4 0 (.div (.sqrt (.add (.var 1) (.mul (.var 2) (.powNat (.var 0) 2)))) (.mul (.var 2) (.sqrt (.var 3)))) (.div (.var 0) (.mul (.sqrt (.var 3)) (.sqrt (.add (.var 1) (.mul (.var 2) (.powNat (.var 0) 2))))))"))

; Показатель корня 3 и 4 (шаг LEAN.RPOWATOM): связь печатается тройкой (атом, n, P),
; производная `a^q` идёт через тот же атом `a^q`, поэтому `x^(4/3)` и `x^(1/3)` сводятся.
(deftest "lean-rel: кубический корень — связь общего вида s³ = P"
  (assert-equal (lean-rel-kernel '(* 3/4 (^ x 4/3)) '(^ x 1/3) 'x)
                "#eval checkIntegralRatRelN [((.rpow (.var 0) (1/3 : ℚ)), 3, [(1, [((.var 0), 1)])])] 8 0 (.mul (.lit (3/4 : ℚ)) (.powNat (.rpow (.var 0) (1/3 : ℚ)) 4)) (.rpow (.var 0) (1/3 : ℚ))"))

; Форма радиканды в ответе (шаг LEAN.RELSRC): `diff` печатает `1 + (−2)x`, а в `F` стоит `1 − 2x`;
; связь нужна и для формы из самого ответа, иначе редукция её атомы не трогает.
(deftest "lean-rel: радиканда ответа в другой форме — связь из самого F"
  (assert-equal (lean-rel-kernel '(^ (- 1 (* 2 x)) 3/2) '(* -3 (sqrt (- 1 (* 2 x)))) 'x)
                "#eval checkIntegralRatRel [((.sqrt (.add (.lit 1) (.mul (.lit (-2 : ℚ)) (.var 0)))), [(1, []), (-2, [((.var 0), 1)])])] 4 0 (.mul (.add (.lit 1) (.mul (.lit (-2 : ℚ)) (.var 0))) (.sqrt (.add (.lit 1) (.mul (.lit (-2 : ℚ)) (.var 0))))) (.mul (.lit (-3 : ℚ)) (.sqrt (.add (.lit 1) (.mul (.lit (-2 : ℚ)) (.var 0)))))"))

; Имена параметров: снимок переименовал постоянную E во входах в e1, ответы остались с e.
; Эмиттер заменяет e1 на e (тот же параметр), иначе стороны расходятся по имени атома.
(deftest "lean-rel: e1 во входе и e в ответе — один параметр"
  (assert-equal (lean-rel-kernel '(log (+ e x)) '(/ 1 (+ e1 x)) 'x)
                (lean-rel-kernel '(log (+ e x)) '(/ 1 (+ e x)) 'x))
  ; при e во входе замены нет — иначе склеились бы разные параметры
  (assert-true (not (equal? (lean-rel-kernel '(log (+ e x)) '(/ 1 (+ e1 e x)) 'x)
                           (lean-rel-kernel '(log (+ e x)) '(/ 1 (+ e x)) 'x)))))

; Аргумент exp/log печатается канонически (`together` + раскрытие): одна и та же рациональная
; функция даёт один атом, иначе ядро видит два разных `exp`.
(deftest "lean-rel: аргумент exp канонизируется"
  (assert-equal (lean-rel-kernel '(exp (/ 1 (- x 2))) 'x 'x)
                (lean-rel-kernel '(exp (/ 2 (- (* 2 x) 4))) 'x 'x))
  ; не рациональный аргумент не ломается
  (assert-true (string? (lean-rel-kernel '(exp (sin x)) 'x 'x))))
