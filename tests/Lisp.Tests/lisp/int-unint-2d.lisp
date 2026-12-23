; INT.UNINT.2d/D1a — таблица W в ступени int-polylog (lib/integrate/polylog.lisp): «по частям» с u = W(a·x^m).
; Подстановка t = W(a·x^m): ∫x^k·G(W(a·x^m))dx = (1/m)·a^{−p}·∫t^{p−1}·e^{pt}·(1+t)·G(t)dt, p = (k+1)/m;
; при целых показателях ответ — многочлен от W, иначе — неполная гамма Γ(j+1, −p·t).
; Вход как у стенда: (math-eval "integrate(<вход>, x)"). Ответ принимается int-check (формальная производная
; + численная сверка) и независимо проверяется квадратурой Симпсона по самому подынтегральному (значения lambert_w).
; Вне таблицы (polylog с символьным порядком, W от линейного аргумента) — честный отказ, ложных ответов нет.

(define (u2d-open? r) (or (not (pair? r)) (contains-sym? r 'integrate)))
(define (u2d-int s) (try (math-eval (string-append "integrate(" s ", x)")) (lambda (e) #f)))

; значение выражения в точке p при a = 1/2 (ответ может быть комплексным — берём вещественную часть)
(define (u2d-fv e p)
  (let ((v (try (integrate::int-cx-parts (eval-num (subst (list (list 'a 1/2) (list 'x p)) e))) (lambda (er) #f))))
    (and v (car v))))

; квадратура Симпсона ∫_lo^hi f dx при a = 1/2 (f вещественно на отрезке)
(define (u2d-simpson f lo hi n)
  (let ((h (/ (- hi lo) n)))
    (* h 1/3
       (foldl (lambda (acc i)
                (+ acc (* (cond ((or (= i 0) (= i n)) 1) ((= (remainder i 2) 1) 4) (else 2))
                          (u2d-fv f (+ lo (* i h))))))
              0 (range (+ n 1))))))

; F(b) − F(a) против квадратуры подынтегрального
(define (u2d-def-ok? F f lo hi)
  (let ((d (- (u2d-fv F hi) (u2d-fv F lo))) (q (u2d-simpson f lo hi 400)))
    (and d q (< (abs (- d q)) 0.000001))))

; ответ на форму: не открытый, проходит int-check, и (если задан отрезок) сходится с квадратурой
(define (u2d-case s lo hi)
  (let ((F (u2d-int s)) (f (math-read s)))
    (assert-true (not (u2d-open? F)))
    (assert-true (int-check F f 'x))
    (assert-true (u2d-def-ok? F f lo hi))
    F))

; ---------- 1. таблица W: x^k·W(a·x^2)^n ----------

(deftest "int-unint-2d/D1a: x^k·W(a·x^2)^n — ответ там, где прежде был отказ «функция вне башни exp-log»"
  ; 8.9/153, /157, /166, /180, /206 — замер до шага: ответа не было ни у одной из 41 задачи подраздела 8.9
  (let ((F (u2d-case "x^2*lambert_w(a*x^2)" 1.0 2.0)))
    (assert-true (contains-sym? F 'gamma)))
  (u2d-case "lambert_w(a*x^2)" 1.0 2.0)
  (u2d-case "lambert_w(a*x^2)/x^4" 1.0 2.0)
  (u2d-case "lambert_w(a*x^2)^2" 1.0 2.0)
  (let ((F (u2d-case "lambert_w(a*x^2)^3/x^2" 1.0 2.0)))
    (assert-true (contains-sym? F 'gamma)))
  (u2d-case "lambert_w(a*x^2)^(-2)" 1.0 2.0)
  (u2d-case "x^4/lambert_w(a*x^2)" 1.0 2.0)
  (u2d-case "1/(x^2*lambert_w(a*x^2)^2)" 1.0 2.0))

; ---------- 2. семейство 1/(1 + W(a·x^m)) ----------

(deftest "int-unint-2d/D1a: 1/(1 + W(a·x^m)) — 8.9/355, /359, /377"
  (let ((F (u2d-case "1/(x^2*(lambert_w(a*x^2) + 1))" 1.0 2.0)))
    (assert-true (contains-sym? F 'gamma)))
  (u2d-case "1/(lambert_w(a*x^2) + 1)" 1.0 2.0)
  (u2d-case "x^2/(lambert_w(a*x^2) + 1)" 1.0 2.0)
  (u2d-case "1/(lambert_w(a/x^2) + 1)" 1.0 2.0)
  (u2d-case "1/(x^4*(lambert_w(a/x^2) + 1))" 1.0 2.0))

; ---------- 3. целые показатели — многочлен от W; сверка с эталоном источника (8.9/177) ----------

(deftest "int-unint-2d/D1a: x·W(a·x^2)^3 — ответ совпадает с эталоном источника (8.9/177)"
  ; эталон главы 8.9: x²·W³/2 − 3x²·W²/2 + 9x²·W/2 − 9x² + 9x²/W (показатели целые — без Γ)
  (let* ((F (u2d-case "x*lambert_w(a*x^2)^3" 1.0 2.0))
         (ref '(+ (* 1/2 (^ x 2) (^ (lambert_w (* a (^ x 2))) 3))
                  (* -3/2 (^ x 2) (^ (lambert_w (* a (^ x 2))) 2))
                  (* 9/2 (^ x 2) (lambert_w (* a (^ x 2))))
                  (* -9 (^ x 2))
                  (* 9 (^ x 2) (^ (lambert_w (* a (^ x 2))) -1)))))
    (assert-true (not (contains-sym? F 'gamma)))
    (assert-true (< (abs (- (u2d-fv F 1.7) (u2d-fv ref 1.7))) 1e-9)))
  ; целый p и при m = 1: ∫x²·W(a·x) = x³·(W/3 − 1/9 + 1/(9W) − 2/(27W²) + 2/(81W³))
  (u2d-case "x^2*lambert_w(a*x)" 1.0 2.0))

; ---------- 4. ветвь при чётном m и чётном k: ответ верен и на x < 0 ----------

(deftest "int-unint-2d/D1a: чётное m и чётное k — ответ верен также при x < 0 (множитель sgn(x))"
  ; без sgn(x) t-выражение чётно, а первообразная чётного подынтегрального нечётна: F′ = −f при x < 0
  (u2d-case "lambert_w(a*x^2)/x^2" -2.0 -1.0)
  (u2d-case "x^2*lambert_w(a*x^2)" -2.0 -1.0)
  (u2d-case "1/(x^2*(lambert_w(a*x^2) + 1))" -2.0 -1.0))

; ---------- 5. границы таблицы: честный отказ ----------

(deftest "int-unint-2d: вне таблицы — честный отказ (polylog с символьным порядком, W от линейного аргумента)"
  ; 8.8/116, /114 — порядок Li_s символьный: сведение к Li_{s+1} не замыкается
  (assert-true (u2d-open? (u2d-int "polylog(n, a*x)/x^2")))
  (assert-true (u2d-open? (u2d-int "polylog(n, a*x)")))
  ; 8.9/28, /34 — W от линейного аргумента a + b·x (не моном a·x^m): вне подстановки t
  (assert-true (u2d-open? (u2d-int "lambert_w(a + b*x)/x")))
  (assert-true (u2d-open? (u2d-int "lambert_w(a + b*x)^2/x^2")))
  ; k = −1 (p = 0) берут прежние ступени: ∫W(a·x)/x = W + W²/2 — как прежде
  (assert-equal (math-eval "integrate(lambert_w(a*x)/x, x)")
                '(+ (lambert_w (* a x)) (* 1/2 (^ (lambert_w (* a x)) 2)))))

; ---------- 6. подделки отвергаются ----------

(deftest "int-unint-2d: подделка ответа таблицы W отвергается (знак, множитель, другой вход)"
  (let* ((f (math-read "x^2*lambert_w(a*x^2)"))
         (F (u2d-int "x^2*lambert_w(a*x^2)")))
    (assert-true (not (u2d-open? F)))
    (assert-true (not (int-check (list '* -1 F) f 'x)))
    (assert-true (not (int-check (list '* 2 F) f 'x)))
    (assert-true (not (int-check F (math-read "x^2*lambert_w(a*x^2)^2") 'x)))
    (assert-true (not (integrate::ipl-F-ok? (list '* -1 F) f 'x)))))

; ---------- 7. таблица Li (D2): по частям, u = a·x^n (n = 1, 2), s целое ≥ 0 ----------

(deftest "int-unint-2d/D2: x^k·Li_s(a·x) и Li_s(a·x)/x^j — ответ и int-check"
  (u2d-case "polylog(2, a*x)" 1/4 3/4)
  (u2d-case "x^4*polylog(2, a*x)" 1/4 3/4)
  (u2d-case "polylog(2, a*x)/x^3" 1/4 3/4)
  (u2d-case "polylog(1, a*x)/x^2" 1/4 3/4)
  (let ((F (u2d-case "x^2*polylog(2, a*x)" 1/4 3/4)))
    (assert-true (contains-sym? F 'polylog)))
  ; k = −1 — прежняя ступень ipl-over-x: ∫Li_s(a·x)/x = Li_{s+1}(a·x)
  (assert-equal (u2d-int "polylog(2, a*x)/x") '(polylog 3 (* a x))))

(deftest "int-unint-2d/D2: Li_s(a·x²) — чётный аргумент (8.8/27, /40, /26, /43)"
  (u2d-case "polylog(2, a*x^2)" 1/4 3/4)
  (u2d-case "polylog(3, a*x^2)" 1/4 3/4)
  (u2d-case "x^2*polylog(2, a*x^2)" 1/4 3/4)
  (u2d-case "polylog(3, a*x^2)/x^6" 1/4 3/4))

(deftest "int-unint-2d/D2: вне таблицы Li и подделки"
  (assert-true (u2d-open? (u2d-int "polylog(2, a*x^2)/(x+1)")))
  (assert-true (u2d-open? (u2d-int "polylog(2, a*x^2)/(1+x^2)")))
  (let* ((f (math-read "x^2*polylog(2, a*x^2)"))
         (F (u2d-int "x^2*polylog(2, a*x^2)")))
    (assert-true (not (u2d-open? F)))
    (assert-true (not (int-check (list '* -1 F) f 'x)))
    (assert-true (not (int-check (list '* 2 F) f 'x)))
    (assert-true (not (int-check F (math-read "x^2*polylog(3, a*x^2)") 'x)))))
