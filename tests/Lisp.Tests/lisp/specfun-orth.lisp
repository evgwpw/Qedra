; specfun-orth.lisp — LL.2a: Эрмит, обобщённый Лагерр, присоединённые Лежандра (Феррерс, фаза Кондона — Шортли), Y_l^m.
; Соглашения — DLMF 14.7.10, 14.9.3, 14.30.1, 18.3.

(define (so-t-zero? e) (equal? (simplify (expand e)) 0))
(define (so-t-at e rules) (eval-num (subst rules e)))
(define (so-t-close? a b tol) (and (number? a) (number? b) (<= (abs (- a b)) (* tol (max 1.0 (abs b))))))

; |a − b| для комплексных значений eval-num (a + b·%i)
(define (so-t-cdiff a b) (so-cabs-t (simplify (list '- a b))))
(define (so-t-re v) (simplify (subst '(%i 0) v)))
(define (so-t-im v) (simplify (subst '(%i 1) (simplify (list '- v (so-t-re v))))))
(define (so-cabs-t v)
  (if (number? v) (abs v)
      (let ((re (so-t-re v)) (im (so-t-im v))) (+ (abs re) (abs im)))))

; ---------- точные значения ----------

(deftest "LL.2a/1: H_n — таблица DLMF 18.5.13 (физический Эрмит)"
  (assert-equal (hermite-h 0 'x) 1)
  (assert-equal (hermite-h 1 'x) '(* 2 x))
  (assert-true (so-t-zero? (list '- (hermite-h 2 'x) '(+ -2 (* 4 (^ x 2))))))
  (assert-true (so-t-zero? (list '- (hermite-h 3 'x) '(+ (* -12 x) (* 8 (^ x 3))))))
  (assert-true (so-t-zero? (list '- (hermite-h 4 'x) '(+ 12 (* -48 (^ x 2)) (* 16 (^ x 4))))))
  ; старший коэффициент 2^n
  (assert-equal (nth (coefficients (hermite-h 7 'x) 'x) 7) 128)
  ; значение в точке
  (assert-equal (hermite-h 3 1/2) -5)
  ; голова при символьном или слишком большом индексе
  (assert-equal (hermite-h 'n 'x) '(hermite-h n x))
  (assert-equal (hermite-h 61 'x) '(hermite-h 61 x)))

(deftest "LL.2a/2: L_n^(α) — таблица DLMF 18.5.12, α = 0 по умолчанию"
  (assert-equal (laguerre-l 0 'x) 1)
  (assert-true (so-t-zero? (list '- (laguerre-l 1 'x) '(+ 1 (* -1 x)))))
  (assert-true (so-t-zero? (list '- (laguerre-l 2 'x) '(+ 1 (* -2 x) (* 1/2 (^ x 2))))))
  (assert-true (so-t-zero? (list '- (laguerre-l 2 'a 'x)
                                 '(+ (* 1/2 (+ a 1) (+ a 2)) (* -1 (+ a 2) x) (* 1/2 (^ x 2))))))
  (assert-equal (laguerre-l 3 0 'x) (laguerre-l 3 'x))
  (assert-equal (laguerre-l 'n 'a 'x) '(laguerre-l n a x))
  (assert-equal (laguerre-l 'n 'x) '(laguerre-l n 0 x)))

(deftest "LL.2a/3: присоединённые Лежандра P_l^m — фаза Кондона — Шортли (DLMF 14.7.10)"
  (assert-true (so-t-zero? (list '- (legendre-p 1 1 'x) '(* -1 (^ (+ 1 (* -1 (^ x 2))) 1/2)))))
  (assert-true (so-t-zero? (list '- (legendre-p 2 1 'x) '(* -3 x (^ (+ 1 (* -1 (^ x 2))) 1/2)))))
  (assert-true (so-t-zero? (list '- (legendre-p 2 2 'x) '(* 3 (+ 1 (* -1 (^ x 2)))))))
  ; m = 0 — обычный многочлен Лежандра
  (assert-equal (legendre-p 3 0 'x) (legendre-p 3 'x))
  ; |m| > l — нуль
  (assert-equal (legendre-p 2 3 'x) 0)
  (assert-equal (legendre-p 1 -2 'x) 0)
  ; отрицательный m — DLMF 14.9.3: P_l^{-m} = (−1)^m (l−m)!/(l+m)! P_l^m
  (assert-true (so-t-zero? (list '- (legendre-p 2 -1 'x) (list '* -1/6 (legendre-p 2 1 'x)) )))
  (assert-true (so-t-zero? (list '- (legendre-p 2 -2 'x) (list '* 1/24 (legendre-p 2 2 'x)))))
  ; двухаргументная форма не изменилась
  (assert-true (so-t-zero? (list '- (legendre-p 2 'x) '(+ -1/2 (* 3/2 (^ x 2))))))
  (assert-equal (legendre-p 'l 'x) '(legendre-p l x))
  ; символьные индексы — голова; m = 0 сворачивается в двухаргументную
  (assert-equal (legendre-p 'l 1 'x) '(legendre-p l 1 x))
  (assert-equal (legendre-p 'l 0 'x) '(legendre-p l x)))

(deftest "LL.2a/4: Y_l^m против таблицы DLMF 14.30 (eval-num)"
  (let ((rules '((th 0.7) (ph 0.4))))
    (define (ref-y10) '(* (^ (/ 3 (* 4 pi)) 1/2) (cos th)))
    (define (ref-y11) '(* -1 (^ (/ 3 (* 8 pi)) 1/2) (sin th) (exp (* %i ph))))
    (define (ref-ym11) '(* (^ (/ 3 (* 8 pi)) 1/2) (sin th) (exp (* -1 %i ph))))
    (define (ref-y20) '(* (^ (/ 5 (* 16 pi)) 1/2) (+ (* 3 (^ (cos th) 2)) -1)))
    (define (ref-y21) '(* -1 (^ (/ 15 (* 8 pi)) 1/2) (sin th) (cos th) (exp (* %i ph))))
    (assert-true (< (so-t-cdiff (so-t-at (spherical-y 1 0 'th 'ph) rules) (so-t-at (ref-y10) rules)) 1e-12))
    (assert-true (< (so-t-cdiff (so-t-at (spherical-y 1 1 'th 'ph) rules) (so-t-at (ref-y11) rules)) 1e-12))
    (assert-true (< (so-t-cdiff (so-t-at (spherical-y 1 -1 'th 'ph) rules) (so-t-at (ref-ym11) rules)) 1e-12))
    (assert-true (< (so-t-cdiff (so-t-at (spherical-y 2 0 'th 'ph) rules) (so-t-at (ref-y20) rules)) 1e-12))
    (assert-true (< (so-t-cdiff (so-t-at (spherical-y 2 1 'th 'ph) rules) (so-t-at (ref-y21) rules)) 1e-12))
    ; Y_l^{-m} = (−1)^m conj Y_l^m
    (let ((a (so-t-at (spherical-y 3 -2 'th 'ph) rules))
          (b (so-t-at (spherical-y 3 2 'th 'ph) rules)))
      (assert-true (< (so-t-cdiff a (simplify (subst '(%i (* -1 %i)) b))) 1e-12)))
    ; |m| > l
    (assert-equal (spherical-y 1 2 'th 'ph) 0)
    (assert-equal (spherical-y 'l 'm 'th 'ph) '(spherical-y l m th ph))))

(deftest "LL.2a/5: подделка фазы и нормы Y_1^1 — не совпадает с таблицей"
  (let ((rules '((th 0.7) (ph 0.4))))
    ; без фазы Кондона — Шортли: +sqrt(3/8π) sinθ e^{iφ}
    (let ((fake '(* (^ (/ 3 (* 8 pi)) 1/2) (sin th) (exp (* %i ph)))))
      (assert-true (> (so-t-cdiff (so-t-at (spherical-y 1 1 'th 'ph) rules) (so-t-at fake rules)) 0.1)))
    ; неверная нормировка (без 1/√2)
    (let ((fake '(* -1 (^ (/ 3 (* 4 pi)) 1/2) (sin th) (exp (* %i ph)))))
      (assert-true (> (so-t-cdiff (so-t-at (spherical-y 1 1 'th 'ph) rules) (so-t-at fake rules)) 0.1)))))

; ---------- числа (eval-num) ----------

(deftest "LL.2a/6: eval-num голов (вещественные аргументы, целые индексы)"
  (assert-true (so-t-close? (eval-num '(hermite-h 3 0.5)) -5.0 1e-12))
  (assert-true (so-t-close? (eval-num '(hermite-h 5 1.3)) (eval-num (subst '((x 1.3)) (hermite-h 5 'x))) 1e-12))
  (assert-true (so-t-close? (eval-num '(laguerre-l 2 1 0.5)) 1.625 1e-12))
  (assert-true (so-t-close? (eval-num '(laguerre-l 4 0.3 1.7)) (eval-num (subst '((x 1.7)) (laguerre-l 4 3/10 'x))) 1e-12))
  (assert-true (so-t-close? (eval-num '(legendre-p 2 1 0.5)) -1.299038105676658 1e-12))
  (assert-true (so-t-close? (eval-num '(legendre-p 2 -1 0.5)) 0.21650635094610965 1e-12))
  (assert-true (so-t-close? (eval-num '(legendre-p 4 2 0.3)) (eval-num (subst '((x 0.3)) (legendre-p 4 2 'x))) 1e-12))
  ; значение голов вне области — не число
  (assert-true (not (number? (eval-num '(hermite-h 2.5 0.5)))))
  (let ((v (eval-num '(spherical-y 2 -2 0.7 0.4)))
        (w (eval-num (spherical-y 2 -2 0.7 0.4))))
    (assert-true (< (so-t-cdiff v w) 1e-12))))

; ---------- производные ----------

(define (so-t-nd e x0)
  (let ((h 0.001))
    (/ (+ (* -1 (so-t-at e (list (list 'x (+ x0 (* 2 h))))))
          (* 8 (so-t-at e (list (list 'x (+ x0 h)))))
          (* -8 (so-t-at e (list (list 'x (- x0 h)))))
          (so-t-at e (list (list 'x (- x0 (* 2 h))))))
       (* 12 h))))

(deftest "LL.2a/7: diff голов (H′ = 2nH_{n−1}, L′ = −L^{α+1}_{n−1}, присоединённые Лежандра)"
  (assert-equal (diff 'x '(hermite-h n x)) '(* 2 n (hermite-h (+ -1 n) x)))
  (assert-equal (diff 'x '(laguerre-l n a x)) '(* -1 (laguerre-l (+ -1 n) (+ 1 a) x)))
  ; целые индексы — производная многочлена
  (assert-true (so-t-zero? (list '- (diff 'x (hermite-h 4 'x)) (list '* 8 (hermite-h 3 'x)))))
  (assert-true (so-t-zero? (list '- (diff 'x (laguerre-l 3 1/2 'x)) (list '* -1 (laguerre-l 2 3/2 'x)))))
  ; правило присоединённых — против центральной разности
  (for-each (lambda (lm)
              (let ((d (diff 'x (list 'legendre-p (car lm) (cadr lm) 'x))))
                (for-each (lambda (x0)
                            (assert-true (so-t-close? (so-t-at d (list (list 'x x0)))
                                                      (so-t-nd (legendre-p (car lm) (cadr lm) 'x) x0) 1e-6)))
                          '(-0.6 0.2 0.55))))
            '((3 1) (3 2) (4 -2) (4 3)))
  ; цепное правило
  (assert-true (so-t-close? (so-t-at (diff 'x (hermite-h 3 '(* 2 x))) '((x 0.3)))
                            (so-t-nd (hermite-h 3 '(* 2 x)) 0.3) 1e-6))
  ; Y — явная формула, диф по θ и φ
  (assert-true (so-t-zero? (list '- (diff 'ph (spherical-y 1 1 'th 'ph)) (list '* '%i (spherical-y 1 1 'th 'ph))))))

; ---------- уравнения ----------

(deftest "LL.2a/8: осциллятор — ψ_n = H_n e^{−x²/2} решает −ψ″ + x²ψ = (2n+1)ψ, n = 0…5 (точно)"
  (for-each (lambda (n)
              (let* ((psi (list '* (hermite-h n 'x) '(exp (* -1/2 (^ x 2)))))
                     (r (list '- (list '+ (list '* -1 (diff 'x (diff 'x psi))) (list '* '(^ x 2) psi))
                              (list '* (+ (* 2 n) 1) psi))))
                (assert-true (so-t-zero? r))))
            '(0 1 2 3 4 5)))

(deftest "LL.2a/9: водород — R = ρ^l e^{−ρ/2} L_{n−l−1}^{2l+1}(ρ): ρ²R″ + 2ρR′ + (−ρ²/4 + nρ − l(l+1))R = 0"
  (for-each (lambda (nl)
              (let* ((n (car nl)) (l (cadr nl))
                     (R (list '* (list '^ 'r l) '(exp (* -1/2 r)) (laguerre-l (- n l 1) (+ (* 2 l) 1) 'r)))
                     (res (list '+ (list '* '(^ r 2) (diff 'r (diff 'r R))) (list '* 2 'r (diff 'r R))
                                (list '* (list '+ '(* -1/4 (^ r 2)) (list '* n 'r) (- (* l (+ l 1)))) R))))
                (assert-true (so-t-zero? res))))
            '((1 0) (2 0) (2 1) (3 2)))
  ; (n, l) = (3, 1) верно; при n = 4 с той же R уравнение не выполнено
  (let* ((R (list '* '(^ r 1) '(exp (* -1/2 r)) (laguerre-l 1 3 'r)))
         (mk (lambda (n)
               (list '+ (list '* '(^ r 2) (diff 'r (diff 'r R))) (list '* 2 'r (diff 'r R))
                     (list '* (list '+ '(* -1/4 (^ r 2)) (list '* n 'r) -2) R)))))
    (assert-true (so-t-zero? (mk 3)))
    (assert-true (not (so-t-zero? (mk 4))))))

(deftest "LL.2a/10: orth-equation-check — Эрмит, Лагерр (сертификат #t; подделка #f)"
  (for-each (lambda (n) (assert-equal (orth-equation-check 'hermite (hermite-h n 'x) 'x n) #t)) '(0 1 2 3 4 5 6))
  (assert-equal (orth-equation-check 'hermite (hermite-h 4 'x) 'x 3) #f)
  (for-each (lambda (n) (assert-equal (orth-equation-check 'laguerre (laguerre-l n 'a 'x) 'x n 'a) #t)) '(0 1 2 3 4))
  (assert-equal (orth-equation-check 'laguerre (laguerre-l 3 'x) 'x 3 0) #t)
  (assert-equal (orth-equation-check 'laguerre (laguerre-l 3 'x) 'x 3 1) #f)
  ; не решение: H_4 + 1
  (assert-equal (orth-equation-check 'hermite (list '+ (hermite-h 4 'x) 1) 'x 4) #f))

(deftest "LL.2a/11: orth-equation-check — присоединённое уравнение Лежандра (Феррерс), |m| ≤ l"
  (for-each (lambda (lm) (assert-equal (orth-equation-check 'legendre (legendre-p (car lm) (cadr lm) 'x) 'x (car lm) (cadr lm)) #t))
            '((1 1) (2 1) (2 2) (3 1) (3 2) (3 3) (4 2) (3 -1) (4 -3)))
  (assert-equal (orth-equation-check 'legendre (legendre-p 3 2 'x) 'x 3 1) #f)
  (assert-equal (orth-equation-check 'legendre (legendre-p 3 2 'x) 'x 4 2) #f))

(deftest "LL.2a/12: orth-equation-check — −Δ_{S²} Y = l(l+1) Y (точно через t = tan(θ/2))"
  (for-each (lambda (lm) (assert-equal (orth-equation-check 'spherical (spherical-y (car lm) (cadr lm) 'th 'ph) '(th ph) (car lm)) #t))
            '((0 0) (1 0) (1 1) (1 -1) (2 0) (2 1) (2 -2) (3 2)))
  (assert-equal (orth-equation-check 'spherical (spherical-y 2 1 'th 'ph) '(th ph) 3) #f)
  (assert-equal (orth-equation-check 'spherical (spherical-y 2 1 'th 'ph) '(th ph) 1) #f))

; ---------- ортогональность, норма ----------

(deftest "LL.2a/13: ∫ H_2 H_3 e^{−x²} = 0, ∫ H_3² e^{−x²} = 2³·3!·√π"
  (assert-equal (orth-integral 'hermite (hermite-h 2 'x) (hermite-h 3 'x) 'x) 0)
  (assert-true (so-t-zero? (list '- (orth-integral 'hermite (hermite-h 3 'x) (hermite-h 3 'x) 'x) '(* 48 (^ pi 1/2)))))
  (assert-equal (orth-orthogonal-check 'hermite (hermite-h 2 'x) (hermite-h 4 'x) 'x) #t)
  (assert-equal (orth-orthogonal-check 'hermite (hermite-h 3 'x) (hermite-h 3 'x) 'x) #f)
  ; 2^n n! √π при n = 0…5
  (for-each (lambda (n)
              (assert-equal (orth-norm-check 'hermite (hermite-h n 'x) 'x (list '* (^ 2 n) (sf-t-fact n) '(^ pi 1/2))) #t))
            '(0 1 2 3 4 5))
  ; подделка нормы
  (assert-equal (orth-norm-check 'hermite (hermite-h 3 'x) 'x '(* 24 (^ pi 1/2))) #f))

(define (sf-t-fact n) (if (= n 0) 1 (* n (sf-t-fact (- n 1)))))

(deftest "LL.2a/14: ∫_0^∞ x^α e^{−x} (L_2^α)² = Γ(α+3)/2! при α = 1; ортогональность Лагерра"
  (assert-equal (orth-integral 'laguerre (laguerre-l 2 1 'x) (laguerre-l 2 1 'x) 'x 1) 3)
  (assert-equal (orth-norm-check 'laguerre (laguerre-l 2 1 'x) 'x 3 1) #t)
  (assert-equal (orth-norm-check 'laguerre (laguerre-l 2 1 'x) 'x 4 1) #f)
  (assert-equal (orth-orthogonal-check 'laguerre (laguerre-l 1 1/2 'x) (laguerre-l 3 1/2 'x) 'x 1/2) #t)
  (assert-equal (orth-orthogonal-check 'laguerre (laguerre-l 2 1 'x) (laguerre-l 3 1 'x) 'x 1) #t)
  ; ∫ x^α e^{−x} (L_n^α)² = Γ(n+α+1)/n! (DLMF 18.3): n = 3, α = 3/2 (полуцелое Γ)
  (assert-true (so-t-zero? (list '- (orth-integral 'laguerre (laguerre-l 3 3/2 'x) (laguerre-l 3 3/2 'x) 'x 3/2)
                                 (list '* 1/6 (sf-gamma 11/2))))))

(deftest "LL.2a/15: присоединённые Лежандра — норма 2(l+m)!/((2l+1)(l−m)!) и ортогональность по l"
  (assert-equal (orth-norm-check 'legendre (legendre-p 2 1 'x) 'x 12/5) #t)
  (assert-equal (orth-norm-check 'legendre (legendre-p 2 2 'x) 'x 48/5) #t)
  (assert-equal (orth-norm-check 'legendre (legendre-p 3 1 'x) 'x 24/7) #t)
  (assert-equal (orth-norm-check 'legendre (legendre-p 3 -1 'x) 'x 1/42) #t)
  (assert-equal (orth-norm-check 'legendre (legendre-p 2 1 'x) 'x 6/5) #f)
  (assert-equal (orth-orthogonal-check 'legendre (legendre-p 2 1 'x) (legendre-p 3 1 'x) 'x) #t)
  (assert-equal (orth-orthogonal-check 'legendre (legendre-p 3 2 'x) (legendre-p 5 2 'x) 'x) #t)
  (assert-equal (orth-orthogonal-check 'legendre (legendre-p 2 1 'x) (legendre-p 2 1 'x) 'x) #f)
  ; нормировка Y_l^m на сфере: 2π · (2l+1)(l−m)!/(4π(l+m)!) · ∫ (P_l^m)² dx = 1 (DLMF 14.30.1)
  (for-each (lambda (lm)
              (let* ((l (car lm)) (m (cadr lm))
                     (n2 (/ (* (+ (* 2 l) 1) (sf-t-fact (- l m))) (* 2 (sf-t-fact (+ l m))))))   ; 2π·N²·π⁻¹... (без π)
                (assert-equal (* n2 (orth-integral 'legendre (legendre-p l m 'x) (legendre-p l m 'x) 'x)) 1)))
            '((1 1) (2 1) (3 2) (4 0))))

; ---------- рекуррентности ----------

(deftest "LL.2a/16: рекуррентности и явные формулы (сумма DLMF 18.5, Родриг 14.7.13) — точно"
  (for-each (lambda (n) (assert-equal (orth-recurrence-check 'hermite n) #t)) '(1 2 3 5 8))
  (for-each (lambda (n) (assert-equal (orth-recurrence-check 'laguerre n 'a) #t)) '(1 2 3 5))
  (assert-equal (orth-recurrence-check 'laguerre 4 3/2) #t)
  (for-each (lambda (lm) (assert-equal (orth-recurrence-check 'legendre (car lm) (cadr lm)) #t))
            '((2 1) (3 1) (4 2) (5 3) (3 -1) (4 -2) (3 3))))

; ---------- входной язык ----------

(deftest "LL.2a/17: входной язык — hermite_h, laguerre_l, legendre_p (3 арг.), spherical_y"
  (assert-true (so-t-zero? (list '- (math-eval "hermite_h(3, x)") '(+ (* -12 x) (* 8 (^ x 3))))))
  (assert-true (so-t-zero? (list '- (math-eval "laguerre_l(2, x)") '(+ 1 (* -2 x) (* 1/2 (^ x 2))))))
  (assert-true (so-t-zero? (list '- (math-eval "laguerre_l(2, 1, x)") (laguerre-l 2 1 'x))))
  (assert-true (so-t-zero? (list '- (math-eval "legendre_p(2, 1, x)") '(* -3 x (^ (+ 1 (* -1 (^ x 2))) 1/2)))))
  (assert-true (so-t-zero? (list '- (math-eval "legendre_p(2, x)") '(+ -1/2 (* 3/2 (^ x 2))))))
  (assert-equal (math-eval "hermite_h(n, x)") '(hermite-h n x))
  (assert-equal (math-eval "diff(hermite_h(n, x), x)") '(* 2 n (hermite-h (+ -1 n) x)))
  (assert-true (< (so-t-cdiff (so-t-at (math-eval "spherical_y(1, 1, th, ph)") '((th 0.7) (ph 0.4)))
                              (so-t-at (spherical-y 1 1 'th 'ph) '((th 0.7) (ph 0.4)))) 1e-12)))
