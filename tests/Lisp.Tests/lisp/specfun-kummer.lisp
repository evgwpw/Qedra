; specfun-kummer.lisp — LL.2b: вырожденная гипергеометрическая M (Куммер), U (Трикоми), функции Уиттекера M_{κ,μ}, W_{κ,μ}.
; Соглашения — DLMF гл. 13: M = ₁F₁ (13.2.2, не нормированная), U (13.2.6), 13.14.2–3. Эталоны — независимые формулы (замкнутые формы,
; Бессель, erf, Лагерр, Эрмит, ряд hyper-eval), центральные разности и уравнение (сертификат).

(define (ku-t-zero? e) (equal? (simplify (expand e)) 0))
(define (ku-t-at e rules) (eval-num (subst rules e)))
(define (ku-t-close? a b tol) (and (number? a) (number? b) (<= (abs (- a b)) (* tol (max 1.0 (abs b))))))

(define (ku-t-pow x y) (eval-num (list '^ x y)))
; независимый ряд Σ (a)_k/(b)_k z^k/k!: рациональные a, b, z — точная сумма 160 членов, результат — float
(define (ku-t-ref a b z)
  (let loop ((k 0) (t 1) (s 0))
    (if (= k 160) (* 1.0 s) (loop (+ k 1) (/ (* t (+ a k) z) (* (+ b k) (+ k 1))) (+ s t)))))

; центральная разность 4-го порядка по z в точке z0
(define (ku-t-nd e z0)
  (let ((h 0.001))
    (/ (+ (* -1 (ku-t-at e (list (list 'z (+ z0 (* 2 h))))))
          (* 8 (ku-t-at e (list (list 'z (+ z0 h)))))
          (* -8 (ku-t-at e (list (list 'z (- z0 h)))))
          (ku-t-at e (list (list 'z (- z0 (* 2 h))))))
       (* 12 h))))

; ---------- точные сведения ----------

(deftest "LL.2b/1: M — z = 0, a = 0, a = b, голова при символьных параметрах"
  (assert-equal (kummer-m 'a 'b 0) 1)
  (assert-equal (kummer-m 0 'b 'z) 1)
  (assert-equal (kummer-m 'a 'a 'z) '(exp z))
  (assert-equal (kummer-m 2/3 2/3 '(* 2 x)) '(exp (* 2 x)))
  (assert-equal (kummer-m 'a 'b 'z) '(kummer-m a b z))
  ; b — целое ≤ 0: ряд не определён, голова (не число и не сведение)
  (assert-equal (kummer-m 1 -2 'z) '(kummer-m 1 -2 z))
  (assert-equal (kummer-m 1/3 0 'z) '(kummer-m 1/3 0 z)))

(deftest "LL.2b/2: M(−n; b; z) — многочлен Σ (−n)_k/(b)_k z^k/k! (DLMF 13.2.2)"
  (assert-true (ku-t-zero? (list '- (kummer-m -1 'b 'z) '(+ 1 (* -1 z (^ b -1))))))
  (assert-true (ku-t-zero? (list '- (kummer-m -2 'b 'z)
                                 '(+ 1 (* -2 z (^ b -1)) (* (^ z 2) (^ b -1) (^ (+ b 1) -1))))))
  (assert-equal (kummer-m -2 3 'z) (simplify '(+ 1 (* -2/3 z) (* 1/12 (^ z 2)))))
  ; значение в точке — рациональное число
  (assert-equal (kummer-m -3 1/2 1) -23/15))

(deftest "LL.2b/3: M(−n; α+1; z) = n!/(α+1)_n · L_n^α(z) (DLMF 13.6.19 через 13.2.2) — против Лагерра LL.2a"
  (for-each (lambda (na)
              (let* ((n (car na)) (al (cadr na))
                     (poch (let loop ((j 0) (p 1)) (if (= j n) p (loop (+ j 1) (* p (+ al 1 j))))))
                     (c (/ (let loop ((j 2) (f 1)) (if (> j n) f (loop (+ j 1) (* f j)))) poch)))
                (assert-true (ku-t-zero? (list '- (kummer-m (- 0 n) (+ al 1) 'z) (list '* c (laguerre-l n al 'z)))))))
            '((1 0) (2 0) (3 0) (2 1/2) (3 1/2) (4 2) (3 3/7))))

(deftest "LL.2b/4: Эрмит через M (DLMF 13.6.17–18): H_{2n} = (−1)ⁿ(2n)!/n!·M(−n;1/2;x²), H_{2n+1} = (−1)ⁿ(2n+1)!/n!·2x·M(−n;3/2;x²)"
  (for-each (lambda (n)
              (let ((f (lambda (k) (let loop ((j 2) (r 1)) (if (> j k) r (loop (+ j 1) (* r j)))))))
                (assert-true (ku-t-zero?
                              (list '- (hermite-h (* 2 n) 'x)
                                    (list '* (/ (* (if (= 0 (remainder n 2)) 1 -1) (f (* 2 n))) (f n)) (kummer-m (- 0 n) 1/2 '(^ x 2))))))
                (assert-true (ku-t-zero?
                              (list '- (hermite-h (+ (* 2 n) 1) 'x)
                                    (list '* (/ (* (if (= 0 (remainder n 2)) 1 -1) (f (+ (* 2 n) 1))) (f n)) 2 'x
                                          (kummer-m (- 0 n) 3/2 '(^ x 2))))))))
            '(0 1 2 3 4)))

(deftest "LL.2b/5: M — замкнутые формы: ₁F₁(1;2), erf (13.6.7), Бессель I (13.6.9)"
  (assert-true (ku-t-zero? (list '- (kummer-m 1 2 'z) '(* (+ (exp z) -1) (^ z -1)))))
  ; M(1/2; 3/2; −x²) = √π erf(x)/(2x)
  (assert-true (ku-t-zero? (list '- (kummer-m 1/2 3/2 '(* -1 (^ x 2))) '(* 1/2 (^ pi 1/2) (^ x -1) (erf x)))))
  ; M(a; 2a; z) = Γ(a+1/2) e^{z/2} (z/4)^{1/2−a} I_{a−1/2}(z/2): голова bessel-i, значения — против ряда
  (let ((m (kummer-m 1/2 1 'z)))
    (assert-equal m '(* (bessel-i 0 (* 1/2 z)) (exp (* 1/2 z)))))
  (let ((m (kummer-m 3/2 3 'z)))
    (assert-true (ku-t-close? (ku-t-at m '((z 1.3))) (ku-t-ref 3/2 3 13/10) 1e-10))
    (assert-true (ku-t-close? (ku-t-at m '((z 2.1))) (ku-t-ref 3/2 3 21/10) 1e-10)))
  ; полуцелый порядок Бесселя — элементарная форма: M(2; 4; z) (ν = 3/2)
  (let ((m (kummer-m 2 4 'z)))
    (assert-true (ku-t-close? (ku-t-at m '((z 0.9))) (ku-t-ref 2 4 9/10) 1e-10))))

(deftest "LL.2b/6: U — многочлен (13.2.7), U(a,a+1,z) = z^{−a} (13.6.4), Бессель K (13.6.10)"
  (assert-equal (kummer-u 0 'b 'z) 1)
  (assert-true (ku-t-zero? (list '- (kummer-u -1 'b 'z) '(+ z (* -1 b)))))
  (assert-true (ku-t-zero? (list '- (kummer-u -2 1 'z) '(+ 2 (* -4 z) (^ z 2)))))
  (assert-true (ku-t-zero? (list '- (kummer-u -2 'b 'z) '(+ b (^ b 2) (* -2 z) (* -2 b z) (^ z 2)))))
  ; U(−n; b; z) = (−1)ⁿ (b)_n M(−n; b; z)
  (assert-true (ku-t-zero? (list '- (kummer-u -3 5/2 'z) (list '* (- 0 (* 5/2 7/2 9/2)) (kummer-m -3 5/2 'z)))))
  (assert-equal (kummer-u 'a '(+ a 1) 'z) '(^ z (* -1 a)))
  (assert-equal (kummer-u 3 4 'z) '(^ z -3))
  (assert-equal (kummer-u 'a 'b 'z) '(kummer-u a b z))
  ; b = 2a: U(1/2; 1; z) = π^{−1/2} e^{z/2} K_0(z/2); при z = 40 — против числа через асимптотику
  (let ((u (kummer-u 1/2 1 'z)))
    (assert-equal u '(* (^ pi -1/2) (bessel-k 0 (* 1/2 z)) (exp (* 1/2 z))))
    (assert-true (ku-t-close? (ku-t-at u '((z 40.0))) (kummer-u 0.5 1.0 40.0) 1e-9))))

; ---------- числа ----------

(deftest "LL.2b/7: M числом — замкнутые формы (z > 0 и z < 0, большие |z|)"
  (let ((e1 (lambda (z) (exp z))))
    (for-each (lambda (z)
                ; M(1;2;z) = (e^z − 1)/z, M(1;3;z) = 2(e^z − 1 − z)/z², M(2;3;z) = 2((z−1)e^z + 1)/z²
                (assert-true (ku-t-close? (kummer-m 1.0 2.0 z) (/ (- (e1 z) 1.0) z) 1e-12))
                (assert-true (ku-t-close? (kummer-m 1.0 3.0 z) (/ (* 2.0 (- (e1 z) 1.0 z)) (* z z)) 1e-11))
                (assert-true (ku-t-close? (kummer-m 2.0 3.0 z) (/ (* 2.0 (+ (* (- z 1.0) (e1 z)) 1.0)) (* z z)) 1e-11)))
              '(0.3 1.7 9.5 -0.6 -4.2 -25.0 60.0 150.0))
    ; M(1/2; 3/2; −x²) = √π erf(x)/(2x)
    (assert-true (ku-t-close? (kummer-m 0.5 1.5 -0.49) (/ (* (sqrt 3.14159265358979) (eval-num '(erf 0.7))) 1.4) 1e-11))
    ; M(1/2; 1; z) = e^{z/2} I_0(z/2)
    (assert-true (ku-t-close? (kummer-m 0.5 1.0 3.0) (* (e1 1.5) (eval-num '(bessel-i 0 1.5))) 1e-11))
    ; нормировка M(a,b,0) = 1 (не 1/Γ(b))
    (assert-equal (kummer-m 0.5 2.5 0.0) 1.0)))

(deftest "LL.2b/8: M числом — против точного ряда и преобразование Куммера M(a,b,z) = eᶻ M(b−a,b,−z) (13.2.39)"
  (for-each (lambda (abz)
              (let* ((a (car abz)) (b (cadr abz)) (z (caddr abz))
                     (af (* 1.0 a)) (bf (* 1.0 b)) (zf (* 1.0 z)))
                (assert-true (ku-t-close? (kummer-m af bf zf) (ku-t-ref a b z) 1e-10))
                (assert-true (ku-t-close? (kummer-m af bf zf) (* (exp zf) (kummer-m (- bf af) bf (- 0.0 zf))) 1e-10))))
            '((7/10 19/10 23/10) (11/5 31/10 -7/2) (-13/10 3/5 17/10) (11/10 2/5 4/5) (3/10 11/5 -7/5) (9/2 3/2 1)
              (1/3 7/3 -9) (-5/2 3/2 5))))

(deftest "LL.2b/9: U числом — замкнутые формы, уравнение, связь 13.2.40"
  ; U(1;3;z) = 1/z + 1/z², U(a;a+1;z) = z^{−a}, U(−2;1;z) = z² − 4z + 2, при z на асимптотике, на ряде и многочленом
  (for-each (lambda (z)
              (assert-true (ku-t-close? (kummer-u 1.0 3.0 z) (+ (/ 1.0 z) (/ 1.0 (* z z))) 1e-10))
              (assert-true (ku-t-close? (kummer-u 1.7 2.7 z) (ku-t-pow z -1.7) 1e-10))
              (assert-true (ku-t-close? (kummer-u -2.0 1.0 z) (+ (* z z) (* -4.0 z) 2.0) 1e-10)))
            '(35.0 60.0 200.0))
  (assert-true (ku-t-close? (kummer-u -2.0 1.0 3.0) -1.0 1e-12))
  (assert-true (ku-t-close? (kummer-u -2 1 3.0) -1.0 1e-12))
  ; U(1/2; 1/2; x²) = √π e^{x²} erfc(x), x = 1.2 (ряд 13.2.42 при b = 1/2)
  (assert-true (ku-t-close? (kummer-u 0.5 0.5 1.44) (* (sqrt 3.14159265358979) (exp 1.44) (eval-num '(erfc 1.2))) 1e-10))
  ; 13.2.40: U(a,b,z) = z^{1−b} U(a−b+1, 2−b, z)
  (assert-true (ku-t-close? (kummer-u 0.3 0.7 2.0) (* (ku-t-pow 2.0 0.3) (kummer-u 0.6 1.3 2.0)) 1e-10))
  (assert-true (ku-t-close? (kummer-u 0.3 0.7 40.0) (* (ku-t-pow 40.0 0.3) (kummer-u 0.6 1.3 40.0)) 1e-10)))

(deftest "LL.2b/10: U при целом b — интеграл 13.4.4 против K-Бесселя и E₁; честный отказ вне области"
  ; U(1/2; 1; z) = π^{−1/2} e^{z/2} K_0(z/2) (13.6.10): z = 40 и z = 3
  (assert-true (ku-t-close? (kummer-u 0.5 1.0 40.0) (* (ku-t-pow 3.14159265358979 -0.5) (exp 20.0) (eval-num '(bessel-k 0 20.0))) 1e-9))
  (assert-true (ku-t-close? (kummer-u 0.5 1.0 3.0) (* (ku-t-pow 3.14159265358979 -0.5) (exp 1.5) (eval-num '(bessel-k 0 1.5))) 1e-9))
  ; U(1; 1; z) = eᶻ E₁(z); E₁(2) = 0.04890051070806112
  (assert-true (ku-t-close? (kummer-u 1.0 1.0 2.0) (* (exp 2.0) 0.04890051070806112) 1e-10))
  ; U(1;3;z) = 1/z + 1/z² и U(3;1;z) — малые z; U(a, a+1, z) = z^{−a}
  (assert-true (ku-t-close? (kummer-u 1.0 3.0 0.5) 6.0 1e-11))
  (assert-true (ku-t-close? (kummer-u 2.0 3.0 0.01) 10000.0 1e-11))
  ; интеграл и асимптотика/ряд — разные маршруты: U(a,b,z) = z^{1−b} U(a−b+1, 2−b, z), a−b+1 < 0 — не интеграл
  (assert-true (ku-t-close? (kummer-u 0.3 1.9 40.0) (* (ku-t-pow 40.0 -0.9) (kummer-u -0.6 0.1 40.0)) 1e-10))
  (assert-true (ku-t-close? (kummer-u 0.3 1.9 3.0) (* (ku-t-pow 3.0 -0.9) (kummer-u -0.6 0.1 3.0)) 1e-10))
  ; вне области — не число (голова), а не неточное значение: z ≤ 0; a ≤ 0, a−b+1 ≤ 0, целый b, умеренный z
  (assert-equal (kummer-u -0.5 1.0 2.0) '(kummer-u -0.5 1.0 2.0))
  (assert-equal (kummer-u 0.3 0.7 -1.0) '(kummer-u 0.3 0.7 -1.0))
  (assert-true (not (number? (eval-num '(kummer-u -0.5 1.0 2.0)))))
  ; M: огромный |z| и b — целое ≤ 0 — не число
  (assert-equal (kummer-m 1.0 3.0 400.0) '(kummer-m 1.0 3.0 400.0))
  (assert-true (not (number? (eval-num '(kummer-m 1.0 -2.0 1.0))))))

(deftest "LL.2b/11: Уиттекер — через M и U; W_{0,μ}(2z) = √(2z/π) K_μ(z) (13.18.9); симметрия W_{κ,−μ} = W_{κ,μ} (13.14.31)"
  (assert-true (ku-t-close? (whittaker-w 0.0 0.3333333333333333 2.2) (* (sqrt (/ 2.2 3.14159265358979)) (eval-num '(bessel-k 1/3 1.1))) 1e-10))
  (assert-true (ku-t-close? (whittaker-w 0.5 0.3 2.0) (whittaker-w 0.5 -0.3 2.0) 1e-10))
  (assert-true (ku-t-close? (whittaker-w 0.5 0.3 50.0) (whittaker-w 0.5 -0.3 50.0) 1e-10))
  ; M_{κ,μ}(z) = e^{−z/2} z^{μ+1/2} ₁F₁(1/2+μ−κ; 1+2μ; z)
  (assert-true (ku-t-close? (whittaker-m 0.5 0.3 2.0)
                            (* (exp -1.0) (ku-t-pow 2.0 0.8) (ku-t-ref 3/10 8/5 2)) 1e-10))
  ; W = e^{−z/2} z^{μ+1/2} U(1/2+μ−κ, 1+2μ, z)
  (assert-true (ku-t-close? (whittaker-w 0.5 0.3 2.0) (* (exp -1.0) (ku-t-pow 2.0 0.8) (kummer-u 0.3 1.6 2.0)) 1e-12))
  ; eval-num понимает головы
  (assert-true (ku-t-close? (eval-num '(whittaker-m 1/3 1/5 2)) (whittaker-m 1/3 1/5 2.0) 1e-12))
  (assert-true (ku-t-close? (eval-num '(whittaker-w 1/3 1/5 2)) (whittaker-w 1/3 1/5 2.0) 1e-12))
  (assert-true (ku-t-close? (eval-num '(kummer-m 1/3 2/3 1.5)) (kummer-m 1/3 2/3 1.5) 1e-12)))

(deftest "LL.2b/12: Уиттекер — точные случаи (M при a = b и a = −n, W при a = −n), голова при символьных параметрах"
  ; κ = −μ − 1/2: a = b, M_{κ,μ} = e^{z/2} z^{μ+1/2}
  (assert-true (ku-t-zero? (list '- (whittaker-m -1 1/2 'z) '(* z (exp (* 1/2 z))))))
  ; a = −2: M_{3,1/2} = z e^{−z/2} (1 − z + z²/6)
  (assert-true (ku-t-zero? (list '- (whittaker-m 3 1/2 'z) '(* z (exp (* -1/2 z)) (+ 1 (* -1 z) (* 1/6 (^ z 2)))))))
  ; W_{3/2,0}: U(−1; 1; z) = z − 1
  (assert-true (ku-t-zero? (list '- (whittaker-w 3/2 0 'z) '(* (^ z 1/2) (exp (* -1/2 z)) (+ z -1)))))
  (assert-equal (whittaker-m 'k 'mu 'z) '(whittaker-m k mu z))
  (assert-equal (whittaker-w 'k 'mu 'z) '(whittaker-w k mu z))
  ; z = 0: M_{κ,μ}(0) = 0 при μ > −1/2
  (assert-equal (whittaker-m 1/3 1/5 0) 0))

; ---------- производные ----------

(deftest "LL.2b/13: diff — правила M′ = (a/b)M(a+1,b+1), U′ = −aU(a+1,b+1); цепное правило; против центральной разности"
  (assert-equal (diff 'z '(kummer-m a b z)) '(* a (^ b -1) (kummer-m (+ 1 a) (+ 1 b) z)))
  (assert-equal (diff 'z '(kummer-u a b z)) '(* -1 a (kummer-u (+ 1 a) (+ 1 b) z)))
  (assert-equal (diff 'z '(kummer-m 1/3 2/5 z)) '(* 5/6 (kummer-m 4/3 7/5 z)))
  (for-each (lambda (z0)
              (for-each (lambda (f)
                          (assert-true (ku-t-close? (ku-t-at (diff 'z f) (list (list 'z z0))) (ku-t-nd f z0) 1e-6)))
                        (list '(kummer-m 0.4 1.3 z) '(kummer-m 1/3 2/5 z) '(kummer-u 0.4 1.3 z) '(kummer-u 1/3 5/2 z)
                              '(whittaker-m 0.3 0.2 z) '(whittaker-w 0.3 0.2 z) '(whittaker-m 1/3 3/5 z) '(whittaker-w 1/3 3/5 z))))
            '(0.8 1.9 3.3))
  ; цепное правило: (diff u z) в множителе вычисляется арифметикой языка
  (assert-true (ku-t-close? (ku-t-at (math-eval "diff(kummer_m(1/3, 2/5, 2*x), x)") '((x 0.9)))
                            (ku-t-nd (kummer-m 1/3 2/5 '(* 2 z)) 0.9) 1e-6)))

(deftest "LL.2b/14: подделки — неверный параметр в производной и неверная нормировка не проходят"
  (let* ((f '(kummer-m 0.4 1.3 z))
         (good '(* (/ 0.4 1.3) (kummer-m 1.4 2.3 z)))
         (bad-a '(* (/ 0.4 1.3) (kummer-m 0.4 2.3 z)))          ; M(a, b+1) вместо M(a+1, b+1)
         (bad-c '(* 0.4 (kummer-m 1.4 2.3 z)))                  ; потерян делитель b
         (bad-n '(* (/ 0.4 2.3) (kummer-m 1.4 2.3 z))))         ; делитель b+1
    (assert-true (ku-t-close? (ku-t-at good '((z 1.1))) (ku-t-nd f 1.1) 1e-6))
    (assert-true (not (ku-t-close? (ku-t-at bad-a '((z 1.1))) (ku-t-nd f 1.1) 1e-3)))
    (assert-true (not (ku-t-close? (ku-t-at bad-c '((z 1.1))) (ku-t-nd f 1.1) 1e-3)))
    (assert-true (not (ku-t-close? (ku-t-at bad-n '((z 1.1))) (ku-t-nd f 1.1) 1e-3))))
  ; нормировка: M(a,b,0) = 1, а не 1/Γ(b) (M-жирная); U — нет нормировки в нуле
  (assert-true (not (ku-t-close? (kummer-m 0.5 2.5 0.0) (/ 1.0 (eval-num '(gamma 2.5))) 1e-3)))
  (assert-true (ku-t-close? (kummer-m 0.5 2.5 1e-9) 1.0 1e-8)))

; ---------- сертификат уравнения ----------

(deftest "LL.2b/15: kummer-equation-check — M, U решают z y″ + (b − z) y′ − a y = 0; Уиттекер — своё уравнение"
  ; многочлены — точно
  (assert-equal (kummer-equation-check 'kummer (kummer-m -2 'b 'z) 'z -2 'b) #t)
  (assert-equal (kummer-equation-check 'kummer (kummer-u -2 'b 'z) 'z -2 'b) #t)
  (assert-equal (kummer-equation-check 'whittaker (whittaker-m 3 1/2 'z) 'z 3 1/2) #t)
  ; головы — численно в 3 точках z > 0 (значения U при нецелом b, M при любом)
  (assert-equal (kummer-equation-check 'kummer '(kummer-m 1/3 2/5 z) 'z 1/3 2/5) 'numeric)
  (assert-equal (kummer-equation-check 'kummer '(kummer-u 1/3 2/5 z) 'z 1/3 2/5) 'numeric)
  (assert-equal (kummer-equation-check 'kummer '(kummer-m 2/3 7/3 z) 'z 2/3 7/3) 'numeric)
  (assert-equal (kummer-equation-check 'whittaker '(whittaker-m 1/3 1/5 z) 'z 1/3 1/5) 'numeric)
  (assert-equal (kummer-equation-check 'whittaker '(whittaker-w 1/3 1/5 z) 'z 1/3 1/5) 'numeric)
  ; подделки: параметр уравнения не тот; U(a,b) решает уравнение с (a,b), но не с другим a; чужая функция
  (assert-equal (kummer-equation-check 'kummer '(kummer-m 1/3 2/5 z) 'z 1/2 2/5) #f)
  (assert-equal (kummer-equation-check 'kummer '(kummer-u 1/3 2/5 z) 'z 1/3 3/5) #f)
  (assert-equal (kummer-equation-check 'whittaker '(whittaker-m 1/3 1/5 z) 'z 1/3 1/4) #f)
  (assert-equal (kummer-equation-check 'whittaker '(whittaker-w 1/3 1/5 z) 'z 1/2 1/5) #f)
  (assert-equal (kummer-equation-check 'kummer '(sin z) 'z 1/3 2/5) #f))

(deftest "LL.2b/16: Уиттекер M_{κ,μ} — шесть значений (κ, μ) решают уравнение 13.14.1, в том числе при целом 2μ"
  (for-each (lambda (km)
              (let ((r (kummer-equation-check 'whittaker (list 'whittaker-m (car km) (cadr km) 'z) 'z (car km) (cadr km))))
                (assert-true (or (equal? r #t) (equal? r 'numeric)))))
            '((1/3 1/5) (0 1/4) (2 1/3) (-1/2 3/4) (3/2 1/2) (1/4 2/3)))
  (for-each (lambda (km)
              (let ((r (kummer-equation-check 'whittaker (list 'whittaker-w (car km) (cadr km) 'z) 'z (car km) (cadr km))))
                (assert-true (or (equal? r #t) (equal? r 'numeric)))))
            '((1/3 1/5) (0 1/4) (2 1/3) (-1/2 3/4) (1/4 2/3))))

; ---------- кулоновская радиальная задача ----------

(deftest "LL.2b/17: водород — R ∝ ρ^l e^{−ρ/2} M(l+1−n; 2l+2; ρ) совпадает с формой через Лагерра LL.2a, (n, l) = (2,0), (3,1), (3,0), (4,2)"
  (for-each (lambda (nl)
              (let* ((n (car nl)) (l (cadr nl)) (k (- n l 1))
                     (R1 (list '* (list '^ 'r l) '(exp (* -1/2 r)) (kummer-m (- 0 k) (+ (* 2 l) 2) 'r)))
                     (R2 (list '* (list '^ 'r l) '(exp (* -1/2 r)) (laguerre-l k (+ (* 2 l) 1) 'r)))
                     ; константа: M(−k; α+1; ρ) = k!/(α+1)_k · L_k^α(ρ), α = 2l+1
                     (c (/ (let loop ((j 2) (f 1)) (if (> j k) f (loop (+ j 1) (* f j))))
                           (let loop ((j 0) (p 1)) (if (= j k) p (loop (+ j 1) (* p (+ (* 2 l) 2 j))))))))
                (assert-true (ku-t-zero? (list '- R1 (list '* c R2))))
                ; радиальное уравнение ρ²R″ + 2ρR′ + (−ρ²/4 + nρ − l(l+1))R = 0
                (let ((res (list '+ (list '* '(^ r 2) (diff 'r (diff 'r R1))) (list '* 2 'r (diff 'r R1))
                                 (list '* (list '+ '(* -1/4 (^ r 2)) (list '* n 'r) (- (* l (+ l 1)))) R1))))
                  (assert-true (ku-t-zero? res)))))
            '((2 0) (3 1) (3 0) (4 2)))
  ; (n, l) = (2, 0): M(−1; 2; ρ) = 1 − ρ/2 = L_1^1(ρ)/2
  (assert-true (ku-t-zero? (list '- (kummer-m -1 2 'r) '(+ 1 (* -1/2 r)))))
  ; то же через Уиттекер: u = ρ R = M_{n,l+1/2}(ρ) = ρ^{l+1} e^{−ρ/2} M(l+1−n; 2l+2; ρ)
  (assert-true (ku-t-zero? (list '- (whittaker-m 2 1/2 'r)
                                 (list '* 'r '(exp (* -1/2 r)) (kummer-m -1 2 'r)))))
  ; ложная форма: другой n при той же R не решает уравнение
  (let* ((R (list '* '(^ r 1) '(exp (* -1/2 r)) (kummer-m -1 4 'r)))
         (mk (lambda (n)
               (list '+ (list '* '(^ r 2) (diff 'r (diff 'r R))) (list '* 2 'r (diff 'r R))
                     (list '* (list '+ '(* -1/4 (^ r 2)) (list '* n 'r) -2) R)))))
    (assert-true (ku-t-zero? (mk 3)))
    (assert-true (not (ku-t-zero? (mk 4))))))

; ---------- входной язык ----------

(deftest "LL.2b/18: входной язык — kummer_m, kummer_u, whittaker_m, whittaker_w; печать и чтение круговые"
  (assert-equal (math-eval "kummer_m(a, b, z)") '(kummer-m a b z))
  (assert-equal (math-eval "kummer_m(a, a, z)") '(exp z))
  (assert-equal (math-eval "kummer_u(a, a + 1, z)") '(^ z (* -1 a)))
  (assert-equal (math-eval "kummer_u(a, b, z)") '(kummer-u a b z))
  (assert-equal (math-eval "whittaker_m(k, mu, z)") '(whittaker-m k mu z))
  (assert-equal (math-eval "whittaker_w(k, mu, z)") '(whittaker-w k mu z))
  (assert-true (ku-t-zero? (list '- (math-eval "kummer_m(-2, 3, z)") '(+ 1 (* -2/3 z) (* 1/12 (^ z 2))))))
  (assert-true (ku-t-close? (math-eval "kummer_m(1.0, 2.0, 1.0)") (- (exp 1.0) 1.0) 1e-12))
  (assert-equal (math-eval "diff(kummer_m(a, b, z), z)") '(* a (^ b -1) (kummer-m (+ 1 a) (+ 1 b) z)))
  (assert-equal (math-print '(kummer-m a b z)) "kummer_m(a, b, z)")
  (assert-equal (math-print '(whittaker-w k mu z)) "whittaker_w(k, mu, z)")
  (assert-equal (math-eval (math-print '(whittaker-m k mu z))) '(whittaker-m k mu z))
  (assert-equal (math-eval (math-print '(kummer-u a b (^ z 2)))) '(kummer-u a b (^ z 2))))

; ---------- PDE.4: M(a, a+1, −z) = a z^{−a} γ(a, z), DLMF 13.6.5 ----------

(deftest "LL.2b/19: M(a, a+1, −z) сводится к нижней неполной гамме Γ(a) − Γ(a, z), числа совпадают с рядом"
  (let ((r (kummer-m 'a '(+ a 1) '(* -1 z))))
    (assert-equal r '(* a (^ z (* -1 a)) (+ (gamma a) (* -1 (gamma a z)))))
    (assert-true (ku-t-close? (ku-t-at r '((a 0.5) (z 0.7))) (kummer-m 0.5 1.5 -0.7) 1e-12))
    (assert-true (ku-t-close? (ku-t-at r '((a 2.5) (z 3.1))) (kummer-m 2.5 3.5 -3.1) 1e-12)))
  ; точные числа: a = 1/2, z = −1/2
  (assert-true (ku-t-close? (ku-t-at (kummer-m 1/2 3/2 -1/2) '()) (kummer-m 0.5 1.5 -0.5) 1e-12))
  ; аргумент без знака ветви — голова (разрез степени (−z)^{−a} не выдумывается)
  (assert-equal (kummer-m 'a '(+ a 1) 'z) '(kummer-m a (+ a 1) z)))
