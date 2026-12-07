; INT.SF.2: кирпичики Ei(c·(x − ρ)) по полюсам знаменателя (integrate/sf-poles.lisp) — Ei/Si/Ci/Shi/Chi для Σ R(x)·e^(cx+d).
; Ответы проверяет int-check (F′ = f); подделки отвергаются; элементарный ответ не подменяется спецфункцией.

(define (tsf-mem? e s) (cond ((equal? e s) #t) ((pair? e) (any? (lambda (u) (tsf-mem? u s)) e)) (else #f)))
(define (tsf-special? F) (any? (lambda (s) (tsf-mem? F s)) '(Ei Si Ci Shi Chi)))
(define (tsf-ok f s) (let ((F (int-sf-poles (math-eval f) 'x))) (and F (int-check F (math-eval f) 'x) F)))

(deftest "int-sf-poles/1: eˣ/x², cosh x/x² и sin(x+1)/x² — рациональная часть и Ei, Shi, Ci/Si"
  (let ((F1 (tsf-ok "exp(x)/x^2" 'x)) (F2 (tsf-ok "cosh(x)/x^2" 'x)) (F3 (tsf-ok "sin(x + 1)/x^2" 'x)))
    (assert-true F1) (assert-true (tsf-mem? F1 'Ei))
    (assert-true F2) (assert-true (tsf-mem? F2 'Shi))
    (assert-true F3) (assert-true (tsf-mem? F3 'Ci)) (assert-true (tsf-mem? F3 'Si))))

(deftest "int-sf-poles/2: eˣ/(x²+1), eˣ/(x³+1) — корни знаменателя явные (±i, кубические корни из −1)"
  (let ((F1 (tsf-ok "exp(x)/(x^2 + 1)" 'x)) (F2 (tsf-ok "exp(x)/(x^3 + 1)" 'x)) (F3 (tsf-ok "sin(x)/(x^2 + 1)" 'x)))
    (assert-true F1) (assert-true (tsf-mem? F1 'Ei))
    (assert-true F2) (assert-true (tsf-mem? F2 'Ei))
    (assert-true F3) (assert-true (tsf-special? F3))))

(deftest "int-sf-poles/3: параметры — sin(c+dx)/(x(a+bx³)), cosh(c+dx)/(x²(a+bx³)), eᵈ⁺ᵉ¹ˣ/(x(a+bx+cx²)), aˣbˣ/x²"
  (let ((F1 (tsf-ok "sin(c + d*x)/(x*(a + b*x^3))" 'x)) (F2 (tsf-ok "cosh(c + d*x)/(x^2*(a + b*x^3))" 'x))
        (F3 (tsf-ok "exp(d + e1*x)/(x*(a + b*x + c*x^2))" 'x)) (F4 (tsf-ok "a^x*b^x/x^2" 'x)))
    (assert-true F1) (assert-true (tsf-special? F1))
    (assert-true F2) (assert-true (tsf-special? F2))
    (assert-true F3) (assert-true (tsf-mem? F3 'Ei))
    (assert-true F4) (assert-true (tsf-mem? F4 'Ei))))

(deftest "int-sf-poles/4: квотентный режим — sin(3a+3bx)·csc(a+bx)/(c+dx)² (sin 3u/sin u = 1 + 2cos 2u)"
  (let ((F (tsf-ok "sin(3*a + 3*b*x)*csc(a + b*x)/(c + d*x)^2" 'x)))
    (assert-true F) (assert-true (tsf-special? F))))

(deftest "int-sf-poles/5: элементарное не подменяется — (x−1)eˣ/x² даёт eˣ/x без Ei; xeˣ/(x+1)² = eˣ/(x+1) — без Ei"
  (let ((F1 (tsf-ok "(x - 1)*exp(x)/x^2" 'x)) (F2 (tsf-ok "x*exp(x)/(x + 1)^2" 'x)))
    (assert-true F1) (assert-true (not (tsf-special? F1)))
    (assert-true F2) (assert-true (not (tsf-special? F2)))))

(deftest "int-sf-poles/6: подделки отвергаются — неверный коэффициент, неверный полюс, лишний член"
  (let* ((f (math-eval "exp(x)/(x^2 + x - 2)"))
         (F (int-sf-poles f 'x)))
    (assert-true F) (assert-true (int-check F f 'x))
    (assert-true (not (int-check (list '+ F 1/3 (list '* 2 (list 'Ei 'x))) f 'x)))
    (assert-true (not (int-check (list '* 2 F) f 'x)))
    (assert-true (not (int-check (list '+ (list 'Ei '(+ x -1)) (list '* -1 (list 'Ei '(+ x 2)))) f 'x)))))

(deftest "int-sf-poles/7: вне класса — #f (e^(x²)/x, log x/x, радикальные корни знаменателя степени ≥ 3, не рациональный наклон)"
  (assert-true (not (int-sf-poles (math-eval "exp(x^2)/x") 'x)))
  (assert-true (not (int-sf-poles (math-eval "log(x)/(x + 1)") 'x)))
  (assert-true (not (int-sf-poles (math-eval "exp(x)/(x^4 - x^2 + 1)") 'x)))
  (assert-true (int-sf-poles (math-eval "exp(x)/(x^3 - 2)") 'x))        ; биномиальный: 2^(1/3)·ζ — явные корни
  (assert-true (not (int-sf-poles (math-eval "exp(x)/(x^5 + x + 1)") 'x)))
  (assert-true (not (int-sf-poles-applicable? (math-eval "exp(x)*sin(x)") 'x)))
  (assert-true (not (int-sf-poles-applicable? (math-eval "x^2 + 1") 'x))))

(deftest "int-sf-poles/8: через integrate — eˣ/(x³+1) берётся (корни из −1), ответ с Ei, неэлементарность остаётся доказанной (условие снято)"
  (let* ((f (math-eval "exp(x)/(x^3 + 1)"))
         (F (with-int-limit 60 (lambda () (math-eval "integrate(exp(x)/(x^3 + 1), x)")))))
    (assert-true (not (equal? (car F) 'integrate)))
    (assert-true (tsf-mem? F 'Ei))
    (assert-true (int-check F f 'x))))

(deftest "int-sf-poles/9: integrate — eˣ/x² больше не частичный ответ с невзятым интегралом (рациональная часть + Ei)"
  (let* ((f (math-eval "exp(x)/x^2"))
         (F (with-int-limit 60 (lambda () (math-eval "integrate(exp(x)/x^2, x)")))))
    (assert-true (not (tsf-mem? F 'integrate)))
    (assert-true (tsf-mem? F 'Ei))
    (assert-true (int-check F f 'x))))
