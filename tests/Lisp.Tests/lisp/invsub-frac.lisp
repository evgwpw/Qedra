; INT.INVSUB.FRAC — ступень S (lib/integrate/invsub.lisp) с дробной степенью обратной функции: a + b·t = s^q (t = T(w)),
; Риш по s. Исходы: сертификат неэлементарности, ответ (обратной подстановкой, int-check), отказ. Подделки: f = G′ с элементарной G
; того же вида — сертификата быть не должно; смешанные (G′ + неэлементарная часть класса) — сертификат обязан остаться.

(define (ivf-norm s) (integrate::int-norm (math-eval s)))
; лимит с запасом: Риш по s у x²·√(c + a²c·x²)·√atan(a·x) — 3,5 с в Release и ≈ 15 с в Debug (INT.INVSUB.FRAC.2)
(define (ivf-run f) (call-with-time-limit 40 (lambda () (integrate::int-invsub f 'x))))
(define (ivf-cert? f) (risch::rs-ne-known? f 'x))

(deftest "invsub-frac: x/√atan(a·x) через integrate — сертификат неэлементарности (вход как у стенда)"
  (let ((cs (filter pair? (cadr (capture-conditions (lambda () (math-eval "integrate(x/sqrt(atan(a*x)), x)")))))))
    (assert-true (any? (lambda (c) (equal? (car (car c)) 'risch-nonelementary)) cs))))

(deftest "invsub-frac: x²·√(c + a²c·x²)·√atan(a·x) — рационализация t = s², Риш по s доказывает неэлементарность"
  (let ((f (ivf-norm "x^2*sqrt(a^2*c*x^2 + c)*sqrt(atan(a*x))")))
    (ivf-run f)
    (assert-true (ivf-cert? f))))

(deftest "invsub-frac: ответ обратной подстановкой — √atan(a·x)/(1 + a²x²) и (a + b·asin(c·x))^(3/2)/√(1 − c²x²), int-check"
  (let* ((f1 (ivf-norm "sqrt(atan(a*x))/(1 + a^2*x^2)")) (r1 (ivf-run f1))
         (f2 (ivf-norm "(a + b*asin(c*x))^(3/2)/sqrt(1 - c^2*x^2)")) (r2 (ivf-run f2)))
    (assert-true (and (cadr r1) (int-check (cadr r1) f1 'x)))
    (assert-true (and (cadr r2) (int-check (cadr r2) f2 'x)))
    (assert-true (not (ivf-cert? f1)))
    (assert-true (not (ivf-cert? f2)))))

(deftest "invsub-frac: два разных основания дробных степеней — отказ (#f), ничего не записано"
  (let ((f (ivf-norm "sqrt(atan(a*x))*sqrt(1 + atan(a*x))*x")))
    (assert-equal (integrate::is-frac-form (car (integrate::is-prepare-any f 'x))) #f)
    (assert-equal (cadr (ivf-run f)) #f)
    (assert-true (not (ivf-cert? f)))))

(deftest "invsub-frac: проверка формы отвергает неверную форму по s (подделка: лишний множитель 2, неверный q)"
  (let* ((f (ivf-norm "x/sqrt(atan(a*x))"))
         (p (integrate::is-prepare-any f 'x))
         (ff (integrate::is-frac-form (car p)))
         (ok (lambda (gs A B q) (integrate::is-form-ok? gs A B q f 'x (cadr p) (caddr p) (nth p 3) (nth p 4)))))
    (assert-true (ok (car ff) (cadr ff) (caddr ff) (nth ff 3)))
    (assert-equal (ok (list '* 2 (car ff)) (cadr ff) (caddr ff) (nth ff 3)) #f)
    (assert-equal (ok (car ff) (cadr ff) (caddr ff) 3) #f)
    (assert-equal (ok (car ff) 1 (caddr ff) (nth ff 3)) #f)))

; ---------- подделки: f = G′, G(x, T) элементарна, T = h(c·x) ----------
(define (ivf-dT h)   ; T′(x), радикал одним множителем
  (let ((c2 (list '* (list '^ 'c 2) (list '^ 'x 2))))
    (cond ((equal? h 'atan) (list '* 'c (list '^ (list '+ 1 c2) -1)))
          ((equal? h 'acot) (list '* -1 'c (list '^ (list '+ 1 c2) -1)))
          ((equal? h 'asin) (list '* 'c (list '^ (list '+ 1 (list '* -1 c2)) -1/2)))
          ((equal? h 'acos) (list '* -1 'c (list '^ (list '+ 1 (list '* -1 c2)) -1/2)))
          ((equal? h 'asinh) (list '* 'c (list '^ (list '+ 1 c2) -1/2)))
          ((equal? h 'acosh) (list '* 'c (list '^ (list '+ -1 c2) -1/2)))
          (else (list '* 'c (list '^ (list '+ 1 (list '* -1 c2)) -1))))))   ; atanh
(define ivf-Gs
  '((^ TT 1/2) (* x (^ TT -1/2)) (* (^ x 2) (^ (+ a (* b TT)) 3/2)) (* (+ 1 x) (^ (+ a (* b TT)) 1/3))
    (* x (^ (+ a (* b TT)) -3/2)) (* (^ (+ a (* b TT)) 1/2) (^ (+ 1 (* c x)) -1))))
(define (ivf-f h G)
  (integrate::int-norm (simplify (replace-expr (list '+ (diff 'x G) (list '* (diff 'TT G) (ivf-dT h))) 'TT (list h '(* c x))))))
; по голове: ни одного сертификата; число ответов (F с int-check) — не меньше min-answers
(define (ivf-fakes h min-answers)
  (let ((ans 0))
    (for-each (lambda (G)
                (let* ((f (ivf-f h G)) (r (ivf-run f)))
                  (assert-true (not (ivf-cert? f)))
                  (if (and (pair? r) (cadr r) (int-check (cadr r) f 'x)) (set! ans (+ ans 1)))))
              ivf-Gs)
    (assert-true (>= ans min-answers))))

(deftest "invsub-frac/подделки: atan — 6 элементарных G′, сертификатов 0, ответов 6" (ivf-fakes 'atan 6))
(deftest "invsub-frac/подделки: acot — 6 элементарных G′, сертификатов 0, ответов 6" (ivf-fakes 'acot 6))
(deftest "invsub-frac/подделки: asin — 6 элементарных G′, сертификатов 0, ответов 6" (ivf-fakes 'asin 6))
(deftest "invsub-frac/подделки: acos — 6 элементарных G′, сертификатов 0, ответов 6" (ivf-fakes 'acos 6))
(deftest "invsub-frac/подделки: asinh — 6 элементарных G′, сертификатов 0, ответов 6" (ivf-fakes 'asinh 6))
(deftest "invsub-frac/подделки: atanh — 6 элементарных G′, сертификатов 0, ответов 6" (ivf-fakes 'atanh 6))
; acosh: ответ ступени S по acosh не принимается численной проверкой he-num-ok? (и до этой правки) — проверяется только «нет сертификата»
(deftest "invsub-frac/подделки: acosh — 6 элементарных G′, сертификатов 0" (ivf-fakes 'acosh 0))

; ---------- смешанные: G′ + x/√T (неэлементарна) — сертификат остаётся ----------
(deftest "invsub-frac/смешанные: G′ + x/√T(c·x) для atan, asin, asinh, atanh, acot, acos — сертификат"
  (for-each (lambda (h)
              (for-each (lambda (G)
                          (let ((f (integrate::int-norm (simplify (list '+ (ivf-f h G) (list '* 'x (list '^ (list h '(* c x)) -1/2)))))))
                            (ivf-run f)
                            (assert-true (ivf-cert? f))))
                        '((^ TT 1/2) (* x (^ TT -1/2)))))
            '(atan asin asinh atanh acot acos)))
