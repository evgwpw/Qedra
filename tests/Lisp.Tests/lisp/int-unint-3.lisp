; INT.UNINT.3 — задачи, которые сам Rubi не берёт: ступень S (подстановка t = обратная функция линейного аргумента, затем Риш по t,
; lib/integrate/invsub.lisp) и ступень P (по частям с остатком строго проще; отделение берущейся части суммы, lib/integrate/partial.lisp).
; Вход — как у стенда: (math-eval "integrate(<вход>, x)"). Ступени вызываются и напрямую (без долгого каскада до них).

(define (u3-conds thunk) (filter pair? (cadr (capture-conditions thunk))))
(define (u3-has? head cs) (any? (lambda (c) (equal? (car (car c)) head)) cs))
(define (u3-norm s) (integrate::int-norm (math-eval s)))
(define (u3-eq-input? r f x) (equal? r (list 'integrate f x)))

(define (u3-find-int e)
  (cond ((not (op-expr? e)) #f)
        ((and (equal? (car e) 'integrate) (= (length e) 3)) e)
        (else (integrate::int-first u3-find-int (cdr e)))))

; r = E + c·(integrate h x): (E h c) — элементарная часть, подынтегральное остатка и множитель при нём
(define (u3-split r)
  (let* ((terms (if (equal? (car r) '+) (cdr r) (list r)))
         (its (filter (lambda (t) (integrate::int-has-integrate? t)) terms))
         (rest (filter (lambda (t) (not (integrate::int-has-integrate? t))) terms))
         (node (and (= (length its) 1) (u3-find-int (car its)))))
    (and node (list (simplify (cons '+ (cons 0 rest))) (cadr node) (simplify (list '* (car its) (list '^ node -1)))))))

(deftest "int.unint.3/S: x/(a + b·acsc(c·x)) — доказана неэлементарность (подстановка t = acsc(c·x), Риш по t)"
  (let* ((cs (u3-conds (lambda () (math-eval "integrate(x/(a + b*acsc(c*x)), x)")))))
    (assert-true (u3-has? 'risch-nonelementary cs))))

(deftest "int.unint.3/S: 1/(a + b·asech(c·x)) — доказана неэлементарность"
  (let* ((cs (u3-conds (lambda () (math-eval "integrate(1/(a + b*asech(c*x)), x)")))))
    (assert-true (u3-has? 'risch-nonelementary cs))))

(deftest "int.unint.3/S: ответ переводится обратно — 1/((a + b·asinh(c·x))·√(1 + c²x²)) = log(a + b·asinh(c·x))/(b·c), проверено дифференцированием"
  (let* ((f (u3-norm "1/((a + b*asinh(c*x))*sqrt(1 + c^2*x^2))"))
         (F (integrate::int-invsub f 'x)))
    (assert-true (and F (not (integrate::int-has-integrate? F))))
    (assert-true (int-check F f 'x))))

(deftest "int.unint.3/S: элементарный интеграл не объявляется неэлементарным — (a + b·asin(c·x))·c/√(1 − c²x²) берётся"
  (let* ((f (u3-norm "(a + b*asin(c*x))*c/sqrt(1 - c^2*x^2)"))
         (F (integrate::int-invsub f 'x)))
    (assert-true (and F (int-check F f 'x)))
    (assert-true (not (risch::rs-ne-known? f 'x)))))

(deftest "int.unint.3/S: x^m (символьный показатель) и дробная степень головы — отказ ступени (#f), ничего не записано"
  (assert-equal (integrate::is-prepare (u3-norm "x^m/(a + b*asinh(c*x))") 'x) #f)
  (assert-equal (integrate::is-prepare (u3-norm "sqrt(a + b*asinh(c*x))/(1 + c^2*x^2)") 'x) #f)
  (assert-equal (integrate::is-prepare (u3-norm "(a + b*asin(c*x))*sqrt(d + e1*x^2)") 'x) #f))

(deftest "int.unint.3/P: sqrt(a + b·log(c·xⁿ))/(d + e1·x)² — частичный ответ по частям, остаток 1/((d + e1·x)·√L) (степень знаменателя 2 → 1)"
  (let* ((f (u3-norm "sqrt(a + b*log(c*x^n))/(d + e1*x)^2"))
         (r (integrate::ip-parts f 'x))
         (sp (and r (u3-split r))))
    (assert-true (and sp (integrate::int-has-integrate? r)))
    ;; E′ = f − (остаток): E = u·v, r = E − ∫g, E′ = f + g
    (let ((E (car sp)) (g (cadr sp)) (c (caddr sp)))
      (assert-true (int-check E (simplify (list '+ f (list '* -1 c g))) 'x)))))

(deftest "int.unint.3/P: мера — x·√(atan(a·x)): остаток не проще (степень знаменателя растёт), частичный ответ не выдаётся"
  (assert-equal (integrate::ip-parts (u3-norm "x*sqrt(atan(a*x))") 'x) #f))

(deftest "int.unint.3/P: логарифм в знаменателе (p < 0) и остаток с логарифмом в v не берутся по частям"
  (assert-equal (integrate::ip-parts (u3-norm "1/((a + b*log(c*x^n))*(d + e1*x)^2)") 'x) #f)
  (assert-equal (integrate::ip-parts (u3-norm "sqrt(a + b*log(c*x^n))/(d + e1*x)") 'x) #f))

(deftest "int.unint.3/P′: (a + b·asin(c·x))/√(d + e1·x²) — берущаяся часть a·∫dx/√(d + e1·x²) отделена, остаток — подсумма из одного слагаемого"
  (let* ((f (u3-norm "(a + b*asin(c*x))/sqrt(d + e1*x^2)"))
         (r (integrate::ip-split-sum f 'x))
         (sp (and r (u3-split r))))
    (assert-true (and sp (integrate::int-has-integrate? r)))
    (let ((E (car sp)) (g (cadr sp)) (c (caddr sp)))
      (assert-true (int-check E (simplify (list '+ f (list '* -1 c g))) 'x)))))
