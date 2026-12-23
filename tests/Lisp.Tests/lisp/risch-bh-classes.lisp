; risch-bh-classes.lisp — классы blake/hebisch: log чётной степени (9609) и константы %i·π (7010).
; Ответ Риша проверяется int-check и численно по производной (включая x < 0 для log((x−a)²)).

(define (bhc-dok? s x0)
  (let* ((f (math-eval s))
         (F (math-eval (string-append "risch_only(" s ", x)")))
         (dF (diff 'x F))
         (env (list (list 'x x0)))
         (u (eval-num (subst env f)))
         (v (eval-num (subst env dF))))
    (and (not (contains-sym? F 'integrate))
         (int-check F f 'x)
         (< (eval-num (list 'abs (list '- u v))) (* 0.000001 (+ 1 (eval-num (list 'abs u))))))))

; символьная проверка без численной точки (7416: exp(15675 + …) переполняет double при eval-num)
(define (bhc-sym-dok? s)
  (let* ((f (math-eval s))
         (F (math-eval (string-append "risch_only(" s ", x)"))))
    (and (not (contains-sym? F 'integrate))
         (int-check F f 'x))))

(deftest "risch-bh: log((x−1)²) (hebisch/9609) — ответ и производная при x < 1 и x > 2"
  (let ((s "((2*x^2-3*x+1)*exp(5)*log(x^2-2*x+1)*log(log(x^2-2*x+1))+(2*x^2-2*x-12)*exp(5))/(x-1)/log(x^2-2*x+1)"))
    (assert-true (bhc-dok? s -2.5))
    (assert-true (bhc-dok? s 2.5))))

(deftest "risch-bh: log(x²)² — верно при x < 0 (ветвь логарифма)"
  (assert-true (bhc-dok? "log(x^2)^2" -2.5))
  (assert-true (bhc-dok? "log(x^2)^2" 2.5)))

(deftest "risch-bh: константы %i·π (hebisch/7010) — ответ Риша, int-check и производная"
  (let ((s "((x^2*(log(2)+%i*pi)*exp(x)*log(x)+x*(log(2)+%i*pi)*exp(x))*log(4*exp(2/x))-2*(log(2)+%i*pi)*exp(x)*log(x)+x^2*(log(2)+%i*pi)*exp(x))/x^2"))
    (assert-true (bhc-dok? s 2))
    (assert-true (bhc-dok? s 1/2))))

; символ внутреннего имени поля Риша: %tN — уровень башни, %bcN — константа ветви
(define (bhc-prefix? s p)
  (and (>= (string-length s) (string-length p)) (equal? (substring s 0 (string-length p)) p)))
(define (bhc-internal-in? e)
  (cond ((symbol? e) (or (bhc-prefix? (symbol->string e) "%t") (bhc-prefix? (symbol->string e) "%bc")))
        ((pair? e) (any? bhc-internal-in? e))
        (else #f)))

; H-U-4487: log(c·x) с отрицательной константой c даёт константу ветви %bc1; она константа поля, не параметр,
; и в условии risch-generic её (и θ-символа %t1) быть не должно. Настоящий параметр a — по-прежнему даёт условие.
(deftest "risch-bh: константа ветви %bc1 не попадает в условие risch-generic (hebisch/4487); параметр a — попадает"
  (let* ((s "((x*log(1/5*x*log(5)^2-4/5*x*log(5)+3/5*x)+x+1)*exp(x*log(1/5*x*log(5)^2-4/5*x*log(5)+3/5*x))-1)")
         (r (capture-conditions (lambda () (math-eval (string-append "integrate(" s ", x)")))))
         (F (car r)) (cs (cadr r)))
    (assert-true (not (contains-sym? F 'integrate)))                  ; ответ получен
    (assert-true (int-check F (math-read s) 'x))                      ; и он верен (проверка дифференцированием)
    (assert-true (not (any? (lambda (c) (equal? (car (car c)) 'risch-generic)) cs)))
    (assert-true (not (any? (lambda (c) (bhc-internal-in? (car c))) cs))))
  (let ((cc (capture-conditions (lambda () (risch-integrate '(* x (exp (* a x))) 'x)))))
    (assert-true (int-check (car cc) '(* x (exp (* a x))) 'x))
    (assert-true (any? (lambda (c) (equal? (car (car c)) 'risch-generic)) (cadr cc)))))

; H-U1/H-U2: exp-константы (exp 2, exp 4, exp(exp 1)) ходят в поле отдельными атомами, together не видит
; связей exp(2)·exp(4) = exp(6) и не сокращает общий множитель в Эрмите (2626); канонизация exp-констант (E = exp(1),
; %ceN = exp(w)) и отдельный атом для больших показателей (exp 15675 в 7416) снимают рост выражений.
(deftest "risch-bh: exp-константы и большой показатель — 2626, 2271, 7416 (ответ и int-check)"
  (assert-true (bhc-dok? "((10*x^2+5)*exp(exp(1)-x^2)+30*exp(4)+30)/(exp(2)*exp(exp(1)-x^2)^2+(12*exp(2)*exp(4)+(2*x+12)*exp(2))*exp(exp(1)-x^2)+36*exp(2)*exp(4)^2+(12*x+72)*exp(2)*exp(4)+(x^2+12*x+36)*exp(2))" 2))
  (assert-true (bhc-dok? "(-3*log(x)-3*exp(2)*x-2*x^2-x+3)/((9*x^2*exp(2)^2+(6*x^2-18*x)*exp(2)+x^2-6*x+9)*log(x)^2+(12*x^3*exp(2)+4*x^3-12*x^2)*log(x)+4*x^4)" 2))
  (assert-true (bhc-sym-dok? "((50*x^4+1250*x^3-1250*x-50)*exp((25*x^4+1250*x^3+15675*x^2+1250*x+25)/x^2)*log(x)^2-4*x^2)/x^3/log(x)^2")))

; RISCH.FALSENE.603: hebisch/603 — exp(8/3) и exp(5/3)·exp(1) в разных слагаемых одного числителя, вместе с log(x²),
; log(5/x), log(log(5/x)). До RISCH.BH.HU (канонизация exp-констант) башня считала их независимыми атомами, SPDE
; (НОД(a, b) не делит c) ложно заключал «нет решения», и предпроверка Риша выдавала сертификат «неэлементарен» —
; хотя первообразная элементарна. Регрессия: ответ (int-check), условия risch-nonelementary нет.
(deftest "risch-bh: hebisch/603 — ответ (int-check), не сертификат (exp-константы, log(x²), log(5/x), log(log(5/x)))"
  (let* ((s "(((exp(5/3)*log(5/x)*log(x^2)-2*exp(5/3)*log(5/x))*exp((-log(x^2)+x)/x)+x*log(5/x))*log(log(5/x))+x*exp(5/3)*exp((-log(x^2)+x)/x)+x*log(x))/x^2/log(5/x)/log(log(5/x))^2")
         (e (math-read s))
         (cc (capture-conditions (lambda () (math-eval (string-append "integrate(" s ", x)")))))
         (F (car cc)) (cs (cadr cc)))
    (assert-true (not (contains-sym? F 'integrate)))
    (assert-true (int-check F e 'x))
    (assert-true (not (any? (lambda (c) (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary))) cs)))
    (assert-true (not (equal? (risch-nonelementary? e 'x) #t)))))
