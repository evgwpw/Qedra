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
