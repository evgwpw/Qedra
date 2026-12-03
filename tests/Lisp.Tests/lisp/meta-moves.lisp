; META.2a: ходы мета-перебора в каскаде (lib/integrate/heur.lisp): trigexp (тригонометрия под exp → exp(±i·u)) и
; expsub (t = exp(g·x)). Ответ каждого хода — через he-accept (int-check по исходному f и численно, в том числе при x < 0).

(define (mm-ok? F f) (and F (not (contains-sym? F 'integrate)) (int-check F f 'x)))

(deftest "meta: trigexp — exp(sin x)·sin 2x (задача 303 пула), ответ проверен по f"
  (let* ((f (math-eval "exp(sin(x))*sin(2*x)")) (F (integrate::he-trigexp f 'x)))
    (assert-true (mm-ok? F f))))

(deftest "meta: trigexp — форма: sin/cos в показателе exp или степени; без этого не применим"
  (assert-true (integrate::he-trigexp-top? (math-eval "exp(sin(x))*sin(2*x)") 'x))
  (assert-true (integrate::he-trigexp-top? (math-eval "2**cos(x)*sin(x)") 'x))
  (assert-equal (integrate::he-trigexp-top? (math-eval "sin(x)**2*cos(x)") 'x) #f)
  (assert-equal (integrate::he-trigexp-top? (math-eval "exp(x)*sin(x)") 'x) #f)
  (assert-equal (integrate::he-trigexp-top? (math-eval "exp(sin(a))*x") 'x) #f))

(deftest "meta: trigexp — тождества переписывания верны при x < 0 и x > 0"
  (every? (lambda (xv)
            (every? (lambda (h)
                      (let* ((e (list h (list '* 3/2 'x)))
                             (r (integrate::he-trig-exp e 'x))
                             (a (eval-num (subst (list 'x xv) e)))
                             (b (eval-num (subst (list 'x xv) r))))
                        (< (abs (- a b)) 0.000000001)))
                    '(sin cos tan cot sec csc)))
          '(-2.3 -0.7 0.4 1.9)))

(deftest "meta: trigexp — обратный перевод exp(i·u) → cos u + i·sin u"
  (let ((r (integrate::he-ei->trig '(+ (exp (* %i x)) (exp (* -2 %i x))))))
    (assert-true (< (abs (- (eval-num (subst '(x 0.6) r)) (eval-num (subst '(x 0.6) '(+ (exp (* %i x)) (exp (* -2 %i x))))))) 0.000000001))))

(deftest "meta: expsub — t = e^(2x) (задача 315 пула): ответ без log(exp …), проверен по f"
  (let* ((f (math-eval "((-2*exp(1)-4*x+1252)*exp(2*x)-3*exp(1)+1875)/(exp(1)^2+(4*x-1250)*exp(1)+4*x^2-2500*x+390625)"))
         (F (integrate::he-expsub f 'x)))
    (assert-true (mm-ok? F f))
    (assert-true (not (contains-sym? F 'log)))))

(deftest "meta: expsub — разные показатели e^x и e^(2x): g = НОД, ответ по x"
  (let* ((f (math-eval "exp(x)/(1+exp(2*x))")) (F (integrate::he-expsub f 'x)))
    (assert-true (mm-ok? F f))))

(deftest "meta: expsub — g = НОД дробных показателей e^(x/2), e^(x/3)"
  (assert-equal (length (integrate::he-expsub-nodes (math-eval "exp(x/2)+exp(x/3)") 'x)) 2)
  (let* ((f (math-eval "exp(x/2)/(1+exp(x/3))")) (F (integrate::he-expsub f 'x)))
    (assert-true (mm-ok? F f))))

(deftest "meta: expsub — форма: нелинейный показатель и отсутствие exp — не применим"
  (assert-equal (integrate::he-expsub-nodes (math-eval "exp(x**2)") 'x) '())
  (assert-equal (integrate::he-expsub-nodes (math-eval "exp(a)*x") 'x) '())
  (assert-equal (integrate::he-expsub-nodes (math-eval "1/(x**2+1)") 'x) '())
  (assert-equal (length (integrate::he-expsub-nodes (math-eval "exp(exp(x))*x") 'x)) 1))

(deftest "meta: ходы не вызываются на форме без хода (в журнале ступени нет trigexp/expsub)"
  (int-heur (math-eval "1/(x**2+1)") 'x)
  (assert-equal (filter (lambda (b) (member? (car b) '(trigexp expsub))) (cadr (int-heur-stats))) '())
  (int-heur (math-eval "sqrt(x**4+1)") 'x)
  (assert-equal (filter (lambda (b) (member? (car b) '(trigexp expsub))) (cadr (int-heur-stats))) '()))

(deftest "meta: решённое прежним каскадом не меняется — ∫e^x·sin x, ∫x·e^(2x)"
  (assert-true (mm-ok? (integrate (math-eval "x*exp(2*x)") 'x) (math-eval "x*exp(2*x)")))
  (assert-true (mm-ok? (integrate (math-eval "exp(x)*sin(x)") 'x) (math-eval "exp(x)*sin(x)"))))
