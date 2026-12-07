;; Шаг DIFF.N: n-я производная при символьном n и индукционный сертификат.

(define (dn-num F xv nv)
  (eval-num (simplify (subst (list (list 'x xv) (list 'n nv)) F))))

(define (dn-num-ref f xv nv)
  (eval-num (subst (list (list 'x xv)) (diff-n f 'x nv))))

(define (dn-close? a b)
  (< (abs (- a b)) 0.000000001))

(deftest "diff-n: sin, cos и экспонента"
  (assert-equal (diff-n '(sin x) 'x 'n) '(sin (+ x (* 1/2 n pi))))
  (assert-equal (diff-n '(cos (* 2 x)) 'x 'n)
                (simplify '(* (^ 2 n) (cos (+ (* 2 x) (* 1/2 n pi))))))
  (assert-equal (diff-n '(exp (* 3 x)) 'x 'n) '(* (^ 3 n) (exp (* 3 x))))
  (assert-true (member? (diff-n-check '(sinh (* 2 x)) 'x 'n
                                      (diff-n '(sinh (* 2 x)) 'x 'n))
                        '(#t numeric)))
  (assert-true (member? (diff-n-check '(cosh (* 2 x)) 'x 'n
                                      (diff-n '(cosh (* 2 x)) 'x 'n))
                        '(#t numeric)))
  (assert-true (member? (diff-n-check '(sin x) 'x 'n (diff-n '(sin x) 'x 'n)) '(#t numeric)))
  (assert-true (member? (diff-n-check '(exp (* 3 x)) 'x 'n (diff-n '(exp (* 3 x)) 'x 'n)) '(#t numeric))))

(deftest "diff-n: степень, логарифм и рациональная функция"
  (let ((p (diff-n '(^ (+ (* 2 x) 1) 1/2) 'x 'n))
        (e (diff-n '(^ 2 (* 3 x)) 'x 'n))
        (l (diff-n '(log (+ (* 2 x) 1)) 'x 'n))
        (r (diff-n '(^ (+ -1 (^ x 2)) -1) 'x 'n))
        (rm (math-eval "diff(1/(x^2-1), x, n)")))
    (assert-true (dn-close? (dn-num p 1/2 3) (dn-num-ref '(^ (+ (* 2 x) 1) 1/2) 1/2 3)))
    (assert-true (dn-close? (dn-num e 1/2 3) (dn-num-ref '(^ 2 (* 3 x)) 1/2 3)))
    (assert-true (dn-close? (dn-num l 1/2 3) (dn-num-ref '(log (+ (* 2 x) 1)) 1/2 3)))
    (assert-true (dn-close? (dn-num r 1/2 3) (dn-num-ref '(^ (+ -1 (^ x 2)) -1) 1/2 3)))
    (assert-true (dn-close? (dn-num rm 1/2 3) (dn-num-ref '(^ (+ -1 (^ x 2)) -1) 1/2 3)))
    (assert-true (member? (diff-n-check '(^ 2 (* 3 x)) 'x 'n e) '(#t numeric)))
    (assert-true (member? (diff-n-check '(log (+ (* 2 x) 1)) 'x 'n l) '(#t numeric)))
    (assert-true (member? (diff-n-check '(^ (+ -1 (^ x 2)) -1) 'x 'n r) '(#t numeric)))))

(deftest "diff-n: Лейбниц и многочлены Эрмита"
  (assert-equal (diff-n '(* (^ x 2) (exp x)) 'x 'n)
                '(+ (* 2 n x (exp x)) (* n (+ -1 n) (exp x)) (* (^ x 2) (exp x))))
  (assert-equal (diff-n-check '(* (^ x 2) (exp x)) 'x 'n
                              (diff-n '(* (^ x 2) (exp x)) 'x 'n))
                #t)
  (assert-true (member? (diff-n-check '(exp (^ x 2)) 'x 'n
                                      (diff-n '(exp (^ x 2)) 'x 'n))
                        '(#t numeric)))
  (assert-equal (diff-n '(* (^ x 2) (exp x)) 'x 0) '(* (^ x 2) (exp x))))

(deftest "diff-n: константа, сумма и числовой порядок"
  (assert-equal (diff-n 5 'x 'n) '(* 5 (ff 0 n)))
  (assert-equal (diff-n '(+ (sin x) (exp x)) 'x 'n)
                '(+ (exp x) (sin (+ x (* 1/2 n pi)))))
  (assert-equal (diff-n '(^ x 5) 'x 5)
                (diff 'x (diff 'x (diff 'x (diff 'x (diff 'x '(^ x 5)))))))
  (assert-equal (math-eval "diff(x^3, x, 2)") '(* 6 x)))

(deftest "diff-n: подделки не проходят сертификат"
  (assert-equal (diff-n-check '(sin x) 'x 'n '(* (sin (+ x (* n pi)))) ) #f)
  (assert-equal (diff-n-check '(log x) 'x 'n
                              '(* (^ -1 n) (factorial (- n 1)) (^ x (- n)))) #f)
  (assert-equal (diff-n-check '(^ x 1/2) 'x 'n
                              '(* (^ x (- 1/2 n)) (/ (gamma 3/2) (gamma (- 1/2 n))))) #f)
  (assert-equal (diff-n-check '(* (^ x 2) (exp x)) 'x 'n '(* (^ x 2) (exp x))) #f))

(deftest "diff-n: log и целая степень — условие в канале"
  (let* ((cap (capture-conditions (lambda () (diff-n '(log x) 'x 'n))))
         (conds (map car (cadr cap))))
    (assert-true (member? '(>= n 1) conds)))
  (let* ((cap (capture-conditions (lambda () (diff-n '(^ x 2) 'x 'n))))
         (conds (map car (cadr cap))))
    (assert-true (member? '(<= n 2) conds))))

(deftest "diff-n: неизвестный класс — unknown с причиной"
  (let ((u (diff-n '(sin (^ x 2)) 'x 'n))
        (t (diff-n '(tan x) 'x 'n)))
    (assert-equal (car u) 'unknown)
    (assert-equal (car t) 'unknown)
    (assert-true (string? (cadr t)))))
