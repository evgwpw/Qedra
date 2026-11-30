; meta-names.lisp — META.1: ответ не зависит от записи. Метаморфный прогон (tools/meta/meta.lisp) нашёл в solve класс:
; √(p/q) = c не решалось (обращение по одной части упиралось в x/(x+1) = c), а √p/√q = c — решалось.
; Теперь invert-sum/invert-prod при x в нескольких частях решают u − v = 0 как уравнение.

(define (mn-ren al e)
  (cond ((symbol? e) (let ((r (assoc e al))) (if r (cdr r) e)))
        ((pair? e) (cons (car e) (map (lambda (z) (mn-ren al z)) (cdr e))))
        (else e)))

(deftest "META.1: solve √(x/(x+1)) = 1/2 и √x/√(x+1) = 1/2 — одно множество"
  (assert-equal (solve '(= (^ (/ x (+ x 1)) 1/2) 1/2) 'x) (set 1/3))
  (assert-equal (solve '(= (/ (^ x 1/2) (^ (+ x 1) 1/2)) 1/2) 'x) (set 1/3))
  (assert-equal (solve '(= (* 2 (^ (/ x (+ x 1)) 1/2)) 1) 'x) (set 1/3))
  (assert-equal (solve '(= (^ (/ x (+ x 1)) 1/3) 1/2) 'x) (set 1/7)))

(deftest "META.1: корень из дроби — посторонние корни отсеиваются, отрицательное значение корня — пусто"
  (assert-equal (solve '(= (^ (/ x (+ x 1)) 1/2) -1/2) 'x) (set))
  (assert-equal (solve '(= (^ (/ (+ x 1) (- x 2)) 1/2) 3) 'x) (set 19/8))
  (assert-equal (solve '(= (^ (/ (- 1 x) x) 1/2) 2) 'x) (set 1/5)))

(deftest "META.1: √(r/(r0 − r)) = 1 при любых именах неизвестной и параметра"
  (for-each
   (lambda (p)
     (let* ((al (list (cons 'r (car p)) (cons 'r0 (cadr p))))
            (s (solve (mn-ren al '(= (^ (/ r (- r0 r)) 1/2) 1)) (car p))))
       (assert-equal s (set (mn-ren al '(* 1/2 r0))))))
   '((x a) (t k) (u C1) (z e1) (y b) (lambda theta))))

(deftest "META.1: x в нескольких слагаемых радикального уравнения"
  (assert-equal (solve '(= (+ (^ x 1/2) x) 2) 'x) (set 1))
  (assert-equal (solve '(= (^ (/ (^ x 2) (+ x 1)) 1/2) 1) 'x)
                (set '(+ 1/2 (* -1/2 (^ 5 1/2))) '(+ 1/2 (* 1/2 (^ 5 1/2))))))

; во входном языке `x = x` вычисляется в true раньше solve (как y'(x) в ODE.NAMES): тождество — вся область, противоречие — пусто
(deftest "META.1: solve(x = x, x) и solve(1 = 2, x) во входном языке"
  (assert-equal (math-eval "solve(x = x, x)") complexes)
  (assert-equal (math-eval "solve(x + 1 = 1 + x, x)") complexes)
  (assert-equal (math-eval "solve(1 = 2, x)") (set))
  (assert-equal (math-eval "solve(x^2 = 4, x)") (set -2 2)))
