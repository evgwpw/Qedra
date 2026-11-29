; ode-names.lisp — ODE.NAMES: dsolve не зависит от имён неизвестной и переменной и от записи y'(x).
; Метаморфный прогон: уравнение, решённое при (y x), должно решаться при любой паре имён
; (u t), (M r), (x t) — неизвестная названа x, (f y) — переменная названа y, (T s), (y z) — и ответ проходит проверку.

; одновременная замена символов (включая головы вызовов): al — список (старое . новое)
(define (on-ren al e)
  (cond ((symbol? e) (let ((r (assoc e al))) (if r (cdr r) e)))
        ((pair? e) (map (lambda (z) (on-ren al z)) e))
        (else e)))

; пары имён (неизвестная переменная)
(define on-pairs '((u t) (M r) (x t) (f y) (T s) (y z)))

; решено и ответ проверен подстановкой: статус ok, проверка не #f
(define (on-solved? eq yx)
  (let ((r (try (dsolve eq yx) (lambda (e) #f))))
    (and r (equal? (ode-status r) 'ok) (not (equal? (ode::ode-field r :check) #f))
         (pair? (ode-solutions r)))))

; вариант канонического уравнения eq (в y, x) с именами p = (имя-неизвестной имя-переменной)
(define (on-variant eq p)
  (let ((yo (car p)) (vo (cadr p)))
    ; одновременно: y → yo, x → vo; параметры с этими именами в шаблонах не используются
    (cons (on-ren (list (cons 'y yo) (cons 'x vo)) eq)
          (list yo vo))))

; таблица ОДУ из задания (Y(V) → (y x)); k, w, a, g, T0 — параметры
(define on-table
  '((= (diff (y x) x) (/ (* -1 k) (y x)))
    (= (* (y x) (diff (y x) x)) (* -1 k))
    (= (diff (y x) x) (* a (y x)))
    (= (diff (y x) x) (^ (y x) 2))
    (= (+ (diff (diff (y x) x) x) (* (^ w 2) (y x))) 0)
    (= (diff (y x) x) (* x (y x)))
    (= (+ (diff (y x) x) (/ (y x) x)) x)
    (= (diff (y x) x) (/ (+ 1 (^ (y x) 2)) (+ 1 (^ x 2))))
    (= (diff (diff (y x) x) x) (* -1 g))
    (= (diff (y x) x) (* k (- T0 (y x))))))

; уравнения из существующих тестов dsolve (все решаются)
(define on-more
  '((= (diff (y x) x) (y x))
    (= (+ (diff (diff (y x) x) x) (y x)) 0)
    (= (diff (y x) x) 0)
    (= (diff (y x) x) (/ x (y x)))
    (= (diff (y x) x) (/ 1 (y x)))
    (= (+ (diff (y x) x) (y x)) x)
    (= (diff (y x) x) (+ (* 2 x (y x)) x))
    (= (diff (y x) x) (+ 1 (^ (y x) 2)))
    (= (diff (y x) x) (* (y x) (- (y x) 1)))
    (= (diff (y x) x) (/ (+ x (y x)) (- x (y x))))
    (= (diff (diff (y x) x) x) (exp x))
    (= (+ (diff (diff (y x) x) x) (* -3 (diff (y x) x)) (* 2 (y x))) (exp x))
    (= (+ (diff (diff (y x) x) x) (y x)) (sin x))
    (= (+ (* (^ x 2) (diff (diff (y x) x) x)) (* x (diff (y x) x)) (y x)) 0)
    (= (diff (y x) x) (+ (* a (y x)) b))
    (= (diff (y x) x) (* (y x) (cos x)))
    (= (diff (y x) x) (/ (y x) x))
    (= (diff (y x) x) (+ (/ (y x) x) 1))
    (= (+ (diff (y x) x) (* 2 (y x))) (exp (* -1 x)))
    (= (diff (y x) x) (* k (^ (y x) 3)))
    (= (+ (diff (y x) x) (* (y x) (cos x))) (* (sin x) (cos x)))
    (= (+ (diff (diff (y x) x) x) (* 3 (diff (y x) x)) (* 2 (y x))) 0)
    (= (+ (diff (diff (y x) x) x) (* -2 (diff (y x) x)) (y x)) 0)
    (= (+ (diff (diff (y x) x) x) (* 4 (y x))) 0)
    (= (diff (diff (y x) x) x) (* 6 x))
    (= (diff (y x) x) (* (+ x 1) (y x)))
    (= (diff (y x) x) (- (* 3 (y x)) 2))
    (= (diff (y x) x) (/ (^ x 2) (y x)))
    (= (+ (* x (diff (y x) x)) (* 2 (y x))) (^ x 3))))

; каждое уравнение таблицы: канонический вид решается, и все варианты тоже
(define (on-run-all eqs pairs)
  (let ((bad '()))
    (for-each
     (lambda (eq)
       (if (on-solved? eq '(y x))
           (for-each
            (lambda (p)
              (let ((v (on-variant eq p)))
                (if (not (on-solved? (car v) (cdr v)))
                    (set! bad (cons (list p eq) bad)))))
            pairs)))
     eqs)
    (reverse bad)))

(deftest "ODE.NAMES: таблица 10 ОДУ × 6 пар имён — все решены"
  ; в каноническом виде все десять решаются
  (assert-equal (filter (lambda (eq) (not (on-solved? eq '(y x)))) on-table) '())
  (for-each
   (lambda (p)
     (for-each
      (lambda (eq)
        (let ((v (on-variant eq p)))
          (assert-true (on-solved? (car v) (cdr v)))))
      on-table))
   on-pairs))

(deftest "ODE.NAMES: метаморфный прогон по уравнениям тестов dsolve (первая половина пар)"
  (assert-equal (on-run-all on-more '((u t) (M r) (x t))) '()))

(deftest "ODE.NAMES: метаморфный прогон по уравнениям тестов dsolve (вторая половина пар)"
  (assert-equal (on-run-all on-more '((f y) (T s) (y z))) '()))

; имена параметров, совпадающие с именами переменных/неизвестной другого варианта
(deftest "ODE.NAMES: параметры с именами x, y, t, u в уравнении"
  ; параметр x при переменной t, параметр y при неизвестной u
  (let ((r (dsolve '(= (diff (u t) t) (* x (u t))) '(u t))))
    (assert-equal (ode-status r) 'ok)
    (assert-equal (car (ode-solutions r)) '(= (u t) (* C1 (exp (* x t))))))
  (let ((r (dsolve '(= (diff (u t) t) (+ (* y (u t)) 1)) '(u t))))
    (assert-equal (ode-status r) 'ok)
    (assert-true (dsolve-check '(= (diff (u t) t) (+ (* y (u t)) 1)) (car (ode-solutions r)) '(u t))))
  ; неизвестная x, переменная y и параметр t
  (let ((eq '(= (diff (x y) y) (* t (x y)))))
    (assert-true (on-solved? eq '(x y))))
  ; обмен ролями: неизвестная y(x) и переменная y нельзя, но x(y) при y' = x/y
  (assert-true (on-solved? '(= (diff (x y) y) (/ (x y) y)) '(x y))))

(deftest "ODE.NAMES: исходная задача M(t)*M'(t) = -k → M = ±√(2C₁ − 2kt)"
  (let* ((r (math-eval "dsolve(M(t)*M'(t) = -k, M(t))"))
         (sols (ode-solutions r)))
    (assert-equal (ode-status r) 'ok)
    (assert-equal (length sols) 2)
    (assert-true (member? '(= (M t) (sqrt (+ (* 2 C1) (* -2 k t)))) sols))
    (assert-true (member? '(= (M t) (* -1 (sqrt (+ (* 2 C1) (* -2 k t))))) sols))
    (for-each (lambda (s) (assert-true (dsolve-check '(= (* (M t) (diff (M t) t)) (* -1 k)) s '(M t)))) sols)))

; y'(x) ≡ y' ≡ diff(y(x), x) во входном языке
(define (on-sols src) (ode-solutions (math-eval src)))

(deftest "ODE.NAMES: y'(x), y' и diff(y(x), x) — одна запись"
  (let ((a (on-sols "dsolve(y'(x) = 2*y(x), y(x))"))
        (b (on-sols "dsolve(y' = 2*y, y(x))"))
        (c (on-sols "dsolve(diff(y(x), x) = 2*y(x), y(x))")))
    (assert-true (pair? a))
    (assert-equal a b)
    (assert-equal a c))
  ; задача Коши: y'(0) — значение в точке, остаётся точкой
  (let ((a (on-sols "dsolve(y''(x) + y(x) = 0, y(x), y(0) = 1, y'(0) = 0)"))
        (b (on-sols "dsolve(y'' + y = 0, y(x), y(0) = 1, y'(0) = 0)")))
    (assert-equal a '((= (y x) (cos x))))
    (assert-equal a b))
  (assert-equal (on-sols "dsolve(y'(x) = 2*y(x), y(x), y(0) = 1)") '((= (y x) (exp (* 2 x)))))
  ; другая переменная: y'(t) и y'
  (assert-equal (on-sols "dsolve(y'(t) = 2*y(t), y(t), y(0) = 1)") '((= (y t) (exp (* 2 t)))))
  ; ode_check принимает ту же запись
  (assert-true (math-eval "ode_check(y'(x) = 2*y(x), y(x) = C1*exp(2*x), y(x))")))

(deftest "ODE.NAMES: линейное с постоянными коэффициентами k·(T0 − T)"
  (let* ((eq '(= (diff (T s) s) (* k (- T0 (T s)))))
         (r (dsolve eq '(T s))))
    (assert-equal (ode-status r) 'ok)
    (assert-true (dsolve-check eq (car (ode-solutions r)) '(T s)))))
