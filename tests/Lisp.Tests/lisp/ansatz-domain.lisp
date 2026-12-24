; ANSATZ.DOMAIN — ответ запасной ступени принимается, только если определён и верен на всей области вещественности f
; (int-domain-status, lib/integrate/check.lisp; проверка в an-accept? и int-ansatz-fallback). Класс — log(u + √(u²)) для 1/√(u²):
; ответ анзаца 1/3·log(3x − 2 + √Q) верен лишь при x > 2/3 (при x < 2/3 аргумент log равен 0); пилот r253: t_1_2_1_1/68
; (UNVERIFIED), /65, t_1_2_1_2/208, 212, 213, t_1_1_3_2/2712.

(define (ad-st Fs fs) (integrate::int-domain-status (math-read Fs) (math-read fs) 'x))

; вещественная часть значения eval-num: число | (* b %i) | (+ a (* b %i))
(define (ad-re v)
  (cond ((number? v) v)
        ((and (pair? v) (equal? (car v) '+) (= (length v) 3) (number? (cadr v))) (cadr v))
        ((and (pair? v) (equal? (car v) '*) (= (length v) 3) (equal? (caddr v) '%i)) 0)
        (else 'nan)))
; nan в диалекте сравнивается как наименьшее число ((< nan 1e300) → #t): конечность — двусторонне
(define (ad-fin? v) (and (number? v) (let ((a (abs v))) (and (< a 1e300) (> a -1)))))
; независимая проверка: центральная разность вещественной части F в точке p против f(p)
(define (ad-deriv-ok? F f p)
  (let* ((h 1/10000)
         (a (ad-re (eval-num (subst (list (list 'x (+ p h))) F))))
         (b (ad-re (eval-num (subst (list (list 'x (- p h))) F))))
         (fv (eval-num (subst (list (list 'x p)) f))))
    (and (ad-fin? a) (ad-fin? b) (ad-fin? fv)
         (< (abs (- (/ (- a b) (* 2 h)) fv)) (* 0.001 (+ 1 (abs fv)))))))
(define ad-sides '(-23/10 -1 0 3/10 1/2 1 5/2 7))

(deftest "ansatz-domain/68: 1/sqrt(9x²−12x+4) — ответ верен по обе стороны x = 2/3 (оракул стенда: x = −2,3)"
  (let* ((f (math-eval "1/sqrt(9*x^2-12*x+4)"))
         (F (math-eval "integrate(1/sqrt(9*x^2-12*x+4), x)")))
    (assert-equal 'ok (integrate::int-domain-status F f 'x))
    (for-each (lambda (p) (assert-true (ad-deriv-ok? F f p))) ad-sides)))

(define ad-class
  '("1/sqrt(9*x^2+12*x+4)" "x/sqrt(4*x^2+12*x+9)" "1/sqrt((5*x+3)^2)" "x/sqrt(9*x^2+12*x+4)" "x/sqrt(9*x^2-12*x+4)"))
(deftest "ansatz-domain/класс: пять входов того же вида — ответ верен на всей оси, не пуст"
  (for-each
   (lambda (s)
     (let* ((f (math-eval s)) (F (math-eval (string-append "integrate(" s ", x)"))))
       (assert-true (not (integrate::int-has-integrate? F)))
       (assert-equal 'ok (integrate::int-domain-status F f 'x))
       (for-each (lambda (p) (assert-true (ad-deriv-ok? F f p))) '(-23/10 -1 1 3 7))))
   ad-class))

(deftest "ansatz-domain/анзац сам: 68 — ответ отвергнут или верен на всей области"
  (let* ((f (math-eval "1/sqrt(9*x^2-12*x+4)")) (r (int-ansatz f 'x)))
    (assert-true (or (not r) (integrate::int-domain-ok? r f 'x)))))

(deftest "ansatz-domain/контроль: верные ответы анзаца остаются (Эрмит, полюса, кирпичики)"
  (for-each
   (lambda (s)
     (let* ((f (math-eval s)) (r (int-ansatz f 'x)))
       (assert-true r)
       (assert-true (integrate::int-domain-ok? r f 'x))))
   '("x*exp(x)" "x^2*log(x)" "exp(x)/x")))

; ---------- подделки: F, верная на части области, отвергается ----------
(define ad-fakes
  '(("1/3*log(3x-2+sqrt(9x^2-12x+4))" "1/sqrt(9x^2-12x+4)")
    ("1/3*log(2-3x+sqrt(9x^2-12x+4))" "1/sqrt(9x^2-12x+4)")
    ("1/3*log(2+3x+sqrt(9x^2+12x+4))" "1/sqrt(9x^2+12x+4)")
    ("1/3*log(-2-3x+sqrt(9x^2+12x+4))" "1/sqrt(9x^2+12x+4)")
    ("1/5*log(3+5x+sqrt((3+5x)^2))" "1/sqrt((5x+3)^2)")
    ("1/3*log(3x-2+sqrt(9x^2-12x+4))" "1/sqrt((3x-2)^2)")
    ("1/5*log(3+5x+abs(3+5x))" "1/abs(3+5x)")
    ("log(x+abs(x))" "1/x")
    ("log(2*x+2*abs(x))" "1/x")
    ("log(sqrt(x^2)+x)" "1/x")
    ("log(x^2-4+abs(x^2-4))" "2x/(x^2-4)")
    ("x" "x/sqrt(x^2)")
    ("x^2/2" "abs(x)")
    ("x^2" "2*abs(x)")
    ("sqrt(x^2)" "1")
    ("abs(x)" "1")
    ("log(x)" "1/sqrt(x^2)")
    ("atan(x)+abs(x)" "1/(1+x^2)")
    ("2*sqrt(x+1)" "1/sqrt(x^2+2x+1)")
    ("log(a*x+abs(a*x))/a" "1/(a*x)")
    ("log(a*x+sqrt(a^2*x^2))/a" "1/(a*x)")
    ("sqrt(x^2-1)" "1/sqrt(x^2-1)")))
(deftest "ansatz-domain/подделки: F на части области (log(u+|u|), √(u²), вынос знака) — не ok"
  (let ((passed (filter (lambda (p) (not (member? (ad-st (car p) (cadr p)) '(undef bad)))) ad-fakes)))
    (assert-equal '() passed)
    (assert-true (>= (length ad-fakes) 20))))

; верные ответы той же области (в том числе log(−u) вместо log u: вещественная часть та же) — остаются ok
(define ad-controls
  '(("log(x)" "1/x") ("log(abs(x))" "1/x") ("log(-x)" "1/x") ("log(x^2)/2" "1/x")
    ("1/3*log(2-3x)*(3x-2)/sqrt(9x^2-12x+4)" "1/sqrt(9x^2-12x+4)")
    ("1/3*(3x-2)/abs(3x-2)*log(3x-2)" "1/sqrt(9x^2-12x+4)")
    ("1/3*(3x-2)/abs(3x-2)*log(2-3x)" "1/sqrt(9x^2-12x+4)")
    ("atan(x)" "1/(1+x^2)") ("asin(x)" "1/sqrt(1-x^2)") ("log(x+sqrt(x^2-1))" "1/sqrt(x^2-1)")
    ("-log(-x+sqrt(x^2-1))" "1/sqrt(x^2-1)")
    ("2*sqrt(x)" "1/sqrt(x)") ("x^3/3" "x^2") ("sqrt(x^2)" "x/sqrt(x^2)")
    ("1/2*log(1+x)-1/2*log(1-x)" "1/(1-x^2)") ("a*x" "a") ("log(a*x)/a" "1/(a*x)")
    ("exp(x)*(sin(x)-cos(x))/2" "exp(x)*sin(x)")))
(deftest "ansatz-domain/контроль: верные ответы (в т. ч. log(−u) и log|u|) остаются ok"
  (let ((lost (filter (lambda (p) (not (equal? (ad-st (car p) (cadr p)) 'ok))) ad-controls)))
    (assert-equal '() lost)))
