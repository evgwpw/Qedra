; checkfalse.lisp — CHECK.FALSE.REJECT: верные ответы, которые проверка первообразной отвергала (шум double, вырожденный
; знаменатель, F₁ вне круга сходимости), и подделки, которые новая ветвь обязана отвергать (lib/integrate/check.lisp;
; разбор — research/rubi/checker-false-rejects.md)

(define (cf-ok? how) (member? how '(simplify together numeric)))

; Класс N, рациональный: F′ − f = (x + M)² − M² − 2Mx − x² при M = m²⁵ ≈ 5,8·10⁵ (m = 1,7) — в double шум ~1e-5 при допуске 1e-7;
; точная проверка (целые точки) — нуль. Так выглядели подзадачи 1.1.2.7 #27 и 1.1.2.9 #19 цепочки 4.1.1.2/463.
(define cf-n-f '(^ x 2))
(define cf-n-F '(+ (* 1/3 (^ (+ x (^ m 25)) 3)) (* -1 (^ m 50) x) (* -1 (^ m 25) (^ x 2))))

(deftest "checkfalse: N — шум double у рационального ответа, точный нуль принимает"
  (assert-true (cf-ok? (int-check-rubi-how cf-n-F cf-n-f 'x))))

(deftest "checkfalse: N — подделки (+x/1000, +x³/3000, ×(1+10⁻³)) отвергаются"
  (assert-true (not (cf-ok? (int-check-rubi-how (list '+ cf-n-F '(* 1/1000 x)) cf-n-f 'x))))
  (assert-true (not (cf-ok? (int-check-rubi-how (list '+ cf-n-F '(* 1/3000 (^ x 3))) cf-n-f 'x))))
  (assert-true (not (cf-ok? (int-check-rubi-how (list '* 1001/1000 cf-n-F) cf-n-f 'x)))))

; Класс N, тригонометрический: x только в sin/cos одного аргумента — точный нуль в рациональных точках окружности
; (4.7.5 #34 цепочки 4.1.1.2/463: шум 3e-4 относительно при |f| = 0,075)
(define cf-t-f '(* (^ (sin x) 2) (cos x)))
(define cf-t-F '(+ (* 1/3 (^ (+ (sin x) (^ m 25)) 3)) (* -1 (^ m 50) (sin x)) (* -1 (^ m 25) (^ (sin x) 2))))

(deftest "checkfalse: N — шум double у тригонометрического ответа, точный нуль на окружности принимает"
  (assert-true (cf-ok? (int-check-rubi-how cf-t-F cf-t-f 'x))))

(deftest "checkfalse: N — тригонометрические подделки (+sin/1000, +x/1000, другой аргумент) отвергаются"
  (assert-true (not (cf-ok? (int-check-rubi-how (list '+ cf-t-F '(* 1/1000 (sin x))) cf-t-f 'x))))
  (assert-true (not (cf-ok? (int-check-rubi-how (list '+ cf-t-F '(* 1/1000 x)) cf-t-f 'x))))
  (assert-true (not (cf-ok? (int-check-rubi-how (list '+ cf-t-F '(* 1/1000 (sin (* 2 x)))) cf-t-f 'x)))))

; Класс N, гиперболический: та же проверка на гиперболе sinh u = 2t/(1−t²), cosh u = (1+t²)/(1−t²) (6.1.7/196)
(define cf-h-f '(* (^ (sinh x) 2) (cosh x)))
(define cf-h-F '(+ (* 1/3 (^ (+ (sinh x) (^ m 25)) 3)) (* -1 (^ m 50) (sinh x)) (* -1 (^ m 25) (^ (sinh x) 2))))

(deftest "checkfalse: N — шум double у гиперболического ответа, точный нуль на гиперболе принимает"
  (assert-true (cf-ok? (int-check-rubi-how cf-h-F cf-h-f 'x))))

(deftest "checkfalse: N — гиперболические подделки (+sinh/1000, +x/1000, sin вместо sinh) отвергаются"
  (assert-true (not (cf-ok? (int-check-rubi-how (list '+ cf-h-F '(* 1/1000 (sinh x))) cf-h-f 'x))))
  (assert-true (not (cf-ok? (int-check-rubi-how (list '+ cf-h-F '(* 1/1000 x)) cf-h-f 'x))))
  (assert-true (not (cf-ok? (int-check-rubi-how (list '+ cf-h-F '(* 1/1000 (sin x))) cf-h-f 'x)))))

; Класс D: ответ источника для ∫1/(x·log(eˣ)) — знаменатель x − log(eˣ) на вещественной оси 0 (3.5/151, /178);
; проверка — в комплексных точках, где он 2πik
(define cf-d-f '(* (^ x -1) (^ (log (exp x)) -1)))
(define cf-d-F '(+ (* (^ (+ x (* -1 (log (exp x)))) -1) (log (log (exp x))))
                   (* -1 (^ (+ x (* -1 (log (exp x)))) -1) (log x))))

(deftest "checkfalse: D — вырожденный на оси ответ сверяется в комплексных точках"
  (assert-true (cf-ok? (integrate::int-check-rubi-formal cf-d-F cf-d-f 'x))))

(deftest "checkfalse: D — подделки (×(1+10⁻³), +x/1000, без последнего слагаемого) отвергаются"
  (assert-true (not (cf-ok? (integrate::int-check-rubi-formal (list '* 1001/1000 cf-d-F) cf-d-f 'x))))
  (assert-true (not (cf-ok? (integrate::int-check-rubi-formal (list '+ cf-d-F '(* 1/1000 x)) cf-d-f 'x))))
  (assert-true (not (cf-ok? (integrate::int-check-rubi-formal (nth cf-d-F 1) cf-d-f 'x)))))

; Класс S: ответ правила 4.1.1.2 (F₁ Аппеля с символьным показателем p, 4.1.1.2/622) — при пробных параметрах ни одной
; вычислимой точки; сверка на других наборах параметров
(define cf-s-f (math-read "(e1*cos(c + d*x))^p/sqrt(a + b*sin(c + d*x))"))
(define cf-s-F '(* 2 (^ b -1) (^ d -1) e1 (^ (* b (^ (+ (* a b (^ (+ a b) -1)) (* (^ b 2) (^ (+ a b) -1))) -1)) (* -1/2 (+ -1 p))) (^ (* b (^ (+ (* a b (^ (+ a (* -1 b)) -1)) (* -1 (^ b 2) (^ (+ a (* -1 b)) -1))) -1)) (* -1/2 (+ -1 p))) (^ (* e1 (cos (+ c (* d x)))) (+ -1 p)) (^ (+ 1 (* -1 (^ (+ a b) -1) (+ a (* b (sin (+ c (* d x))))))) (* -1/2 (+ -1 p))) (^ (+ 1 (* -1 (^ (+ a (* -1 b)) -1) (+ a (* b (sin (+ c (* d x))))))) (* -1/2 (+ -1 p))) (^ (+ a (* b (sin (+ c (* d x))))) 1/2) (appell-f1 1/2 (* -1/2 (+ -1 p)) (* -1/2 (+ -1 p)) 3/2 (* b (^ (+ a b) -1) (+ a (* b (sin (+ c (* d x))))) (^ (+ (* a b (^ (+ a b) -1)) (* (^ b 2) (^ (+ a b) -1))) -1)) (* b (^ (+ a (* -1 b)) -1) (+ a (* b (sin (+ c (* d x))))) (^ (+ (* a b (^ (+ a (* -1 b)) -1)) (* -1 (^ b 2) (^ (+ a (* -1 b)) -1))) -1)))))

(deftest "checkfalse: S — ответ с F₁ вне круга сходимости принимается на других наборах параметров"
  (assert-true (int-check cf-s-F cf-s-f 'x)))

(deftest "checkfalse: S — подделки (×(1+10⁻³), +x, F₁ с другим показателем) отвергаются"
  (assert-true (not (int-check (list '* 1001/1000 cf-s-F) cf-s-f 'x)))
  (assert-true (not (int-check (list '+ cf-s-F 'x) cf-s-f 'x)))
  (assert-true (not (int-check (replace-expr cf-s-F 3/2 5/2) cf-s-f 'x))))
