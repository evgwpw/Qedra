; INT.UNINT.2c — tan/cot-уровень в башне Риша над exp/log (C1: снят запрет «tan только верхним уровнем»).
; Вход тестов — как у стенда: (math-eval "integrate(<вход>, x)") в чистом канале условий.
; Приёмка карточки: П1 (c+d·x)^m·sec(a+b·x)², П2 (e1·x)^m/(a+b·sin(c+d·x²))², П3 (c+d·x)^m·csc(a+b·x),
; П4 sin(a+b·(c+d·x)^n)/x — башня строится, причина отказа не «tan не на верхнем уровне».
; Условие risch-generic в ответах — признак того, что доказательство условное (INT.GENERIC.1): тесты его
; фиксируют, чтобы «условное» не выглядело безусловным.

(define (c2c-conds thunk) (filter pair? (cadr (capture-conditions thunk))))
(define (c2c-int s) (c2c-conds (lambda () (math-eval (string-append "integrate(" s ", x)")))))
(define (c2c-heads cs) (map (lambda (c) (car (car c))) cs))
(define (c2c-has? head cs) (member? head (c2c-heads cs)))
(define (c2c-note? needle cs)
  (any? (lambda (c) (and (>= (length c) 2) (string? (cadr c)) (string-contains? (cadr c) needle))) cs))
(define (c2c-kinds s)
  (let* ((bt (car (capture-conditions
                    (lambda () (risch::rs-build-tower (integrate::int-norm (math-read s)) 'x))))))
    (and (pair? bt) (map cadr (cdr (car bt))))))

; RISCH.GENERIC.FIX: tan — выше ядер без tan, поэтому x^m теперь под tan: (log exp tan). Прежде (log tan exp) — RDE на поле
; с верхним tan (схема для tan не полна) и ложные «неэлементарен» (rubi t_4_7_6/30, /31).
(deftest "int.unint.2c/П1: (c + d·x)^m·sec(a + b·x)² — tan над exp, отказ не «tan не на верхнем уровне»"
  (assert-equal (c2c-kinds "(c + d*x)^m*sec(a + b*x)^2") '(log exp tan))
  (let ((cs (c2c-int "(c + d*x)^m*sec(a + b*x)^2")))
    (assert-true (not (c2c-note? "tan не на верхнем уровне" cs)))
    (assert-true (c2c-has? 'risch-nonelementary cs))                 ; остаток неэлементарен
    (assert-true (c2c-has? 'risch-generic cs))))                     ; ... но при генерическом m

; Риш здесь ≈ 14 с (Debug): в каскаде общий бюджет задачи до него не доходит — тест проверяет башню прямым вызовом
; RISCH.GENERIC.FIX: прежний вердикт шёл через RDE на поле с верхним tan (не доказателен) — теперь честное «не знаю»;
; имя теста прежнее (на него ссылается вес в tests/LispShards/LispFileTests.fs)
(deftest "int.unint.2c/П2: (e1·x)^m/(a + b·sin(c + d·x²))² — вердикт вместо отказа башни"
  (assert-equal (c2c-kinds "(e1*x)^m/(a + b*sin(c + d*x^2))^2") '(log exp tan))
  (let ((cs (c2c-conds (lambda () (risch-integrate (math-read "(e1*x)^m/(a + b*sin(c + d*x^2))^2") 'x)))))
    (assert-true (not (c2c-note? "tan не на верхнем уровне" cs)))
    (assert-true (not (c2c-has? 'risch-nonelementary cs)))))

(deftest "int.unint.2c/П3: (c + d·x)^m·csc(a + b·x) — доказанная неэлементарность (с условием risch-generic)"
  (let ((cs (c2c-int "(c + d*x)^m*csc(a + b*x)")))
    (assert-true (not (c2c-note? "tan не на верхнем уровне" cs)))
    (assert-true (c2c-has? 'risch-nonelementary cs))
    (assert-true (c2c-has? 'risch-generic cs))))

; RISCH.GENERIC.FIX: бюджет системы tan над башней 6 уровней/80 — вердикт есть (специальная часть: комплексное RDE над exp-полем)
(deftest "int.unint.2c/П4: sin(a + b·(c + d·x)^n)/x — башня строится (tan над exp), вердикт при генерическом n"
  (assert-equal (c2c-kinds "sin(a + b*(c + d*x)^n)/x") '(log exp tan))
  (let ((cs (c2c-int "sin(a + b*(c + d*x)^n)/x")))
    (assert-true (not (c2c-note? "tan не на верхнем уровне" cs)))
    (assert-true (c2c-has? 'risch-nonelementary cs))
    (assert-true (c2c-has? 'risch-generic cs))))

; RISCH.GENERIC.FIX: d/dx[F^(2x)·x^m·sin x] — элементарен при всех m; прежде x^m вставал над tan и RDE на tan-поле
; ложно отвергало решение («неэлементарен» при генерическом m, rubi t_4_7_6/30, /31). Риш напрямую: ответ, без сертификата.
(deftest "int.unint.2c/generic-fix: x^m·F^(2x)·(x·cos x + (2x·log F + m + 1)·sin x) — ответ Риша, не «неэлементарен»"
  (let* ((e (math-read "F^(2*x)*x^m*(x*cos(x) + (2*x*log(F) + m + 1)*sin(x))"))
         (r #f)
         (cs (c2c-conds (lambda () (set! r (risch-integrate e 'x))))))
    (assert-true (not (c2c-has? 'risch-nonelementary cs)))
    (assert-true (and r (not (contains-sym? r 'integrate)) (int-check r e 'x)))))

(deftest "int.unint.2c/запреты сохранены: exp(tan x) и tan x·atan x — отказ башни, а не ложная независимость"
  (let ((cc (capture-conditions (lambda () (risch::rs-build-tower (integrate::int-norm (math-read "exp(tan(x))")) 'x)))))
    (assert-true (not (pair? (car cc))))
    (assert-true (c2c-note? "tan не на верхнем уровне" (filter pair? (cadr cc)))))
  (let ((cc (capture-conditions (lambda () (risch::rs-build-tower (integrate::int-norm (math-read "tan(x)*atan(x)")) 'x)))))
    (assert-true (not (pair? (car cc))))
    (assert-true (c2c-note? "второй tan/atan" (filter pair? (cadr cc))))))

(deftest "int.unint.2c/контроль: прежние tan-ответы не меняются (int-check, без условий)"
  (assert-true (int-check (math-eval "integrate(1/cos(x)^2, x)") '(^ (cos x) -2) 'x))
  (assert-true (int-check (math-eval "integrate(sin(x)/cos(x), x)") '(/ (sin x) (cos x)) 'x))
  (let* ((cc (capture-conditions (lambda () (math-eval "integrate(1/(1+tan(x)), x)"))))
         (F (car cc)))
    (assert-true (not (contains-sym? F 'integrate)))
    (assert-true (c2c-has? 'risch-tan-branch (filter pair? (cadr cc))))))
