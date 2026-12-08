; INT.GENERIC.1 — доказательства неэлементарности «для общего значения параметра».
; Условие `risch-generic` в канале условий означает: ответ верен только при генерических
; параметрах; особые значения (показатель 1 или 0/−1, совпадение экспоненты с уровнем башни)
; могут давать элементарный ответ. Такое `nonelementary` нельзя засчитывать как безусловное
; «доказано» (ложное «доказано» хуже unknown).
;
; Помощники: чистый канал условий вокруг `integrate`, вход — как у стенда (math-eval).
(define (ig-conds thunk) (cadr (capture-conditions thunk)))
(define (ig-heads conds)
  (filter (lambda (h) h) (map (lambda (c) (and (pair? c) (pair? (car c)) (car (car c)))) conds)))
(define (ig-has? head conds) (member? head (ig-heads conds)))
(define (ig-int s) (ig-conds (lambda () (math-eval (string-append "integrate(" s ", x)")))))

(deftest "int.generic/пример 2e: при p = 1 интеграл рациональный — условий Риша нет"
  (let ((cs (ig-int "((a + b*x^4 + c*x^2))/(c + e*x^2)")))
    (assert-true (not (ig-has? 'risch-nonelementary cs)))
    (assert-true (not (ig-has? 'risch-generic cs)))))

(deftest "int.generic/пример 2e: особое p = 0 — интеграл элементарен, условий нет"
  (let ((cs (ig-int "((a + b*x^4 + c*x^2)^0)/(c + e*x^2)")))
    (assert-true (not (ig-has? 'risch-nonelementary cs)))
    (assert-true (not (ig-has? 'risch-generic cs)))))

(deftest "int.generic/экспонента с параметром: условие «показатель не вырождается»"
  (let ((cs (ig-int "f^(c*(a + b*x)^2)/x")))
    (assert-true (ig-has? 'risch-nonelementary cs))
    (assert-true (ig-has? 'risch-generic cs))))

; INT.LI.36: Rubi берёт эту задачу целиком (ответ через полилог, int-check) — тогда условия Риша нет вовсе;
; контроль — что ни ответ, ни доказательство не опираются на risch-generic
(deftest "int.generic/контроль: log(c + dx)/(x³(a + bx³)) — ответ (полилог) или безусловное доказательство, без risch-generic"
  (let* ((f (math-read "log(c + d*x)/(x^3*(a + b*x^3))"))
         (r (capture-conditions (lambda () (math-eval "integrate(log(c + d*x)/(x^3*(a + b*x^3)), x)"))))
         (F (car r)) (cs (cadr r)))
    (assert-true (or (ig-has? 'risch-nonelementary cs)
                     (and (not (contains-sym? F 'integrate)) (int-check F f 'x))))
    (assert-true (not (ig-has? 'risch-generic cs)))))

