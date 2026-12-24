; DISC.COND — доказательство неэлементарности (1-й род, кубика/квартика) верно при бесквадратном радиканде.
; При параметрах в радиканде он бесквадратен генерически: условие (risch-generic D), D — множители дискриминанта
; радиканда по x (общая функция alg-note-disc!, integrate/algebraic.lisp). Числовые коэффициенты — условия нет.

(define (dc-conds thunk) (cadr (capture-conditions thunk)))
(define (dc-run s) (capture-conditions (lambda () (math-eval (string-append "integrate(" s ", x)")))))
(define (dc-generic cs)
  (let ((l (filter (lambda (c) (and (pair? c) (pair? (car c)) (equal? (car (car c)) 'risch-generic))) cs)))
    (and (pair? l) (cadr (car (car l))))))
(define (dc-at D alst) (simplify (subst alst D)))

(deftest "disc-cond/кубика x^3+a x+b: условие 4a^3+27b^2 ≠ 0, ответ верен при подстановке"
  (let* ((r (dc-run "1/sqrt(x^3+a*x+b)")) (F (car r)) (D (dc-generic (cadr r))))
    (assert-true D)
    ; D = 0 ровно на вырожденной кубике: a = −3, b = 2 (корень e = 1 кратный)
    (assert-equal 0 (dc-at D '((a -3) (b 2))))
    (assert-true (not (equal? 0 (dc-at D '((a 1) (b 1))))))
    ; ответ без integrate; при a = b = 1 (невырожденная) проходит проверку дифференцированием
    (assert-true (not (contains-sym? F 'integrate)))
    (let ((f (math-read "1/sqrt(x^3+x+1)")) (G (simplify (subst '((a 1) (b 1)) F))))
      (assert-true (int-check G f 'x)))))

(deftest "disc-cond/кубика x^3+x+1: числовые коэффициенты — условия нет"
  (let* ((r (dc-run "1/sqrt(x^3+x+1)")))
    (assert-true (not (contains-sym? (car r) 'integrate)))
    (assert-true (not (dc-generic (cadr r))))))

(deftest "disc-cond/кубика x^3-3x+2: элементарный ответ, как прежде, без условия дискриминанта"
  (let* ((r (dc-run "1/sqrt(x^3-3*x+2)")))
    (assert-true (not (contains-sym? (car r) 'integrate)))
    (assert-true (contains-sym? (car r) 'log))
    (assert-true (not (dc-generic (cadr r))))))

(deftest "disc-cond/три параметрических корня: условие — попарные различия"
  (let* ((r (dc-run "1/sqrt((x-a)*(x-b)*(x-c))")) (D (dc-generic (cadr r))))
    (assert-true D)
    (assert-true (not (equal? 0 (dc-at D '((a 1) (b 2) (c 3))))))
    (assert-equal 0 (dc-at D '((a 1) (b 1) (c 3))))
    (assert-equal 0 (dc-at D '((a 1) (b 2) (c 2))))
    (assert-equal 0 (dc-at D '((a 3) (b 2) (c 3))))))

(deftest "disc-cond/квартика x^4+a x^2+b: условие b(a^2−4b) ≠ 0"
  (let* ((r (dc-run "1/sqrt(x^4+a*x^2+b)")) (D (dc-generic (cadr r))))
    (assert-true D)
    (assert-equal 0 (dc-at D '((a 2) (b 1))))
    (assert-equal 0 (dc-at D '((a 1) (b 0))))
    (assert-true (not (equal? 0 (dc-at D '((a 1) (b 1))))))))
