; checkzero.lisp — тесты шага CHECK.ZERO: проверка первообразной не принимает F = 0 для малой f (допуск был абсолютным),
; запасная подстановка не подбирает R = 0 (lib/integrate/check.lisp, subst.lisp; цепочка на hebisch/4586 — tools/rubi/cases/check-zero.lisp)

; f ~ 1e-12 во всех пробных точках: численная сверка с допуском 1e-7·(1 + |f|) принимала любой F с F′ ≈ 0
(define cz-f '(* (^ 10 -12) x (^ (+ 1 (^ x 2)) 1/2)))
(define cz-F '(* 1/3 (^ 10 -12) (^ (+ 1 (^ x 2)) 3/2)))

(deftest "checkzero: F = 0 не первообразная малой f"
  (assert-true (not (equal? (int-check 0 cz-f 'x) #t)))
  (assert-true (not (member? (int-check-how 0 cz-f 'x) '(simplify together numeric))))
  (assert-true (not (member? (int-check-rubi-how 0 cz-f 'x) '(simplify together numeric)))))

(deftest "checkzero: верная первообразная малой f принимается"
  (assert-true (int-check cz-F cz-f 'x))
  (assert-true (not (equal? (int-check-how cz-F cz-f 'x) 'bad))))

(deftest "checkzero: ошибочная первообразная малой f (множитель 1,001) не принимается"
  (assert-true (not (equal? (int-check (list '* 1001/1000 cz-F) cz-f 'x) #t))))

(deftest "checkzero: численная проверка самого ответа — F = 0 не 'ok для малой f"
  (assert-true (not (equal? (integrate::int-check-F-status-try 0 cz-f 'x integrate::int-numchk-params) 'ok))))

(deftest "checkzero: запасная подстановка не отвечает 0 на малую f"
  (assert-true (not (equal? (int-hidden-subst cz-f 'x) 0))))

(deftest "checkzero: нулевая f — F = 0 по-прежнему верна (zero-test доказывает f ≡ 0)"
  (assert-true (int-check 0 '(+ (* x (^ 10 -12)) (* -1 x (^ 10 -12))) 'x)))

; CHECK.BRANCH: верный ответ с Li₂ и log(отношение) (правило Rubi 3.3 #6) на первом наборе пробных
; параметров даёт чисто мнимый остаток 2πi·k/(d+e₁x) — это ветвь логарифма при отрицательном e₁f − dg,
; а не расхождение производных; вторая таблица параметров сверяет в вещественной области и принимает.
(define cz-branch-f (math-read "log(c*(d + e1*x)^n)/(f + g*x)"))
(define cz-branch-F (math-read "n/g*polylog(2, -g*(d + e1*x)/(e1*f - d*g)) + log(c*(d + e1*x)^n)*log(e1*(f + g*x)/(e1*f - d*g))/g"))

(deftest "checkzero: Li₂-ответ с log(отношением) принимается (вторая таблица параметров)"
  (assert-true (not (equal? (int-check-how cz-branch-F cz-branch-f 'x) 'bad)))
  (assert-true (int-check-rubi cz-branch-F cz-branch-f 'x)))

(deftest "checkzero: испорченный Li₂-ответ (множитель 2) отвергается"
  (assert-true (not (equal? (int-check-how (list '* 2 cz-branch-F) cz-branch-f 'x) 'numeric)))
  (assert-true (not (int-check-rubi (list '* 2 cz-branch-F) cz-branch-f 'x))))
