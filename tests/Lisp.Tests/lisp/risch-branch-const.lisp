; risch-branch-const.lisp — RISCH.BRANCH.CONST: константа ветви при неточном разбиении логарифма.
; Ожидания: ответ (не «не знаю» и не c^p·x^(2p+1) без множителя ветви), производная ответа = f
; численно в точках обоих знаков x (в т. ч. c < 0 и x < 0), в ответе нет служебных %bcN.

(define (rbc-ans s) (math-eval (string-append "risch_only(" s ", x)")))
(define (rbc-dok? s env)
  (let* ((f (math-eval s)) (F (rbc-ans s)) (dF (diff 'x F))
         (u (eval-num (subst env f))) (v (eval-num (subst env dF))))
    (and (not (contains-sym? F 'integrate))
         (not (string-contains? (to-string F) "%bc"))
         (< (eval-num (list 'abs (list '- u v))) (* 0.000001 (+ 1 (eval-num (list 'abs u))))))))
(deftest "risch-branch-const: (c·x²)^p·x^p — ответ с константой ветви при x < 0 и c < 0"
  (assert-true (rbc-dok? "(c*x^2)^p*x^p" '((x -3.7) (c 0.7) (p 1.5))))
  (assert-true (rbc-dok? "(c*x^2)^p*x^p" '((x -0.6) (c -1.5) (p 0.45))))
  (assert-true (rbc-dok? "(c*x^2)^p*x^p" '((x 2.3) (c -0.9) (p 1.1)))))
(deftest "risch-branch-const: прежние 15 WRONG r230 остаются верными при x < 0"
  (assert-true (rbc-dok? "(b*x^2)^p" '((x -3.7) (b 0.7) (p 1.5))))
  (assert-true (rbc-dok? "(b*x^2)^p" '((x 2.3) (b 0.7) (p 1.5))))
  (assert-true (rbc-dok? "x^3*(b*x^2)^p" '((x -1.3) (b 1.1) (p 0.35))))
  (assert-true (rbc-dok? "(c*x)^p" '((x 1.3) (c -0.9) (p 0.45)))))
(deftest "risch-branch-const: логарифм вне exp — ветвь log(c·x^n) при c < 0 и x < 0"
  (assert-true (rbc-dok? "(d*x)^(n - 1)*log(c*x^n)" '((x -3.7) (d 0.83) (n 0.4) (c 1.5))))
  (assert-true (rbc-dok? "(d*x)^(n - 1)*log(c*x^n)" '((x -0.6) (d 0.83) (n 0.4) (c -1.5))))
  (assert-true (rbc-dok? "(d*x)^(n - 1)*log(c*x^n)" '((x 0.7) (d 0.83) (n 0.4) (c -1.5)))))
(deftest "risch-branch-const: бывшие потери r232 — ответы с проверкой производной"
  (assert-true (rbc-dok? "(c*x)^(n - 1)/(a + b*x^n)^2" '((x -3.7) (a 2.3) (b 1.1) (c -0.7) (n 0.4))))
  (assert-true (rbc-dok? "(d*x)^(n - 1)*log(c*x^n)^2" '((x -1.3) (d 0.7) (n 0.45) (c -1.5)))))
