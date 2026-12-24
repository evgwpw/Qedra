; Шаг USUB.VERDICT: перенос вердикта неэлементарности через замену x = ψ(u) с элементарной обратной (powsubst.lisp, int-usub-verdict).
; Условие записывается ровно для невычисленной формы f; подделки — f = (G(φ(x)))′ с элементарной G ни разу не получают сертификата,
; подменённое отображение g ≠ f/φ′ проверкой uv-map-ok? отвергается.

(define (uvt-ne? r)
  (any? (lambda (c) (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary)
                         (equal? (cadr (car c)) r)))
        (conditions)))

(define (uvt-any-ne?)
  (any? (lambda (c) (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary))) (conditions)))

; вход — как у стенда: строка через math-eval
(define (uvt-run s)
  (conditions-clear)
  (math-eval (string-append "integrate(" s ", x)")))

(define (uvt-cert? s)
  (let ((r (uvt-run s)))
    (and (pair? r) (equal? (car r) 'integrate) (uvt-ne? r))))

; ---------- положительные: интеграл по u доказанно неэлементарен ----------

(deftest "usub-verdict: ∫√sin(1/x) dx — u = 1/x, ∫ −√sin u/u² du неэлементарен"
  (assert-true (uvt-cert? "sqrt(sin(1/x))"))
  ; причина названа: замена, обратная и внутренний вердикт
  (let ((why (cadr (car (filter (lambda (c) (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary))) (conditions))))))
    (assert-true (string-contains? why "замена переменной"))
    (assert-true (string-contains? why "внутренний вердикт"))))

(deftest "usub-verdict: дробно-линейные и степенные φ"
  (assert-true (uvt-cert? "sqrt(cos(1/x))"))
  (assert-true (uvt-cert? "sqrt(sin(1/(x+1)))"))
  (assert-true (uvt-cert? "sqrt(sin(2/x+1))"))
  (assert-true (uvt-cert? "1/sqrt(sin(1/x))"))
  (assert-true (uvt-cert? "sqrt(sin(1/x))/x^3"))
  (assert-true (uvt-cert? "sqrt(sin(x^3))*x^2/x^6")))

; ---------- не трогается: ответ есть (спецфункции или элементарный) ----------

(deftest "usub-verdict: ответы остаются ответами"
  (let ((r (uvt-run "exp(1/x)/x")))        ; −Ei(1/x)
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (not (uvt-any-ne?))))
  (let ((r (uvt-run "sin(1/x)")))          ; x·sin(1/x) − Ci(1/x)
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (not (uvt-any-ne?))))
  (let ((r (uvt-run "sqrt(x)*exp(sqrt(x))")))   ; элементарен
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (int-check r (math-read "sqrt(x)*exp(sqrt(x))") 'x))
    (assert-true (not (uvt-any-ne?))))
  (let ((r (uvt-run "exp(x^2)")))          ; erfi — φ = x² в список не входит (чётная степень)
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (not (uvt-any-ne?)))))

(deftest "usub-verdict: символьный параметр — переноса нет"
  (assert-true (not (uvt-cert? "sqrt(sin(a/x))"))))

; ---------- список обратимых φ (uv-inv) ----------

(deftest "usub-verdict: uv-inv — обратные из списка, остальное — #f"
  (assert-equal (integrate::uv-inv 'x 'x 'w) 'w)
  (assert-equal (integrate::uv-inv '(^ x -1) 'x 'w) '(^ w -1))
  (assert-equal (integrate::uv-inv '(exp x) 'x 'w) '(log w))
  (assert-equal (integrate::uv-inv '(log x) 'x 'w) '(exp w))
  (assert-equal (integrate::uv-inv '(^ x 1/3) 'x 'w) '(^ w 3))
  (assert-equal (integrate::uv-inv '(^ x 2) 'x 'w) #f)            ; чётная степень: не взаимно однозначна
  (assert-equal (integrate::uv-inv '(^ x 0) 'x 'w) #f)
  (assert-equal (integrate::uv-inv '(sin x) 'x 'w) #f)            ; тригонометрия — не в списке
  (assert-equal (integrate::uv-inv '(+ (^ x 2) x) 'x 'w) #f)
  (assert-equal (integrate::uv-inv '(* x (exp x)) 'x 'w) #f)      ; два x-зависимых множителя, не дробно-линейная
  (assert-equal (integrate::uv-inv '(* a (exp x)) 'x 'w) #f)      ; параметр a — не рациональная константа
  ; обратная — настоящая: φ(ψ(w)) = w (численно, w = 3,7 — в области всех φ списка)
  (for-each (lambda (phi)
              (let ((psi (integrate::uv-inv phi 'x 'w)))
                (assert-true psi)
                (assert-true (< (abs (- (eval-num (subst (list 'w 3.7) (replace-expr phi 'x psi))) 3.7)) 1e-9))))
            '((^ x -1) (^ (+ 1 x) -1) (* (+ x 1) (^ (+ (* 2 x) -3) -1)) (+ 1 (* 2 (^ x 1/2))) (exp (* 3 x)) (log (+ x 2))
              (^ (+ x 1) 3) (^ (+ (^ x -1) 1) 1/2))))

; ---------- подделки: проверка отображения обязана отвергнуть подмену ----------

(deftest "usub-verdict: подделки отображения f = g(φ)·φ′ — uv-map-ok? отвергает, верное принимает"
  (let ((f (integrate::int-norm (math-read "sqrt(sin(1/x))")))
        (phi '(^ x -1))
        (g0 '(* -1 (^ w -2) (^ (sin w) 1/2))))
    (assert-true (integrate::uv-map-ok? f 'x phi 'w g0))
    ; масштаб, знак, сдвиг степени, подменённая функция, прибавка, спрятанный x, параметр — все отвергаются
    (for-each
     (lambda (bad)
       (assert-equal (integrate::uv-map-ok? f 'x phi 'w bad) #f))
     (list '(* 1 (^ w -2) (^ (sin w) 1/2))                      ; знак
           '(* -2 (^ w -2) (^ (sin w) 1/2))                     ; множитель 2
           '(* -1/2 (^ w -2) (^ (sin w) 1/2))
           '(* -1 (^ w -3) (^ (sin w) 1/2))                     ; другая степень
           '(* -1 (^ w -1) (^ (sin w) 1/2))
           '(* -1 (^ w -2) (^ (cos w) 1/2))                     ; другая функция
           '(* -1 (^ w -2) (^ (sin w) 1/3))
           '(* -1 (^ w -2) (^ (sin (* 2 w)) 1/2))
           '(+ (* -1 (^ w -2) (^ (sin w) 1/2)) w)               ; прибавка
           '(+ (* -1 (^ w -2) (^ (sin w) 1/2)) 1/1000)
           '(* -1 (^ w -2) (^ (sin w) 1/2) (+ 1 (* 1/100 w)))   ; почти равно
           '(* -1 (^ x -2) (^ (sin w) 1/2))                     ; x вместо w
           '(* -1 (^ w -2) (^ (sin (* x w)) 1/2))               ; спрятанный x
           '(* -1 a (^ w -2) (^ (sin w) 1/2))                   ; параметр
           '(* -1 (^ w -2) (^ (sin (* a w)) 1/2))
           '(* -1 (^ w -2) (^ (sin w) 3/2))))))

(deftest "usub-verdict: константы вне ℚ и ложная φ — отказ"
  ; π, √2 в подынтегральном: флаг «константы ℚ» отвергает
  (assert-true (not (uvt-cert? "sqrt(sin(pi/x))")))
  (assert-true (not (uvt-cert? "sqrt(sin(sqrt(2)/x))")))
  ; сам вердикт для g не доказан (элементарна) — сертификата нет
  (assert-true (not (uvt-cert? "cos(1/x)/(x^2*sqrt(sin(1/x)))"))))

; ---------- генератор подделок: f = (G(φ(x)))′, G элементарна, φ из списка обратимых — ни одного сертификата ----------

(define uvt-G (list (lambda (u) (list 'sin u)) (lambda (u) (list 'exp u)) (lambda (u) (list '^ (list '+ 1 (list '^ u 2)) 1/2))
                    (lambda (u) (list 'log (list '+ 1 (list '^ u 2)))) (lambda (u) (list 'atan u))))
(define uvt-phi '((^ x -1) (^ (+ x 1) -1) (^ x 1/3) (exp x) (log x) (^ x 3)))

(deftest "usub-verdict: генератор подделок (30 пар G∘φ) — сертификата нет, ответ есть"
  (let ((n 0) (cert 0) (solved 0))
    (for-each
     (lambda (mk)
       (for-each
        (lambda (phi)
          (let* ((f (simplify (diff 'x (mk phi))))
                 (r (begin (conditions-clear) (integrate f 'x))))
            (set! n (+ n 1))
            (if (uvt-any-ne?) (set! cert (+ cert 1)))
            (if (and (not (contains-sym? r 'integrate)) (int-check r f 'x)) (set! solved (+ solved 1)))))
        uvt-phi))
     uvt-G)
    (assert-equal n 30)
    (assert-equal cert 0)
    (assert-true (>= solved 20))))

; ---------- генератор положительных: f = g(φ)·φ′ с g доказанно неэлементарной — сертификат есть ----------

(define uvt-g '((* -1 (^ w -2) (^ (sin w) 1/2)) (* -1 (^ w -2) (^ (cos w) 1/2)) (* -1 (^ w -3) (^ (sin w) 1/2))))
(define uvt-phi2 '((^ x -1) (^ (+ x 1) -1) (/ 1 (+ (* 2 x) 3))))

(deftest "usub-verdict: генератор положительных (g(φ)·φ′, g неэлементарна по Ришу) — сертификат"
  (let ((n 0) (cert 0))
    (for-each
     (lambda (g)
       (for-each
        (lambda (phi)
          (let ((f (simplify (list '* (replace-expr g 'w phi) (diff 'x phi)))))
            (set! n (+ n 1))
            (conditions-clear)
            (let ((r (integrate f 'x)))
              (if (and (pair? r) (equal? (car r) 'integrate) (uvt-ne? r)) (set! cert (+ cert 1))))))
        uvt-phi2))
     uvt-g)
    (assert-equal n 9)
    (assert-true (>= cert 7))))
