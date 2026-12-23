; INT.ORDER: короткий проход Риша и башен после прохода Rubi (lib/integrate/api.lisp, int-order-pass)

(define io-4754 "1/5*(4*x^3*log(75/x)^2-9*x^2*log(75/x)-3*x^2)/log(75/x)^2")

(deftest "int-order/1: hebisch/4754 берётся проходом Риша, ответ проверен дифференцированием"
  (let* ((f (math-read io-4754))
         (r (integrate::int-order-risch f 'x)))
    (assert-true (pair? r))
    (assert-true (int-check r f 'x))))

(deftest "int-order/2: путь integrate на 4754 — тот же ответ (int-check) и не unknown"
  (let* ((f (math-read io-4754))
         (r (integrate f 'x)))
    (assert-true (pair? r))
    (assert-true (int-check r f 'x))))

(deftest "int-order/3: вход, где проход молчит (x^x, доказанная неэлементарность), — проход даёт #f"
  (assert-equal (integrate::int-order-pass (math-read "x^x") 'x) #f)
  ; «неэлементарно» проход не засчитывает: exp(-x^2) — ответ со спецфункцией остаётся за каскадом/Rubi
  (assert-equal (integrate::int-order-pass (math-read "exp(-x^2)") 'x) #f)
  (assert-true (contains-sym? (integrate (math-read "exp(-x^2)") 'x) 'erf)))

(deftest "int-order/4: бюджет в работе — нулевой бюджет даёт #f детерминированно, ответ не подменяется"
  (let* ((f (math-read io-4754))
         (old integrate::int-order-risch-work)
         (r (begin (set! integrate::int-order-risch-work 0)
                   (unwind-protect (integrate::int-order-risch f 'x)
                     (set! integrate::int-order-risch-work old)))))
    (assert-equal r #f)))

(deftest "int-order/5: башня радикалов — ступень nested проходом только при форме башни"
  (let ((plain (math-read "1/(1+x^2)")))
    (assert-equal (integrate::int-order-nested plain 'x) #f))
  (let* ((f (math-read "1/(x*sqrt(1+sqrt(x)))"))
         (r (integrate::int-order-nested f 'x)))
    (assert-true (pair? r))
    (assert-true (int-check r f 'x))))
