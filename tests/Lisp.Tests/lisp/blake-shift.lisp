; BLAKE.LOGPART.2: сдвиг-шаблон u = r/(x − x₀)^K с x₀ = 0 при K > N и K ≤ 3N (ступень blake, bk-shift-run).
; Источник каждого случая — эталон r248 (структура ответа: функции от y/x, y = r^(1/m)). Бюджет int-blake поднят только здесь.
(define (bsh-slow f)
  (let ((old integrate::int-blake-time-limit))
    (unwind-protect
     (begin (set! integrate::int-blake-time-limit 120) (int-blake f 'x))
     (set! integrate::int-blake-time-limit old))))

; ответ найден шаблоном (shift x0 K …); сверка с эталоном — разность ответов постоянна (производная нуля), эталон сам первообразная
(define (bsh-solved s ref x0 kk)
  (let* ((f (math-eval s)) (F (bsh-slow f)) (R (math-eval ref)))
    (assert-true F)
    (assert-true (int-check F f 'x))
    (assert-true (int-check R f 'x))
    (assert-true (int-check (- F R) 0 'x))
    (let ((info (cadr (int-blake-stats))))
      (assert-equal (car info) 'shift)
      (assert-equal (cadr info) x0)
      (assert-equal (nth info 2) kk))
    (list F f)))

(deftest "blake-shift/y⁴ = x³ − 1, u = r/x⁴ (K = 4 > N = 3, x₀ = 0 не корень r): atan − atanh от x/y (r248: 350)"
  (let* ((p (bsh-solved "x^2*(x^3-4)/(x^3-1)^(3/4)/(x^4-x^3+1)"
                        "2*atan(x/(x^3-1)^(1/4))-2*atanh(x/(x^3-1)^(1/4))" 0 4))
         (F (car p)) (f (cadr p)))
    ; подделки: сдвиг и масштаб ответа отвергаются проверкой
    (assert-true (not (int-check (+ F 'x) f 'x)))
    (assert-true (not (int-check (* 2 F) f 'x)))))

(deftest "blake-shift/y⁴ = x³ + 1, константа √2 в ответе (r248: 1182)"
  (bsh-solved "x^2*(x^3+4)/(x^3+1)^(3/4)/(x^4+x^3+1)"
              "-2^(1/2)*atan((-1/2*2^(1/2)*x^2+1/2*(x^3+1)^(1/2)*2^(1/2))/x/(x^3+1)^(1/4))-2^(1/2)*atanh(2^(1/2)*x*(x^3+1)^(1/4)/(x^2+(x^3+1)^(1/2)))"
              0 4))
