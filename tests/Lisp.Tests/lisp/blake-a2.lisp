; BLAKE.A2: башня с внутренним квартиком √(a·x² + √(a²x⁴ + b)) — ступень nb-a2 (nested.lisp): кривая рода 1 разложена по автоморфизмам
; (ρ: x → −x при неподвижном n = √Q — подстановка n; σ: (x, n) → (−x, −n) — коника y² = x²·n² и параметр k = x·n/(Q + β)).
; Вызов — через (int-nested-subst f x), как делает каскад; проверка ответа — int-check и численная проверка по обе стороны x = 0.
(define (a2-solve s)
  (let* ((f (math-eval s)) (F (int-nested-subst f 'x)))
    (assert-true F)
    (assert-equal (int-nested-stats) #f)
    (assert-true (int-check F f 'x))
    ; независимая численная проверка (точки по обе стороны особых точек, два набора параметров)
    (assert-true (integrate::bk-numeric-ok? F f 'x))
    F))

(deftest "blake-a2/без параметров: x²·√(x² + √(x⁴+1)) (r245: 1433), эталон — atanh(√2·x·N/(1 + x² + √(x⁴+1)))"
  (let* ((s "x^2*(x^2+(x^4+1)^(1/2))^(1/2)") (F (a2-solve s)) (f (math-eval s)))
    ; подделки: сдвиг по x, масштаб, ответ при x → −x (неверная ветвь по знаку x) отвергаются
    (assert-true (not (int-check (+ F 'x) f 'x)))
    (assert-true (not (int-check (* 2 F) f 'x)))
    (assert-true (not (int-check (subst (list '= 'x '(- x)) F) f 'x)))))

(deftest "blake-a2/ρ- и σ-части вместе: N/(1+x) (r245: 2805), нечётная часть по x даёт подстановку n"
  (a2-solve "(x^2+(x^4+1)^(1/2))^(1/2)/(1+x)"))

(deftest "blake-a2/параметры a, b в квартике: 1/√(a·x² + √(a²x⁴+b)) (r245: 1367) и x²/√(…) (1827)"
  (a2-solve "1/(a*x^2+(a^2*x^4+b)^(1/2))^(1/2)")
  (a2-solve "x^2/(a*x^2+(a^2*x^4+b)^(1/2))^(1/2)"))

(deftest "blake-a2/полюсы подынтегральной по обе стороны корня: (x²−1)/(x²+1)/N (r245: 2678)"
  (a2-solve "(x^2-1)/(x^2+1)/(x^2+(x^4+1)^(1/2))^(1/2)"))

(deftest "blake-a2/честный отказ: чётная по n часть (1/√(x⁴+1) — эллиптический интеграл) не берётся, ложного ответа нет"
  ; f = 1/N + 1/s: слагаемое 1/s — интеграл на кривой рода 1 (неэлементарен), ступень отказывает по чётности, не по ошибке
  (let ((f (math-eval "1/(x^2+(x^4+1)^(1/2))^(1/2)+1/(x^4+1)^(1/2)")))
    (assert-equal (int-nested-subst f 'x) #f)
    (assert-equal (int-nested-stats) 'a2-parity))
  ; квартик с b ≤ 0 (x⁴ − 1, Q = x² + √(x⁴−1) вещественна лишь при |x| ≥ 1) в класс не входит
  (assert-equal (int-nested-subst (math-eval "(x^2+(x^4-1)^(1/2))^(1/2)") 'x) #f)
  (assert-equal (int-nested-stats) 'tower-no-param))
