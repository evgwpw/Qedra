; BLAKE.AUTO: автоморфизмы ветвного множества любого порядка (численный поиск σ, точное разложение r = κ·w^m·ρ(u), int-check).
; Бюджет int-blake поднят только здесь: тесты проверяют ответ, а не скорость (первый вложенный integrate грузит правила Rubi).
(define (ba-slow f)
  (let ((old integrate::int-blake-time-limit))
    (unwind-protect
     (begin (set! integrate::int-blake-time-limit 120) (int-blake f 'x))
     (set! integrate::int-blake-time-limit old))))

; ответ найден ступенью auto: info = (auto вид n rho k) — вид rot (повороты вокруг рациональных точек, u = ((x−p)/(x−q))^n)
; или sum (рациональные σ, u = Σ g(x)^k), n — порядок группы
(define (ba-solved s kind n)
  (let* ((f (math-eval s)) (F (ba-slow f)))
    (assert-true F)
    (assert-true (int-check F f 'x))
    (let ((info (cadr (int-blake-stats))))
      (assert-equal (car info) 'auto)
      (assert-equal (cadr info) kind)
      (assert-equal (nth info 2) n))
    F))

(deftest "blake-auto/порядок 2: σ = −x при неприводимом радиканде x⁴+1 (r245: 1699), BLAKE.3 σ не видел"
  (let* ((s "(-1+x)/(x^2+x+1)/(x^4+1)^(1/4)")
         (F (ba-solved s 'rot 2)) (f (math-eval s)))
    ; подделки: сдвиг и масштаб ответа отвергаются проверкой
    (assert-true (not (int-check (+ F 'x) f 'x)))
    (assert-true (not (int-check (* 2 F) f 'x)))))

(deftest "blake-auto/порядок 4 над ℚ(i): σ = (x − i)/(1 − i·x) у x⁴+6x²+1, неподвижные точки ±1 (r245: 1079)"
  (ba-solved "1/(1+x)/(x^4+6*x^2+1)^(1/4)" 'rot 4))

(deftest "blake-auto/корень степени 3 и радиканд x⁶−1: рациональная инволюция −1/x или x ↦ 1/x (r245: 2516, 2491)"
  (ba-solved "(x^2+1)/(x^2+x-1)/(x^6-1)^(1/3)" 'sum 2)
  (ba-solved "(x^2+1)/(x^2-x-1)/(x^6-1)^(1/3)" 'sum 2))

; σ(x) = 1/(1 − x) над ℚ, порядок 3: орбиты {0, 1, ∞} и {−1, 1/2, 2} — ветвные точки y² = x(x−1)(x+1)(x−2)(2x−1);
; f = R̃(u)·u′/w · y с u = x + σ(x) + σ²(x), ρ̂(u) = 2u − 3, R̃ = 1/(u − 5) (построено разложением, ответ — −2√7·atanh(…) + 2·√(2u − 3))
(deftest "blake-auto/порядок 3 над ℚ (σ = 1/(1−x), u = x + σx + σ²x): орбиты по три ветвные точки"
  (let ((F (ba-solved "(x^4-2*x^3+3*x^2-2*x+1)/(x^7-7*x^6+13*x^5-8*x^4+x^2)*(2*x^5-5*x^4+5*x^2-2*x)^(1/2)" 'sum 3)))
    (assert-true (contains-sym? F 'atanh))))

(deftest "blake-auto/честный отказ: нет автоморфизма ветвного множества, дифференциал не инвариантен, неверное u отвергается"
  ; y² = x⁵ + x + 1: ни одна σ не сохраняет шесть ветвных точек — отказ без таймаута
  (assert-equal (ba-slow (math-eval "1/(x^5+x+1)^(1/2)")) #f)
  (assert-equal (car (int-blake-stats)) 'no-automorphism)
  ; y⁴ = x³ + 1 (r245: 2807): ветвное множество имеет симметрии, но f dx ни одной не инвариантен — AUTO отказывает; ответ даёт
  ; шаблон сдвига u = r/x⁴ (BLAKE.LOGPART.2, x₀ = 0 не корень r, K = 4 > N = 3), а не автоморфизм
  (let* ((f (math-eval "(x^3+4)*(x^4+x^3+1)/(x^3+1)^(1/4)/(x^8+x^6+2*x^3+1)")) (F (ba-slow f)))
    (assert-true F)
    (assert-true (int-check F f 'x))
    (assert-equal (car (cadr (int-blake-stats))) 'shift))
  ; разложение r = κ·w^m·ρ(u): для u = x² и x⁴ + 1 — есть (ρ = u² + 1, w = 1); для x⁶ + x + 1 — нет (не функция x²)
  (let ((ok (integrate::bka-decompose (math-eval "x^4+1") '(1 0 0 0 1) '(((1 0 0 0 1) . 1)) 2 0 '(0 0 1) '(1) 2 'x 'bk-u)))
    (assert-true ok)
    (assert-equal (cadr ok) '(+ 1 (^ bk-u 2))))
  (assert-equal (integrate::bka-decompose (math-eval "x^6+x+1") '(1 1 0 0 0 0 1) '(((1 1 0 0 0 0 1) . 1)) 2 0 '(0 0 1) '(1) 2 'x 'bk-u) #f))
