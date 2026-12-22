; INT.ANSATZ.7: метод Блейка (lib/integrate/blake.lisp) — псевдоэллиптические интегралы R(x)·r(x)^(j/m), deg r > 2:
; подстановка Лорана u = s(x)/x^k, рациональная часть по значениям в точках, integrate по u, обратная подстановка;
; каждый ответ проходит int-check по исходному f; нет подстановки — #f с причиной в (int-blake-stats).

(define (bk-solved f)
  (let ((F (int-blake f 'x)))
    (assert-true F)
    (assert-true (int-check F f 'x))
    F))

(deftest "blake: пример статьи (x²−1)/((x²+1)√(x⁴+1)) = −(1/√2)·atan(√2·x/√(x⁴+1))"
  (let ((F (bk-solved (math-eval "(x**2-1)/(x**2+1)/(1+x**4)**(1/2)"))))
    (assert-true (contains-sym? F 'atan))))

(deftest "blake: √(x⁴+1)/x — точная производная, линейное подкоренное u = r/x⁴"
  (bk-solved (math-eval "(x**4-1)/x**2/(x**4+1)**(1/2)")))

(deftest "blake: x²/√(x⁶−1) = ⅓·log(x³+√(x⁶−1)) — корень степени 6"
  (let ((F (bk-solved (math-eval "x**2/(x**6-1)**(1/2)"))))
    (assert-true (contains-sym? F 'log))))

(deftest "blake: (x⁴−1)√(x⁴+1)/(x⁸+1) — логарифмы и арктангенс от √(x⁴+1)/x"
  (bk-solved (math-eval "(x**4-1)*(x**4+1)**(1/2)/(x**8+1)")))

(deftest "blake: (x−1)/((x+1)√(x³+x²+x)) = −2·atan(x/√(x³+x²+x))"
  (assert-equal (int-blake (math-eval "(-1+x)/(1+x)/(x**3+x**2+x)**(1/2)") 'x)
                '(* -2 (atan (* x (^ (+ x (^ x 2) (^ x 3)) -1/2))))))

; знак (пилот c1b8d62): вынос (x+1) из √((x+1)²·…) неверен при x < −1. BLAKE.SQUAREFREE: ответ теперь с множителем s/|s|
; (подробные тесты — blake-squarefree.lisp); без разрешения знака разбор по-прежнему отказывает (sign)
(deftest "blake: кратный множитель нечётной степени — ответ со знаком s/|s| по обе стороны корня — 1/√(x⁴+4x+3), √((5x+3)²)"
  (assert-true (not (integrate::bk-parse (math-eval "1/(x**4+4*x+3)**(1/2)") 'x)))
  (assert-true (not (integrate::bk-parse (math-eval "((5*x+3)**2)**(1/2)") 'x)))
  (for-each (lambda (pair)
              (let* ((f (math-eval (car pair))) (F (int-blake f 'x)))
                (assert-true F)
                (assert-true (contains-sym? F 'abs))
                (assert-true (integrate::bk-numeric-ok-at? F f 'x (integrate::bk-sign-pts (list (math-eval (cdr pair))) 'x)))))
            (list (cons "1/(x**4+4*x+3)**(1/2)" "x+1") (cons "((5*x+3)**2)**(1/2)" "5*x+3"))))

(deftest "blake: нечётное E/2 — ответ для x < 0 через |x| (проверка численной производной F)"
  ; бюджет метода (8 с) поднят до 120 с только в этом тесте — результат не должен зависеть от нагрузки машины
  (let ((old integrate::int-blake-time-limit))
    (unwind-protect
      (begin
        (set! integrate::int-blake-time-limit 120)
        (let* ((f (math-eval "((-1+x**2)*(1+x**2)*(1+3*x**2+x**4)**(1/2))/(x**2*(1+x+x**2)**2)"))
               (F (int-blake f 'x)))
          (assert-true F)
          ; форма может быть и без abs (после исправления знака при выносе из-под корня) — важна проверка по обе стороны нуля
          (assert-true (integrate::bk-numeric-ok? F f 'x))))
      (set! integrate::int-blake-time-limit old))))

(deftest "blake: эллиптические и непсевдоэллиптические — честный отказ #f"
  (for-each (lambda (s) (assert-equal (int-blake (math-eval s) 'x) #f))
            '("1/(x**4+1)**(1/2)" "1/(x**3+x+1)**(1/2)" "x/(x**5+x+1)**(1/2)")))

(deftest "blake: несколько радикалов и радикал от параметра — не берётся (причина в статистике)"
  (assert-equal (int-blake (math-eval "1/((x**4+1)**(1/2)+(x**4+2)**(1/2))") 'x) #f)
  (assert-equal (int-blake (math-eval "1/(x**4+1)**(1/2)/a**(1/2)") 'x) #f)
  (assert-equal (car (int-blake-stats)) 'parameters))

; BLAKE.2: коэффициенты — из ℚ(параметры); ответ проверен int-check (производная по x с параметрами) и независимо — численной
; производной F в двух наборах значений параметров (bk-numeric-ok?)
; бюджет int-blake поднят только здесь: тест проверяет ответ, а не скорость (Debug-сборка втрое медленнее, 8 с не хватало)
(define (bk-int-blake-slow f)
  (let ((old integrate::int-blake-time-limit))
    (unwind-protect
     (begin (set! integrate::int-blake-time-limit 120) (int-blake f 'x))
     (set! integrate::int-blake-time-limit old))))
(define (bk-solved-par s)
  (let* ((f (math-eval s)) (F (bk-int-blake-slow f)))
    (assert-true F)
    (assert-true (int-check F f 'x))
    (assert-true (integrate::bk-numeric-ok? F f 'x))
    F))

(deftest "blake/параметры: (2+x)/((x−1)√(x³+a·x²+3x−1)) — арктангенс, lin 2 (стенд: 515)"
  (let ((F (bk-solved-par "(2+x)/(-1+x)/(a*x^2+x^3+3*x-1)^(1/2)")))
    (assert-true (contains-sym? F 'atan))
    (assert-equal (cadr (int-blake-stats)) '(lin 2))))

(deftest "blake/параметры: параметры только в рациональной части (662, lin 2) и lin 3 (2233), lin 4 (2509)"
  (bk-solved-par "(4*x^6+x)/(x^6-x)^(1/2)/(a*x^10-2*a*x^5-x^2+a)")
  (bk-solved-par "(-2*a*b+(a+b)*x)/(x*(-a+x)*(-b+x))^(1/3)/(a*b*d-(a+b)*d*x+(-1+d)*x^2)")
  (bk-solved-par "(a*x^4-b)/(a*x^4+b)/(a^2*x^8+c*x^4+b^2)^(1/4)"))

(deftest "blake/параметры: квадратичное подкоренное u = s(x)/x^k (quad 1, 1537) и четыре параметра (471)"
  (bk-solved-par "(a^3*x^3+b^3)/(a^3*x^3-b^3)/(a^4*x^4+b^4)^(1/2)")
  (bk-solved-par "(a*b-x^2)/(x*(-a+x)*(-b+x))^(1/2)/(a*b*d-(a*d+b*d+1)*x+d*x^2)"))

(deftest "blake/параметры: подделка F + a·x отвергается проверкой; без параметров поведение прежнее"
  (let* ((f (math-eval "(2+x)/(-1+x)/(a*x^2+x^3+3*x-1)^(1/2)")) (F (int-blake f 'x)))
    (assert-true F)
    (assert-true (not (int-check (+ F (* 'a 'x)) f 'x)))
    (assert-true (not (int-check (+ F (* 2 'x)) f 'x))))
  (assert-equal (int-blake (math-eval "1/(x**4+a)**(1/2)") 'x) #f))

(deftest "blake/параметры: ответ записывает условие общего положения (знаменатель ≠ 0)"
  (let* ((f (math-eval "(a^3*x^3+b^3)/(a^3*x^3-b^3)/(a^4*x^4+b^4)^(1/2)"))
         (r (capture-conditions (lambda () (bk-int-blake-slow f)))))
    (assert-true (car r))
    (assert-true (> (length (cadr r)) 0))
    (assert-true (every? (lambda (c) (equal? (car (car c)) '/=)) (cadr r)))))

(deftest "blake: integrate с радикалом степени 4 даёт ответ (ступень каскада)"
  (let ((f (math-eval "(x**4-1)/x**2/(x**4+1)**(1/2)")))
    (assert-equal (integrate f 'x) '(* (^ x -1) (^ (+ 1 (^ x 4)) 1/2)))))

; BLAKE.3: подстановки вычисляются — инволюция ветвных точек σ (u = x + σ(x)) и сдвиг u = r/(x − x₀)ᴷ в ветвную точку (info: moeb / shift)
(define (bk-solved-kind s kind)
  (let* ((f (math-eval s)) (F (bk-int-blake-slow f)))
    (assert-true F)
    (assert-true (int-check F f 'x))
    (assert-equal (car (cadr (int-blake-stats))) kind)
    F))

(deftest "blake/BLAKE.3: 429 (x²−2x−1)/((3x²+2x+1)√(x³−x)) — инволюция ветвных точек, atanh"
  (let ((F (bk-solved-kind "(x^2-2*x-1)/(3*x^2+2*x+1)/(x^3-x)^(1/2)" 'moeb)))
    (assert-true (contains-sym? F 'atanh))))

(deftest "blake/BLAKE.3: корни — рациональные точки и неприводимый квадратный множитель (1280, 956, 1212)"
  (bk-solved-kind "(x^2+2)/(x^2+2*x-2)/(x^3+1)^(1/2)" 'moeb)
  (bk-solved-kind "(x^2+3*x-2)/(x^2-2*x-1)/(x^3-x)^(1/2)" 'moeb)
  (bk-solved-kind "(x^2+2)/(x^2-2*x-2)/(x^3-1)^(1/2)" 'moeb))

(deftest "blake/BLAKE.3: корень степени 3 — σ с неподвижной ветвной точкой, ρ — дробь по u (2260, 2626)"
  (bk-solved-kind "(1+x)/(x^2+4*x+1)/(-x^3+1)^(1/3)" 'moeb)
  (bk-solved-kind "(1+x)/(x^2+3*x+1)/(-x^3+1)^(1/3)" 'moeb))

(deftest "blake/BLAKE.3: эталон 568 с параметрами a, b, d — z = y/(x−a)², сдвиг в ветвную точку"
  (let ((F (bk-solved-kind "(a^2*b-a*(2*a-b)*x-(-a+2*b)*x^2+x^3)/(x*(-a+x)*(-b+x))^(1/2)/(-a^3+(3*a^2+b*d)*x-(3*a+d)*x^2+x^3)" 'shift)))
    ; −2·atanh(√d·z)/√d записывается как 2·atan(z/√(−1/d))/(d·√(−1/d)): те же функции, ветвь √(−1/d)
    (assert-true (or (contains-sym? F 'atan) (contains-sym? F 'atanh)))
    (assert-equal (take (cadr (int-blake-stats)) 3) '(shift a 4))))

(deftest "blake/BLAKE.3: сдвиг при m = 3 и m = 2, K > N (2861, 296)"
  (bk-solved-kind "(-b+x)/((-a+x)*(-b+x)^2)^(2/3)/(a-b*d+(-1+d)*x)" 'shift)
  (bk-solved-kind "x^4*(4*x^5+9)/(x^6+x)^(1/2)/(a*x^9-x^5-1)" 'shift))

(deftest "blake/BLAKE.3: σ с параметрами (698, 1008) и три параметра a, b, c (2852)"
  (bk-solved-kind "(k^2*x^2-2*x+1)/((1-x)*x*(-k^2*x+1))^(1/2)/(-1+2*x+(k^2-2)*x^2)" 'moeb)
  (bk-solved-kind "x*(-b+x)*(a*b-2*a*x+x^2)/(-a+x)/(x*(-a+x)*(-b+x))^(1/2)/(a*d+(-b-d)*x+x^2)" 'moeb)
  (bk-solved-kind "(-a*(a*b+a*c-2*b*c)+2*(a^2-b*c)*x+(-2*a+b+c)*x^2)/((-a+x)*(-b+x)*(-c+x))^(2/3)/(-b*c+a^2*d+(-2*a*d+b+c)*x+(-1+d)*x^2)" 'moeb))

(deftest "blake/BLAKE.3: подделка отвергается int-check; дифференциал без инвариантности — честный отказ"
  (let* ((f (math-eval "(x^2-2*x-1)/(3*x^2+2*x+1)/(x^3-x)^(1/2)")) (F (bk-int-blake-slow f)))
    (assert-true F)
    (assert-true (not (int-check (* 2 F) f 'x)))
    (assert-true (not (int-check (+ F 'x) f 'x))))
  ; (2x−1)/((x+1)√(x³−x²−x)) и (2x²−1)/((x²+1)√(x⁴−x²−1)) — ни одна σ не оставляет f dx инвариантным
  (assert-equal (bk-int-blake-slow (math-eval "(-1+2*x)/(1+x)/(x^3-x^2-x)^(1/2)")) #f)
  (assert-equal (bk-int-blake-slow (math-eval "(2*x^2-1)/(x^2+1)/(x^4-x^2-1)^(1/2)")) #f))
