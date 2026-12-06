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

; знак (пилот c1b8d62): вынос (x+1) из √((x+1)²·…) неверен при x < −1 — метод отказывается (а не даёт ответ, верный на полуоси)
(deftest "blake: кратный множитель нечётной степени не выносится из-под корня — 1/√(x⁴+4x+3), √((5x+3)²)"
  (assert-true (not (int-blake (math-eval "1/(x**4+4*x+3)**(1/2)") 'x)))
  (assert-true (not (int-blake (math-eval "((5*x+3)**2)**(1/2)") 'x))))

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
