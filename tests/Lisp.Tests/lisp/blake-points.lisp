; BLAKE.POINTS: ветвные точки и полюса с символьными параметрами (UNK.DIAG: auto-points 16, parameters 5 из невзятых blake).
; Подклассы: gcdred (общий делитель показателей радикала и m: ((x²−4)⁴)^(1/8) = (x²−4)^(1/2) с постоянным множителем ρ), pole-num
; (u = r/D^K, D — решение линейной системы r′D − K·D′·r = λT по числителю), pole-fac (D — произведение множителей r над ℚ(параметры)),
; branch-fix (нечётное m: ответ ρ·F, ρ = f/f₀ — корень из единицы между f и формальной формой), nested-radical (причина вместо ложной
; «parameters»). Источник случаев — пилот r254 (blake: 537, 2707, 2721, 2781, 1362, 731, 1841, 2125, 3115, 2209).
; Бюджет int-blake поднят только здесь: тесты проверяют ответ, а не скорость (Debug втрое медленнее).
(define (bpt-run f)
  (let ((old integrate::int-blake-time-limit))
    (unwind-protect
     (begin (set! integrate::int-blake-time-limit 120) (int-blake f 'x))
     (set! integrate::int-blake-time-limit old))))

; ответ проверен формальной производной (int-check) и независимо — численной производной F (центральные разности в точках обеих полуосей)
(define (bpt-solved s)
  (let* ((f (math-eval s)) (F (bpt-run f)))
    (assert-true F)
    (assert-true (int-check F f 'x))
    (assert-true (integrate::bk-numeric-ok? F f 'x))
    F))

(define s537 "(a*p*x^3+3*b*p*x^2-2*a*q)/(p*x^3+q)^(1/2)/(a^2*c*x^2+d*p*x^3+2*a*b*c*x+b^2*c+d*q)")
(define s731 "1/x^3/(x^8-16*x^6+96*x^4-256*x^2+256)^(1/8)")

(deftest "blake-points/gcdred: ((x²−4)⁴)^(1/8) — общий делитель 4 показателей и m = 8; без ok-sign разбор прежний"
  (let ((f (math-eval s731)))
    (assert-equal (car (integrate::bk-parse* f 'x #t)) 'gcdred)
    (assert-true (not (equal? (car (integrate::bk-parse* f 'x #f)) 'gcdred)))))

(deftest "blake-points/gcdred 731: 1/(x³·((x²−4)⁴)^(1/8)) — ответ ρ·F̂ проходит int-check и численную проверку"
  (bpt-solved s731))

(deftest "blake-points/gcdred 731: эталон корпуса принимается, подделки отвергаются (int-check)"
  (let* ((f (math-eval s731))
         (chk (lambda (e) (int-check (math-eval e) f 'x))))
    (assert-true (chk "((x**2-4)**4)**(7/8)*(1/8*(x**2-4)**(1/2)/x**2+1/16*atan(1/2*(x**2-4)**(1/2)))/(x**2-4)**(7/2)"))
    (assert-true (not (chk "((x**2-4)**4)**(7/8)*(1/8*(x**2-4)**(1/2)/x**2-1/16*atan(1/2*(x**2-4)**(1/2)))/(x**2-4)**(7/2)")))
    (assert-true (not (chk "((x**2-4)**4)**(7/8)*(1/8*(x**2-4)**(1/2)/x**2+1/8*atan(1/2*(x**2-4)**(1/2)))/(x**2-4)**(7/2)")))
    (assert-true (not (chk "((x**2-4)**4)**(7/8)*(1/4*(x**2-4)**(1/2)/x**2+1/16*atan(1/2*(x**2-4)**(1/2)))/(x**2-4)**(7/2)")))))

(deftest "blake-points/gcdred 1841: 1/((x−1)²(x+1)⁴)^(1/6) — два ветвных точки, сдвиг u = (x−1)/(x+1)"
  (bpt-solved "1/(x^6+2*x^5-x^4-4*x^3-x^2+2*x+1)^(1/6)"))

(deftest "blake-points/gcdred 2125: радикал квадратный после сокращения — интеграл берёт каскад, ответ ρ·F̂"
  (bpt-solved "(x^8-16*x^6+96*x^4-256*x^2+256)^(1/8)/(x^3-1)"))

(deftest "blake-points/pole-num 537: (…)/(√(px³+q)·(c(ax+b)² + d·r)) — D = ax+b из числителя, ответ atan(√d·√r/(√c·(ax+b)))"
  (let ((F (bpt-solved s537)))
    (assert-equal (car (cadr (int-blake-stats))) 'pole-num)
    (assert-true (contains-sym? F 'atan))))

(deftest "blake-points/pole-num 2707: числитель = D·Nu (E = ax+b), m = 3, r = px⁴+q"
  (bpt-solved "(a*x+b)*(a*p*x^4+4*b*p*x^3-3*a*q)/(p*x^4+q)^(2/3)/(a^3*c*x^3+3*a^2*b*c*x^2+d*p*x^4+3*a*b^2*c*x+b^3*c+d*q)")
  (assert-equal (car (cadr (int-blake-stats))) 'pole-num))

(deftest "blake-points/pole-num 2721: m = 3, r = px³+q, D = ax+b, K = 3 = N (сокращение старших членов)"
  (bpt-solved "(a*x+b)*(b*p*x^2-a*q)/(p*x^3+q)^(2/3)/(b^3*c+d*q+3*a*b^2*c*x+3*a^2*b*c*x^2+(a^3*c+d*p)*x^3)")
  (assert-equal (car (cadr (int-blake-stats))) 'pole-num))

(deftest "blake-points/pole-num 571: D = ax²+b степени 2, m = 2, r = px³+q"
  (bpt-solved "(a*p*x^4-3*b*p*x^2+4*a*q*x)/(p*x^3+q)^(1/2)/(a^2*c*x^4+2*a*b*c*x^2+d*p*x^3+b^2*c+d*q)")
  (assert-equal (car (cadr (int-blake-stats))) 'pole-num))

(deftest "blake-points/pole-num 2781: E = (ax+b)², K = 2, четвёртый корень из c и d в ответе"
  (bpt-solved "(a*x+b)^2*(a*p*x^3+3*b*p*x^2-2*a*q)/(p*x^3+q)^(1/2)/(b^4*c+d*q^2+4*a*b^3*c*x+6*a^2*b^2*c*x^2+(4*a^3*b*c+2*d*p*q)*x^3+a^4*c*x^4+d*p^2*x^6)")
  (assert-equal (car (cadr (int-blake-stats))) 'pole-num))

(deftest "blake-points/pole-fac 1362: четыре рациональных корня ±1, ±1/k, D = (kx−1)(kx+1) — произведение множителей r"
  (bpt-solved "((-3*k^2+1)*x+2*k^2*x^3)/((-x^2+1)*(-k^2*x^2+1))^(1/4)/(-1+d+(3*k^2-d)*x^2-3*k^4*x^4+k^6*x^6)")
  (assert-equal (car (cadr (int-blake-stats))) 'pole-fac))

(deftest "blake-points/pole-fac 1247: D = x²−1 (множитель r), параметры k и d"
  (bpt-solved "((k^2-3)*x+2*k^2*x^3)/((-x^2+1)*(-k^2*x^2+1))^(1/4)/(-1+d+(-d*k^2+3)*x^2-3*x^4+x^6)")
  (assert-equal (car (cadr (int-blake-stats))) 'pole-fac))

(deftest "blake-points/branch-fix 3115: (x/((x²−1)³(ax+1)))^(1/3) — ответ ρ·F, ρ = f/f₀"
  (bpt-solved "(x/(a*x^7-3*a*x^5+x^6+3*a*x^3-3*x^4-a*x+3*x^2-1))^(1/3)"))

(deftest "blake-points/причина отказа: корень под корнем — nested-radical, а не «parameters»"
  (assert-equal (int-blake (math-eval "(a*x^2+b^2)^2/(a*x^2-b^2)^2/(b+(a*x^2+b^2)^(1/2))^(1/2)") 'x) #f)
  (assert-equal (car (int-blake-stats)) 'nested-radical)
  (assert-equal (int-blake (math-eval "1/(x**4+1)**(1/2)/a**(1/2)") 'x) #f)
  (assert-equal (car (int-blake-stats)) 'parameters))

(deftest "blake-points/подделки 537: 13 неверных ответов отвергает int-check, верный (и с константой) принимает"
  (let* ((f (math-eval s537))
         (chk (lambda (e) (int-check (math-eval e) f 'x))))
    (assert-true (chk "2*atan(d^(1/2)*(p*x^3+q)^(1/2)/c^(1/2)/(a*x+b))/c^(1/2)/d^(1/2)"))
    (assert-true (chk "2*atan(d^(1/2)*(p*x^3+q)^(1/2)/c^(1/2)/(a*x+b))/c^(1/2)/d^(1/2)+7"))
    (for-each
     (lambda (e) (assert-true (not (chk e))))
     '("3*atan(d^(1/2)*(p*x^3+q)^(1/2)/c^(1/2)/(a*x+b))/c^(1/2)/d^(1/2)"
       "2*atanh(d^(1/2)*(p*x^3+q)^(1/2)/c^(1/2)/(a*x+b))/c^(1/2)/d^(1/2)"
       "2*atan(d^(1/2)*(p*x^3+q)^(1/2)/c^(1/2)/(a*x-b))/c^(1/2)/d^(1/2)"
       "2*atan(c^(1/2)*(p*x^3+q)^(1/2)/d^(1/2)/(a*x+b))/c^(1/2)/d^(1/2)"
       "2*atan(d^(1/2)*(p*x^3-q)^(1/2)/c^(1/2)/(a*x+b))/c^(1/2)/d^(1/2)"
       "2*atan(d^(1/2)*(p*x^3+q)^(1/2)/c^(1/2)/(a*x+b))/c/d^(1/2)"
       "-2*atan(d^(1/2)*(p*x^3+q)^(1/2)/c^(1/2)/(a*x+b))/c^(1/2)/d^(1/2)"
       "2*log(d^(1/2)*(p*x^3+q)^(1/2)/c^(1/2)/(a*x+b))/c^(1/2)/d^(1/2)"
       "2*atan(c^(1/2)*(a*x+b)/d^(1/2)/(p*x^3+q)^(1/2))/c^(1/2)/d^(1/2)"
       "2*atan(d^(1/2)*(p*x^3+q)/c^(1/2)/(a*x+b))/c^(1/2)/d^(1/2)"
       "2*atan(d^(1/2)*(p*x^3+q)^(1/2)/c^(1/2)/(a*x+b)^2)/c^(1/2)/d^(1/2)"
       "2*atan(d^(1/2)*(p*x^3+q)^(1/2)/c^(1/2)/(a*x+b))/c^(1/2)/d^(1/2)+x"
       "atan(d^(1/2)*(p*x^3+q)^(1/2)/c^(1/2)/(a*x+b))/c^(1/2)/d^(1/2)"))))
