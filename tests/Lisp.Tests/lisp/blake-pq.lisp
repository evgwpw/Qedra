; BLAKE.PQ: радиканд — рациональная дробь P/Q, (P/Q)^(a/m) = (P·Q^(m−1))^(a/m)/Q^a (bk-flatten-ratio); при чётном m и нечётном a
; множитель знака Q/|Q| (как BLAKE.SQUAREFREE), проверка по обе стороны нулей Q. Источник случаев — r248 (blake: 2968, 2347, 2727).
; Бюджет int-blake поднят только здесь: тесты проверяют ответ, а не скорость.
(define (bpq-run f)
  (let ((old integrate::int-blake-time-limit))
    (unwind-protect
     (begin (set! integrate::int-blake-time-limit 120) (int-blake f 'x))
     (set! integrate::int-blake-time-limit old))))

; численная проверка F по исходной f в точках по обе стороны корней sfs (независима от int-check: числа, не формальная производная)
(define (bpq-ok? F f sfs) (integrate::bk-numeric-ok-at? F f 'x (integrate::bk-sign-pts sfs 'x)))

(define (bpq-unabs e s)
  (cond ((equal? e (list 'abs s)) s)
        ((pair? e) (map (lambda (v) (bpq-unabs v s)) e))
        (else e)))

(define s2968 "(-2+x)*(x^2-x+1)/x^3/(x^2+x-1)/((2*x^2-x+1)/(3*x^2-x+1))^(1/3)")
(define s2347 "(x^2+1)*(x^4-3*x^2+1)/x^2/((2*x^2+x-2)/(x^2+x-1))^(1/2)/(x^4+x^3-3*x^2-x+1)")
(define s2727 "x*(_C3*x^2-_C4)/((_C3*x^2+_C0*x+_C4)/(_C3*x^2+_C1*x+_C4))^(1/2)/(3*_C3*x^2+3*_C4+x)/(_C3^2*x^4+2*_C3*_C4*x^2+_C4^2-x^2)")

(deftest "blake-pq/разбор: (P/Q)^(1/3) — радикал P·Q², множитель Q^(−1); нечётный m без знака"
  (let ((p (integrate::bk-parse* (math-eval s2968) 'x #f)))
    (assert-true p)
    (assert-true (not (equal? (car p) 'signed)))
    (assert-equal (nth p 2) 3)))

(deftest "blake-pq/разбор: (P/Q)^(1/2) — чётный m, знак Q/|Q|; без разрешения знака отказ sign"
  (assert-equal (integrate::bk-parse (math-eval s2347) 'x) #f)
  (assert-equal (car (int-blake-stats)) 'sign)
  (let ((p (integrate::bk-parse* (math-eval s2347) 'x #t)))
    (assert-equal (car p) 'signed)
    (assert-equal (length (cadr p)) 1)
    (assert-equal (expand (car (cadr p))) (expand (math-eval "x^2+x-1")))))

(deftest "blake-pq/2968: ((2x²−x+1)/(3x²−x+1))^(1/3), moeb — ответ с эталоном (r248: 2968)"
  (let* ((f (math-eval s2968)) (F (bpq-run f))
         ; эталон пилота r248 (поле `expected`): функции от y = ((2x²−x+1)/(3x²−x+1))^(1/3) без x
         (y "(((2*x^2-x+1)/(3*x^2-x+1))^(1/3))")
         (R (math-eval (string-append "(-3*x^2+x-1)*" y "^2/x^2-2*2^(2/3)*3^(1/6)*atan(1/3*3^(1/2)+2/3*2^(2/3)*" y "*3^(1/6))+7/3*atan(1/3*3^(1/2)+2/3*" y "*3^(1/2))*3^(1/2)+7/3*ln(-1+" y ")-2/3*2^(2/3)*ln(-3+6^(2/3)*" y ")*3^(2/3)-7/6*ln(1+" y "+" y "^2)+1/3*2^(2/3)*ln(3+6^(2/3)*" y "+2*6^(1/3)*" y "^2)*3^(2/3)"))))
    (assert-true F)
    (assert-true (int-check F f 'x))
    ; дифференцирование эталона — независимая сверка: R и F — первообразные одной f, их разность постоянна
    (assert-true (int-check R f 'x))
    (assert-true (every? (lambda (p) (member? (integrate::int-F-point-verdict (- F R) 0 'x p '()) '(ok okw)))
                         '(2 3 5 1/3 -2 -5)))
    ; нечётный m: тождество, знака нет; проверка по обе стороны корней P = 2x²−x+1 (вещественных нет) и x²+x−1 проходит
    (assert-true (bpq-ok? F f (list (math-eval "x^2+x-1"))))
    (assert-true (not (int-check (+ F 'x) f 'x)))
    (assert-true (not (int-check (* (+ 1 1/1000) F) f 'x)))))

(deftest "blake-pq/2347: ((2x²+x−2)/(x²+x−1))^(1/2), чётный m — знак Q/|Q|, обе стороны корней x²+x−1 (r248: 2347)"
  (let* ((f (math-eval s2347)) (F (bpq-run f)) (q (math-eval "x^2+x-1")))
    (assert-true F)
    (assert-true (contains-sym? F 'abs))
    (assert-true (bpq-ok? F f (list q)))
    ; подделка: ответ без множителя знака (верен при Q > 0) отвергается там, где Q < 0
    (assert-true (not (bpq-ok? (bpq-unabs F q) f (list q))))
    (assert-true (not (bpq-ok? (* (+ 1 1/1000) F) f (list q))))
    (assert-true (not (bpq-ok? (+ F 'x) f (list q))))))

(deftest "blake-pq/2727: параметры _C0, _C1, _C3, _C4, чётный m — знак Q/|Q| с параметрами (r248: 2727)"
  (let* ((f (math-eval s2727)) (F (bpq-run f)) (q (math-eval "_C3*x^2+_C1*x+_C4")))
    (assert-true F)
    (assert-true (contains-sym? F 'abs))
    (assert-true (bpq-ok? F f (list q)))
    (assert-true (not (bpq-ok? (bpq-unabs F q) f (list q))))
    ; ×(1 + 10⁻³): численная проверка с параметрами допуска может пропустить, формальная производная — нет
    (assert-true (not (int-check (* (+ 1 1/1000) F) f 'x)))))

; BLAKE.PQ.SIGN (пилот r252, WRONG t_1_1_4_2/411): множитель знака Q/|Q| при параметрах a, b < 0 давал зеркальный ответ на x < 0;
; ответ Блейка с этим множителем обязан пройти int-check (все знаки) — иначе ступень отказывает, а integrate даёт верный ответ.
(deftest "blake-pq/411: 1/√((a − b x⁵)/x³) — ответ верен при всех знаках a, b (r252: WRONG через Блейка)"
  (let* ((f (math-read "1/sqrt((a - b*x^5)/x^3)"))
         (B (integrate::int-blake-fallback (math-eval "1/sqrt((a - b*x^5)/x^3)") 'x))
         (F (math-eval "integrate(1/sqrt((a - b*x^5)/x^3), x)")))
    (assert-true (or (not B) (int-check B f 'x)))
    (assert-true (and (pair? F) (not (contains-sym? F 'integrate))))
    (assert-true (int-check F f 'x))))
