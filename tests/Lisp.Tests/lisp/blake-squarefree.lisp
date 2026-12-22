; BLAKE.SQUAREFREE: радиканд с кратными множителями при чётном m — √(s²·t) = |s|·√t, ответ с s/|s| и проверкой по обе стороны корней s.
; Бюджет int-blake поднят только здесь: тесты проверяют ответ, а не скорость.
(define (bs-run f)
  (let ((old integrate::int-blake-time-limit))
    (unwind-protect
     (begin (set! integrate::int-blake-time-limit 60) (int-blake f 'x))
     (set! integrate::int-blake-time-limit old))))

; численная проверка ответа по исходной f в точках по обе стороны корней sfs
(define (bs-ok? F f sfs) (integrate::bk-numeric-ok-at? F f 'x (integrate::bk-sign-pts sfs 'x)))

; подделка: в ответе |s| заменён на s (множитель s/|s| пропал)
(define (bs-unabs e s)
  (cond ((equal? e (list 'abs s)) s)
        ((pair? e) (map (lambda (v) (bs-unabs v s)) e))
        (else e)))

(deftest "blake-squarefree/∫√((5x+3)²) — |5x+3|·(5x+3)/10, не (5x+3)²/10 без знака"
  (let* ((f '(^ (^ (+ (* 5 x) 3) 2) 1/2)) (F (bs-run f)))
    (assert-true F)
    (assert-true (contains-sym? F 'abs))
    (assert-true (bs-ok? F f (list (math-eval "5*x+3"))))
    ; подделка: (5x+3)²/10 верна при x > −3/5 и отвергается слева от корня
    (assert-true (not (bs-ok? (math-eval "(5*x+3)^2/10") f (list (math-eval "5*x+3")))))))

(deftest "blake-squarefree/595: 1/√(x⁴+4x+3) = 1/(|x+1|·√(x²−2x+3)) — ответ со знаком x+1 (r245: 595)"
  (let* ((f (math-eval "1/(x^4+4*x+3)^(1/2)")) (F (bs-run f)) (s (math-eval "x+1")))
    (assert-true F)
    (assert-true (contains-sym? F 'abs))
    (assert-true (bs-ok? F f (list s)))
    ; подделка: тот же ответ без множителя (x+1)/|x+1| (верен при x > −1) отвергается слева от корня
    (assert-true (not (bs-ok? (bs-unabs F (math-eval "x+1")) f (list s))))
    (assert-true (not (bs-ok? (+ F 'x) f (list s))))))

(deftest "blake-squarefree/(1+x)/√((x−1)²·(x²−10x−7)) — кратный множитель x−1 (r245: 1080), 520"
  (for-each (lambda (s)
              (let* ((f (math-eval s)) (F (bs-run f)))
                (assert-true F)
                (assert-true (contains-sym? F 'abs))
                (assert-true (bs-ok? F f (list (math-eval "x-1"))))))
            (list "(1+x)/(x^4-12*x^3+14*x^2+4*x-7)^(1/2)" "(-1+x)/(x^4-12*x^3+14*x^2+4*x-7)^(1/2)")))

(deftest "blake-squarefree/прежний отказ без разрешения знака: bk-parse не меняет контракт (sign)"
  (assert-equal (integrate::bk-parse (math-eval "1/(x^4+4*x+3)^(1/2)") 'x) #f)
  (assert-equal (car (int-blake-stats)) 'sign)
  (assert-equal (car (integrate::bk-parse* (math-eval "1/(x^4+4*x+3)^(1/2)") 'x #t)) 'signed))

(deftest "blake-squarefree/через integrate: ответ верен по обе стороны x = −1"
  (let* ((s "1/(x^4+4*x+3)^(1/2)") (f (math-eval s)) (F (math-eval (string-append "integrate(" s ", x)"))))
    (assert-true (not (integrate::int-has-integrate? F)))
    (assert-true (bs-ok? F f (list (math-eval "x+1"))))))
