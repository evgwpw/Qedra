; risch-alg-trig.lisp — тесты шага RISCH.ALG.TRIG (маршрут 1: θ = tg(w/2) → алгебраический Риш).
; Исходы: сертификат nonelementary (условие risch-nonelementary), элементарный ответ (int-check),
; подделка ответа отвергается, элементарный интеграл не получает сертификат неэлементарности.

(define (rat-ne-condition? a)
  (any? (lambda (c)
          (and (pair? (car c))
               (equal? (car (car c)) 'risch-nonelementary)
               (equal? (cadr (car c)) a)))
        (conditions)))

; --- сертификат: cos^(4/3)/√(a+b·cos(c+d·x)) (4.2.2.1/672) ---
(deftest "risch-alg-trig: cos^(4/3)/√(a+b cos) — сертификат nonelementary"
  (let ((e '(* (^ (cos (+ c (* d x))) 4/3)
               (^ (^ (+ a (* b (cos (+ c (* d x))))) 1/2) -1))))
    (conditions-clear)
    (assert-true (not (integrate::int-trigalg-fallback e 'x)))
    (assert-true (risch::rs-ne-known? (integrate::int-norm e) 'x))))

; --- сертификат: sec^(4/3)/(a+b·sec)^(3/2) (4.5.1.2/757) ---
(deftest "risch-alg-trig: sec^(4/3)/(a+b sec)^(3/2) — сертификат nonelementary"
  (let ((e '(* (^ (^ (cos x) -1) 4/3)
               (^ (^ (+ a (* b (^ (cos x) -1))) 3/2) -1))))
    (conditions-clear)
    (assert-true (not (integrate::int-trigalg-fallback e 'x)))
    (assert-true (risch::rs-ne-known? (integrate::int-norm e) 'x))))

; --- элементарный ответ √cos·sin (существующий путь; ступень не должна дать сертификат) ---
(deftest "risch-alg-trig: √cos·sin — элементарный ответ, без сертификата"
  (let ((e '(* (^ (cos x) 1/2) (sin x))))
    (conditions-clear)
    (let ((a (integrate e 'x)))
      (assert-true (not (and (pair? a) (equal? (car a) 'integrate))))
      (assert-true (int-check a e 'x))
      (assert-true (not (rat-ne-condition? a))))
    (let ((f (integrate::int-norm e)))
      (assert-true (not (equal? (integrate::int-trigalg f 'x) 'tg%none))))))

; --- элементарный параметрический (a+b sec)^(1/2)·sec·tan: без сертификата ---
(deftest "risch-alg-trig: (a+b sec)^(1/2)·sec·tan — элементарный, без сертификата"
  (let ((e '(* (^ (+ a (* b (^ (cos x) -1))) 1/2)
               (^ (cos x) -1) (sin x) (^ (cos x) -1))))
    (conditions-clear)
    (let ((a (integrate e 'x)))
      (assert-true (not (and (pair? a) (equal? (car a) 'integrate))))
      (assert-true (int-check a e 'x))
      (assert-true (not (rat-ne-condition? a))))
    (let ((f (integrate::int-norm e)))
      (assert-true (not (equal? (integrate::int-trigalg f 'x) 'tg%none))))))

; --- подделка ответа ×(1+10^-3) отвергается ---
(deftest "risch-alg-trig: подделка ответа отвергается int-check"
  (let* ((e '(* (^ (cos x) 1/2) (sin x)))
         (a (integrate e 'x))
         (fake (list '* 1001/1000 a)))
    (assert-true (int-check a e 'x))
    (assert-true (not (int-check fake e 'x)))))
