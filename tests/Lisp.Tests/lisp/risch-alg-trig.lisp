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

; --- пункт 0 карточки 2: вне класса (символьный показатель, x вне тригонометрии) — сразу #f ---
(deftest "risch-alg-trig: символьный показатель и x вне тригонометрии — не наш класс"
  (let ((e1 '(* (^ (+ a (* b (^ (cos (+ e1 (* f x))) -1))) m) (cos (+ e1 (* f x)))))
        (e2 '(* (^ (+ c (* d x)) -2) (^ (cos (+ a (* b x))) -1) (^ (sin (+ a (* b x))) -3))))
    (assert-true (not (integrate::tg-trig-arg e1 'x)))
    (assert-true (not (integrate::tg-trig-arg e2 'x)))
    (conditions-clear)
    (assert-true (not (integrate::int-trigalg-fallback e1 'x)))
    (assert-true (not (any? (lambda (c) (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary)))
                           (conditions))))))

; --- пункт 1 карточки 2: специализация проверяет структуру P (степень, бесквадратность, род) ---
(deftest "risch-alg-trig: вырожденная специализация параметров отвергается"
  (let* ((e '(* (^ (+ a (* b (^ (cos x) -1))) 1/3)))
         (f (integrate::int-norm e))
         (prep (integrate::tg-prepare f 1 integrate::tg-v)))
    (assert-true (integrate::tg-spec-structure-valid? prep '((a 2) (b 3))))
    (assert-true (not (integrate::tg-spec-structure-valid? prep '((a 2) (b -2)))))))

; --- пункт 3 карточки 2: q=3, семейства A–D и S — сертификат nonelementary ---
(deftest "risch-alg-trig: q=3 (a+b sec)^(-4/3) — сертификат A"
  (let ((e '(^ (+ a (* b (^ (cos (+ c (* d x))) -1))) -4/3)))
    (conditions-clear)
    (assert-true (not (integrate::int-trigalg-fallback e 'x)))
    (assert-true (risch::rs-ne-known? (integrate::int-norm e) 'x))))

(deftest "risch-alg-trig: q=3 (a+b sec)^(1/3) — сертификат B"
  (let ((e '(^ (+ a (* b (^ (cos (+ c (* d x))) -1))) 1/3)))
    (conditions-clear)
    (assert-true (not (integrate::int-trigalg-fallback e 'x)))
    (assert-true (risch::rs-ne-known? (integrate::int-norm e) 'x))))

(deftest "risch-alg-trig: q=3 две sec-скобки — сертификат C"
  (let ((e '(* (^ (+ a (* b (^ (cos (+ e1 (* f x))) -1))) 2/3)
               (^ (+ c (* d (^ (cos (+ e1 (* f x))) -1))) -5/3))))
    (conditions-clear)
    (assert-true (not (integrate::int-trigalg-fallback e 'x)))
    (assert-true (risch::rs-ne-known? (integrate::int-norm e) 'x))))

(deftest "risch-alg-trig: q=3 две sec-скобки (степень 2 у второй) — сертификат D"
  (let ((e '(* (^ (+ a (* b (^ (cos (+ e1 (* f x))) -1))) 1/3)
               (^ (+ c (* d (^ (cos (+ e1 (* f x))) -1))) -7/3))))
    (conditions-clear)
    (assert-true (not (integrate::int-trigalg-fallback e 'x)))
    (assert-true (risch::rs-ne-known? (integrate::int-norm e) 'x))))

(deftest "risch-alg-trig: q=3 палиндромное S (sin) — сертификат"
  (let ((e '(* (^ (+ a (* b (sin (+ e1 (* f x))))) -1)
               (^ (+ c (* d (sin (+ e1 (* f x))))) 4/3)
               (^ (cos (+ e1 (* f x))) 2))))
    (conditions-clear)
    (assert-true (not (integrate::int-trigalg-fallback e 'x)))
    (assert-true (risch::rs-ne-known? (integrate::int-norm e) 'x))))
