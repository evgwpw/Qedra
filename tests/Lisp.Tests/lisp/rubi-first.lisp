; RUBI.FIRST: короткий проход Rubi в начале integrate (lib/integrate/api.lisp, int-rubi-first)

(deftest "rubi-first/1: быстрый вход берётся коротким проходом, ответ проверен дифференцированием"
  (let* ((f (math-read "x^2*exp(3*x)"))
         (r (integrate::int-rubi-first f 'x)))
    (assert-true (pair? r))
    (assert-true (int-check r f 'x))))

(deftest "rubi-first/2: вход, где Rubi молчит, — проход даёт #f, каскад отвечает как прежде"
  (let ((f (math-read "x^x")))
    (assert-equal (integrate::int-rubi-first f 'x) #f)
    (assert-true (pair? (integrate f 'x)))))

(deftest "rubi-first/3: без Rubi (without-rubi) проход не запускается"
  (assert-equal (without-rubi (lambda () (integrate::int-rubi-first (math-read "x^2*exp(3*x)") 'x))) #f))

(deftest "rubi-first/4: integrate с проходом Rubi даёт ответ, проверенный дифференцированием"
  (let* ((f (math-read "x*sin(x)^2"))
         (r (integrate f 'x)))
    (assert-true (int-check r f 'x))))

; RUBI.FIRST.STEPS: пример 11 туториала (≈ 10 млн работы: 0,5 с Release, 2,7 с Debug) укладывается в 1 номинальную секунду работы
; (24 млн) — при поднятом потолке часов (в Debug штатный 2 с режет попытку) ответ каскада, не прохода Rubi, в любой сборке
(deftest "rubi-first/5: тяжёлый вход в бюджете работы — каскад, когда потолок часов не мешает"
  (let* ((e '(* (^ (+ (^ (log x) 3) (* -1 (^ x 2) (log x))) -1) (+ (* 2 (^ (log x) 2)) (* -1 (log x)) (* -1 (^ x 2)))))
         (old integrate::int-rubi-first-wall-factor)
         (w0 (work-count))
         (a (begin (set! integrate::int-rubi-first-wall-factor 20)
                   (unwind-protect (integrate::int-antiderivative-or-rubi e 'x)
                     (set! integrate::int-rubi-first-wall-factor old))))
         (w (- (work-count) w0)))
    (assert-equal (car a) 'cascade)
    (assert-true (< w integrate::int-work-per-second))))
