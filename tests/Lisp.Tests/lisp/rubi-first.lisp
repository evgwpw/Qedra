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
