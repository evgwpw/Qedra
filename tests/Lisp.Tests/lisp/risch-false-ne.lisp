; RISCH.FALSE.NE — ложные сертификаты неэлементарности на hebisch (f = G′ — все задачи элементарны).
; Причины (research/risch/false-ne.md): 1) канонизация exp-констант не раскрывала показатель и делала exp(log K) независимым атомом
; (6121); 2) атом-степень E^q (|q| > 32) независим от E (7647: E⁴⁰ и E²⁰); 3) константа ветви %bc при log(x²) — независимый
; параметр, а при x > 0 она нуль (3866). Подделки — генератор research/risch/false-ne-fakes.lisp (f = G′, числитель и знаменатель раскрыты).

(define (fne-cond? cs)
  (any? (lambda (c) (and (pair? c) (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary))) cs))
; подделка: G → f = G′ в виде дроби с раскрытыми числителем и знаменателем (как в hebisch)
(define (fne-f gs)
  (let* ((f (together (diff 'x (math-read gs)))) (n (expand (numer f))) (d (expand (denom f))))
    (math-show (simplify (list '/ n d)))))
; → (ложный сертификат? ответ?) путь стенда
(define (fne-run fs)
  (let* ((cc (capture-conditions (lambda () (math-eval (string-append "integrate(" fs ", x)")))))
         (r (car cc)) (ans (and r (not (contains-sym? r 'integrate)))))
    (list (and (fne-cond? (cadr cc)) (not ans)) ans)))
(define (fne-expect-answer gs)
  (let ((r (fne-run (fne-f gs))))
    (assert-true (not (car r)))
    (assert-true (cadr r))))

(deftest "risch-false-ne/1: exp-константа в разных записях (c, c², c³) — один набор атомов, c³ = (c)³ в канонической форме"
  (set! risch::rs-cnorm-active #t)
  (let* ((e1 (risch::rs-cnorm (math "exp(2*log(exp(4)*log(5/3))-4)")))
         (e3 (risch::rs-cnorm (math "exp(2*log(exp(4)*log(5/3))-4)^3")))
         (tab risch::rs-cnorm-table))
    (risch::rs-cnorm-reset!)
    ; exp(log K) раскрыт в K = e⁴·log(5/3): среди атомов нет ключа с log-слагаемым
    (assert-true (every? (lambda (p) (not (contains-sym? (car p) 'log))) tab))
    (assert-equal (simplify (list '- e3 (list '^ e1 3))) 0)))

(deftest "risch-false-ne/2: exp(n·log v) = vⁿ — атома нет; рациональная часть показателя уходит в E"
  (set! risch::rs-cnorm-active #t)
  (let* ((c (risch::rs-cnorm (math "exp(3 + 2*log(7))"))) (tab risch::rs-cnorm-table))
    (risch::rs-cnorm-reset!)
    (assert-equal tab '())
    (assert-equal (simplify (list '- c (list '* 49 (list '^ risch::rs-cnorm-E 3)))) 0)))

(deftest "risch-false-ne/3: подделка — «неэлементарно» при атоме-степени E (E⁴⁰ рядом с E²⁰) не выдаётся"
  (let ((sv-zu risch::rs-zero-unknown))
    (set! risch::rs-cnorm-active #t)
    (set! risch::rs-cnorm-table '((40 . %ce0)))
    (let ((r (risch::rs-conclude-1 (list 'f 'x) 'x 0 (list 'exp 'x))))
      (assert-true (not r))
      (assert-true (not risch::rs-ne-proved)))
    (assert-true risch::rs-cnorm-untrusted)
    (risch::rs-cnorm-reset!)
    (set! risch::rs-cnorm-untrusted #f)
    (set! risch::rs-zero-unknown sv-zu)))

(deftest "risch-false-ne/4: rs-branch-confirm — подтверждает R ≠ 0 при %bc = 0 (1/log x² неэлементарен), отвергает элементарную подделку"
  (assert-equal (risch::rs-branch-confirm (integrate::int-norm (math-read "1/log(x^2)")) 'x) #t)
  (assert-equal (risch::rs-branch-confirm (integrate::int-norm (math-read (fne-f "log(x^2)/(exp(log(x^2)^2) + 1)"))) 'x) #f)
  (assert-true (not risch::rs-branch-zero)))

(deftest "risch-false-ne/5: подделки с log(x²) в коэффициенте и в exp (%bc) — без ложного сертификата"
  (for-each (lambda (gs) (assert-true (not (car (fne-run (fne-f gs))))))
            (list "log(x^2)/(exp(log(x^2)^2) + 1)" "x*log(x^2)/(exp(log(x^2)^2) + x)"
                  "(log(x^2) + 1)/(x + exp(log(x^2)^2))")))

(deftest "risch-false-ne/6: подделки с exp-константами (exp(20), exp(40), exp(10)^2, вложенные exp/log) — без сертификата, ответ взят"
  (for-each fne-expect-answer
            (list "x^2/((exp(20))*log(x) - 1)"
                  "x^2/((exp(40))*log(x) - 1)"
                  "exp(x^2/(x + (exp(10)^2)))"
                  "x^2/((exp(2*log(exp(4)*log(5/3))-4))*log(x) - 1)^2"
                  "x/(log(x) - (exp(4)*log(5/3)))")))

(deftest "risch-false-ne/7: hebisch/6121 — ответ верен, сертификата нет"
  (let* ((s "((6*x*log(x)-6*x)*exp(2*log(exp(4)*log(5/3))-4)^3-6*x*exp(2*log(exp(4)*log(5/3))-4)^2)/(log(x)^3*exp(2*log(exp(4)*log(5/3))-4)^3-3*log(x)^2*exp(2*log(exp(4)*log(5/3))-4)^2+3*log(x)*exp(2*log(exp(4)*log(5/3))-4)-1)")
         (cc (capture-conditions (lambda () (math-eval (string-append "integrate(" s ", x)")))))
         (r (car cc)))
    (assert-true (not (fne-cond? (cadr cc))))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (int-check r (math s) 'x))))

(deftest "risch-false-ne/9: RISCH.BRANCH — подделки с log(c·u) (главное значение %bc — параметр): сертификата нет, в повторе %bc = 0 и частное ветви = 1"
  (for-each (lambda (gs) (assert-true (not (car (fne-run (fne-f gs))))))
            (list "log(c*x^2)/(exp(log(c*x^2)^2) + 1)" "x*log(c*x^2)/(exp(log(c*x^2)^2) + x)"
                  "(log(c*x^2) + 1)/(x + exp(log(c*x^2)^2))" "log(c*x)/(exp(log(c*x)^2) + 1)"
                  "log(c*(a + x))/(exp(log(c*(a + x))^2) + 1)" "x^2/(log(c*x) - 1)" "exp(x)/(x + log(c*x^2))"
                  "(log(e1*(a + b*x)/(c + d*x)) + 1)/(f + exp(log(e1*(a + b*x)/(c + d*x))^2))")))

(deftest "risch-false-ne/10: RISCH.BRANCH — константа ветви с параметром общая (сертификат без повтора), числовая (0, log 2) — нет"
  ; 1/log(c x²): %bc = log c — параметр; 1/log(x²): %bc = 0 — нужен повтор
  (let ((e1 (integrate::int-norm (math-read "1/log(c*x^2)"))) (e2 (integrate::int-norm (math-read "1/log(x^2)"))))
    (risch::rs-solve e1 'x)
    (assert-true (pair? risch::rs-branch-defs))
    (assert-true (risch::rs-branch-generic? e1 'x))
    (risch::rs-solve e2 'x)
    (assert-true (pair? risch::rs-branch-defs))
    (assert-true (not (risch::rs-branch-generic? e2 'x)))))

(deftest "risch-false-ne/8: настоящие неэлементарные с exp-константой и log(x²) сохраняют сертификат"
  (assert-equal (risch-nonelementary? (math-read "1/log(x^2)") 'x) #t)
  (assert-equal (risch-nonelementary? (math-read "exp(x^2)*exp(20)") 'x) #t)
  (assert-equal (risch-nonelementary? (math-read "exp(x)/(x + exp(20))") 'x) #t))
