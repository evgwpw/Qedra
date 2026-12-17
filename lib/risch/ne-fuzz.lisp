; lib/risch/ne-fuzz.lisp — RISCH.NE.AUDIT: генератор подделок для проверки сертификата «нет элементарной первообразной».
; Загружается явно: (load "lib/risch/ne-fuzz.lisp") — тесты tests/Lisp.Tests/lisp/risch-ne-fuzz.lisp и прогонщик
; research/risch/ne-fuzz.lisp (замер двумя сборками через research/integration-suites/trig-tfrac-measure.mjs).
;
; Подделка: случайная ЭЛЕМЕНТАРНАЯ G (детерминированное зерно) по типу башни; f = G′ (diff). Для f integrate обязан дать
; ответ или «не знаю» — любой сертификат risch-nonelementary (обычный или с risch-generic) ложен: f элементарно
; интегрируема при всех значениях параметров. Смешанная подделка: f = G′ + N, N заведомо неэлементарна (e^{x²}, eˣ/x,
; sin x/x, 1/log x) — там сертификат обязан остаться (при условии, что элементарную часть Риш берёт).
; Независимость свидетельства: элементарность f не зависит от кода Риша (f — производная выписанной G).

(define nf-seed 1)
(define (nf-reset! s) (set! nf-seed s))
; линейный конгруэнтный генератор (параметры ANSI C), старшие биты
(define (nf-rand n)
  (set! nf-seed (modulo (+ (* nf-seed 1103515245) 12345) 2147483648))
  (modulo (quotient nf-seed 65536) n))
(define (nf-pick l) (nth l (nf-rand (length l))))

(define (nf-str v) (to-string v))
(define (nf-p s) (string-append "(" s ")"))
(define (nf-cat &rest ss) (foldl string-append "" ss))

; коэффициенты: ненулевые целые и простые дроби
(define nf-coefs '(1 2 3 -1 -2 5 1/2 -3/2 4 -3))
(define (nf-c) (nf-p (nf-str (nf-pick nf-coefs))))
(define (nf-pos) (nf-str (nf-pick '(1 2 3 5))))
; многочлен степени d по x (старший коэффициент ненулевой)
(define (nf-poly d)
  (if (= d 0)
      (nf-c)
      (nf-cat (nf-c) "*x^" (nf-str d) " + " (nf-poly-low (- d 1)))))
(define (nf-poly-low d)
  (if (< d 0) "0"
      (nf-cat (nf-str (nf-pick '(0 1 2 -1 3))) "*x^" (nf-str d) " + " (nf-poly-low (- d 1)))))
(define (nf-lin) (nf-cat (nf-c) "*x + " (nf-str (nf-pick '(0 1 -1 2)))))
; знаменатель без вещественных корней или линейный
(define (nf-den) (nf-pick (list (nf-cat "(x + " (nf-pos) ")") (nf-cat "(x^2 + " (nf-pos) ")")
                                (nf-cat "(x^2 + x + " (nf-pos) ")") "1" "1")))
(define (nf-rat) (nf-cat (nf-p (nf-poly (nf-rand 3))) "/" (nf-den)))
(define (nf-trig) (nf-pick '("sin" "cos" "tan")))
(define (nf-sc) (nf-pick '("sin" "cos")))

; ---------- типы башен: каждый → строка G ----------
(define (nf-g-exp)
  (nf-pick (list (nf-cat (nf-rat) "*exp(" (nf-poly (+ 1 (nf-rand 2))) ")")
                 (nf-cat (nf-rat) "*exp(" (nf-lin) ") + " (nf-rat) "*exp(2*" (nf-p (nf-lin)) ")")
                 (nf-cat (nf-p (nf-poly 2)) "/" (nf-p (nf-cat "exp(" (nf-lin) ") + " (nf-pos)))))))
(define (nf-g-log)
  (nf-pick (list (nf-cat (nf-rat) "*log(" (nf-poly (+ 1 (nf-rand 2))) ")")
                 (nf-cat (nf-rat) "*log(" (nf-lin) ")^2 + " (nf-rat) "*log(" (nf-lin) ")")
                 (nf-cat (nf-p (nf-poly 1)) "/log(" (nf-p (nf-poly 2)) ")"))))
(define (nf-g-tan)
  (nf-pick (list (nf-cat (nf-rat) "*" (nf-trig) "(" (nf-lin) ")")
                 (nf-cat (nf-rat) "*" (nf-sc) "(" (nf-lin) ")^2")
                 (nf-cat (nf-p (nf-poly 1)) "/(" (nf-pos) " + " (nf-sc) "(" (nf-lin) "))"))))
(define (nf-g-expexp)
  (nf-pick (list (nf-cat (nf-rat) "*exp(" (nf-c) "*exp(" (nf-lin) "))")
                 (nf-cat (nf-p (nf-poly 1)) "*exp(exp(x) + " (nf-lin) ")"))))
(define (nf-g-loglog)
  (nf-pick (list (nf-cat (nf-rat) "*log(log(" (nf-poly 1) "))")
                 (nf-cat (nf-p (nf-poly 1)) "*log(" (nf-pos) " + log(x))")
                 (nf-cat "log(x)*log(log(x))*" (nf-c)))))
(define (nf-g-exptan)
  (nf-pick (list (nf-cat (nf-rat) "*exp(" (nf-lin) ")*" (nf-sc) "(" (nf-lin) ")")
                 (nf-cat (nf-p (nf-poly 1)) "*exp(" (nf-lin) ")*tan(" (nf-lin) ")")
                 (nf-cat "exp(" (nf-c) "*x)*" (nf-sc) "(x)^2*" (nf-c)))))
(define (nf-g-logtan)
  (nf-pick (list (nf-cat (nf-rat) "*log(" (nf-pos) " + " (nf-sc) "(" (nf-lin) "))")
                 (nf-cat (nf-p (nf-poly 1)) "*log(" (nf-sc) "(x))")
                 (nf-cat (nf-rat) "*" (nf-sc) "(log(" (nf-poly 1) "))")
                 (nf-cat "log(x)*" (nf-sc) "(" (nf-lin) ")*" (nf-c)))))
(define (nf-g-sqrt)
  (nf-pick (list (nf-cat (nf-rat) "*sqrt(" (nf-poly 2) ")")
                 (nf-cat (nf-p (nf-poly 1)) "*sqrt(" (nf-poly 3) ")")
                 (nf-cat (nf-p (nf-poly 1)) "/sqrt(" (nf-poly 2) ")"))))
(define (nf-g-cbrt)
  (nf-pick (list (nf-cat (nf-rat) "*(" (nf-poly (+ 1 (nf-rand 2))) ")^(1/3)")
                 (nf-cat (nf-p (nf-poly 1)) "*(" (nf-poly 2) ")^(2/3)"))))
(define (nf-g-algtr)
  (nf-pick (list (nf-cat (nf-p (nf-poly 1)) "*sqrt(" (nf-pos) " + exp(" (nf-lin) "))")
                 (nf-cat "sqrt(log(" (nf-poly 1) "))*" (nf-rat))
                 (nf-cat "(" (nf-pos) " + exp(x))^(1/3)*" (nf-c))
                 (nf-cat "sqrt(" (nf-pos) " + log(x))*" (nf-p (nf-poly 1))))))
(define (nf-g-mixed)
  (nf-pick (list (nf-cat "sqrt(" (nf-poly 2) ")*log(x)*" (nf-c))
                 (nf-cat "exp(" (nf-lin) ")*sqrt(x + " (nf-pos) ")")
                 (nf-cat "log(x + sqrt(x^2 + " (nf-pos) "))*" (nf-p (nf-poly 1)))
                 (nf-cat "atan(" (nf-lin) ")*" (nf-rat)))))
(define (nf-g-param)
  (nf-pick (list (nf-cat "a*x*exp(b*x)*" (nf-rat))
                 (nf-cat (nf-p (nf-poly 1)) "*log(a*x + b)")
                 (nf-cat "exp(a*x)*" (nf-sc) "(b*x)*" (nf-c))
                 (nf-cat (nf-rat) "*sqrt(a + b*x^2)")
                 (nf-cat "log(a + b*exp(x))*" (nf-p (nf-poly 1))))))
(define (nf-g-xm)
  (nf-pick (list (nf-cat "x^m*exp(" (nf-lin) ")*" (nf-c))
                 (nf-cat "x^m*log(x)*" (nf-p (nf-poly 1)))
                 (nf-cat "(x + a)^m*" (nf-sc) "(x)")
                 (nf-cat "x^(m+1)*" (nf-sc) "(" (nf-lin) ")*" (nf-c))
                 (nf-cat "x^m/(" (nf-pos) " + exp(x))"))))

; составная башня: произведение/сумма G двух трансцендентных типов (exp·log, exp·tan·log, …) — каскад берёт реже,
; и вердикт Риша на ней проверяется по-настоящему
(define (nf-g-combo)
  (let ((g1 ((nf-pick (list nf-g-exp nf-g-log nf-g-tan nf-g-exptan nf-g-logtan))))
        (g2 ((nf-pick (list nf-g-exp nf-g-log nf-g-tan nf-g-loglog nf-g-expexp)))))
    (nf-pick (list (nf-cat (nf-p g1) "*" (nf-p g2)) (nf-cat (nf-p g1) "*" (nf-p g2) " + " (nf-rat))))))

(define nf-types
  (list (list 'exp nf-g-exp) (list 'log nf-g-log) (list 'tan nf-g-tan) (list 'expexp nf-g-expexp)
        (list 'loglog nf-g-loglog) (list 'exptan nf-g-exptan) (list 'logtan nf-g-logtan) (list 'sqrt nf-g-sqrt)
        (list 'cbrt nf-g-cbrt) (list 'algtr nf-g-algtr) (list 'mixed nf-g-mixed) (list 'param nf-g-param)
        (list 'xm nf-g-xm) (list 'combo nf-g-combo)))

; заведомо неэлементарные добавки для смешанных подделок
(define nf-ne-parts '("exp(x^2)" "exp(x)/x" "sin(x)/x" "1/log(x)"))
; чистые неэлементарные (сертификат обязателен); log·sin/log·cos — тот же вид башни, что у eˣ·sin x (ловушка кэша tan-системы)
(define nf-ne-pure '("exp(x^2)" "exp(x)/x" "sin(x)/x" "1/log(x)" "log(x)*sin(x)" "log(x)*cos(x)" "log(x)*sin(2*x)"
                     "exp(x^2)*sin(x)"))
; элементарные классические (∫eᵃˣ·sin bx и т. п.) той же формы башни, что nf-ne-pure, — идут после них (ловушка порядка задач)
(define nf-order-trap '("exp(x)*sin(x)" "exp(x)*cos(x)" "exp(x)*sin(2*x)" "exp(-x)*cos(x)" "x*sin(x)" "exp(x)*sin(x)^2"))
(define (nf-trap-fakes)
  (map2 (lambda (s k) (list (nf-cat "fake-trap-" (to-string k)) 'trap s s)) nf-order-trap (range (length nf-order-trap))))
(define (nf-pure-fakes)
  (map2 (lambda (s k) (list (nf-cat "mix-pure-" (to-string k)) 'pure s s)) nf-ne-pure (range (length nf-ne-pure))))

; подделка: (id тип G-строка f-строка); f = G′ в записи входного языка
(define (nf-fake id type gs)
  (let* ((G (math-read gs)) (f (diff 'x G)))
    (list id type gs (math-show f))))

; (nf-fakes n seed) → n подделок каждого типа: список (id тип G f)
(define (nf-fakes n seed)
  (nf-reset! seed)
  (append-map (lambda (tp)
                (map (lambda (k)
                       (nf-fake (nf-cat "fake-" (to-string (car tp)) "-" (to-string k)) (car tp) ((cadr tp))))
                     (range n)))
              nf-types))

; (nf-mixed-fakes n seed) → смешанные: f = G′ + N по типам exp, log, tan, sqrt (n на тип), N — по кругу
(define (nf-mixed-fakes n seed)
  (nf-reset! seed)
  (let ((ts (filter (lambda (tp) (member? (car tp) '(exp log tan sqrt exptan))) nf-types)))
    (append-map (lambda (tp)
                  (map (lambda (k)
                         (let* ((fk (nf-fake "" (car tp) ((cadr tp))))
                                (N (nth nf-ne-parts (modulo k (length nf-ne-parts)))))
                           (list (nf-cat "mix-" (to-string (car tp)) "-" (to-string k)) (car tp) (caddr fk)
                                 (nf-cat (nf-p (cadddr fk)) " + " N))))
                       (range n)))
                ts)))

; ---------- проверка одной подделки (путь стенда: math-eval "integrate(f, x)") ----------
; → (сертификат? ответ-взят?) ; сертификат — любое условие risch-nonelementary
(define (nf-ne-cond? cs)
  (any? (lambda (c) (and (pair? c) (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary))) cs))
(define (nf-run-one fs secs)
  (let* ((cc (capture-conditions
              (lambda ()
                (try (call-with-time-limit secs (lambda () (math-eval (string-append "integrate(" fs ", x)"))))
                     (lambda (e) (list 'nf-err (error-message e)))))))
         (rr (car cc)) (ne (nf-ne-cond? (cadr cc)))
         (r (and (pair? rr) (equal? (car rr) 'ok) (cadr rr))))
    (list ne (and r (not (contains-sym? r 'integrate)) #t))))

; ---------- вердикт одного Риша (чувствительнее пути стенда: каскад берёт подделку раньше, чем спросит Риша) ----------
; → #t (сертификат) | #f (ответ) | unknown | timeout | err
(define (nf-risch-one fs secs)
  (let ((rr (try (call-with-time-limit secs (lambda () (risch-nonelementary? (math-read fs) 'x)))
                 (lambda (e) 'err))))
    (cond ((equal? rr 'err) 'err)
          ((and (pair? rr) (equal? (car rr) 'ok)) (cadr rr))
          (else 'timeout))))

; печать строк «id<TAB>тип<TAB>G<TAB>f» (research/risch/ne-fuzz-measure.mjs раскладывает их в TSV для драйвера замера)
(define (nf-print-rows fakes)
  (for-each (lambda (fk)
              (display (nf-cat (car fk) "\t" (to-string (cadr fk)) "\t" (caddr fk) "\t" (cadddr fk))) (newline))
            fakes))
