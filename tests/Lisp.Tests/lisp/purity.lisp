; INT.PURE.1: интегратор — чистая функция. Ответ integrate (путём стенда: math-eval "integrate(…, x)") не зависит от того,
; что решалось в процессе раньше: прямой порядок, обратный порядок и «каждая дважды подряд» дают те же ответы.
; Полная проверка (400 задач, свежий процесс против общего) — tools/tests/purity.mjs; отчёт — research/tests/PURITY.md.
; Здесь — 23 дешёвые задачи (≤ 150 мс каждая в свежем процессе): тест ловит НОВЫЕ утечки состояния между задачами.
; Известные утечки (на master ac085321 их нет — 0 расхождений на 400 задачах) заносятся в pur-expected как
; (вход . «кто ломает»), чтобы тест оставался зелёным, пока их чинят; список — вход для починки.

(define pur-inputs
  '("sinh(x)^3/(a*sech(x) + a)"
    "1/((d + e1*x)*(c*d^2 + 2*c*d*e1*x + c*e1^2*x^2)^2)"
    "1/(cot(x) + csc(x))"
    "x^3/(x^4 + 1)^(3/2)"
    "sinh(x)/(1 - cosh(x))^3"
    "(a + b*x^2 + c*x^4)/x"
    "x*(a + b*x^3)^5"
    "1/((a + b*x)*(a*d/b + d*x)^3)"
    "(x^3 + 7*x^2 - 5*x + 5)/((x - 1)^2*(x + 1)^3)"
    "(A + B*x^2)*(b*x^2 + c*x^4)^2/x^12"
    "A + B*sec(c + d*x) + C*sec(c + d*x)^2"
    "sin(a + b*x)^2*sec(a + b*x)^2"
    "(-3*exp((3+4*x)/x)+2*x^3+5*x^2)/x^2"
    "1/3*(x+1)*exp(x)-2*x-2"
    "-15*x^2*log(2)*log(x^3)+(-15*x^2+45)*log(2)"
    "(12*x*log(3)+2*exp(2)^2)/exp(2)^2"
    "(160*x^3 + 30*x^2 - 3*x + 3)/(320*x^4 + 80*x^3 - 12*x^2 + 24*x + 9)"
    "x*sin(x)/cos(x)^3"
    "tan(x)^3*sec(x)^3"
    "x^2*(x^3 + 1)^4"
    "x^2/(x^3-1)^(1/4)"
    "x/(x^2-1)^(1/3)"
    "x^2*(x^3+1)^(2/3)"))

; входы с известной утечкой: (вход . описание); пока пусто
(define pur-expected '())

(define (pur-solve input)
  (conditions-clear)                         ; как хост стенда: канал условий очищается на запросе
  (try (math-eval (string-append "integrate(" input ", x)")) (lambda (e) (list 'pur-error (error-message e)))))

(define (pur-known? input) (assoc input pur-expected))

; список входов, на которых ответы из прохода не совпали с эталоном (первым прямым проходом)
(define (pur-diff ref inputs answers)
  (let loop ((i inputs) (a answers) (r ref) (bad '()))
    (cond ((null? i) (reverse bad))
          ((and (not (equal? (car a) (car r))) (not (pur-known? (car i))))
           (loop (cdr i) (cdr a) (cdr r) (cons (car i) bad)))
          (else (loop (cdr i) (cdr a) (cdr r) bad)))))

; эталон — первый проход (задачи в прямом порядке); прогрев и загрузка правил — до него
(define pur-ref (map pur-solve pur-inputs))

(deftest "purity/1: каждая задача решена (эталонный проход не пуст и без ошибок)"
  (assert-equal (length pur-ref) (length pur-inputs))
  (assert-equal '() (filter (lambda (a) (and (pair? a) (equal? (car a) 'pur-error))) pur-ref)))

(deftest "purity/2: обратный порядок — те же ответы"
  (let* ((rev (reverse pur-inputs))
         (ans (map pur-solve rev)))
    (assert-equal '() (pur-diff (reverse pur-ref) rev ans))))

(deftest "purity/3: каждая задача дважды подряд — второй ответ равен первому и эталону"
  (let ((bad '()))
    (let loop ((i pur-inputs) (r pur-ref))
      (if (pair? i)
          (let* ((a1 (pur-solve (car i))) (a2 (pur-solve (car i))))
            (if (and (not (pur-known? (car i))) (or (not (equal? a1 (car r))) (not (equal? a2 (car r)))))
                (set! bad (cons (car i) bad)))
            (loop (cdr i) (cdr r)))))
    (assert-equal '() bad)))
