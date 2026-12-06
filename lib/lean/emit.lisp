; lean/emit.lisp — генератор .lean для проверки первообразных (шаг LEAN.L1, карточка L1).
; Утверждение точечное: HasDerivAt (fun x : ℝ => F) (f x) x при гипотезах; доказательство —
; структурный терм HasDerivAt по дереву F (комбинаторы .add/.mul/.neg/.div/.pow/.comp) и
; convert … using 1 с равенством производной. Голова вне таблицы §1.3 — ответ (unsupported причина).
; Гипотезы §1.4: условия ответа (conditions) + автоматические по дереву F и f.
(module lean
  (export lean-emit-antiderivative lean-certificate lean-status lean-hash
          lean-results-add lean-results-clear lean-results-count
          lean-head-status
          lean-supported-heads lean-toolchain lean-mathlib))

; Версии Lean и mathlib — пин пары (последняя стабильная, без rc); при смене — qedra-lean/lean-toolchain.
(define lean-toolchain "leanprover/lean4:v4.36.0")
(define lean-mathlib "v4.36.0")

; Головы, которые генератор умеет переводить (таблица §1.3).
; atanh/acosh — «свои» через Real.log (в Mathlib artanh без производной).
(define (lean-supported-heads)
  '(+ * - / ^ sqrt exp log sin cos tan atan asin acos sinh cosh tanh atanh acosh))

; Голова-функция выражения? (символ в голове списка)
(define (lean-call? e) (and (pair? e) (symbol? (car e))))

; ----- нормализация: tan и tanh раскрываются в sin/cos и sinh/cosh (так проще терм HasDerivAt) -----

(define (lean-normalize e)
  (if (not (pair? e))
      e
      (let ((h (car e))
            (args (map lean-normalize (cdr e))))
        (cond ((and (equal? h 'tan) (= (length args) 1))
               (list '/ (list 'sin (car args)) (list 'cos (car args))))
              ((and (equal? h 'tanh) (= (length args) 1))
               (list '/ (list 'sinh (car args)) (list 'cosh (car args))))
              (else (cons h args))))))

; ----- поиск неподдерживаемой головы; #f — можно переводить -----

(define (lean-bad-head e)
  (cond ((number? e) (if (equal? (type-of e) 'float) 'float #f))
        ((symbol? e)
         ; мнимая единица и прочие служебные имена с «%» в Lean не переводятся
         (cond ((member? e '(inf unknown)) e)
               ((string-contains? (symbol->string e) "%") e)
               (else #f)))
        ((not (pair? e)) 'value)
        ((not (member? (car e) (lean-supported-heads))) (car e))
        ((equal? (car e) '^)
         ; показатель проверили — но основание тоже надо смотреть (в нём может быть %i или e1)
         (let ((n (if (>= (length e) 3) (caddr e) #f)))
           (cond ((and (number? n) (integer? n)) (lean-bad-head (cadr e)))
                 ((and (number? n) (rational-number? n)) (lean-bad-head (cadr e)))
                 (else 'symbolic-exponent))))
        (else (let loop ((xs (cdr e)))
                (if (null? xs) #f
                    (let ((b (lean-bad-head (car xs))))
                      (if b b (loop (cdr xs)))))))))

(define (lean-unsupported-reason b)
  (cond ((equal? b 'float) "вещественная константа (не рациональная)")
        ((equal? b 'symbolic-exponent) "символьный показатель степени")
        ((equal? b 'value) "невыражение в ответе")
        (else (string-append "голова " (symbol->string b)))))

; ----- перевод выражений в Lean (все составные — в скобках: приоритетов не боимся) -----

(define (lean-join xs sep)
  (if (null? xs)
      ""
      (if (null? (cdr xs))
          (car xs)
          (let loop ((acc (car xs)) (rest (cdr xs)))
            (if (null? rest)
                acc
                (loop (string-append acc sep (car rest)) (cdr rest)))))))

(define (lean-number-lit n)
  (cond ((integer? n) (string-append "(" (number->string n) " : ℝ)"))
        ((equal? (type-of n) 'rational)
         (let ((parts (string-split (number->string n) "/")))
           (if (= (length parts) 2)
               (string-append "((" (car parts) " : ℝ) / (" (cadr parts) " : ℝ))")
               (string-append "(" (number->string n) " : ℝ)"))))
        (else (string-append "(" (number->string n) " : ℝ)"))))

; точное значение постоянного подвыражения: -3 приходит как (- 0 3), 1/2 — как (/ 1 2);
; #f — не константа (или значение float). Свёртка нужна печати: ((0 : ℝ) - (3 : ℝ))
; в терме-свидетеле повторяется десятки раз и распухает до десятков килобайт.
(define (lean-const-pow b n)
  (cond ((and (< n 0) (equal? b 0)) #f)
        ((< n 0) (/ 1 (lean-const-pow b (- n))))
        (else (let loop ((k n) (acc 1))
                (if (= k 0) acc (loop (- k 1) (* acc b)))))))

(define (lean-const-value e)
  (cond ((number? e) (if (equal? (type-of e) 'float) #f e))
        ((not (pair? e)) #f)
        ((equal? (car e) '+)
         (let loop ((xs (cdr e)) (acc 0))
           (if (null? xs) acc
               (let ((a (lean-const-value (car xs))))
                 (if a (loop (cdr xs) (+ acc a)) #f)))))
        ((equal? (car e) '*)
         (let loop ((xs (cdr e)) (acc 1))
           (if (null? xs) acc
               (let ((a (lean-const-value (car xs))))
                 (if a (loop (cdr xs) (* acc a)) #f)))))
        ((and (equal? (car e) '-) (= (length e) 2))
         (let ((a (lean-const-value (cadr e)))) (if a (- a) #f)))
        ((and (equal? (car e) '-) (= (length e) 3))
         (let ((a (lean-const-value (cadr e))) (b (lean-const-value (caddr e))))
           (if (and a b) (- a b) #f)))
        ((equal? (car e) '/)
         (let loop ((acc (lean-const-value (cadr e))) (rest (cddr e)))
           (cond ((not acc) #f)
                 ((null? rest) acc)
                 (else (let ((b (lean-const-value (car rest))))
                         (if (and b (not (equal? b 0))) (loop (/ acc b) (cdr rest)) #f))))))
        ((and (equal? (car e) '^) (= (length e) 3) (integer? (caddr e)))
         (let ((b (lean-const-value (cadr e))) (n (caddr e)))
           (if b (lean-const-pow b n) #f)))
        (else #f)))

(define (lean-expr e)
  (cond ((number? e) (lean-number-lit e))
        ; постоянное подвыражение печатаем одним литералом, а не вложенной арифметикой
        ((and (pair? e) (lean-const-value e)) (lean-number-lit (lean-const-value e)))
        ((symbol? e)
         (cond ((equal? e 'pi) "Real.pi")
               (else (symbol->string e))))
        ((pair? e)
         (let ((h (car e)) (args (map lean-expr (cdr e))))
           (cond ((equal? h '+) (string-append "(" (lean-join args " + ") ")"))
                 ((equal? h '*) (string-append "(" (lean-join args " * ") ")"))
                 ((equal? h '-) (if (= (length args) 1)
                                    (string-append "(-" (car args) ")")
                                    (string-append "(" (lean-join args " - ") ")")))
                 ((equal? h '/) (string-append "(" (lean-join args " / ") ")"))
                 ((equal? h '^)
                  ; (b^p)^n при целом n и рациональном p даёт b^(p*n) — снимает ((a^(1/2))^2)
                  (if (and (pair? (cadr e)) (equal? (car (cadr e)) '^)
                           (integer? (caddr e)) (number? (caddr (cadr e)))
                           (not (integer? (caddr (cadr e)))))
                      (lean-power (car args) (* (caddr (cadr e)) (caddr e)))
                      (lean-power (car args) (caddr e))))
                 ((equal? h 'sqrt) (lean-power (car args) 1/2))
                 ((equal? h 'exp) (string-append "Real.exp (" (car args) ")"))
                 ((equal? h 'log) (string-append "Real.log (" (car args) ")"))
                 ((equal? h 'sin) (string-append "Real.sin (" (car args) ")"))
                 ((equal? h 'cos) (string-append "Real.cos (" (car args) ")"))
                 ((equal? h 'tan) (string-append "Real.tan (" (car args) ")"))
                 ((equal? h 'atan) (string-append "Real.arctan (" (car args) ")"))
                 ((equal? h 'asin) (string-append "Real.arcsin (" (car args) ")"))
                 ((equal? h 'acos) (string-append "Real.arccos (" (car args) ")"))
                 ((equal? h 'sinh) (string-append "Real.sinh (" (car args) ")"))
                 ((equal? h 'cosh) (string-append "Real.cosh (" (car args) ")"))
                 ((equal? h 'tanh) (string-append "Real.tanh (" (car args) ")"))
                 ((equal? h 'atanh) (string-append "qedra_artanh (" (car args) ")"))
                 ((equal? h 'acosh) (string-append "qedra_acosh (" (car args) ")"))
                 (else (string-append "(" (symbol->string h) " " (lean-join args " ") ")")))))
        (else "0")))

; (^ a n): n ≥ 0 — x ^ n; n < 0 — a⁻¹ ^ |n|; дробный — rpow с вещественным показателем
(define (lean-power base n)
  (cond ((and (integer? n) (= n 0)) "(1 : ℝ)")
        ((and (integer? n) (= n 1)) base)
        ((and (integer? n) (> n 0))
         (string-append "(" base " ^ " (number->string n) ")"))
        ((and (integer? n) (< n 0))
         ; скобки вокруг base обязательны: «Real.cos (x)⁻¹» Lean читает как «cos (x⁻¹)»
         (let ((k (- n)))
           (if (= k 1)
               (string-append "((" base ")⁻¹)")
               (string-append "(((" base ")⁻¹) ^ " (number->string k) ")"))))
        (else (string-append "(" base " ^ " (lean-number-lit n) ")"))))

; ----- страж пустых теорем (L4): есть ли x, при котором все гипотезы выполнены -----
; Несовместные гипотезы делают «passed» бессмысленным, поэтому рядом с каждой теоремой
; печатается example : ∃ x, h1 ∧ … ∧ hn, свидетель — точка, найденная численно здесь.

; численное значение дерева при x = v; #f — посчитать нельзя
(define (lean-num-eval e x v)
  (cond ((number? e) e)
        ((equal? e x) v)
        ((not (pair? e)) #f)
        ((equal? (car e) '+)
         (let loop ((xs (cdr e)) (acc 0))
           (if (null? xs) acc
               (let ((a (lean-num-eval (car xs) x v)))
                 (if a (loop (cdr xs) (+ acc a)) #f)))))
        ((equal? (car e) '*)
         (let loop ((xs (cdr e)) (acc 1))
           (if (null? xs) acc
               (let ((a (lean-num-eval (car xs) x v)))
                 (if a (loop (cdr xs) (* acc a)) #f)))))
        ((equal? (car e) '-)
         (if (null? (cddr e))
             (let ((a (lean-num-eval (cadr e) x v))) (if a (- a) #f))
             (let ((a (lean-num-eval (cadr e) x v)) (b (lean-num-eval (caddr e) x v)))
               (if (and a b) (- a b) #f))))
        ((equal? (car e) '/)
         (let ((a (lean-num-eval (cadr e) x v)) (b (lean-num-eval (caddr e) x v)))
           (if (and a b (not (equal? b 0))) (/ a b) #f)))
        ((equal? (car e) '^)
         (let ((a (lean-num-eval (cadr e) x v)) (p (caddr e)))
           (cond ((or (not a) (not (number? p))) #f)
                 ((and (integer? p) (not (< p 0)))
                  (let loop ((k p) (acc 1))
                    (if (equal? k 0) acc (loop (- k 1) (* acc a)))))
                 ; дробная степень считается через exp/log — так получаем float, а не алгебраическое число
                 ((and (number? a) (> (* 1.0 a) 0)) (exp (* (* 1.0 p) (log (* 1.0 a)))))
                 (else #f))))
        ((equal? (car e) 'cos) (let ((a (lean-num-eval (cadr e) x v))) (if a (cos a) #f)))
        ((equal? (car e) 'sin) (let ((a (lean-num-eval (cadr e) x v))) (if a (sin a) #f)))
        ((equal? (car e) 'tan) (let ((a (lean-num-eval (cadr e) x v))) (if a (tan a) #f)))
        ((equal? (car e) 'exp) (let ((a (lean-num-eval (cadr e) x v))) (if a (exp a) #f)))
        ; Real.log в Lean определён и при отрицательном аргументе (log|x|) — свидетель ищем так же
        ((equal? (car e) 'log)
         (let ((a (lean-num-eval (cadr e) x v))) (if (and a (not (= a 0))) (log (abs (* 1.0 a))) #f)))
        ; sqrt и гиперболические — через exp/log и явные формулы, чтобы получить float
        ((equal? (car e) 'sqrt)
         (let ((a (lean-num-eval (cadr e) x v))) (if (and a (> (* 1.0 a) 0)) (exp (* 0.5 (log (* 1.0 a)))) #f)))
        ((equal? (car e) 'sinh)
         (let ((a (lean-num-eval (cadr e) x v))) (if a (/ (- (exp a) (exp (- a))) 2.0) #f)))
        ((equal? (car e) 'cosh)
         (let ((a (lean-num-eval (cadr e) x v))) (if a (/ (+ (exp a) (exp (- a))) 2.0) #f)))
        ((equal? (car e) 'tanh)
         (let ((a (lean-num-eval (cadr e) x v)))
           (if a (let ((e2 (exp (* 2.0 a)))) (/ (- e2 1.0) (+ e2 1.0))) #f)))
        (else #f)))

; гипотеза выполнена при x = v — с запасом от нуля, чтобы свидетель проходил norm_num
(define (lean-hyp-holds? key x v)
  (let ((op (car key)))
    (cond ((equal? op '>)                                   ; ключ (list '> c u) — это «c < u»
           (let ((c (lean-num-eval (cadr key) x v)) (a (lean-num-eval (caddr key) x v)))
             (and c a (> (* 1.0 (- a c)) 1e-6))))
          ((equal? op '!=)
           (let ((a (lean-num-eval (cadr key) x v)))
             (and a (> (abs (* 1.0 a)) 1e-6))))
          ((equal? op 'in)                                  ; -1 < u < 1
           (let ((a (lean-num-eval (cadr key) x v)))
             (and a (> (* 1.0 a) -0.999999) (< (* 1.0 a) 0.999999))))
          (else #f))))

(define lean-vacuity-candidates (list 0 1 2 -1 3 -2 4 -3 5))

(define (lean-hyps-hold? hyps x v)
  (cond ((null? hyps) #t)
        ((lean-hyp-holds? (car (car hyps)) x v) (lean-hyps-hold? (cdr hyps) x v))
        (else #f)))

(define (lean-vacuity-point hyps x)
  (let loop ((cs lean-vacuity-candidates))
    (cond ((null? cs) #f)
          ((lean-hyps-hold? hyps x (car cs)) (car cs))
          (else (loop (cdr cs))))))
; пример «гипотезы совместны»; точка не нашлась — пример заведомо ложный, статус будет vacuous?
(define (lean-vacuity-example id hyps x)
  (if (null? hyps)
      ""
      (let ((point (lean-vacuity-point hyps x)))
        (if (not point)
            (string-append
             "-- vacuous-check: " id " — точка не найдена\n"
             "example : (0 : ℝ) = 1 := by norm_num\n\n")
            (let ((body (let loop ((hs hyps) (acc ""))
                          (if (null? hs) acc
                              (loop (cdr hs) (string-append acc (if (equal? acc "") "" " ∧ ")
                                                            "(" (cadr (car hs)) ")")))))
                  (holes (let loop ((hs hyps) (acc ""))
                           (if (null? hs) acc
                               (loop (cdr hs) (string-append acc (if (equal? acc "") "" ", ") "?_"))))))
              (string-append
               "-- vacuous-check: " id " (x = " (number->string point) ")\n"
               "example : ∃ x : ℝ, " body " := by\n"
               "  refine ⟨" (number->string point) ", " holes "⟩ <;> first\n"
               ; positivity доказывает «0 < P», а цель обычно «P ≠ 0» — связываем через ne_of_gt
               "    | (exact ne_of_gt (by positivity); done)\n"
               "    | (exact ne_of_lt (by positivity); done)\n"
               "    | (norm_num; done)\n"
               "    | (positivity; done)\n"
               ; свёрнутые нули (0^2 и т. п.) мешают positivity — сначала norm_num
               "    | (norm_num; positivity; done)\n"
               ; log от отрицательного числа Lean считает как log|x|
               "    | (simp only [Real.log_neg_eq_log]; norm_num; positivity; done)\n"
               "    | (exact Real.log_pos (by norm_num); done)\n"
               "    | (exact Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num); done)\n"
               "    | (constructor <;> norm_num; done)\n\n"))))))

; ----- гипотезы §1.4 -----

(define (lean-pos-type u) (string-append "0 < " (lean-expr u)))
(define (lean-ne-type u) (string-append (lean-expr u) " ≠ 0"))
; ключ (list '> c u) — это «c < u» (для acosh — «1 < u»)
(define (lean-gt-type c u) (string-append (lean-expr c) " < " (lean-expr u)))
(define (lean-gt-proof c u hyps)
  (let ((p (lean-hyp-name (list '> c u) hyps)))
    (if p p "(by linarith)")))
(define (lean-interval-type u)
  (string-append "-1 < " (lean-expr u) " ∧ " (lean-expr u) " < 1"))

(define (lean-hyp-present? key hyps)
  (cond ((null? hyps) #f)
        ((equal? (car (car hyps)) key) #t)
        (else (lean-hyp-present? key (cdr hyps)))))

; гипотеза — (ключ тип); ключ сравнивается equal?, порядок сохраняется
(define (lean-add-hyp key type hyps)
  (if (lean-hyp-present? key hyps) hyps (append hyps (list (list key type)))))

; имя гипотезы по ключу: h1, h2, …
; гипотеза с тем же значением, но другим деревом (a*x^3 + b против b + a*x^3):
; ключ сравнивается семантически, только когда оба выражения составные
; выражение из ключа гипотезы: у (!= u 0) это (cadr k), у (> 0 u) и (> 1 u) — (caddr k)
(define (lean-key-expr k)
  (let ((a (if (>= (length k) 2) (cadr k) #f))
        (b (if (>= (length k) 3) (caddr k) #f)))
    (cond ((pair? a) a) ((pair? b) b) (else #f))))

; гипотеза с тем же значением, но другим деревом (a*x^3 + b против b + a*x^3)
(define (lean-hyp-name-same key hyps)
  (let ((u (lean-key-expr key)))
    (if (not (pair? u))
        #f
        (let loop ((i 1) (hs hyps))
          (cond ((null? hs) #f)
                (else
                 (let* ((k (car (car hs))) (v (if (pair? k) (lean-key-expr k) #f)))
                   (if (and (pair? k) (equal? (car k) (car key)) v (lean-same-expr? v u))
                       (string-append "h" (number->string i))
                       (loop (+ i 1) (cdr hs))))))))))

(define (lean-hyp-name key hyps)
  (let loop ((i 1) (hs hyps))
    (cond ((null? hs) (lean-hyp-name-same key hyps))
          ((equal? (car (car hs)) key) (string-append "h" (number->string i)))
          (else (loop (+ i 1) (cdr hs))))))

; доказательство u ≠ 0 по структуре: произведение, степень, дробная степень с известным 0 < основание,
; корень, минус. Это то, что не умеет positivity: «6·(5x²−7x) ≠ 0» и «(c + d·x)^(1/2) ≠ 0» при 0 < c + d·x.
; Терм собирается «по значению» (a * b, x ^ 2), а Lean в обязательствах `.div`/`.comp` ждёт функцию
; ((fun x => a) * id) x, поэтому обёртка lean-ne-proof разворачивает применение по точкам.
(define (lean-ne-raw u hyps)
  (let ((direct (lean-hyp-name (list '!= u 0) hyps))
        (pos (lean-hyp-name (list '> 0 u) hyps)))
    (cond (direct direct)
          (pos (string-append "(ne_of_gt " pos ")"))
          ((not (pair? u)) "(by positivity)")
          ((equal? (car u) '*)
           ; раскрытие произведения — слева направо: goal у Lean «5 * x * (x + rexp x)»,
           ; вложенный mul_ne_zero справа дал бы «5 * (x * (x + rexp x))»
           (let ((fs (cdr u)))
             (if (null? fs) "(by positivity)"
                 (let loop ((acc (lean-ne-raw (car fs) hyps)) (rest (cdr fs)))
                   (if (null? rest) acc
                       (loop (string-append "(mul_ne_zero " acc " " (lean-ne-raw (car rest) hyps) ")")
                             (cdr rest)))))))
          ((equal? (car u) '^)
           (let ((b (cadr u)) (n (caddr u)))
             (cond ((and (integer? n) (> n 0))
                    (string-append "(pow_ne_zero " (number->string n) " " (lean-ne-raw b hyps) ")"))
                   ((and (number? n) (not (integer? n)))
                    (string-append "(ne_of_gt (Real.rpow_pos_of_pos " (lean-pos-proof b hyps) " "
                                   (lean-number-lit n) "))"))
                   (else "(by positivity)"))))
          ((equal? (car u) 'sqrt)
           (string-append "(ne_of_gt (Real.sqrt_pos.mpr " (lean-pos-proof (cadr u) hyps) "))"))
          ((and (equal? (car u) '-) (= (length (cdr u)) 1))
           (string-append "(neg_ne_zero.mpr " (lean-ne-raw (cadr u) hyps) ")"))
          (else "(by positivity)"))))

; значение → функция: «√(a+b·x) ≠ 0» обязательство `.div` ждёт как «(√ ∘ ((fun x => a) + (fun x => b)·id)) x ≠ 0».
; У rpow/sqrt обязательство другое — про ЗНАЧЕНИЕ в точке (Real.hasDerivAt_rpow_const (x := u)),
; поэтому там lean-ne-raw: обёртка simpa [Pi…] гоняет whnf по всему выражению (у blake_1716
; шаг hst1 съедал все 50 000 тактов).
(define (lean-ne-proof u hyps)
  (let ((raw (lean-ne-raw u hyps)))
    (if (equal? raw "(by positivity)")
        raw
        (string-append "(by simpa only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply,"
                       " Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, id_eq, Function.comp_apply]"
                       " using " raw ")"))))

(define (lean-pos-proof u hyps)
  (let ((p (lean-hyp-name (list '> 0 u) hyps)))
    (if p p "(by positivity)")))

(define (lean-interval-proof u hyps)
  (let ((p (lean-hyp-name (list 'in u) hyps)))
    (if p p "(by constructor <;> linarith)")))

; arcsin/arccos в mathlib требуют по отдельности u ≠ -1 и u ≠ 1; берём из гипотезы-конъюнкции
(define (lean-interval-ne-proofs u hyps)
  (let ((p (lean-hyp-name (list 'in u) hyps)))
    (if p (string-append "(ne_of_gt " p ".1) (ne_of_lt " p ".2)")
        "(by constructor <;> linarith) (by constructor <;> linarith)")))

; знаменатель-произведение даёт u ≠ 0 по каждому множителю: этого требует field_simp
; (из «x · (x²−1)^(1/2) ≠ 0» иначе не вывести «x ≠ 0»)
(define (lean-add-ne-hyps u hyps)
  (if (and (pair? u) (equal? (car u) '*))
      (let loop ((xs (cdr u)) (hs hyps))
        (if (null? xs) hs
            (loop (cdr xs) (lean-add-ne-hyps (car xs) hs))))
      (lean-add-hyp (list '!= u 0) (lean-ne-type u) hyps)))

; автоматические гипотезы по дереву: знаменатель, log/sqrt/rpow, asin/acos
(define (lean-collect-hyps e x hyps)
  (cond ((or (not (pair? e)) (null? e)) hyps)
        ((equal? (car e) '/)
         (let ((num (cadr e)) (den (caddr e)))
           (lean-collect-hyps num x
             (lean-collect-hyps den x
               (lean-add-ne-hyps den hyps)))))
        ((equal? (car e) '^)
         (let ((b (cadr e)) (n (caddr e)))
           (let ((h1 (lean-collect-hyps b x hyps)))
             (cond ((and (integer? n) (< n 0))
                    (lean-add-hyp (list '!= b 0) (lean-ne-type b) h1))
                   ((and (number? n) (rational-number? n) (not (integer? n)))
                    (lean-add-hyp (list '> 0 b) (lean-pos-type b) h1))
                   (else h1)))))
        ((equal? (car e) 'sqrt)
         (lean-collect-hyps (cadr e) x
           (lean-add-hyp (list '> 0 (cadr e)) (lean-pos-type (cadr e)) hyps)))
        ((equal? (car e) 'log)
         (lean-collect-hyps (cadr e) x
           (lean-add-hyp (list '!= (cadr e) 0) (lean-ne-type (cadr e)) hyps)))
        ; artanh по определению — log((1+u)/(1−u))/2: нужны оба знаменателя
        ((equal? (car e) 'atanh)
         (let ((u (cadr e)))
           (lean-collect-hyps u x
             (lean-add-hyp (list '!= (list '+ 1 u) 0) (lean-ne-type (list '+ 1 u))
               (lean-add-hyp (list '!= (list '- 1 u) 0) (lean-ne-type (list '- 1 u)) hyps)))))
        ; acosh = log(u + √(u²−1)) определён при 1 < u
        ((equal? (car e) 'acosh)
         (lean-collect-hyps (cadr e) x
           (lean-add-hyp (list '> 1 (cadr e)) (lean-gt-type 1 (cadr e)) hyps)))
        ((member? (car e) '(asin acos))
         (lean-collect-hyps (cadr e) x
           (lean-add-hyp (list 'in (cadr e)) (lean-interval-type (cadr e)) hyps)))
        (else (let loop ((xs (cdr e)) (hs hyps))
                (if (null? xs) hs
                    (loop (cdr xs) (lean-collect-hyps (car xs) x hs)))))))

; ----- условия ответа (conditions) → ключ+тип -----

; (conditions) отдаёт пары (условие "причина"); принимаем и голое условие
(define (lean-cond-core c)
  (if (and (pair? c) (= (length c) 2) (equal? (type-of (cadr c)) 'string))
      (car c)
      c))

; ключ нормируется так, чтобы (плюс u 0) и (больше 0 u) давали один ключ (упрощение сравнений с нулём)
(define (lean-zero? e) (and (number? e) (equal? e 0)))

(define (lean-cmp-key op a b)
  (cond ((and (member? op '(> >=)) (lean-zero? b)) (list op 0 a))
        ((and (member? op '(< <=)) (lean-zero? a))
         (list (if (equal? op '<) '> '>=) 0 b))
        (else (list op a b))))

(define (lean-cmp-type op a b)
  (cond ((and (member? op '(> >=)) (lean-zero? b))
         (string-append "0 " (if (equal? op '>) "< " "≤ ") (lean-expr a)))
        ((and (member? op '(< <=)) (lean-zero? a))
         (string-append "0 " (if (equal? op '<) "< " "≤ ") (lean-expr b)))
        (else (string-append (lean-expr a) " "
                             (cond ((equal? op '>) ">") ((equal? op '>=) "≥")
                                   ((equal? op '<) "<") (else "≤"))
                             " " (lean-expr b)))))

(define (lean-cond-entry c)
  (cond ((not (pair? c)) #f)
        ((member? (car c) '(> >= < <=))
         (let ((k (lean-cmp-key (car c) (cadr c) (caddr c))))
           (list k (lean-cmp-type (car c) (cadr c) (caddr c)))))
        ((member? (car c) '(= != /=))
         (let ((op (if (equal? (car c) '=) '= '!=)))
           (list (list op (cadr c) (caddr c))
                 (string-append (lean-expr (cadr c)) (if (equal? op '=) " = " " ≠ ") (lean-expr (caddr c))))))
        ((and (equal? (car c) 'not) (pair? (cadr c)) (equal? (car (cadr c)) '=))
         (list (list '!= (cadr (cadr c)) (caddr (cadr c)))
               (string-append (lean-expr (cadr (cadr c))) " ≠ " (lean-expr (caddr (cadr c))))))
        ((equal? (car c) 'positive) (list (list '> 0 (cadr c)) (lean-pos-type (cadr c))))
        ((equal? (car c) 'negative) (list (list '< 0 (cadr c)) (lean-neg-type (cadr c))))
        ((and (equal? (car c) 'and) (>= (length c) 2))
         (let ((entries (map lean-cond-entry (cdr c))))
           (if (any? (lambda (e) (not e)) entries)
               #f
               (list (cons 'and (map car entries))
                     (lean-join (map cadr entries) " ∧ ")))))
        ((and (equal? (car c) 'or) (>= (length c) 2))
         (let ((entries (map lean-cond-entry (cdr c))))
           (if (any? (lambda (e) (not e)) entries)
               #f
               (list (cons 'or (map car entries))
                     (lean-join (map cadr entries) " ∨ ")))))
        (else #f)))

(define (lean-neg-type u) (string-append (lean-expr u) " < 0"))

; разбор списка условий; (ok гипотезы) либо (unsupported причина)
(define (lean-conditions-entries cs hyps)
  (cond ((null? cs) (list 'ok hyps))
        (else
         (let ((c (lean-cond-core (car cs))))
           (if (null? c)
               (lean-conditions-entries (cdr cs) hyps)
               (let ((entry (lean-cond-entry c)))
                 (if entry
                     (lean-conditions-entries (cdr cs) (lean-add-hyp (car entry) (cadr entry) hyps))
                     (list 'unsupported (string-append "условие не переводится: " (to-string c))))))))))

(define (lean-list-of-conditions conditions)
  (cond ((null? conditions) '())
        ((pair? conditions) conditions)
        (else (list conditions))))

; ----- свободные параметры теоремы -----

(define (lean-add-var s vars)
  (if (or (equal? s 'x) (equal? s 'pi) (member? s vars)) vars (append vars (list s))))

(define (lean-collect-vars e vars)
  (cond ((symbol? e) (lean-add-var e vars))
        ((pair? e)
         (let loop ((xs (cdr e)) (vs vars))
           (if (null? xs) vs (loop (cdr xs) (lean-collect-vars (car xs) vs)))))
        (else vars)))

; ----- структурный терм HasDerivAt по дереву F -----

(define (lean-deriv-sum args x hyps)
  (cond ((null? args) "(hasDerivAt_const (x := x) (c := 0))")
        ((null? (cdr args)) (lean-deriv-term (car args) x hyps))
        (else (let loop ((acc (lean-deriv-term (car args) x hyps)) (rest (cdr args)))
                (if (null? rest) acc
                    (loop (string-append "(" acc ").add (" (lean-deriv-term (car rest) x hyps) ")")
                          (cdr rest)))))))

(define (lean-deriv-prod args x hyps)
  (cond ((null? args) "(hasDerivAt_const (x := x) (c := 1))")
        ((null? (cdr args)) (lean-deriv-term (car args) x hyps))
        (else (let loop ((acc (lean-deriv-term (car args) x hyps)) (rest (cdr args)))
                (if (null? rest) acc
                    (loop (string-append "(" acc ").mul (" (lean-deriv-term (car rest) x hyps) ")")
                          (cdr rest)))))))

; композиция нужна только когда аргумент — не сам x: иначе в терме остаётся f ∘ id.
; Производную аргумента строим ЦЕЛИКОМ без вынесения шагов: .comp знает функцию g только
; в точке g x, и имя из have (этаформа HDiv.hDiv …) с ожидаемым типом не унифицируется
; (проверено на hebisch 5251: сначала на самом .comp, затем на .div внутри аргумента).
(define lean-deriv-inline 0)

(define (lean-unary arg x hyps proof)
  (if (equal? arg 'x)
      proof
      (let ((t (begin
                 (set! lean-deriv-inline (+ lean-deriv-inline 1))
                 (let ((r (lean-deriv-term-raw arg x hyps)))
                   (set! lean-deriv-inline (- lean-deriv-inline 1))
                   r))))
        (string-append "(" proof ").comp x (" t ")"))))

(define (lean-deriv-term-raw e x hyps)
  (cond
    ((not (contains-sym? e x)) (string-append "(hasDerivAt_const (x := x) (c := " (lean-expr e) "))"))
    ((equal? e x) "(hasDerivAt_id x)")
    ((equal? (car e) '+) (lean-deriv-sum (cdr e) x hyps))
    ((equal? (car e) '*) (lean-deriv-prod (cdr e) x hyps))
    ((equal? (car e) '-)
     (if (= (length (cdr e)) 1)
         (string-append "(" (lean-deriv-term (cadr e) x hyps) ").neg")
         (string-append "((" (lean-deriv-term (cadr e) x hyps) ").sub ("
                        (lean-deriv-term (caddr e) x hyps) "))")))
    ((equal? (car e) '/)
     (string-append "((" (lean-deriv-term (cadr e) x hyps) ").div ("
                    (lean-deriv-term (caddr e) x hyps) ") "
                    (lean-ne-proof (caddr e) hyps) ")"))
    ((equal? (car e) '^)
     (let ((b (cadr e)) (n (caddr e)))
       (cond ((and (integer? n) (= n 0)) "(hasDerivAt_const (x := x) (c := 1))")
             ((and (integer? n) (= n 1)) (lean-deriv-term b x hyps))
             ((and (integer? n) (> n 0))
              (string-append "((" (lean-deriv-term b x hyps) ").pow " (number->string n) ")"))
             ((and (integer? n) (= n -1))
              (string-append "((" (lean-deriv-term b x hyps) ").inv " (lean-ne-proof b hyps) ")"))
             ((and (integer? n) (< n 0))
              (string-append "(((" (lean-deriv-term b x hyps) ").inv "
                             (lean-ne-proof b hyps) ").pow " (number->string (- n)) ")"))
             (else
              (lean-unary b x hyps
                          (string-append "(Real.hasDerivAt_rpow_const (x := " (lean-expr b)
                                         ") (p := " (lean-number-lit n) ") (Or.inl "
                                         (lean-ne-raw b hyps) "))"))))))
    ; √u печатается как u^(1/2), поэтому и производную берём rpow-леммой:
    ; Real.hasDerivAt_sqrt даёт функцию Real.sqrt, и `.div`/`.comp` не сходятся с печатью
    ((equal? (car e) 'sqrt)
     (lean-unary (cadr e) x hyps
                 (string-append "(Real.hasDerivAt_rpow_const (x := " (lean-expr (cadr e))
                                ") (p := " (lean-number-lit 1/2) ") (Or.inl "
                                (lean-ne-raw (cadr e) hyps) "))")))
    ((equal? (car e) 'exp)
     (lean-unary (cadr e) x hyps
                 (string-append "(Real.hasDerivAt_exp (" (lean-expr (cadr e)) "))")))
    ((equal? (car e) 'log)
     (lean-unary (cadr e) x hyps
                 (string-append "(Real.hasDerivAt_log " (lean-ne-proof (cadr e) hyps) ")")))
    ((equal? (car e) 'sin)
     (lean-unary (cadr e) x hyps
                 (string-append "(Real.hasDerivAt_sin (" (lean-expr (cadr e)) "))")))
    ((equal? (car e) 'cos)
     (lean-unary (cadr e) x hyps
                 (string-append "(Real.hasDerivAt_cos (" (lean-expr (cadr e)) "))")))
    ((equal? (car e) 'atan)
     (lean-unary (cadr e) x hyps
                 (string-append "(Real.hasDerivAt_arctan (" (lean-expr (cadr e)) "))")))
    ((equal? (car e) 'asin)
     (lean-unary (cadr e) x hyps
                 (string-append "(Real.hasDerivAt_arcsin "
                                (lean-interval-ne-proofs (cadr e) hyps) ")")))
    ((equal? (car e) 'acos)
     (lean-unary (cadr e) x hyps
                 (string-append "(Real.hasDerivAt_arccos "
                                (lean-interval-ne-proofs (cadr e) hyps) ")")))
    ((equal? (car e) 'sinh)
     (lean-unary (cadr e) x hyps
                 (string-append "(Real.hasDerivAt_sinh (" (lean-expr (cadr e)) "))")))
    ((equal? (car e) 'cosh)
     (lean-unary (cadr e) x hyps
                 (string-append "(Real.hasDerivAt_cosh (" (lean-expr (cadr e)) "))")))
    ; artanh/acosh — свои леммы через Real.log (см. lean-helper-lemmas)
    ((equal? (car e) 'atanh)
     (lean-unary (cadr e) x hyps
                 (string-append "(qedra_hasDerivAt_atanh (" (lean-expr (cadr e)) ") ("
                                (lean-ne-proof (list '+ 1 (cadr e)) hyps) ") ("
                                (lean-ne-proof (list '- 1 (cadr e)) hyps) "))")))
    ((equal? (car e) 'acosh)
     (lean-unary (cadr e) x hyps
                 (string-append "(qedra_hasDerivAt_acosh (" (lean-expr (cadr e)) ") ("
                                (lean-gt-proof 1 (cadr e) hyps) "))")))
    (else "(hasDerivAt_const (x := x) (c := 0))")))

; ----- пошаговый терм-свидетель -----
; Один вложенный терм .mul/.comp на 21 КБ упирается в isDefEq (timeout на одном терме).
; Поэтому каждый подтерм длиннее порога выносим в отдельный have и дальше ссылаемся по имени:
; в шаге остаются только имена детей и собственные литералы. Порог 250 символов держит
; каждый have в сотнях байт, а не в килобайтах.
; Шаги запоминаются парами (имя терм) и повторно не печатаются: у ответов с одинаковыми
; ветвями (у blake_1716 четыре arctan-композиции, две пары совпадают) один и тот же терм
; стоил 2,5 с элаборации на каждое повторение.
(define lean-deriv-steps '())
(define lean-deriv-counter 0)

(define (lean-deriv-step-reset!)
  (set! lean-deriv-steps '())
  (set! lean-deriv-counter 0)
  (set! lean-deriv-inline 0))

(define (lean-deriv-step-lookup term)
  (let loop ((xs lean-deriv-steps))
    (cond ((null? xs) #f)
          ((equal? (cadr (car xs)) term) (car (car xs)))
          (else (loop (cdr xs))))))

(define (lean-deriv-step term)
  (let ((same (lean-deriv-step-lookup term)))
    (cond (same same)
          ((< (string-length term) 250) term)
          (else
           (set! lean-deriv-counter (+ lean-deriv-counter 1))
           (let ((n (string-append "hst" (number->string lean-deriv-counter))))
             ; хвост строки `have <имя> <хвост>`: «:= терм» либо объявление с типом
             (set! lean-deriv-steps (cons (list n (string-append ":= " term)) lean-deriv-steps))
             n)))))

; ----- лямбда-форма узла (LEAN.CLASS, шаг 3.1) -----
; Правила Mathlib дают point-free комбинации ((fun x => 1/6) * (f ∘ g)), а формулировка теоремы —
; лямбду ответа; мост `change` между ними идёт через проекции структур по всему терму и на больших
; теоремах упирается в whnf (замер: 60 с против 23–32 с без него). Объявляя узел сразу с типом
; `HasDerivAt (fun x : ℝ => <узел>) <значение> x`, получаем функцию-лямбду у родителя.
(define (lean-deriv-lambda-worth? t)
  (and (> (string-length t) 60)
       (or (string-contains? t ".add") (string-contains? t ".sub")
           (string-contains? t ".mul") (string-contains? t ".div")
           (string-contains? t ".comp") (string-contains? t ".pow")
           (string-contains? t ".inv") (string-contains? t ".neg"))))

(define (lean-dv-bin op a b) (string-append "(" a " " op " " b ")"))

; значение производной узла; формы повторяют правила Mathlib, чтобы у convert не осталось
; работы по производной (порядок множителей может отличаться — это добивает ring в шаге)
(define (lean-dv e x)
  (cond
    ((not (contains-sym? e x)) "(0 : ℝ)")
    ((equal? e x) "1")
    ((equal? (car e) '+)
     (let loop ((xs (cdr e)) (acc #f))
       (cond ((null? xs) (if acc acc "(0 : ℝ)"))
             ((not acc) (loop (cdr xs) (lean-dv (car xs) x)))
             (else (loop (cdr xs) (lean-dv-bin "+" acc (lean-dv (car xs) x)))))))
    ((equal? (car e) '*)
     (let loop ((xs (cdr e)) (acc #f) (val #f))
       (cond ((null? xs) (if acc val "(0 : ℝ)"))
             ((not acc) (loop (cdr xs) (lean-expr (car xs)) (lean-dv (car xs) x)))
             (else
              (let ((u (lean-expr (car xs))))
                (loop (cdr xs)
                      (lean-dv-bin "*" acc u)
                      (lean-dv-bin "+" (lean-dv-bin "*" val u)
                                   (lean-dv-bin "*" acc (lean-dv (car xs) x)))))))))
    ((equal? (car e) '-)
     (if (= (length (cdr e)) 1)
         (lean-dv-bin "-" "0" (lean-dv (cadr e) x))
         (lean-dv-bin "-" (lean-dv (cadr e) x) (lean-dv (caddr e) x))))
    ((equal? (car e) '/)
     (let ((u (lean-expr (cadr e))) (v (lean-expr (caddr e))))
       (lean-dv-bin "/"
                    (lean-dv-bin "-" (lean-dv-bin "*" (lean-dv (cadr e) x) v)
                                 (lean-dv-bin "*" u (lean-dv (caddr e) x)))
                    (lean-dv-bin "^" v "2"))))
    ((equal? (car e) '^)
     (let ((b (lean-expr (cadr e))) (n (caddr e)))
       (cond ((and (integer? n) (= n 0)) "(0 : ℝ)")
             ((and (integer? n) (= n 1)) (lean-dv (cadr e) x))
             ((and (integer? n) (> n 0))
              (lean-dv-bin "*"
                           (lean-dv-bin "*" (string-append "(" (number->string n) " : ℝ)")
                                        (lean-dv-bin "^" b (number->string (- n 1))))
                           (lean-dv (cadr e) x)))
             ((and (integer? n) (< n 0))
              (let ((k (- n))
                    (inv (lean-dv-bin "/" "1" b)))
                (lean-dv-bin "*"
                             (lean-dv-bin "*" (string-append "(" (number->string k) " : ℝ)")
                                          (lean-dv-bin "^" inv (number->string (- k 1))))
                             (lean-dv-bin "/" (lean-dv-bin "-" "0" (lean-dv (cadr e) x))
                                          (lean-dv-bin "^" b "2")))))
             (else
              (lean-dv-bin "*"
                           (lean-dv-bin "*" (lean-number-lit n)
                                        (lean-dv-bin "^" b (lean-dv-bin "-" (lean-number-lit n) "1")))
                           (lean-dv (cadr e) x))))))
    ((equal? (car e) 'sqrt)
     (lean-dv-bin "*"
                  (lean-dv-bin "*" (lean-number-lit 1/2)
                               (lean-dv-bin "^" (lean-expr (cadr e))
                                            (lean-dv-bin "-" (lean-number-lit 1/2) "1")))
                  (lean-dv (cadr e) x)))
    ((equal? (car e) 'exp) (lean-dv-bin "*" (lean-expr e) (lean-dv (cadr e) x)))
    ((equal? (car e) 'log) (lean-dv-bin "/" (lean-dv (cadr e) x) (lean-expr (cadr e))))
    ((equal? (car e) 'sin)
     (lean-dv-bin "*" (string-append "cos (" (lean-expr (cadr e)) ")") (lean-dv (cadr e) x)))
    ((equal? (car e) 'cos)
     (lean-dv-bin "*" (string-append "-sin (" (lean-expr (cadr e)) ")") (lean-dv (cadr e) x)))
    ((equal? (car e) 'atan)
     (lean-dv-bin "/" (lean-dv (cadr e) x)
                  (lean-dv-bin "+" "1" (lean-dv-bin "^" (lean-expr (cadr e)) "2"))))
    ((equal? (car e) 'atanh)
     (lean-dv-bin "/" (lean-dv (cadr e) x)
                  (lean-dv-bin "-" "1" (lean-dv-bin "^" (lean-expr (cadr e)) "2"))))
    ((equal? (car e) 'asin)
     (lean-dv-bin "/" (lean-dv (cadr e) x)
                  (string-append "sqrt (1 - " (lean-expr (cadr e)) " ^ 2)")))
    ((equal? (car e) 'acos)
     (lean-dv-bin "/" (lean-dv-bin "-" "0" (lean-dv (cadr e) x))
                  (string-append "sqrt (1 - " (lean-expr (cadr e)) " ^ 2)")))
    ((equal? (car e) 'sinh)
     (lean-dv-bin "*" (string-append "sinh (" (lean-expr (cadr e)) ")") (lean-dv (cadr e) x)))
    ((equal? (car e) 'cosh)
     (lean-dv-bin "*" (string-append "cosh (" (lean-expr (cadr e)) ")") (lean-dv (cadr e) x)))
    (else "(0 : ℝ)")))

; ветвь-значение (simp only по применённой форме point-free комбинации) нужна только на малых
; целях: на больших она сама уходит в whnf (замер: таймауты возвращались) — поэтому по размеру терма
(define (lean-deriv-value-branch term)
  (if (< (string-length term) 800)
      "      | (simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)\n"
      ""))

(define (lean-deriv-lambda-step e term)
  (set! lean-deriv-counter (+ lean-deriv-counter 1))
  (let* ((n (string-append "hst" (number->string lean-deriv-counter))))
    (set! lean-deriv-steps
          (cons (list n (string-append ": HasDerivAt (fun x : ℝ => " (lean-expr e) ") ("
                                       (lean-dv e 'x) ") x := by\n"
                                       "    convert " term " using 1\n"
                                       "    all_goals first\n"
                                       "      | (rfl)\n"
                                       "      | (funext y; simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)\n"
                                       (lean-deriv-value-branch term)
                                       "      | (ring)\n"
                                       "      | (norm_num; ring)"))
                lean-deriv-steps))
    n))

; все рекурсивные вызовы идут через обёртку, поэтому дети вынесены в шаги, а корень — нет
(define (lean-deriv-term e x hyps)
  (let ((t (lean-deriv-term-raw e x hyps)))
    (cond ((> lean-deriv-inline 0) t)
          ((lean-deriv-lambda-worth? t) (lean-deriv-lambda-step e t))
          (else (lean-deriv-step t)))))

(define (lean-deriv-steps-text)
  (let loop ((xs (reverse lean-deriv-steps)) (acc ""))
    (if (null? xs)
        acc
        (loop (cdr xs)
              (string-append acc "  have " (car (car xs)) " " (cadr (car xs)) "\n")))))

; тело цели: шаги-свидетели, затем сам терм производной под именем h
(define (lean-deriv-body Fn x hyps)
  (lean-deriv-step-reset!)
  (let ((term (lean-deriv-term Fn x hyps)))
    (string-append (lean-deriv-steps-text) "  have h := " term "\n")))

; ----- сборка текста теоремы -----

(define (lean-named-hyps hyps)
  (let loop ((i 1) (hs hyps) (acc '()))
    (if (null? hs)
        (reverse acc)
        (loop (+ i 1) (cdr hs)
              (cons (string-append "(h" (number->string i) " : " (cadr (car hs)) ")") acc)))))

; имена гипотез через запятую — для field_simp [h1, h2, …]
(define (lean-hyp-names hyps)
  (let loop ((i 1) (hs hyps) (acc '()))
    (if (null? hs)
        (lean-join (reverse acc) ", ")
        (loop (+ i 1) (cdr hs) (cons (string-append "h" (number->string i)) acc)))))

(define (lean-param-list vars hyps)
  (lean-join (append (list "(x : ℝ)")
                     (map (lambda (s) (string-append "(" (symbol->string s) " : ℝ)")) vars)
                     (lean-named-hyps hyps))
             " "))

(define (lean-conditions-comment conds)
  (if (null? conds)
      "[]"
      (string-append "[" (lean-join (map (lambda (c) (math-print c)) conds) ", ") "]")))

; вспомогательные леммы для rpow со степенью 1/2 — их порождает производная sqrt/степени
(define lean-helper-lemmas
  (string-append
   "-- qedra: леммы о rpow со степенью 1/2 (одинаковы во всех сертификатах)\n"
   "macro \"qedra_discharge\" : tactic =>\n"
   "  `(tactic| first | positivity | assumption | (apply ne_of_gt; assumption) | (simp only [sub_eq_add_neg, add_comm] at *; assumption) | (ring_nf; assumption) | linarith)\n"
   "\n"
   "-- field_simp спрашивает знаменатели в своей нормальной форме (горнеровской), а гипотезы\n"
   "-- после ring_nf — в канонической: сверяем через ring_nf в discharger (ветка выше).\n"
   "-- У rpow-ответов ring_nf на больших целях дорог — им оставлен discharger без него.\n"
   "macro \"qedra_discharge_cheap\" : tactic =>\n"
   "  `(tactic| first | positivity | assumption | (apply ne_of_gt; assumption) | (simp only [sub_eq_add_neg, add_comm] at *; assumption) | linarith)\n"
   "\n"
   "private lemma qedra_rpow_half_mul (a : ℝ) (ha : 0 < a) : a ^ (1 / 2 : ℝ) * a ^ (-1 / 2 : ℝ) = 1 := by\n"
   "  rw [← Real.rpow_add ha]\n"
   "  norm_num\n"
   "\n"
   "private lemma qedra_rpow_half_sq (a : ℝ) (ha : 0 ≤ a) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by\n"
   "  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]\n"
   "  norm_num\n"
   "\n"
   "private lemma qedra_rpow_half_cube (a : ℝ) (ha : 0 ≤ a) : (a ^ (1 / 2 : ℝ)) ^ 3 = a * a ^ (1 / 2 : ℝ) := by\n"
   "  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, qedra_rpow_half_sq a ha]\n"
   "\n"
   "private lemma qedra_rpow_half_neg (a : ℝ) (ha : 0 < a) : a ^ (-1 / 2 : ℝ) = a ^ (1 / 2 : ℝ) / a := by\n"
   "  rw [eq_div_iff (ne_of_gt ha)]\n"
   "  calc a ^ (-1 / 2 : ℝ) * a = a ^ (-1 / 2 : ℝ) * a ^ (1 : ℝ) := by rw [Real.rpow_one]\n"
   "    _ = a ^ (-1 / 2 + 1 : ℝ) := by rw [Real.rpow_add ha]\n"
   "    _ = a ^ (1 / 2 : ℝ) := by norm_num\n"
   "\n"
   "-- одна и та же обратная степень приходит двумя формами: (a^(1/2))⁻¹ и a^(−1/2)\n"
   "private lemma qedra_rpow_neg_half_inv (a : ℝ) (ha : 0 < a) : a ^ (-1 / 2 : ℝ) = (a ^ (1 / 2 : ℝ))⁻¹ := by\n"
   "  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (le_of_lt ha)]\n"
   "\n"
   ; корни 3-й, 4-й, 6-й степени (ответы Rubi вида u^(1/4)): полустепенных лемм для них нет,
   ; поэтому общие — сложение показателей, степень степени и обратная форма
   "private lemma qedra_rpow_mul_add (a : ℝ) (ha : 0 < a) (p q : ℝ) : a ^ p * a ^ q = a ^ (p + q) :=\n"
   "  (Real.rpow_add ha p q).symm\n"
   "\n"
   "private lemma qedra_rpow_inv (a : ℝ) (ha : 0 < a) (p : ℝ) : (a ^ p)⁻¹ = a ^ (-p) :=\n"
   "  (Real.rpow_neg (le_of_lt ha) p).symm\n"
   "\n"
   "private lemma qedra_rpow_pow (a : ℝ) (ha : 0 < a) (p : ℝ) (k : ℕ) : (a ^ p) ^ k = a ^ (p * (k : ℝ)) := by\n"
   "  rw [← Real.rpow_natCast (a ^ p) k, ← Real.rpow_mul (le_of_lt ha) p (k : ℝ)]\n"
   "\n"
   ; artanh/acosh через Real.log: в Mathlib artanh без производной, а форма acosh иная, чем у CAS
   "-- qedra: обёртки HasDerivAt в лямбда-форме (для тела-цепочки по узлам).
-- Правила Mathlib дают point-free комбинации ((fun x => 1) * (f ∘ g)), а теорема печатает лямбду
-- ответа; сверка этих форм — whnf по всему терму. Обёртки над именованными функциями дают лямбду
-- сразу, и defeq раскрывает только Pi.instAdd/Pi.instMul.
private lemma qedra_add {a b : ℝ → ℝ} {a' b' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun y => a y + b y) (a' + b') x := ha.add hb
private lemma qedra_sub {a b : ℝ → ℝ} {a' b' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun y => a y - b y) (a' - b') x := ha.sub hb
private lemma qedra_mul {a b : ℝ → ℝ} {a' b' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun y => a y * b y) (a' * b x + a x * b') x := ha.mul hb
private lemma qedra_div {a b : ℝ → ℝ} {a' b' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) (hbx : b x ≠ 0) :
    HasDerivAt (fun y => a y / b y) ((a' * b x - a x * b') / b x ^ 2) x := ha.div hb hbx
private lemma qedra_pow {a : ℝ → ℝ} {a' x : ℝ} (ha : HasDerivAt a a' x) (n : ℕ) :
    HasDerivAt (fun y => a y ^ n) (↑n * a x ^ (n - 1) * a') x := ha.pow n

-- qedra: artanh и acosh через Real.log (производные — под форму CAS)\n"
   "noncomputable def qedra_artanh (x : ℝ) : ℝ := (Real.log (1 + x) - Real.log (1 - x)) / 2\n"
   "\n"
   "private lemma qedra_hasDerivAt_atanh (x : ℝ) (h1 : 1 + x ≠ 0) (h2 : 1 - x ≠ 0) :\n"
   "    HasDerivAt qedra_artanh ((1 - x ^ 2)⁻¹) x := by\n"
   "  have hA : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹) x := by\n"
   "    have h := (Real.hasDerivAt_log h1).comp x ((hasDerivAt_id x).const_add (1 : ℝ))\n"
   "    rw [show (Real.log ∘ (fun y : ℝ => 1 + y)) = (fun y : ℝ => Real.log (1 + y)) from rfl] at h\n"
   "    rwa [mul_one] at h\n"
   "  have hB : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - x)⁻¹) x := by\n"
   "    have hd : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) x := (hasDerivAt_id x).const_sub 1\n"
   "    have h := (Real.hasDerivAt_log h2).comp x hd\n"
   "    rw [show (Real.log ∘ (fun y : ℝ => (1 : ℝ) - y)) = (fun y : ℝ => Real.log (1 - y)) from rfl] at h\n"
   "    rwa [mul_neg, mul_one] at h\n"
   "  have hx2 : (1 : ℝ) - x ^ 2 ≠ 0 := by\n"
   "    rw [show (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) by ring]\n"
   "    exact mul_ne_zero h2 h1\n"
   "  have hs : HasDerivAt (fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / 2)\n"
   "      (((1 + x)⁻¹ - (-(1 - x)⁻¹)) / 2) x := (hA.sub hB).div_const 2\n"
   "  have hval : ((1 + x)⁻¹ - (-(1 - x)⁻¹)) / 2 = (1 - x ^ 2)⁻¹ := by\n"
   "    field_simp\n"
   "    ring\n"
   "  rw [hval] at hs\n"
   "  exact hs\n"
   "\n"
   "noncomputable def qedra_acosh (x : ℝ) : ℝ := Real.log (x + Real.sqrt (x ^ 2 - 1))\n"
   "\n"
   "private lemma qedra_hasDerivAt_acosh_raw (x : ℝ) (h : 1 < x) :\n"
   "    HasDerivAt qedra_acosh ((Real.sqrt (x - 1) * Real.sqrt (x + 1))⁻¹) x := by\n"
   "  have h1 : (0 : ℝ) < x - 1 := by linarith\n"
   "  have h2 : (0 : ℝ) < x + 1 := by linarith\n"
   "  have hsq : (0 : ℝ) < x ^ 2 - 1 := by nlinarith\n"
   "  have hs : Real.sqrt (x ^ 2 - 1) = Real.sqrt (x - 1) * Real.sqrt (x + 1) := by\n"
   "    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, Real.sqrt_mul (le_of_lt h1)]\n"
   "  have harg : x + Real.sqrt (x ^ 2 - 1) ≠ 0 := by\n"
   "    have := Real.sqrt_nonneg (x ^ 2 - 1)\n"
   "    linarith\n"
   "  have hder : HasDerivAt (fun y : ℝ => y + Real.sqrt (y ^ 2 - 1))\n"
   "      (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 1))) x := by\n"
   "    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by\n"
   "      simpa using hasDerivAt_pow 2 x\n"
   "    have hpoly : HasDerivAt (fun y : ℝ => y ^ 2 - 1) (2 * x) x := hp.sub_const 1\n"
   "    exact (hasDerivAt_id x).add (hpoly.sqrt (ne_of_gt hsq))\n"
   "  have hlog := hder.log harg\n"
   "  have hval : (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 1))) / (x + Real.sqrt (x ^ 2 - 1))\n"
   "      = (Real.sqrt (x - 1) * Real.sqrt (x + 1))⁻¹ := by\n"
   "    rw [hs]\n"
   "    have hs1 : Real.sqrt (x - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h1)\n"
   "    have hs2 : Real.sqrt (x + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h2)\n"
   "    have hsum : x + Real.sqrt (x - 1) * Real.sqrt (x + 1) ≠ 0 := by\n"
   "      have h3 := Real.sqrt_nonneg (x - 1)\n"
   "      have h4 := Real.sqrt_nonneg (x + 1)\n"
   "      nlinarith\n"
   "    field_simp\n"
   "    try ring\n"
   "  rw [hval] at hlog\n"
   "  exact hlog\n"
   "\n"
   ; производная CAS: (√(u−1))⁻¹·(√(u+1))⁻¹, а sqrt генератор печатает как rpow
   "private lemma qedra_hasDerivAt_acosh (x : ℝ) (h : 1 < x) :\n"
   "    HasDerivAt qedra_acosh\n"
   "      (((((-1 : ℝ) + x) ^ ((1 : ℝ) / (2 : ℝ)))⁻¹) * ((((1 : ℝ) + x) ^ ((1 : ℝ) / (2 : ℝ)))⁻¹)) x := by\n"
   "  have hc := qedra_hasDerivAt_acosh_raw x h\n"
   "  convert hc using 1\n"
   "  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← mul_inv]\n"
   "  ring\n"
   "\n"
   "private lemma qedra_atanh_comp {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)\n"
   "    (h1 : 1 + u x ≠ 0) (h2 : 1 - u x ≠ 0) :\n"
   "    HasDerivAt (fun y => qedra_artanh (u y)) ((1 - u x ^ 2)⁻¹ * u') x := by\n"
   "  have h := (qedra_hasDerivAt_atanh (u x) h1 h2).comp x hu\n"
   "  rw [show (qedra_artanh ∘ u) = (fun y => qedra_artanh (u y)) from rfl] at h\n"
   "  exact h\n"
   "\n"
   "private lemma qedra_acosh_comp {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)\n"
   "    (h : 1 < u x) :\n"
   "    HasDerivAt (fun y => qedra_acosh (u y))\n"
   "      ((Real.sqrt (u x - 1) * Real.sqrt (u x + 1))⁻¹ * u') x := by\n"
   "  have h' := (qedra_hasDerivAt_acosh_raw (u x) h).comp x hu\n"
   "  rw [show (qedra_acosh ∘ u) = (fun y => qedra_acosh (u y)) from rfl] at h'\n"
   "  exact h'\n"
   "\n"
   "-- qedra: пара условий atanh 1∓A/D ≠ 0 даёт (D−A)(D+A) = D²−A² ≠ 0 (nz-мост)\n"
   "private lemma qedra_nz_pair {A D : ℝ} (hd : D ≠ 0) (h1 : 1 - A / D ≠ 0) (h2 : 1 + A / D ≠ 0) :\n"
   "    D ^ 2 - A ^ 2 ≠ 0 := by\n"
   "  rw [show D ^ 2 - A ^ 2 = (D - A) * (D + A) by ring]\n"
   "  apply mul_ne_zero\n"
   "  · intro h; apply h1; field_simp [hd]; linarith\n"
   "  · intro h; apply h2; field_simp [hd]; linarith\n"
   "\n"))

; ----- произведения гипотез «u ≠ 0» как отдельные факты -----
; field_simp склеивает знаменатели в произведения ((x−1)·(x+1) → x²−1) и потом спрашивает
; «x²−1 ≠ 0», а такой склейки в контексте нет: discharger не выводит её из двух гипотез.
; Кладём произведения пар в контекст — там их находит ветка assumption.

(define (lean-ne-hyps hyps)
  (let loop ((i 1) (hs hyps) (acc '()))
    (if (null? hs)
        (reverse acc)
        (let ((k (car (car hs))))
          (loop (+ i 1) (cdr hs)
                (if (and (pair? k) (equal? (car k) '!=) (pair? (cddr k)) (lean-zero? (caddr k)))
                    (cons (list (string-append "h" (number->string i)) (cadr k)) acc)
                    acc))))))

(define (lean-poly-prod a b)
  (simplify (expand (list '* a b))))

(define (lean-poly-known? p polys)
  (cond ((null? polys) #f)
        ((lean-zero? (simplify (expand (list '- p (car polys))))) #t)
        (else (lean-poly-known? p (cdr polys)))))

(define (lean-prod-have a b p)
  (string-append
   "  have hq_" (car a) "_" (car b) " : " (lean-expr p) " ≠ 0 := by\n"
   "    rw [show " (lean-expr p) " = (" (lean-expr (cadr a)) ") * (" (lean-expr (cadr b)) ") by ring]\n"
   ; гипотеза после `ring_nf at *` может быть записана иначе (x^3 - x против -x + x^3):
   ; пробуем её напрямую, иначе сводим формы через linarith (convert тут не годится —
   ; он сопоставляет аргументы позиционно и на x + 1 против 1 + x даёт ложную цель 1 = x)
   "    exact mul_ne_zero (by first | exact " (car a) " | (intro hh; exact " (car a) " (by linarith)))\n"
   "      (by first | exact " (car b) " | (intro hh; exact " (car b) " (by linarith)))\n"))

(define (lean-product-haves hyps)
  ; только короткие гипотезы: у огромных ответов Rubi раскрытие произведений стоит секунд,
  ; а такие цели всё равно уходят в timeout
  (let ((nes (let loop ((xs (lean-ne-hyps hyps)) (acc '()))
               (cond ((null? xs) (reverse acc))
                     ; гипотезы с дробной степенью пропускаем: факт u^(1/4)·v^(1/4) = (u·v)^(1/2)
                     ; через ring не доказывается (rpow — не кольцо), и такой have падал
                     ; до всех ветвей, убивая теорему целиком
                     ((and (< (string-length (lean-expr (cadr (car xs)))) 80)
                           (null? (lean-frac-powers (cadr (car xs)) '())))
                      (loop (cdr xs) (cons (car xs) acc)))
                     (else (loop (cdr xs) acc))))))
    (let ((polys (map (lambda (e) (cadr e)) nes)))
      (let pairs ((rest nes) (acc "") (made 0))
        (if (or (null? rest) (>= made 12))
            acc
            (let ((a (car rest)))
              (let more ((ms (cdr rest)) (s acc) (m made))
                (if (or (null? ms) (>= m 12))
                    (pairs (cdr rest) s m)
                    (let ((p (lean-poly-prod (cadr a) (cadr (car ms)))))
                      (more (cdr ms)
                            (if (lean-poly-known? p polys)
                                s
                                (string-append s (lean-prod-have a (car ms) p)))
                            (+ m 1)))))))))))

; есть ли в дереве голова h — exp-ветки не нужны в теоремах без экспоненты
(define (lean-has-head? e h)
  (cond ((not (pair? e)) #f)
        ((equal? (car e) h) #t)
        (else (let loop ((xs (cdr e)))
                (cond ((null? xs) #f)
                      ((lean-has-head? (car xs) h) #t)
                      (else (loop (cdr xs))))))))

; CAS печатает exp(−k) как rexp (−k), а Lean приводит к (rexp k)⁻¹; exp(k·x) у Lean — rexp x ^ k
(define (lean-exp-branches Fn fn)
  (if (or (lean-has-head? Fn 'exp) (lean-has-head? fn 'exp))
      (string-append
       "    | (simp only [Real.exp_neg]; done)\n"
       ; norm_num часто закрывает цель целиком — поэтому варианты с ring отдельно
       "    | (rw [Real.exp_mul]; norm_num; done)\n"
       "    | (rw [Real.exp_mul]; norm_num; ring; done)\n"
       "    | (rw [Real.exp_mul]; ring; done)\n"
       "    | (rw [← Real.exp_add]; ring_nf; done)\n"
       "    | (rw [← Real.exp_add]; ring_nf; ring; done)\n")
      ""))

; есть ли в дереве дробная степень (sqrt или ^ с нецелым показателем) — нужны rpow-ветви
(define (lean-frac-pow? e)
  (cond ((not (pair? e)) #f)
        ((equal? (car e) 'sqrt) #t)
        ((and (equal? (car e) '^) (>= (length e) 3) (number? (caddr e)) (not (integer? (caddr e)))) #t)
        (else (let loop ((xs (cdr e)))
                (cond ((null? xs) #f)
                      ((lean-frac-pow? (car xs)) #t)
                      (else (loop (cdr xs))))))))

; есть ли деление или отрицательная степень — нужны field_simp-ветви
(define (lean-has-div? e)
  (cond ((not (pair? e)) #f)
        ((equal? (car e) '/) #t)
        ((and (equal? (car e) '^) (>= (length e) 3) (number? (caddr e)) (< (caddr e) 0)) #t)
        (else (let loop ((xs (cdr e)))
                (cond ((null? xs) #f)
                      ((lean-has-div? (car xs)) #t)
                      (else (loop (cdr xs))))))))

; тригонометрия (tan/tanh раскрыты выше в sin/cos, sinh/cosh)
(define (lean-has-trig? e)
  (or (lean-has-head? e 'sin) (lean-has-head? e 'cos)
      (lean-has-head? e 'sinh) (lean-has-head? e 'cosh)))

; ----- степени гипотез «u ≠ 0»: знаменатель производной — это u^k, а в контексте только u -----
; field_simp спрашивает (a+bx)^2 ≠ 0, а гипотеза — (a+bx) ≠ 0: выписываем факты u^2, u^3.
; Развёрнутый многочлен считает CAS; ring_nf приводит факт к той же канонической форме,
; что даёт discharger (ветка ring_nf; assumption). Дорого на больших ответах — потому с отсечкой.

(define (lean-power-have name k u h)
  (let ((p (simplify (expand (list '^ u k)))))
    (string-append
     "  have " name " : " (lean-expr p) " ≠ 0 := by\n"
     "    rw [show " (lean-expr p) " = (" (lean-expr u) ") ^ " (number->string k) " by ring]\n"
     "    exact pow_ne_zero " (number->string k) " " h "\n"
     "  ring_nf at " name "\n")))

; только многочлен: числа, символы, + - * ^ с целым показателем (без exp/log/тригонометрии).
; У таких выражений CAS-разложение u^2 совпадает с ring-разложением; у exp(x)^2 — нет
; (CAS печатает exp(2x)), и факт `u ^ 2 ≠ 0` переставал доказываться.
(define (lean-poly-only? e)
  (cond ((number? e) (not (equal? (type-of e) 'float)))
        ((symbol? e) (not (equal? e 'pi)))
        ((pair? e)
         (and (member? (car e) '(+ - * ^))
              (if (equal? (car e) '^) (and (>= (length e) 3) (integer? (caddr e))) #t)
              (let loop ((xs (cdr e)))
                (cond ((null? xs) #t)
                      ((lean-poly-only? (car xs)) (loop (cdr xs)))
                      (else #f)))))
        (else #f)))

(define (lean-power-haves hyps)
  (let loop ((i 1) (hs hyps) (acc "") (made 0))
    (if (or (null? hs) (>= made 6))
        acc
        (let* ((k (car (car hs))) (u (if (and (pair? k) (>= (length k) 2)) (cadr k) #f)))
          (if (and (pair? k) (equal? (car k) '!=) (pair? (cddr k)) (lean-zero? (caddr k)) u
                   ; только многочленные гипотезы: у exp/log/степеней CAS-разложение не ring-овское
                   (lean-poly-only? u)
                   (< (string-length (lean-expr u)) 60)
                   (< (string-length (lean-expr (simplify (expand (list '^ u 2))))) 160))
              (let ((h (string-append "h" (number->string i))))
                (loop (+ i 1) (cdr hs)
                      (string-append acc (lean-power-have (string-append "hp2_" h) 2 u h))
                      (+ made 1)))
              (loop (+ i 1) (cdr hs) acc made))))))

; ----- атомы дробных степеней 3/4/6: s = u^(1/b), s^b = u, мосты u^(k/b) = s^k -----
; Ответ u^q (q = 1/3, 1/4, 1/6) даёт в производной показатель q − 1; перебор полустепенных
; ветвей на таких целях упирался в бюджет тактов (timeout). Атом сводит цель к
; полиномиальному тождеству от s: field_simp [s ≠ 0]; ring.
; Атом ставится ДО ring_nf: там база ответа и база производной ещё записаны своими
; деревьями (`(0 − x^2) + x^3` против `x^3 − x^2`), и мост между ними даёт ring.
; Сам атом вводится через obtain, а не set: set сопоставляет цель синтаксически и молча
; ничего не делает, если дерево не совпало.

; знаменатель дробного показателя в несократимой записи (2, 3, 4, 6) или #f
(define (lean-root-denom q)
  (cond ((not (number? q)) #f)
        ((integer? q) #f)
        ((integer? (* 2 q)) 2)
        ((integer? (* 3 q)) 3)
        ((integer? (* 4 q)) 4)
        ((integer? (* 6 q)) 6)
        (else #f)))

(define (lean-str-member? s xs)
  (cond ((null? xs) #f)
        ((equal? s (car xs)) #t)
        (else (lean-str-member? s (cdr xs)))))

; дробные степени дерева: список (база . показатель), по одной на различную печать базы
(define (lean-frac-powers e acc)
  (cond ((not (pair? e)) acc)
        ((and (equal? (car e) '^) (>= (length e) 3) (number? (caddr e)) (not (integer? (caddr e))))
         (let* ((b (cadr e)) (q (caddr e)) (inner (lean-frac-powers b acc)))
           (if (lean-str-member? (lean-expr b) (map (lambda (p) (lean-expr (car p))) inner))
               inner
               (append inner (list (cons b q))))))
        (else (let loop ((xs (cdr e)) (a acc))
                (cond ((null? xs) a)
                      (else (loop (cdr xs) (lean-frac-powers (car xs) a))))))))

; годится ли дробная степень в атом: знаменатель 3/4/6 и короткая многочленная база
; (2 — полустепенные ответы, у них свои ветви; exp/log-базы ring не сведёт)
(define (lean-root-candidate? p)
  (let ((b (lean-root-denom (cdr p))))
    (and b (not (= b 2))
         (lean-poly-only? (car p))
         (< (string-length (lean-expr (car p))) 60))))

; одна и та же функция, записанная разными деревьями (база ответа против базы производной)
(define (lean-same-expr? a b)
  (lean-zero? (simplify (expand (list '- a b)))))

; все дробные степени дерева, база которых та же функция, что u
(define (lean-frac-powers-on e u acc)
  (cond ((not (pair? e)) acc)
        ((and (equal? (car e) '^) (>= (length e) 3) (number? (caddr e)) (not (integer? (caddr e)))
              (lean-same-expr? (cadr e) u))
         (lean-frac-powers-on (cadr e) u (cons (cons (cadr e) (caddr e)) acc)))
        (else (let loop ((xs (cdr e)) (a acc))
                (cond ((null? xs) a)
                      (else (loop (cdr xs) (lean-frac-powers-on (car xs) u a))))))))

; НОК из 2/3/4/6/12 — знаменателей, которые встречаются у дробных показателей
(define (lean-lcm a b)
  (let loop ((xs (list 2 3 4 6 12)))
    (cond ((null? xs) 12)
          ((and (integer? (/ (car xs) a)) (integer? (/ (car xs) b))) (car xs))
          (else (loop (cdr xs))))))

; НОК знаменателей всех дробных степеней с базой u (по одному дереву); #f — знаменатель не из 2/3/4/6
(define (lean-root-lcm e u acc)
  (let loop ((ps (lean-frac-powers-on e u '())) (b acc))
    (cond ((not b) #f)
          ((null? ps) b)
          (else
           (let ((d (lean-root-denom (cdr (car ps)))))
             (loop (cdr ps) (if d (lean-lcm b d) #f)))))))

; все ли корневые степени ответа сидят на одной базе u (иначе атом одну цель не покроет)
(define (lean-one-root-base? u ps)
  (cond ((null? ps) #t)
        ((lean-same-expr? (car (car ps)) u) (lean-one-root-base? u (cdr ps)))
        (else #f)))

; атом ответа: (база . b) или #f. b — НОК показателей этой базы в ответе И в производной:
; иначе k = q*b не целое и печать даёт «sq1 ^ 7/2» (синтаксическая ошибка Lean).
(define (lean-root-atom Fn fn)
  (let ((roots (filter lean-root-candidate? (reverse (lean-frac-powers Fn '())))))
    (if (null? roots)
        #f
        (let* ((u (car (car roots)))
               (b (if (lean-one-root-base? u roots)
                      (lean-root-lcm fn u (lean-root-lcm Fn u 1))
                      #f)))
          ; b = 2 — полустепенные ответы, у них свои ветви; > 12 — слишком дорого
          (if (and b (> b 2) (<= b 12)) (cons u b) #f)))))

; мосты для баз производной, записанных другим деревом: hU1 : <база производной> = bigU
; Только базы, равные базе атома: иначе мост вида x^3-x^2 = bigU (при bigU = x−1) ложен.
(define (lean-root-base-rewrites fn u uprint)
  (let loop ((ps (lean-frac-powers fn '())) (i 1) (seen '()) (acc ""))
    (cond ((or (null? ps) (> i 2)) acc)
          (else
           (let* ((base (car (car ps))) (key (lean-expr base)))
             (if (or (equal? key uprint)
                     (not (lean-same-expr? base u))
                     (lean-str-member? key seen))
                 (loop (cdr ps) i seen acc)
                 (let ((nm (string-append "hU" (number->string i))))
                   (loop (cdr ps) (+ i 1) (cons key seen)
                         (string-append acc
                                        "  have " nm " : " key " = bigU := by rw [hbigU]; ring\n"
                                        "  try rw [" nm "]\n")))))))))

; показатели k/b для мостов: q (ответ) и q − 1 (форма Real.hasDerivAt_rpow_const).
; Собираем из обоих деревьев: производная даёт u^(q−1) (а при ответе u^(4/3) ещё и u^(1/3)),
; таких показателей в ответе нет.
(define (lean-root-exponents e u b)
  (let loop ((ps (lean-frac-powers-on e u '())) (acc '()))
    (if (null? ps)
        (reverse acc)
        (let ((q (cdr (car ps))))
          (loop (cdr ps)
                (cons (list (string-append "(" (lean-expr q) " - 1)") (- (* q b) b))
                      (cons (list (lean-expr q) (* q b)) acc)))))))

; мост bigU ^ (показатель) = sq1^k; при k < 0 правая часть — обратная степень
(define (lean-root-bridge name b k exp)
  (let* ((rhs (cond ((= k 0) "1")
                    ((= k 1) "sq1")
                    ((> k 1) (string-append "sq1 ^ " (number->string k)))
                    (else (string-append "(sq1 ^ " (number->string (- 0 k)) ")⁻¹"))))
         (mul (if (> k 0)
                  (string-append "(" (number->string k) " : ℝ)")
                  (string-append "(-" (number->string (- 0 k)) " : ℝ)")))
         ; показатель 1 приходит и как rpow, и как nat-степень — обычный simp закрывает обе формы
         (finish (if (> k 0)
                     "    simp\n"
                     (string-append
                      "    rw [show (" (number->string k) " : ℝ) = -((" (number->string (- 0 k))
                      " : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hq1pos)]\n"
                      "    simp\n"))))
    (string-append
     "  have " name " : bigU ^ (" exp ") = " rhs " := by\n"
     "    rw [show (" exp ") = ((1 : ℝ) / (" (number->string b) " : ℝ)) * " mul " by norm_num,\n"
     "        Real.rpow_mul (le_of_lt hUpos), ← hsq1]\n"
     finish)))

(define (lean-root-bridges b exps)
  (let loop ((xs exps) (i 1) (seen '()) (haves "") (rw ""))
    (cond ((null? xs) (string-append haves rw))
          (else
           (let ((exp (car (car xs))) (k (cadr (car xs))))
             ; k обязано быть целым: иначе печать даст «sq1 ^ 7/2» и Lean не разберёт файл
             (if (or (not (integer? k)) (lean-str-member? exp seen))
                 (loop (cdr xs) i seen haves rw)
                 (let ((nm (string-append "he" (number->string i))))
                   (loop (cdr xs) (+ i 1) (cons exp seen)
                         (string-append haves (lean-root-bridge nm b k exp))
                         ; по одному: rw со списком откатывает все переписывания, если хоть
                         ; один мост в цели не встречается (так терялись blake/48, blake/328)
                         (string-append rw "  try rw [" nm "]\n")))))))))

; степени sq1 выше b: в цели встречается sq1^k (k > b), а hq1b знает только sq1^b,
; и rw [hq1b] такую степень не видит. Мост: sq1^k = sq1^(k−b) * bigU (blake/209, k = 4, b = 3).
(define (lean-root-power-bridges b exps)
  (let loop ((xs exps) (seen '()) (haves "") (rw ""))
    (cond ((null? xs) (string-append haves rw))
          (else
           (let* ((k (cadr (car xs))) (key (and (integer? k) (number->string k))))
             (if (or (not key) (<= k b) (lean-str-member? key seen))
                 (loop (cdr xs) seen haves rw)
                 (let ((nm (string-append "hq1p" key))
                       (low (number->string (- k b))))
                   (loop (cdr xs) (cons key seen)
                         (string-append haves
                                        "  have " nm " : sq1 ^ " key " = sq1 ^ " low " * bigU := by\n"
                                        "    rw [show (" key " : ℕ) = " low " + "
                                        (number->string b) " by norm_num, pow_add, hq1b]\n")
                         (string-append rw "  try rw [" nm "]\n")))))))))

; мост bigU^(1/2) = sq1^(b/2): в цели после «simp [Real.sqrt_eq_rpow]» стоит x^(1/2),
; а в дереве ответа было sqrt x — такого показателя в мостах he нет (rubi 755, b = 6)
(define (lean-root-half-bridge b)
  (if (even? b)
      (let ((k (/ b 2)))
        (string-append
         "  have hq1s : bigU ^ (((1 : ℝ) / (2 : ℝ))) = sq1 ^ " (number->string k) " := by\n"
         "    rw [show (((1 : ℝ) / (2 : ℝ))) = ((1 : ℝ) / (" (number->string b) " : ℝ)) * ("
         (number->string k) " : ℝ) by norm_num,\n"
         "        Real.rpow_mul (le_of_lt hUpos), ← hsq1]\n"
         "    simp\n"
         "  try rw [hq1s]\n"))
      ""))

; блок атомизации: вводим bigU и sq1, доказываем s^b = u и мосты, подставляем в цель
(define (lean-root-haves Fn fn hyps)
  (let ((a (lean-root-atom Fn fn)))
    (if (not a)
        ""
        (let* ((u (car a)) (b (cdr a))
               (uprint (lean-expr u))
               (hp (lean-hyp-name (list '> 0 u) hyps))
               (rewrites (lean-root-base-rewrites fn u uprint))
               (exps (append (lean-root-exponents Fn u b)
                             (lean-root-exponents fn u b))))
          (if (null? exps)
              ""
              (string-append
               "  obtain ⟨bigU, hbigU⟩ : ∃ U : ℝ, U = " uprint " := ⟨_, rfl⟩\n"
               "  have hUpos : (0 : ℝ) < bigU := by rw [hbigU]; "
               (if hp (string-append "exact " hp) "positivity") "\n"
               "  try rw [← hbigU]\n"
               rewrites
               "  obtain ⟨sq1, hsq1⟩ : ∃ s : ℝ, s = bigU ^ (" (lean-expr (/ 1 b)) ") := ⟨_, rfl⟩\n"
               "  have hq1pos : (0 : ℝ) < sq1 := by rw [hsq1]; exact Real.rpow_pos_of_pos hUpos _\n"
               "  have hq1nz : sq1 ≠ 0 := ne_of_gt hq1pos\n"
               "  have hq1b : sq1 ^ " (number->string b) " = bigU := by\n"
               "    rw [hsq1, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hUpos)]\n"
               "    norm_num\n"
               (lean-root-bridges b exps)
               (lean-root-power-bridges b exps)
               (lean-root-half-bridge b)
               ; sq1^b и bigU убираем из цели до ветвей: внутри цепочки «;» неудачный
               ; try rw не восстанавливает цель, и следующая тактика падает (blake/209)
               "  try rw [hq1b]\n"
               "  try rw [hbigU]\n"))))))

; включён ли атом: есть одна корневая база с b = 3/4/6/12 и хотя бы один показатель для моста
(define (lean-root-on? Fn fn)
  (let ((a (lean-root-atom Fn fn)))
    (and a
         (let ((u (car a)) (b (cdr a)))
           (not (null? (append (lean-root-exponents Fn u b)
                               (lean-root-exponents fn u b))))))))

; шаги атома после ring_nf: чистка поля, затем sq1^b = bigU и bigU = многочлен.
; Отдельными строками, а не ветвями first: внутри цепочки «;» неудачный try rw
; не восстанавливает цель и следующая тактика падает (проверено на blake/48, /209).
; Каждый шаг под своим try — если атом не сработал, цель остаётся ветвям first.
(define (lean-root-steps Fn fn)
  (if (lean-root-on? Fn fn)
      (string-append
       "  try all_goals field_simp (discharger := qedra_discharge_cheap)\n"
       "  try all_goals rw [hq1b]\n"
       "  try all_goals rw [hbigU]\n"
       "  try all_goals ring_nf\n"
       "  try all_goals ring\n"
       ; обратный ход: база ответа — сам x (bigU = x), и цель просит x = sq1^b,
       ; а не sq1^b = x; без него rubi 755 не сходится
       "  try all_goals rw [← hbigU]\n"
       "  try all_goals rw [← hq1b]\n"
       "  try all_goals ring_nf\n"
       "  try all_goals ring\n")
      ""))

; подкоренные числовых rpow 1/2 в гипотезах: после подстановки точки norm_num сводит их
; к числу, а nlinarith из √v·√v = v и √v ≥ 0 доводит «выражение ≠ 0»
(define (lean-vac-sqrts-in e x point acc)
  (cond ((not (pair? e)) acc)
        ((and (equal? (car e) '^) (= (length e) 3) (equal? (caddr e) 1/2))
         (let ((v (lean-num-eval (cadr e) x point)))
           (if v (cons v acc) (lean-vac-sqrts-in (cadr e) x point acc))))
        (else (let loop ((xs (cdr e)) (a acc))
                (if (null? xs) a
                    (loop (cdr xs) (lean-vac-sqrts-in (car xs) x point a)))))))

(define (lean-vac-sqrts hyps x point)
  (let loop ((hs hyps) (acc '()))
    (if (null? hs) acc
        (loop (cdr hs) (lean-vac-sqrts-in (car (car hs)) x point acc)))))

; ----- гипотезы §1.4 -----

; ----- тело-цепочка по узлам (шаг 5 спайка) -----
; Старое тело: have h := <терм>; change HasDerivAt (fun x => ответ) _ x at h; convert h using 1 —
; change/convert сверяют point-free функцию терма с лямбдой ответа, и на больших теоремах это whnf
; на весь терм (бюджет 200k и даже 1.2M исчерпывается). Здесь корень объявляется лямбда-шагом с
; явным значением, а дальше congr_deriv сводит всё к скалярному равенству «значение = ответ»,
; которое закрывает атомный закрыватель: функции на границе не сверяются вовсе.
; ----- цепочка по узлам на обёртках qedra_* -----
; Узел объявляется как have hstN : HasDerivAt (fun y => <узел>) (<значение>) x := <терм>, где
; терм — qedra_add/qedra_sub/qedra_mul/qedra_div/qedra_pow над именами детей и правила Mathlib для
; голов (.exp/.log/.arctan/…): тип сходится по defeq, convert не нужен вовсе.
(define (lean-fold2 f a b) (string-append "(" f " " a " " b ")"))

(define (lean-in-list? s xs)
  (cond ((null? xs) #f)
        ((equal? s (car xs)) #t)
        (else (lean-in-list? s (cdr xs)))))

(define (lean-node-ok? e)
  (cond ((not (pair? e)) #t)
        ((lean-in-list? (car e) '(asin acos)) #f)
        (else (let loop ((xs (cdr e)))
                (cond ((null? xs) #t)
                      ((not (lean-node-ok? (car xs))) #f)
                      (else (loop (cdr xs))))))))

(define (lean-step-lam e x hyps)
  (set! lean-deriv-counter (+ lean-deriv-counter 1))
  (let ((n (string-append "hst" (number->string lean-deriv-counter))))
    (set! lean-deriv-steps
          ; тип не печатаем: у каждой леммы свой порядок множителей в значении, и сверка
          ; с печатным lean-dv даёт Type mismatch; выведенный тип всегда верный
          (cons (list n (string-append ":= " (lean-chain-term e x hyps)))
                lean-deriv-steps))
    n))

(define (lean-chain-term e x hyps)
  (cond
    ((not (contains-sym? e x))
     (string-append "(hasDerivAt_const (x := x) (c := " (lean-expr e) "))"))
    ((equal? e x) "(hasDerivAt_id' x)")
    ((equal? (car e) '+)
     (let loop ((xs (cdr e)) (acc #f))
       (cond ((null? xs) acc)
             ((not acc) (loop (cdr xs) (lean-step-lam (car xs) x hyps)))
             (else (loop (cdr xs) (lean-fold2 "qedra_add" acc (lean-step-lam (car xs) x hyps)))))))
    ((equal? (car e) '*)
     (let loop ((xs (cdr e)) (acc #f))
       (cond ((null? xs) acc)
             ((not acc) (loop (cdr xs) (lean-step-lam (car xs) x hyps)))
             (else (loop (cdr xs) (lean-fold2 "qedra_mul" acc (lean-step-lam (car xs) x hyps)))))))
    ((equal? (car e) '-)
     (if (= (length (cdr e)) 1)
         (string-append "(" (lean-step-lam (cadr e) x hyps) ").neg")
         (lean-fold2 "qedra_sub" (lean-step-lam (cadr e) x hyps)
                     (lean-step-lam (caddr e) x hyps))))
    ((equal? (car e) '/)
     (string-append "(qedra_div " (lean-step-lam (cadr e) x hyps) " "
                    (lean-step-lam (caddr e) x hyps) " " (lean-ne-proof (caddr e) hyps) ")"))
    ((equal? (car e) '^)
     (let ((b (cadr e)) (n (caddr e)))
       (cond ((and (integer? n) (= n 0)) "(hasDerivAt_const (x := x) (c := 1))")
             ((and (integer? n) (= n 1)) (lean-step-lam b x hyps))
             ((and (integer? n) (> n 0))
              (string-append "(qedra_pow " (lean-step-lam b x hyps) " " (number->string n) ")"))
             ((and (integer? n) (< n 0))
              (string-append "(qedra_pow (" (lean-step-lam b x hyps) ").inv ("
                             (lean-ne-proof b hyps) ") " (number->string (- n)) ")"))
             (else
              (string-append "((" (lean-step-lam b x hyps) ").rpow_const (p := "
                             (lean-number-lit n) ") (Or.inl " (lean-ne-raw b hyps) "))")))))
    ((equal? (car e) 'sqrt)
     (string-append "((" (lean-step-lam (cadr e) x hyps) ").rpow_const (p := "
                    (lean-number-lit 1/2) ") (Or.inl " (lean-ne-raw (cadr e) hyps) "))"))
    ((equal? (car e) 'exp) (string-append "(" (lean-step-lam (cadr e) x hyps) ").exp"))
    ((equal? (car e) 'log)
     (string-append "(" (lean-step-lam (cadr e) x hyps) ").log " (lean-ne-proof (cadr e) hyps)))
    ((equal? (car e) 'sin) (string-append "(" (lean-step-lam (cadr e) x hyps) ").sin"))
    ((equal? (car e) 'cos) (string-append "(" (lean-step-lam (cadr e) x hyps) ").cos"))
    ((equal? (car e) 'atan) (string-append "(" (lean-step-lam (cadr e) x hyps) ").arctan"))
    ((equal? (car e) 'sinh) (string-append "(" (lean-step-lam (cadr e) x hyps) ").sinh"))
    ((equal? (car e) 'cosh) (string-append "(" (lean-step-lam (cadr e) x hyps) ").cosh"))
    ; свои головы (в Mathlib производной нет): композиция через qedra_*_comp в лямбда-форме;
    ; если гипотезы 1 ± u ≠ 0 в теореме нет — подставляем positivity, чтобы генерация не падала
    ((equal? (car e) 'atanh)
     (string-append "(qedra_atanh_comp (" (lean-step-lam (cadr e) x hyps) ") "
                    (or (lean-ne-raw (list '+ 1 (cadr e)) hyps) "(by positivity)")
                    " "
                    (or (lean-ne-raw (list '- 1 (cadr e)) hyps) "(by positivity)")
                    ")"))
    ((equal? (car e) 'acosh)
     (string-append "(qedra_acosh_comp (" (lean-step-lam (cadr e) x hyps) ") "
                    (or (lean-gt-proof 1 (cadr e) hyps) "(by positivity)")
                    ")"))
    (else "(hasDerivAt_const (x := x) (c := 0))")))

(define (lean-node-body Fn x hyps closer)
  (lean-deriv-step-reset!)
  (let ((root (lean-step-lam Fn x hyps)))
    (string-append
     (lean-deriv-steps-text)
     ; если значение цепочки совпало с ответом дефиниционно, побочных целей нет и блок (by …)
     ; падает «No goals to be solved» — поэтому сначала rfl как тактика (термовый rfl даёт
     ; неустранимую ошибку элаборации). Это выбор из двух форм, а не перебор ветвей.
     "  first\n"
     "   | exact " root ".congr_deriv (by rfl)\n"
     "   | exact " root ".congr_deriv (by\n"
     closer
     "  )\n")))

; каждая ветвь first обёрнута в try: ошибки вида «simp made no progress» фатальны и без обёртки
; обрывают перебор, хотя следующие ветви могли бы закрыть цель

(define (lean-rmb-find key xs)
  (cond ((null? xs) #f)
        ((equal? (car (car xs)) key) (car xs))
        (else (lean-rmb-find key (cdr xs)))))

; канонический вид базы: слагаемые суммы по печати — иначе ring_nf даёт «x^3 + x^4», а дерево
; ответа «x^4 + x^3», и одна база попадает в список дважды (две копии атома, у второй нет 0 < база)

; канонический вид базы: слагаемые суммы по печати — иначе ring_nf даёт «x^3 + x^4», а дерево
; ответа «x^4 + x^3», и одна база попадает в список дважды (две копии атома, у второй нет 0 < база)
(define (lean-rmb-canon e)
  (if (and (pair? e) (equal? (car e) '+))
      (let ((xs (sort (cdr e) (lambda (a b) (string<? (lean-expr a) (lean-expr b))))))
        (cond ((null? xs) e)
              ((null? (cdr xs)) (car xs))
              (else (cons '+ xs))))
      e))

; базы: список (ключ-печать L дерево альтернативные-формы). Базы с равным значением
; (x^6 − 1 и −1 + x^6) сводим к одной: иначе в цели два атома одного и того же корня,
; и ring не может сложить тождество. Вторую форму переписываем через show … = … by ring.

; базы: список (ключ-печать L дерево альтернативные-формы). Базы с равным значением
; (x^6 − 1 и −1 + x^6) сводим к одной: иначе в цели два атома одного и того же корня,
; и ring не может сложить тождество. Вторую форму переписываем через show … = … by ring.
; база-многочлен от x и уже принятых баз: дробная степень допустима, если её основание —
; уже принятая база (x + (1+x)^(1/2)); прочие нецелые степени — только чисто многочленные
(define (lean-rmb-poly-atoms? e bs i)
  (cond ((number? e) #t)
        ((symbol? e) (not (equal? e 'pi)))
        ((pair? e)
         (and (member? (car e) '(+ - * ^))
              (if (equal? (car e) '^)
                  (if (and (>= (length e) 3) (integer? (caddr e)))
                      #t
                      (or (lean-poly-only? e)
                          (let find ((xs bs) (j 1))
                            (cond ((null? xs) #f)
                                  ((and (not (= j i)) (lean-same-expr? (caddr (car xs)) (cadr e))) #t)
                                  (else (find (cdr xs) (+ j 1)))))))
                  #t)
              (let loop ((xs (cdr e)))
                (cond ((null? xs) #t)
                      ((lean-rmb-poly-atoms? (car xs) bs i) (loop (cdr xs)))
                      (else #f)))))
        (else #f)))

; подстановка принятых баз на их атомы (для печати связи):
; узел u^(p/q) с основанием-принятой базой заменяется атомом целиком (sq_j),
; остальные подвыражения — рекурсивно
(define (lean-rmb-atom-subst e bs i)
  (if (not (pair? e))
      e
      (let ((frac (and (equal? (car e) '^) (>= (length e) 3)
                       (number? (caddr e)) (not (integer? (caddr e))))))
        (let find ((xs bs) (j 1))
          (cond ((null? xs)
                 (cons (car e) (map (lambda (a) (lean-rmb-atom-subst a bs i)) (cdr e))))
                ((and (not (= j i))
                      (lean-same-expr? (caddr (car xs)) (if frac (cadr e) e)))
                 (string->symbol (string-append "sq" (number->string j))))
                (else (find (cdr xs) (+ j 1))))))))

(define (lean-rmb-bases Fn fn)
  (let loop ((ps (append (lean-frac-powers Fn '()) (lean-frac-powers fn '()))) (acc '()))
    (cond ((null? ps)
           ; порядок принятия = изнутри наружу: связь внешнего атома ссылается на уже объявленные
           (if (and (pair? acc) (<= (length acc) 5)) acc '()))
          (else
           (let* ((base0 (if (pair? (car ps)) (car (car ps)) #f))
                  (q (if (pair? (car ps)) (cdr (car ps)) #f))
                  (base (lean-rmb-canon base0))
                  (d (lean-root-denom q))
                  (key (lean-expr base)))
             (if (or (not base0) (not (number? q)) (not d) (< d 2)
                     (not (lean-rmb-poly-atoms? base acc (+ (length acc) 1)))
                     (> (string-length key) 80))
                 (loop (cdr ps) acc)
                 (let ((hit (let find ((xs acc))
                              (cond ((null? xs) #f)
                                    ((or (equal? key (car (car xs)))
                                         (and (lean-same-expr? base (caddr (car xs)))
                                              (lean-same-expr? (caddr (car xs)) base)))
                                     (car xs))
                                    (else (find (cdr xs)))))))
                   (cond
                    (hit
                     (loop (cdr ps)
                           (map (lambda (p)
                                  (if (equal? (car p) (car hit))
                                      (list (car p) (lean-lcm (cadr p) d) (caddr p)
                                            (if (equal? key (car p))
                                                (car (cdddr p))
                                                (append (car (cdddr p)) (list base))))
                                      p))
                                acc)))
                    (else (loop (cdr ps) (append acc (list (list key d base '())))))))))))))

(define (lean-rmb-on? Fn fn)
  (let ((bs (lean-rmb-bases Fn fn)))
    (and (pair? bs) (<= (length bs) 5))))

; показатель k/L печатаем как у ring_nf: отрицательные — (-m : ℝ) / L

; показатель k/L печатаем как у ring_nf: отрицательные — (-m : ℝ) / L
(define (lean-rmb-kexp k L)
  (if (< k 0)
      (string-append "(-" (number->string (- 0 k)) " : ℝ) / " (number->string L))
      (string-append "(" (number->string k) " : ℝ) / " (number->string L))))

(define (lean-rmb-rhs atom k)
  (cond ((= k 1) atom)
        ((> k 1) (string-append atom " ^ " (number->string k)))
        ((= k -1) (string-append atom "⁻¹"))
        (else (string-append "(" atom " ^ " (number->string (- 0 k)) ")⁻¹"))))

(define (lean-rmb-name i k)
  (string-append "he" (number->string i) "_"
                 (if (< k 0) (string-append "m" (number->string (- 0 k))) (number->string k))))

; показатели базы: у базы-переменной — весь диапазон (в цели после field_simp появляются
; показатели, которых нет в деревьях, например -9/4), у составной — только q и q-1 из деревьев
; (иначе термы с огромной базой раздувают контекст и whnf упирается в такты)

; показатели базы: у базы-переменной — весь диапазон (в цели после field_simp появляются
; показатели, которых нет в деревьях, например -9/4), у составной — только q и q-1 из деревьев
; (иначе термы с огромной базой раздувают контекст и whnf упирается в такты)
(define (lean-rmb-sort-ints xs)
  (cond ((null? xs) '())
        (else
         (let ((m (let loop ((l xs) (best (car xs)))
                    (cond ((null? l) best)
                          ((< (car l) best) (loop (cdr l) (car l)))
                          (else (loop (cdr l) best))))))
           (cons m (lean-rmb-sort-ints (let loop ((l xs) (acc '()))
                                         (cond ((null? l) acc)
                                               ((and (= (car l) m) (not (null? acc)))
                                                (loop (cdr l) acc))
                                               ((= (car l) m) (loop (cdr l) acc))
                                               (else (loop (cdr l) (cons (car l) acc)))))))))))

(define (lean-rmb-member? x xs)
  (cond ((null? xs) #f)
        ((= x (car xs)) #t)
        (else (lean-rmb-member? x (cdr xs)))))

(define (lean-rmb-ks base L Fn fn)
  (if (symbol? base)
      (lean-rmb-krange L)
      (let loop ((ps (append (lean-frac-powers-on Fn base '())
                             (lean-frac-powers-on fn base '())))
                 (acc '()))
        (cond ((null? ps) (lean-rmb-sort-ints acc))
              (else
               (let* ((q (cdr (car ps))) (k1 (* q L)) (k2 (* (- q 1) L)))
                 (loop (cdr ps)
                       (append acc
                               (if (and (integer? k1) (not (= k1 0)) (not (= 0 (modulo k1 L))))
                                   (list k1) '())
                               (if (and (integer? k2) (not (= k2 0)) (not (= 0 (modulo k2 L))))
                                   (list k2) '())))))))))

(define (lean-rmb-krange L)
  (let ((K (if (> (* 3 L) 12) 12 (* 3 L))))
    (let loop ((k (- 0 K)) (acc '()))
      (if (> k K) (reverse acc)
          (if (or (= k 0) (= 0 (modulo k L)))
              (loop (+ k 1) acc)
              (loop (+ k 1) (cons k acc)))))))

; тактики одной базы: положительность базы, атом sq = база^(1/L), sq^L = база и мост
; «∀ p, база^p = sq^((L:ℝ) * p)» — один на базу, вместо перечисления показателей k/L
; (показатели в цели после ring_nf заранее не угадываются: там бывают -9/4, -3/4 и т. п.)

; тактики одной базы: положительность базы, атом sq = база^(1/L), sq^L = база и мост
; «∀ p, база^p = sq^((L:ℝ) * p)» — один на базу, вместо перечисления показателей k/L
; (показатели в цели после ring_nf заранее не угадываются: там бывают -9/4, -3/4 и т. п.)
; field_simp печатает двучленную базу в обратном порядке (x + sq1 против sq1 + x) —
; для такого случая печатаем второй мост с обратным порядком слагаемых
(define (lean-rmb-rev-sum e)
  (if (and (pair? e) (equal? (car e) '+) (= (length (cdr e)) 2))
      (list '+ (caddr e) (cadr e))
      e))

(define (lean-rmb-base i key L base hyps bs)
  (let* ((n (number->string i)) (s (string-append "sq" n))
         (hs (string-append "hsq" n)) (hUp (string-append "hU" n "pos"))
         (hsp (string-append "hq" n "pos")) (hL (string-append "hq" n "L"))
         (hP (string-append "hq" n "pow"))
         (hR (string-append "hq" n "rad"))
         (hp (lean-hyp-name (list '> 0 base) hyps)))
    (list
     (string-append "have " hUp " : (0 : ℝ) < " key " := by "
                    (if hp (string-append "(first | exact " hp " | linarith [" hp "])")
                        "positivity"))
     (string-append "obtain ⟨" s ", " hs "⟩ : ∃ s : ℝ, s = " key " ^ ((1 : ℝ) / "
                    (number->string L) ") := ⟨_, rfl⟩")
     (string-append "have " hsp " : (0 : ℝ) < " s " := by rw [" hs
                    "]; exact Real.rpow_pos_of_pos " hUp " (1 / " (number->string L) ")")
     (string-append "have " hL " : " s " ^ " (number->string L) " = "
                    (lean-expr (lean-rmb-atom-subst base bs i))
                    " := by rw [" hs ", ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt "
                    hUp ")]; norm_num"
                    (let ((inner (let loop ((xs bs) (j 1) (acc '()))
                                   (cond ((null? xs) (if (null? acc) "" (string-append "; try (simp only [" (lean-join acc ", ") "])")))
                                         ((and (not (= j i))
                                               (contains-sym? (lean-rmb-atom-subst base bs i)
                                                              (string->symbol (string-append "sq" (number->string j)))))
                                          (loop (cdr xs) (+ j 1) (append acc (list (string-append "← hsq" (number->string j))))))
                                         (else (loop (cdr xs) (+ j 1) acc))))))
                      inner))
     (string-append "have " hR " : " key " ^ ((1 : ℝ) / " (number->string L) ") = " s
                    " := by rw [← " hs "]")
     (string-append "have " hR "R : " (lean-expr (lean-rmb-rev-sum base)) " ^ ((1 : ℝ) / " (number->string L) ") = " s
                    " := by rw [show " (lean-expr (lean-rmb-rev-sum base)) " = " key " by ring, ← " hs "]")
     (string-append "have " hP " : ∀ p : ℝ, " (lean-expr (lean-rmb-atom-subst base bs i)) " ^ p = " s " ^ (("
                    (number->string L) " : ℝ) * p) := by intro p; rw [← " hL
                    ", ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt "
                    hsp ")]; norm_num")
     (string-append "have " hP "R : ∀ p : ℝ, "
                    (lean-expr (lean-rmb-atom-subst (lean-rmb-rev-sum base) bs i))
                    " ^ p = " s " ^ ((" (number->string L) " : ℝ) * p) := by intro p; rw [show "
                    (lean-expr (lean-rmb-atom-subst (lean-rmb-rev-sum base) bs i)) " = "
                    (lean-expr (lean-rmb-atom-subst base bs i)) " by ring]; exact " hP " p"))))

; символ базы, которого нет среди баз-переменных (для составной базы — кого выражать)

; символ базы, которого нет среди баз-переменных (для составной базы — кого выражать)
(define (lean-rmb-free-var base basekeys)
  (let loop ((vs (lean-collect-vars base '())))
    (cond ((null? vs) #f)
          ((lean-str-member? (symbol->string (car vs)) basekeys) (loop (cdr vs)))
          (else (car vs)))))

; имена гипотез вида «u ≠ 0» по их месту в списке (h<j>) — их берёт field_simp

; имена гипотез вида «u ≠ 0» по их месту в списке (h<j>) — их берёт field_simp
(define (lean-rmb-ne-names hyps)
  (let loop ((l hyps) (j 1) (acc '()))
    (cond ((null? l) (reverse acc))
          ((and (pair? (car l)) (equal? (car (car l)) '!=))
           (loop (cdr l) (+ j 1) (cons (string-append "h" (number->string j)) acc)))
          (else (loop (cdr l) (+ j 1) acc)))))

; тактики цепочки по атомам дробных степеней (список строк); мост применяется ДО ring_nf,
; чтобы база ещё совпадала с печатью дерева ответа (указание куратора 2026-11-29, п. 3)

; тактики цепочки по атомам дробных степеней (список строк); мост применяется ДО ring_nf,
; чтобы база ещё совпадала с печатью дерева ответа (указание куратора 2026-11-29, п. 3)
(define (lean-atoms-tactics Fn fn hyps)
  (if (not (lean-rmb-on? Fn fn))
      '()
      (let* ((bs (lean-rmb-bases Fn fn))
             (n (length bs))
             (basekeys (map (lambda (b) (if (symbol? (caddr b)) (symbol->string (caddr b)) "")) bs))
             (nums (let loop ((i 1) (acc '()))
                     (if (> i n) (reverse acc) (loop (+ i 1) (cons (number->string i) acc)))))
             (defs (let loop ((xs bs) (i 1) (acc '()))
                     (if (null? xs) acc
                         (loop (cdr xs) (+ i 1)
                               (append acc (lean-rmb-base i (car (car xs)) (cadr (car xs))
                                                          (caddr (car xs)) hyps bs))))))
             (bridges (let loop ((xs nums) (acc '()))
                        (if (null? xs) acc
                            (loop (cdr xs)
                                  (append acc (list (string-append "hq" (car xs) "rad")
                                                    (string-append "hq" (car xs) "radR")
                                                    (string-append "hq" (car xs) "pow")
                                                    (string-append "hq" (car xs) "powR")))))))
             ; альтернативные формы базы приводим к канонической до моста: (x^6 − 1) → (−1 + x^6)
             (alts (let loop ((xs bs) (acc '()))
                     (if (null? xs) acc
                         (loop (cdr xs)
                               (append acc
                                       (map (lambda (a)
                                              (string-append "try rw [show " (lean-expr a) " = "
                                                             (lean-expr (caddr (car xs))) " by ring]"))
                                            (car (cdddr (car xs)))))))))
             (rpowneg (map (lambda (i)
                             (string-append "Real.rpow_neg (le_of_lt hq" i "pos)")) nums))
             ; составная база: свободную переменную выражаем через атом (b = t^L - остальное);
             ; только если есть база-переменная — иначе выражать не через что (x^3+x^4 при одной базе)
             (varcnt (let loop ((xs bs) (c 0))
                       (cond ((null? xs) c)
                             ((symbol? (caddr (car xs))) (loop (cdr xs) (+ c 1)))
                             (else (loop (cdr xs) c)))))
             (subs (let loop ((xs bs) (i 1) (acc '()))
                     (if (null? xs) acc
                         (let* ((base (caddr (car xs))) (L (cadr (car xs))) (k (number->string i))
                                (v (if (and (>= varcnt 1) (not (symbol? base)))
                                       (lean-rmb-free-var base basekeys)
                                       #f)))
                           (loop (cdr xs) (+ i 1)
                                 (if v
                                     (append acc
                                             (list (string-append
                                                    "have hsub" k " : " (symbol->string v)
                                                    " = sq" k " ^ " (number->string L) " - ("
                                                    (lean-expr (simplify (list '- base v)))
                                                    ") := by have h := hq" k "L; linarith")
                                                   (string-append "try rw [hsub" k "]")))
                                     acc))))))
             ; база-переменная: подставляем её целиком, чтобы x исчез из цели
             (vsubs (let loop ((xs bs) (i 1) (acc '()))
                      (if (null? xs) acc
                          (loop (cdr xs) (+ i 1)
                                (if (symbol? (caddr (car xs)))
                                    (append acc (list (string-append "← hq" (number->string i) "L")))
                                    acc)))))
             (vsub (if (null? vsubs) ""
                       (string-append "simp only [" (lean-join vsubs ", ") "]")))
             ; мосты гипотез: у гипотезы-отношения a/b ≠ 0 field_simp спрашивает про сам
             ; числитель a (в любой печатной форме), поэтому заводим a ≠ 0 и переписываем
             ; базы на атомы (иначе форма содержит корень, а в цели — sq)
             (ratio-lines (let loop ((hs hyps) (j 1) (acc '()))
                            (if (null? hs) acc
                                (let ((k (if (pair? (car hs)) (car (car hs)) #f)))
                                  (loop (cdr hs) (+ j 1)
                                        (if (and k (pair? k) (equal? (car k) '!=)
                                                 (pair? (cadr k)) (equal? (car (cadr k)) '/))
                                            (append acc
                                                    (list (string-append
                                                           "have hn" (number->string j) " : "
                                                           (lean-expr (cadr (cadr k)))
                                                           " ≠ 0 := (div_ne_zero_iff.mp h"
                                                           (number->string j) ").1")
                                                          (string-append
                                                           "try (simp only ["
                                                           (lean-join (map (lambda (i)
                                                                             (string-append "← hsq" i))
                                                                           nums)
                                                                      ", ")
                                                           "] at hn" (number->string j) ")")))
                                            acc))))))
             (ratio-names (let loop ((hs hyps) (j 1) (acc '()))
                            (if (null? hs) (reverse acc)
                                (let ((k (if (pair? (car hs)) (car (car hs)) #f)))
                                  (loop (cdr hs) (+ j 1)
                                        (if (and k (pair? k) (equal? (car k) '!=)
                                                 (pair? (cadr k)) (equal? (car (cadr k)) '/))
                                            (cons (string-append "hn" (number->string j)) acc)
                                            acc))))))
             ; field_simp чистит x⁻¹ и (база^(1/L))⁻¹: знаменатели берём из гипотез теоремы
             ; (лишние аргументы — только предупреждения) плюс ненулевость самих атомов
             (hn (lean-hyp-names hyps))
             (fieldargs (append (if (equal? hn "") '() (list hn))
                                ratio-names
                                (map (lambda (i) (string-append "ne_of_gt hq" i "pos")) nums)))
             (closer (string-append "field_simp [" (lean-join fieldargs ", ") "]"))
             (tactics (append defs
                              ratio-lines
                              alts
                              (list (string-append "simp only [" (lean-join bridges ", ") "]"))
                              (list "norm_num")
                              ; field_simp ДО ring_nf: иначе знаменатели успевают развернуться
                              ; и перестают совпадать с гипотезами
                              (list closer)
                              (list (string-append "try (simp only [" (lean-join rpowneg ", ") ", Real.rpow_one])"))
                              subs
                              (if (equal? vsub "") '() (list vsub))
                              (list "ring_nf")
                              (list (string-append "try (simp only ["
                                                   (lean-join (map (lambda (i) (string-append "hq" i "L")) nums)
                                                              ", ")
                                                   "])"))
                              (list "ring"))))
        tactics)))

; старый путь (головы вне цепочки): та же цепочка одной попыткой, без проваливания

; старый путь (головы вне цепочки): та же цепочка одной попыткой, без проваливания
(define (lean-rmb-steps Fn fn hyps)
  (let ((ts (lean-atoms-tactics Fn fn hyps)))
    (if (null? ts)
        ""
        (string-append "  try all_goals first | ("
                       (lean-join (map (lambda (t) (string-append "(" t ")")) ts) "; ")
                       ") | skip\n"))))

; один детерминированный закрыватель, выбирает генератор (указание куратора 2026-11-29, п. 1а):
; есть базы дробных степеней — атомы + мост + field_simp с фактами; нет — поле и многочлен.
; Перебора ветвей нет: при провале остаётся одна понятная ошибка.

; один детерминированный закрыватель, выбирает генератор (указание куратора 2026-11-29, п. 1а):
; есть базы дробных степеней — атомы + мост + field_simp с фактами; нет — поле и многочлен.
; Перебора ветвей нет: при провале остаётся одна понятная ошибка.
(define (lean-closer Fn fn hyps)
  (let ((ts (lean-atoms-tactics Fn fn hyps)))
    (cond ((not (null? ts))
           (string-append "  " (lean-join ts (string-append "\n  ")) "\n"))
          ((or (lean-has-div? Fn) (lean-has-div? fn)
               (lean-has-head? Fn 'log) (lean-has-head? fn 'log))
           (string-append "  field_simp [" (lean-hyp-names hyps) "]\n  ring\n"))
          (else "  ring\n"))))

(define (lean-theorem-text-chain id f F fn Fn x conditions vars hyps)
  (let* ((params (lean-param-list vars hyps))
        (hnames (lean-hyp-names hyps))
        (facts (lean-product-haves hyps))
        (powers (if (or (lean-has-div? Fn) (lean-has-div? fn)) (lean-power-haves hyps) ""))
        ; атомы дробных степеней 3/4/6 — до ring_nf, пока деревья базы ещё свои
        (rootbr (lean-root-haves Fn fn hyps))
        (expbr (lean-exp-branches Fn fn))
        (divbr (if (or (lean-has-div? Fn) (lean-has-div? fn)
                       ; производная log даёт x⁻¹ даже в ответе без деления
                       (lean-has-head? Fn 'log) (lean-has-head? fn 'log))
                   (let ((dis (if (or (lean-frac-pow? Fn) (lean-frac-pow? fn))
                                  "qedra_discharge_cheap" "qedra_discharge")))
                     (string-append
                      ; field_simp-ветви — первыми: рациональные ответы самый частый класс
                      "    | (field_simp (discharger := " dis "); ring; done)\n"
                      "    | (field_simp (discharger := " dis "); ring_nf; done)\n"
                      ; field_simp иногда закрывает цель целиком (например ½·atan(x/2)) — тогда ring уже нечего решать
                      "    | (field_simp (discharger := " dis "); done)\n"
                      "    | (field_simp (discharger := positivity); ring; done)\n"
                      "    | (field_simp [" (lean-hyp-names hyps) "]; ring_nf; done)\n"
                      "    | (field_simp; ring; done)\n"
                      "    | (field_simp; ring_nf; done)\n"
                      ; дорогая ветвь: четыре passed прошлого пилота держались только на ней, потому в конце
                      "    | (field_simp (discharger := nlinarith); ring; done)\n"))
                   ""))
        (trigbr (if (or (lean-has-trig? Fn) (lean-has-trig? fn))
                    (string-append
                     "    | (nlinarith [Real.sin_sq_add_cos_sq x]; done)\n"
                     "    | (ring_nf; nlinarith [Real.sin_sq_add_cos_sq x]; done)\n"
                     "    | (linear_combination ((2 : ℝ) / 3 * Real.sin x) * hs; done)\n"
                     "    | (linear_combination ((2 : ℝ) / 3 * Real.cos x) * hs; done)\n"
                     ; тригонометрическая цель после очистки поля: sin² + cos² = 1
                     "    | (field_simp (discharger := qedra_discharge); nlinarith [Real.sin_sq_add_cos_sq x]; done)\n")
                    ""))
        (rpowbr (if (or (lean-frac-pow? Fn) (lean-frac-pow? fn))
                    (string-append
                     ; корни 3-й/4-й/6-й степени (ответы вида u^(1/4)): складываем показатели,
                     ; убираем степень степени и обратную форму — первыми, иначе десяток
                     ; полустепенных ветвей сожжёт такты и теорема уйдёт в timeout
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge) only [mul_assoc, qedra_rpow_inv, qedra_rpow_pow, qedra_rpow_mul_add, Real.rpow_one]; field_simp (discharger := qedra_discharge); ring; done)\n"
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge) only [mul_assoc, qedra_rpow_inv, qedra_rpow_pow, qedra_rpow_mul_add, Real.rpow_one]; field_simp (discharger := qedra_discharge); ring_nf; done)\n"
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge) only [mul_assoc, qedra_rpow_inv, qedra_rpow_pow, qedra_rpow_mul_add, Real.rpow_one]; done)\n"
                     "    | (simp only [mul_assoc, ← Real.rpow_add (by positivity)]; done)\n"
                     "    | (ring_nf; rw [← Real.rpow_add (by positivity)]; norm_num; ring; done)\n"
                     "    | (rw [← Real.rpow_neg (le_of_lt (by positivity))]; ring_nf; rw [← Real.rpow_add (by positivity)]; norm_num; ring; done)\n"
                     "    | (nth_rewrite 1 [← Real.rpow_one x]; rw [← Real.rpow_add (by positivity)]; norm_num; done)\n"
                     ; rpow-половина: две формы обратной степени (a^(−1/2) и (a^(1/2))⁻¹) приводим к одной
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_neg_half_inv]; field_simp (discharger := qedra_discharge_cheap); ring; done)\n"
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_neg_half_inv]; field_simp (discharger := qedra_discharge_cheap); done)\n"
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_neg_half_inv]; done)\n"
                     ; s², s³ и пара s·s⁻¹ внутри произведения — сворачиваем и добиваем ring
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_half_sq, qedra_rpow_half_cube, qedra_rpow_half_mul]; ring; done)\n"
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_half_sq, qedra_rpow_half_mul]; ring; done)\n"
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_half_mul, qedra_rpow_half_sq]; done)\n"
                     ; то же с делением: a^(−1/2) → a^(1/2)/a, поле очищаем field_simp, произведения — снова в квадраты
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge_cheap) only [mul_assoc, ← sq, qedra_rpow_half_neg, qedra_rpow_half_sq]; field_simp (discharger := qedra_discharge_cheap); simp (discharger := qedra_discharge_cheap) only [← sq, qedra_rpow_half_sq]; ring; done)\n"
                     ; «x⁻¹»: поле очищаем, x ≠ 0 берём из разложенной гипотезы о знаменателе
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_half_sq, qedra_rpow_half_mul]; field_simp (discharger := qedra_discharge_cheap); ring; done)\n"
                     ; √(1+x²): после field_simp нужен ring_nf (раскрыть произведения), затем s² = a и s³ = a·s
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_neg_half_inv]; field_simp (discharger := qedra_discharge_cheap); ring_nf; simp (discharger := qedra_discharge_cheap) only [← sq, qedra_rpow_half_sq, qedra_rpow_half_cube]; ring; done)\n"
                     "    | (simp (config := { failIfUnchanged := false }) (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_neg_half_inv]; field_simp (discharger := qedra_discharge_cheap); ring_nf; simp (discharger := qedra_discharge_cheap) only [← sq, qedra_rpow_half_sq, qedra_rpow_half_cube]; done)\n")
                    ""))
        (nmode (and (lean-node-ok? Fn) (lean-node-ok? fn)))
        (nodebody (if (and (lean-node-ok? Fn) (lean-node-ok? fn))
                    (lean-node-body Fn x hyps (lean-closer Fn fn hyps))
                    ""))
        (hbody (if (and (lean-node-ok? Fn) (lean-node-ok? fn)) "" (lean-deriv-body Fn x hyps))))
    (string-append
     "import Mathlib\n"
     "open Real\n"
     "\n"
     lean-helper-lemmas
     "-- qedra: integrate(" (math-print f) ", " (symbol->string x) ") -> " (math-print F)
     "; conditions: " (lean-conditions-comment conditions) "\n"
     "theorem qedra_int_" id (if (equal? params "") "" (string-append " " params)) " :\n"
     "    HasDerivAt (fun x : ℝ => " (lean-expr Fn) ") (" (lean-expr fn) ") x := by\n"
     nodebody
     (if nmode
         ""
         (string-append
       hbody
       "  try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, id_eq, Function.comp_apply] at h\n"
       "  change HasDerivAt (fun x : ℝ => " (lean-expr Fn) ") _ x at h\n"
       facts
       powers
       "  convert h using 1\n"
       "  try simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.sub_apply, Pi.div_apply, Pi.inv_apply, Real.sqrt_eq_rpow]\n"
       rootbr
       "  try ring_nf at *\n"
       (lean-root-steps Fn fn)
       (lean-rmb-steps Fn fn hyps)
       "  try have hs := Real.sin_sq_add_cos_sq x\n"
       "  all_goals first\n"
       expbr
       "    | (ring; done)\n"
       "    | (ring_nf; done)\n"
       "    | (norm_num; done)\n"
       divbr
       trigbr
         ))
     ; страж пустых теорем: только когда кроме x нет параметров (свидетеля для них не подобрать)
     (if (null? vars)
         (lean-vacuity-example id hyps x)
         ""))))

; Учёт покрытия: #f — ответ переводится, иначе символ-причина (голова, float, value,
; symbolic-exponent). Классификация ровно та же, что у генератора теорем.
(define (lean-head-status f F)
  (or (lean-bad-head (lean-normalize f)) (lean-bad-head (lean-normalize F))))

(define (lean-emit-antiderivative f F x conditions &rest rest)
  (let* ((id (if (null? rest) "antiderivative" (to-string (car rest))))
         (fn (lean-normalize f))
         (Fn (lean-normalize F))
         (bad (or (lean-bad-head fn) (lean-bad-head Fn))))
    (if bad
        (list 'unsupported (lean-unsupported-reason bad))
        (let ((ce (lean-conditions-entries (lean-list-of-conditions conditions) '())))
          (if (equal? (car ce) 'unsupported)
              ce
              (let* ((hyps0 (cadr ce))
                     (hyps (lean-collect-hyps Fn x (lean-collect-hyps fn x hyps0)))
                     (vars (sort (lean-collect-vars fn (lean-collect-vars Fn '()))
                                 (lambda (a b) (string<? (symbol->string a) (symbol->string b)))))
                     (conds (map lean-cond-core (lean-list-of-conditions conditions))))
                (lean-theorem-text id f F fn Fn x conds vars hyps (if (and (pair? (cdr rest))) (cadr rest) (quote plain)))))))))

; ----- хеш текста .lean (полиномиальный, UTF-16; одинаков в Lisp и в сборщике результатов) -----

(define lean-alphabet
  (string-append " !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`"
                 "abcdefghijklmnopqrstuvwxyz{|}~\n\tℝ≠≤≥∧∨¬⁻¹π→·×…"))

(define (lean-hash s)
  (let loop ((i 0) (h 0))
    (if (>= i (string-length s))
        (string-append (number->string (string-length s)) "-" (number->string h))
        (let* ((c (string-ref s i))
               (k (string-index lean-alphabet c))
               (v (if k (+ k 1) 250)))
          (loop (+ i 1) (modulo (+ (* h 131) v) 4294967296))))))

; ----- приём результатов Lean (LEAN.L3): записи по хешу текста .lean -----

(define lean-results '())
(define lean-results-loaded #f)

(define (lean-results-add hash status file lemma toolchain log)
  (begin
    (set! lean-results (cons (list hash status file lemma toolchain log) lean-results))
    (set! lean-results-loaded #t)
    #t))

(define (lean-results-clear)
  (begin (set! lean-results '()) (set! lean-results-loaded #f) #t))

(define (lean-results-count) (length lean-results))

(define (lean-result-for source)
  (let ((h (lean-hash source)))
    (let loop ((rs lean-results))
      (cond ((null? rs) #f)
            ((equal? (car (car rs)) h) (car rs))
            (else (loop (cdr rs)))))))

; статус по тексту .lean: запись с тем же хешем либо not-run
(define (lean-status source)
  (let ((r (lean-result-for source)))
    (if r
        (list (cons 'status (nth r 1)) (cons 'file (nth r 2)) (cons 'lemma (nth r 3))
              (cons 'toolchain (nth r 4)) (cons 'log (nth r 5)))
        (list (cons 'status "not-run") (cons 'file "") (cons 'lemma "")
              (cons 'toolchain lean-toolchain) (cons 'log "")))))

; сертификат для MCP: source + статус (generated, если результаты ещё не принимались)
(define (lean-certificate f F x conditions)
  (let ((res (lean-emit-antiderivative f F x conditions "antiderivative")))
    (if (string? res)
        (let ((st (lean-status res)))
          (cons (cons 'source res)
                (if (equal? (cdr (assoc 'status st)) "not-run")
                    (if lean-results-loaded st (cons (cons 'status "generated") (cdr st)))
                    st)))
        (list (cons 'status "unsupported")
              (cons 'reason (if (pair? res) (cadr res) "ответ не переводится"))
              (cons 'source "") (cons 'file "") (cons 'lemma "")
              (cons 'toolchain lean-toolchain) (cons 'log "")))))

(define (lean-theorem-text-legacy id f F fn Fn x conditions vars hyps)
  (let ((params (lean-param-list vars hyps))
        (hnames (lean-hyp-names hyps))
        (facts (lean-product-haves hyps))
        (powers (if (or (lean-has-div? Fn) (lean-has-div? fn)) (lean-power-haves hyps) ""))
        ; атомы дробных степеней 3/4/6 — до ring_nf, пока деревья базы ещё свои
        (rootbr (lean-root-haves Fn fn hyps))
        (expbr (lean-exp-branches Fn fn))
        (divbr (if (or (lean-has-div? Fn) (lean-has-div? fn)
                       ; производная log даёт x⁻¹ даже в ответе без деления
                       (lean-has-head? Fn 'log) (lean-has-head? fn 'log))
                   (let ((dis (if (or (lean-frac-pow? Fn) (lean-frac-pow? fn))
                                  "qedra_discharge_cheap" "qedra_discharge")))
                     (string-append
                      ; field_simp-ветви — первыми: рациональные ответы самый частый класс
                      "    | (field_simp (discharger := " dis "); ring; done)\n"
                      "    | (field_simp (discharger := " dis "); ring_nf; done)\n"
                      ; field_simp иногда закрывает цель целиком (например ½·atan(x/2)) — тогда ring уже нечего решать
                      "    | (field_simp (discharger := " dis "); done)\n"
                      "    | (field_simp (discharger := positivity); ring; done)\n"
                      "    | (field_simp [" (lean-hyp-names hyps) "]; ring_nf; done)\n"
                      "    | (field_simp; ring; done)\n"
                      "    | (field_simp; ring_nf; done)\n"
                      ; дорогая ветвь: четыре passed прошлого пилота держались только на ней, потому в конце
                      "    | (field_simp (discharger := nlinarith); ring; done)\n"))
                   ""))
        (trigbr (if (or (lean-has-trig? Fn) (lean-has-trig? fn))
                    (string-append
                     "    | (nlinarith [Real.sin_sq_add_cos_sq x]; done)\n"
                     "    | (ring_nf; nlinarith [Real.sin_sq_add_cos_sq x]; done)\n"
                     "    | (linear_combination ((2 : ℝ) / 3 * Real.sin x) * hs; done)\n"
                     "    | (linear_combination ((2 : ℝ) / 3 * Real.cos x) * hs; done)\n"
                     ; тригонометрическая цель после очистки поля: sin² + cos² = 1
                     "    | (field_simp (discharger := qedra_discharge); nlinarith [Real.sin_sq_add_cos_sq x]; done)\n")
                    ""))
        (rpowbr (if (or (lean-frac-pow? Fn) (lean-frac-pow? fn))
                    (string-append
                     ; корни 3-й/4-й/6-й степени (ответы вида u^(1/4)): складываем показатели,
                     ; убираем степень степени и обратную форму — первыми, иначе десяток
                     ; полустепенных ветвей сожжёт такты и теорема уйдёт в timeout
                     "    | (simp (discharger := qedra_discharge) only [mul_assoc, qedra_rpow_inv, qedra_rpow_pow, qedra_rpow_mul_add, Real.rpow_one]; field_simp (discharger := qedra_discharge); ring; done)\n"
                     "    | (simp (discharger := qedra_discharge) only [mul_assoc, qedra_rpow_inv, qedra_rpow_pow, qedra_rpow_mul_add, Real.rpow_one]; field_simp (discharger := qedra_discharge); ring_nf; done)\n"
                     "    | (simp (discharger := qedra_discharge) only [mul_assoc, qedra_rpow_inv, qedra_rpow_pow, qedra_rpow_mul_add, Real.rpow_one]; done)\n"
                     "    | (simp only [mul_assoc, ← Real.rpow_add (by positivity)]; done)\n"
                     "    | (ring_nf; rw [← Real.rpow_add (by positivity)]; norm_num; ring; done)\n"
                     "    | (rw [← Real.rpow_neg (le_of_lt (by positivity))]; ring_nf; rw [← Real.rpow_add (by positivity)]; norm_num; ring; done)\n"
                     "    | (nth_rewrite 1 [← Real.rpow_one x]; rw [← Real.rpow_add (by positivity)]; norm_num; done)\n"
                     ; rpow-половина: две формы обратной степени (a^(−1/2) и (a^(1/2))⁻¹) приводим к одной
                     "    | (simp (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_neg_half_inv]; field_simp (discharger := qedra_discharge_cheap); ring; done)\n"
                     "    | (simp (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_neg_half_inv]; field_simp (discharger := qedra_discharge_cheap); done)\n"
                     "    | (simp (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_neg_half_inv]; done)\n"
                     ; s², s³ и пара s·s⁻¹ внутри произведения — сворачиваем и добиваем ring
                     "    | (simp (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_half_sq, qedra_rpow_half_cube, qedra_rpow_half_mul]; ring; done)\n"
                     "    | (simp (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_half_sq, qedra_rpow_half_mul]; ring; done)\n"
                     "    | (simp (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_half_mul, qedra_rpow_half_sq]; done)\n"
                     ; то же с делением: a^(−1/2) → a^(1/2)/a, поле очищаем field_simp, произведения — снова в квадраты
                     "    | (simp (discharger := qedra_discharge_cheap) only [mul_assoc, ← sq, qedra_rpow_half_neg, qedra_rpow_half_sq]; field_simp (discharger := qedra_discharge_cheap); simp (discharger := qedra_discharge_cheap) only [← sq, qedra_rpow_half_sq]; ring; done)\n"
                     ; «x⁻¹»: поле очищаем, x ≠ 0 берём из разложенной гипотезы о знаменателе
                     "    | (simp (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_half_sq, qedra_rpow_half_mul]; field_simp (discharger := qedra_discharge_cheap); ring; done)\n"
                     ; √(1+x²): после field_simp нужен ring_nf (раскрыть произведения), затем s² = a и s³ = a·s
                     "    | (simp (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_neg_half_inv]; field_simp (discharger := qedra_discharge_cheap); ring_nf; simp (discharger := qedra_discharge_cheap) only [← sq, qedra_rpow_half_sq, qedra_rpow_half_cube]; ring; done)\n"
                     "    | (simp (discharger := qedra_discharge_cheap) only [mul_assoc, qedra_rpow_neg_half_inv]; field_simp (discharger := qedra_discharge_cheap); ring_nf; simp (discharger := qedra_discharge_cheap) only [← sq, qedra_rpow_half_sq, qedra_rpow_half_cube]; done)\n")
                    ""))
        (hbody (lean-deriv-body Fn x hyps)))
    (string-append
     "import Mathlib\n"
     "open Real\n"
     "\n"
     lean-helper-lemmas
     "-- qedra: integrate(" (math-print f) ", " (symbol->string x) ") -> " (math-print F)
     "; conditions: " (lean-conditions-comment conditions) "\n"
     "theorem qedra_int_" id (if (equal? params "") "" (string-append " " params)) " :\n"
     "    HasDerivAt (fun x : ℝ => " (lean-expr Fn) ") (" (lean-expr fn) ") x := by\n"
     hbody
     ; терм производной несёт функцию в виде pointwise-комбинации ((fun x => 5) * id - …);
     ; разворачиваем её, иначе change на напечатанную форму не проходит («not definitionally equal»)
     "  try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, id_eq, Function.comp_apply] at h\n"
     "  change HasDerivAt (fun x : ℝ => " (lean-expr Fn) ") _ x at h\n"
     ; факты про произведения — до convert: convert иногда закрывает цель целиком,
     ; и тогда have упал бы с «No goals to be solved»
     facts
     powers
     "  convert h using 1\n"
     "  try simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.sub_apply, Pi.div_apply, Pi.inv_apply, Real.sqrt_eq_rpow]\n"
     rootbr
     "  try ring_nf at *\n"
     (lean-root-steps Fn fn)
     "  try have hs := Real.sin_sq_add_cos_sq x\n"
     "  all_goals first\n"
     expbr
     "    | (ring; done)\n"
     "    | (ring_nf; done)\n"
     ; раньше здесь стояло (ring_nf; ring; done): ring_nf уже нормализует, а ring после него
     ; падал на целях-неравенствах и платил whnf на огромных термах (6 раз за теорему)
     "    | (norm_num; done)\n"
     divbr
     trigbr
     rpowbr
     ; страж пустых теорем: только когда кроме x нет параметров (свидетеля для них не подобрать)
     (if (null? vars)
         (lean-vacuity-example id hyps x)
         ""))))

; Учёт покрытия: #f — ответ переводится, иначе символ-причина (голова, float, value,
; symbolic-exponent). Классификация ровно та же, что у генератора теорем.

; цепочка узлов включается только там, где разбор атома дал ровно одну базу;
; остальным теоремам — прежний путь через convert (он проверен на 8/8)
(define (lean-theorem-text id f F fn Fn x conditions vars hyps mode)
  (if (and (equal? mode (quote chain)) (lean-rmb-eligible? Fn fn))
      (lean-theorem-text-chain id f F fn Fn x conditions vars hyps)
      (lean-theorem-text-legacy id f F fn Fn x conditions vars hyps)))

; сколько РАЗЛИЧНЫХ баз у дробных степеней ответа и производной (по значению, не по печати);
; падающий lean-rmb-bases здесь не вызывается
; цепочка узлов включается только вторым проходом (после провала обычного сертификата)
(define *lean-chain* #f)

(define (lean-rmb-unique-bases Fn fn)
  (let loop ((xs (append (lean-frac-powers Fn '()) (lean-frac-powers fn '()))) (acc '()))
    (if (not (pair? xs))
        acc
        (let ((b (if (pair? (car xs)) (car (car xs)) #f)))
          (if (not b)
              (loop (cdr xs) acc)
              (let ((seen (let find ((ys acc))
                            (cond ((null? ys) #f)
                                  (else (let ((d (if (lean-same-expr? b (car ys)) 0 1)))
                                          (if (equal? 0 d) #t (find (cdr ys)))))))))
                (loop (cdr xs) (if seen acc (cons b acc)))))))))

(define (lean-rmb-eligible? Fn fn)
  (let ((n (length (lean-rmb-unique-bases Fn fn)))) (and (>= n 1) (<= n 5))))
