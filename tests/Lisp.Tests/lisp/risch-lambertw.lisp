; risch-lambertw: интегралы с W(u(x)) подстановкой v = W(u) (шаг RISCH.LW.PL, П2; lib/risch/lambertw.lisp).
; Представители — research/risch/lw-polylog-tasks.tsv, глава 8.9 (вход и эталон). Оракул ответа —
; численная производная (независимо от внутреннего int-check): |F′ − f| мала в точках с W ≥ 0.
; Подделки f = G′ (G с W) получают ответ или #f, но сертификата не бывает: для них подстановка даёт элементарный
; интеграл по v. Сертификат «неэлементарно в классе элементарных + W» выдаёт rs-lambertw-decision (answer/cert/#f);
; rs-lambertw-integrate отдаёт наружу только ответ (F) и по-прежнему #f при сертификате.

; ответ F есть (без integrate), и |F′ − f| мала в каждой точке pt
(define (lwt-dok? f pts)
  (let* ((F (rs-lambertw-integrate f 'x)) (dF (and (not (equal? F #f)) (diff 'x F))))
    (and (not (equal? F #f)) (not (contains-sym? F 'integrate)) dF
         (every? (lambda (pt)
                   (let ((u (eval-num (subst pt f))) (v (eval-num (subst pt dF))))
                     (and (number? u) (number? v) (< (abs (- u v)) (* 0.0001 (+ 1 (abs u)))))))
                 pts))))

(define lwt-pts '(((x 1.3) (a 0.7) (b 0.4) (d 1.1)) ((x 2.1) (a 0.7) (b 0.4) (d 1.1))))

(deftest "risch-lambertw: u = a + b·x (линейная обратимость) — ответ и численная проверка"
  (assert-true (lwt-dok? '(lambert_w (* a x)) lwt-pts))                          ; 8.9/63
  (assert-true (lwt-dok? '(lambert_w (+ a (* b x))) lwt-pts))                    ; 8.9/3
  (assert-true (lwt-dok? '(* x (lambert_w (+ a (* b x)))) lwt-pts))              ; 8.9/26
  (assert-true (lwt-dok? '(^ (lambert_w (+ a (* b x))) 2) lwt-pts))              ; 8.9/33
  (assert-true (lwt-dok? '(^ (lambert_w (+ a (* b x))) 4) lwt-pts))              ; 8.9/0
  (assert-true (lwt-dok? '(* (^ x 2) (^ (* d (+ 1 (lambert_w (+ a (* b x))))) -1)) lwt-pts))) ; 8.9/55

(deftest "risch-lambertw: u = a·x, дроби по W — ответ, в том числе точная форма"
  (assert-equal (rs-lambertw-integrate '(^ (+ 1 (lambert_w (* a x))) -1) 'x)     ; 8.9/349
                '(* x (^ (lambert_w (* a x)) -1)))
  (assert-equal (rs-lambertw-integrate '(^ (* x (+ 1 (lambert_w (* a x)))) -1) 'x) ; 8.9/350
                '(log (lambert_w (* a x))))
  (assert-true (lwt-dok? '(* x (^ (lambert_w (* a x)) -1)) lwt-pts))             ; 8.9/94
  (assert-true (lwt-dok? '(* (^ x 3) (^ (+ 1 (lambert_w (* a x))) -1)) lwt-pts)) ; 8.9/346
  (assert-true (lwt-dok? '(* (^ x 3) (lambert_w (* a x))) lwt-pts))              ; 8.9/60
  (assert-true (lwt-dok? '(* (^ x 3) (^ (lambert_w (* a x)) -1)) lwt-pts))      ; 8.9/92
  (assert-true (lwt-dok? '(^ (* x (^ (lambert_w (* a x)) 3)) -1) lwt-pts)))      ; 8.9/116

(deftest "risch-lambertw: u = a·xⁿ, степени x, кратные n (n = 2)"
  (assert-true (lwt-dok? '(* x (lambert_w (* a (^ x 2)))) lwt-pts))              ; 8.9/154
  (assert-true (lwt-dok? '(* (^ (lambert_w (* a (^ x 2))) 2) (^ x -1)) lwt-pts)) ; 8.9/167
  (assert-true (lwt-dok? '(* x (^ (lambert_w (* a (^ x 2))) 3)) lwt-pts))        ; 8.9/177
  (assert-true (lwt-dok? '(* (^ x 5) (^ (lambert_w (* a (^ x 2))) -1)) lwt-pts)) ; 8.9/188
  (assert-true (lwt-dok? '(* x (^ (+ 1 (lambert_w (* a (^ x 2)))) -1)) lwt-pts)) ; 8.9/356
  (assert-true (lwt-dok? '(^ (* x (lambert_w (* a (^ x 2)))) -1) lwt-pts)))      ; 8.9/194 (логарифм)

(deftest "risch-lambertw: u = a/xⁿ (n < 0) — ответ"
  (assert-true (lwt-dok? '(^ (lambert_w (* a (^ x -1))) 2) lwt-pts))             ; 8.9/289
  (assert-true (lwt-dok? '(* (lambert_w (* a (^ x -1))) (^ x -4)) lwt-pts))      ; 8.9/253
  (assert-equal (rs-lambertw-integrate '(^ (* x (+ 1 (lambert_w (* a (^ x -1))))) -1) 'x) ; 8.9/366
                '(* -1 (log (lambert_w (* a (^ x -1)))))))

(deftest "risch-lambertw: дробные n = 1/2, 1/3, 1/4 и степень W^(−1/2)"
  (assert-true (lwt-dok? '(^ (lambert_w (* a (^ x 1/2))) -1) lwt-pts))           ; 8.9/290
  (assert-true (lwt-dok? '(^ (lambert_w (* a (^ x 1/3))) -2) lwt-pts))           ; 8.9/291
  (assert-true (lwt-dok? '(^ (lambert_w (* a (^ x 1/4))) -3) lwt-pts))           ; 8.9/292
  (assert-true (lwt-dok? '(^ (* x (^ (lambert_w (* a (^ x 2))) 1/2)) -1) lwt-pts)) ; 8.9/233
  (assert-true (lwt-dok? '(* (^ (lambert_w (* a (^ x -1))) 1/2) (^ x -1)) lwt-pts))) ; 8.9/269

(deftest "risch-lambertw: Ei/erf-класс и вне подстановки — ровно #f, сертификата нет"
  (assert-equal (rs-lambertw-integrate '(* (^ x -4) (^ (+ 1 (lambert_w (* a x))) -1)) 'x) #f) ; 8.9/353
  (assert-equal (rs-lambertw-integrate '(^ (lambert_w (* a x)) -2) 'x) #f)                     ; 8.9/297
  (assert-equal (rs-lambertw-integrate '(^ (* (^ x 3) (^ (lambert_w (* a x)) 2)) -1) 'x) #f)   ; 8.9/108
  (assert-equal (rs-lambertw-integrate '(* x (^ (lambert_w (* a (^ x 2))) -1)) 'x) #f)         ; 8.9/192
  (assert-equal (rs-lambertw-integrate '(^ (lambert_w (* a (^ x 1/2))) -3) 'x) #f)             ; 8.9/298
  (assert-equal (rs-lambertw-integrate '(^ (+ 1 (lambert_w (* a (^ x -1)))) -1) 'x) #f)        ; 8.9/365
  ; вне класса подстановки: W(W(x)) — вложенность, W(x·e^W(x)) — W в показателе аргумента,
  ; W(x + log x) — u не обратима элементарно, W(a) — аргумент без x, W(a·xᵖ) — символический показатель
  (assert-equal (rs-lambertw-integrate '(lambert_w (lambert_w x)) 'x) #f)
  (assert-equal (rs-lambertw-integrate '(lambert_w (* x (exp (lambert_w x)))) 'x) #f)
  (assert-equal (rs-lambertw-integrate '(lambert_w (+ x (log x))) 'x) #f)
  (assert-equal (rs-lambertw-integrate '(lambert_w a) 'x) #f)
  (assert-equal (rs-lambertw-integrate '(^ (lambert_w (* a (^ x p))) -1) 'x) #f))

(deftest "risch-lambertw: подделки f = G′ (G с W) — ответ или #f, но не сертификат"
  ; подделки внутри класса: производная выписывается (проверяем численно)
  (assert-true (lwt-dok? (diff 'x '(* x (lambert_w (* a x)))) lwt-pts))
  (assert-true (lwt-dok? (diff 'x '(* (^ x 2) (^ (lambert_w (+ a (* b x))) 2))) lwt-pts))
  (assert-true (lwt-dok? (diff 'x '(* (^ x 2) (lambert_w (* a (^ x 2))))) lwt-pts))
  ; подделки вне класса (чётные степени x при n = 2, смесь с eˣ): «не знаю» допустимо, сертификат — нет
  (let ((r (rs-lambertw-integrate (diff 'x '(* x (lambert_w (* a (^ x 2))))) 'x)))
    (assert-true (or (equal? r #f)
                     (and (not (contains-sym? r 'integrate)) (not (contains-sym? r 'risch-nonelementary))))))
  (let ((r (rs-lambertw-integrate (diff 'x '(+ (* x (lambert_w (* a x))) (exp x))) 'x)))
    (assert-true (or (equal? r #f) (not (contains-sym? r 'risch-nonelementary))))))

; ---------- сертификат «неэлементарно в классе элементарных + W» (шаг RISCH.LW.PL, П2) ----------
; decision → (answer F) | (cert note) | #f; класс в сертификате называется точно (не «неэлементарно» вообще),
; на подделках f = G′ (элементарная G с W) сертификата быть не может — только answer или #f
(define (lwt-decision f) (risch::rs-lambertw-decision f 'x))          ; приватное имя модуля risch

(define (lwt-cert? f)                                                 ; (cert note) с фразой класса
  (let ((d (lwt-decision f)))
    (and (pair? d) (equal? (car d) 'cert) (string? (cadr d))
         (string-contains? (cadr d) "неэлементарно в классе элементарных + W"))))

(deftest "risch-lambertw: сертификат «неэлементарно в классе элементарных + W» на неэлементарных входах"
  (assert-true (lwt-cert? '(^ (lambert_w x) -2)))                        ; 8.9/297 при a = 1: u = x, Ei-класс
  (assert-true (lwt-cert? '(^ (lambert_w (+ a (* b x))) -2)))            ; u = a + b·x (линейная инверсия)
  (assert-true (lwt-cert? '(* x (^ (lambert_w (* a (^ x 2))) -2))))      ; u = a·x² (алгебраическое расширение)
  (assert-true (lwt-cert? '(^ (+ 1 (lambert_w (* a (^ x -1)))) -1)))     ; u = a/x (n = −1)
  (assert-true (lwt-cert? '(^ (lambert_w (* a (^ x 1/2))) -3)))          ; 8.9/298: дробное n = 1/2
  ; довод сертификата: подстановка v = W(u), поле v и доказательство Риша (теорема Лиувилля)
  (let ((n (cadr (lwt-decision '(^ (lambert_w x) -2)))))
    (assert-true (and (string-contains? n "v = W(u)") (string-contains? n "C(v, e^v)")
                      (string-contains? n "Риша") (string-contains? n "Лиувилля")))))

(deftest "risch-lambertw: при сертификате rs-lambertw-integrate по-прежнему #f (контракт сохранён)"
  (assert-equal (rs-lambertw-integrate '(^ (lambert_w x) -2) 'x) #f)
  (assert-equal (rs-lambertw-integrate '(^ (lambert_w (+ a (* b x))) -2) 'x) #f)
  (assert-equal (rs-lambertw-integrate '(* x (^ (lambert_w (* a (^ x 2))) -2)) 'x) #f)
  (assert-equal (rs-lambertw-integrate '(^ (+ 1 (lambert_w (* a (^ x -1)))) -1) 'x) #f)
  ; ответ и сертификат разделены: (answer F) у decision, тот же F у integrate
  (let ((d (lwt-decision '(^ (+ 1 (lambert_w (* a x))) -1))))
    (assert-true (and (pair? d) (equal? (car d) 'answer)
                      (equal? (cadr d) (rs-lambertw-integrate '(^ (+ 1 (lambert_w (* a x))) -1) 'x))))))

(deftest "risch-lambertw: на подделках f = G′ сертификата нет (answer или #f)"
  (for-each (lambda (G)
              (let ((d (lwt-decision (diff 'x G))))
                (assert-true (or (equal? d #f) (and (pair? d) (equal? (car d) 'answer))))))
            '((* x (lambert_w (* a x)))
              (* (^ x 2) (^ (lambert_w (+ a (* b x))) 2))
              (* (^ x 2) (lambert_w (* a (^ x 2))))
              (* x (lambert_w (* a (^ x 2))))
              (^ (lambert_w (* a x)) -1)
              (* (^ x 3) (^ (lambert_w (* a x)) -1))
              (+ (* x (lambert_w (* a x))) (exp x))
              (* (lambert_w x) (exp (lambert_w x)))))
  ; вне класса подстановки — сертификата тоже нет
  (assert-equal (lwt-decision '(lambert_w (lambert_w x))) #f)
  (assert-equal (lwt-decision '(lambert_w (+ x (log x)))) #f)
  (assert-equal (lwt-decision '(lambert_w a)) #f)
  (assert-equal (lwt-decision '(^ (lambert_w (* a (^ x p))) -1)) #f)
  ; сведение не прошло (x^{k+1} не кратно n) — сертификата нет, хотя интеграл и неэлементарен
  (assert-equal (lwt-decision '(^ (lambert_w (* a (^ x 2))) -2)) #f))

; ---------- дробные степени W: сертификат через алгебраическое расширение v = t^q (шаг RISCH.LW.PL, П5) ----------
; Все 104 erf/erfi-задачи (эталон с erf/erfi): подстановка v = W(u) даёт дробную степень v, она снимается
; заменой v = t^q (q наименьшее, при котором все степени t целые); доказательство Риша над ℚ(t) переносится
; на исходный интеграл. Входы — через (math-eval …), как в шине.
(deftest "risch-lambertw: дробные степени W (erf/erfi-класс) — сертификат через v = t^q"
  (assert-true (lwt-cert? (math-eval "(c*lambert_w(a + b*x))^(3/2)")))            ; 8.9/10 (erfi)
  (assert-true (lwt-cert? (math-eval "(c*lambert_w(a + b*x))^(5/2)")))            ; 8.9/9
  (assert-true (lwt-cert? (math-eval "1/(x^2*sqrt(c*lambert_w(a*x)))")))          ; 8.9/135 (erf)
  (assert-true (lwt-cert? (math-eval "sqrt(c*lambert_w(a*x))/x^3")))              ; 8.9/125
  (assert-true (lwt-cert? (math-eval "x^(-2*n - 1)*(c*lambert_w(a*x^n))^(11/2)"))) ; 8.9/311 (символьный n)
  (assert-true (lwt-cert? (math-eval "x^(2*n - 1)/(c*lambert_w(a*x^n))^(9/2)")))  ; 8.9/333 (символьный n)
  ; довод: алгебраическое расширение v = t^q и доказательство Риша; контракт integrate при сертификате — #f
  (let ((n (cadr (lwt-decision (math-eval "(c*lambert_w(a + b*x))^(3/2)")))))
    (assert-true (and (string-contains? n "неэлементарно в классе элементарных + W")
                      (string-contains? n "v = W(u)") (string-contains? n "v = t^")
                      (string-contains? n "Риша") (string-contains? n "Лиувилля"))))
  (assert-equal (rs-lambertw-integrate (math-eval "(c*lambert_w(a + b*x))^(3/2)") 'x) #f))

; ---------- символический показатель W: структурный сертификат Γ-класса ----------
; 19 задач неполной Γ (эталон с uppergamma): f — одно слагаемое из x^a и (c·W(u))^b с символическим
; показателем, ровно один атом W, u = a·x^k (k числовое) или a + b·x; подстановка v не даёт условия Риша,
; класс доказывается структурно (research/risch/lw-polylog.md §4).
(deftest "risch-lambertw: символический показатель W (Γ-класс) — структурный сертификат"
  (assert-true (lwt-cert? (math-eval "(c*lambert_w(a*x))^p/x^2")))        ; 8.9/142
  (assert-true (lwt-cert? (math-eval "x*(c*lambert_w(a*x))^p")))          ; 8.9/140
  (assert-true (lwt-cert? (math-eval "x^m*(c*lambert_w(a*x))^p")))        ; 8.9/150
  (assert-true (lwt-cert? (math-eval "x^m/(d*lambert_w(a*x) + d)")))      ; 8.9/380 (знаменатель d·(W+1))
  (assert-true (lwt-cert? (math-eval "x^m/sqrt(c*lambert_w(a*x))")))      ; 8.9/149 (дробный показатель W)
  (assert-true (lwt-cert? (math-eval "x^m/lambert_w(a*x)^2")))            ; 8.9/147
  (assert-true (lwt-cert? (math-eval "(c*lambert_w(a + b*x))^n")))        ; 8.9/23 (линейное u)
  (assert-true (lwt-cert? (math-eval "(c*lambert_w(a/x))^p/x^2")))        ; 8.9/284 (u = a/x)
  ; довод называет класс и символический показатель
  (let ((n (cadr (lwt-decision (math-eval "(c*lambert_w(a*x))^p/x^2")))))
    (assert-true (and (string-contains? n "неэлементарно в классе элементарных + W")
                      (string-contains? n "символический показатель")
                      (string-contains? n "lw-polylog.md"))))
  (assert-equal (rs-lambertw-integrate (math-eval "(c*lambert_w(a*x))^p/x^2") 'x) #f))

(deftest "risch-lambertw: подделки с символической/дробной степенью W — сертификата нет"
  ; производные W-выражений (f = G′): сумма или x⁻¹ при (1+W) — структурный сертификат не выдаётся
  (for-each (lambda (G)
              (let ((d (lwt-decision (try (diff 'x G) (lambda (e) #f)))))
                (assert-true (or (equal? d #f) (and (pair? d) (equal? (car d) 'answer))))))
            (list '(^ (* c (lambert_w (* a x))) p)                       ; p·c^p·W^p/(x·(1+W))
                  '(^ (lambert_w (* a (^ x 2))) p)                       ; 2p·W^p/(x·(1+W))
                  '(^ (lambert_w (/ a x)) p)                             ; −p·W^p/(x·(1+W))
                  '(^ (lambert_w (* a (^ x p))) -1)                      ; u с символьным показателем
                  '(* x (^ (lambert_w (* a x)) p))))
  ; сумма не проходит (производная x^m·W(a·x) = m·x^{m−1}·W + x^{m-1}·W/(1+W))
  (assert-true (not (lwt-cert? (diff 'x '(* (^ x m) (lambert_w (* a x)))))))
  ; x⁻¹ при W^p — логарифмический (элементарный) случай: сертификата нет
  (assert-true (not (lwt-cert? '(* (^ x -1) (^ (lambert_w (* a x)) p)))))
  ; числовые показатели вне подстановки — по-прежнему #f
  (assert-equal (lwt-decision '(lambert_w (* a (^ x p)))) #f))

; символьные подделки П4: на W-подделках f = G′ сертификата нет (набор из lib/risch/lwpl-fuzz.lisp)
(load "lib/risch/lwpl-fuzz.lisp")
(deftest "risch-lambertw: символьные подделки lwpl-sym-fakes — сертификата нет"
  (let ((ws (filter (lambda (p) (contains-sym? (cadr p) 'lambert_w)) (lwpl-sym-fakes))))
    (assert-true (>= (length ws) 1))
    (for-each (lambda (p)
                (let ((d (lwt-decision (car p))))
                  (assert-true (or (equal? d #f) (and (pair? d) (equal? (car d) 'answer))))))
              ws)))

; ---------- ответы при дробных степенях W (шаг RISCH.LW.PL: последние 18 элементарных W-задач таблицы) ----------
; sqrt(c·W) и дробные степени W не берутся полем v (там остаётся радикал (c·t²)^{1/2}); решает прямая замена
; v = t^q вместе с x = (t^q·e^{t^q}/c)^{1/n}: G(t) = f·dx/dt лежит в ℚ(t, e^{t^q}). При чётном q замена t^m → v^{m/q}
; теряет знак t (t^q = |t|^q) — у чётной по x подынтегральной ответ нечётен по x, поэтому в ответе есть множитель
; sign(x) = x/|x|; проверка — численной производной в точках x > 0 и x < 0 (lwt-dok?), плюс чётность/нечётность F.
(define lwt-pts-c '(((x 1.3) (a 0.7) (c 1.1)) ((x 2.1) (a 0.7) (c 1.1))))
(define lwt-pts-c-neg '(((x -1.3) (a 0.7) (c 1.1)) ((x -2.1) (a 0.7) (c 1.1))))
; показатели n и p заданы численно (n = 2, p = 1/2): тот же вход, что у стенда, но вычислимый по точкам
(define lwt-pts-np '(((x 1.3) (a 0.7) (c 1.1) (n 2) (p 1/2)) ((x 2.1) (a 0.7) (c 1.1) (n 2) (p 1/2))
                     ((x -1.3) (a 0.7) (c 1.1) (n 2) (p 1/2)) ((x -2.1) (a 0.7) (c 1.1) (n 2) (p 1/2))))

(deftest "risch-lambertw: sqrt(c·W(a·x)) при u = a·x — ответ и численная проверка"
  (assert-true (lwt-dok? (math-eval "sqrt(c*lambert_w(a*x))/x") lwt-pts-c))                ; 8.9/123
  (assert-true (lwt-dok? (math-eval "1/(x*sqrt(c*lambert_w(a*x)))") lwt-pts-c))            ; 8.9/134
  ; числовые показатели: подстановка даёт ту же точную форму, что у линейного u = a·x
  (assert-equal (rs-lambertw-integrate '(^ (lambert_w (* a x)) 1/2) 'x)
                (rs-lambertw-integrate (math-eval "lambert_w(a*x)^(1/2)") 'x)))

(deftest "risch-lambertw: sqrt(c·W(a·x²)) и 1/sqrt — ответ, включая проверку при x < 0"
  (assert-true (lwt-dok? (math-eval "sqrt(c*lambert_w(a*x^2))") (append lwt-pts-c lwt-pts-c-neg)))        ; 8.9/217
  (assert-true (lwt-dok? (math-eval "sqrt(c*lambert_w(a*x^2))/x") (append lwt-pts-c lwt-pts-c-neg)))      ; 8.9/218
  (assert-true (lwt-dok? (math-eval "1/(x*sqrt(c*lambert_w(a*x^2)))") (append lwt-pts-c lwt-pts-c-neg)))  ; 8.9/233
  (assert-true (lwt-dok? (math-eval "x^2*sqrt(c*lambert_w(a*x^2))") (append lwt-pts-c lwt-pts-c-neg)))    ; 8.9/215
  (assert-true (lwt-dok? (math-eval "x^4/sqrt(c*lambert_w(a*x^2))") (append lwt-pts-c lwt-pts-c-neg)))    ; 8.9/228
  (assert-true (lwt-dok? (math-eval "x^6*sqrt(c*lambert_w(a*x^2))") (append lwt-pts-c lwt-pts-c-neg)))    ; 8.9/211
  ; f = sqrt(c·W(a·x²)) чётна по x ⇒ F нечётна: F(−x) = −F(x) (знак x учтён, а не потерян)
  (let ((F (rs-lambertw-integrate (math-eval "sqrt(c*lambert_w(a*x^2))") 'x))
        (p1 '((x 1.3) (a 0.7) (c 1.1))) (p2 '((x -1.3) (a 0.7) (c 1.1))))
    (assert-true (and (not (equal? F #f))
                      (< (abs (+ (eval-num (subst p1 F)) (eval-num (subst p2 F)))) 0.0001)))))

(deftest "risch-lambertw: x^{n(k−p)−1}·(c·W(a·xⁿ))^p (символьные n, p) — ответ"
  (assert-true (lwt-dok? (math-eval "x^(n*(1 - p) - 1)*(c*lambert_w(a*x^n))^p") lwt-pts-np))  ; 8.9/343
  (assert-true (lwt-dok? (math-eval "x^(n*(2 - p) - 1)*(c*lambert_w(a*x^n))^p") lwt-pts-np))  ; 8.9/344
  (assert-true (lwt-dok? (math-eval "x^(n*(3 - p) - 1)*(c*lambert_w(a*x^n))^p") lwt-pts-np))) ; 8.9/345

(deftest "risch-lambertw: символический показатель W при u = a·xⁿ и a·x^{1/(1−p)} — ответ (не Γ-сертификат)"
  (assert-true (lwt-dok? (math-eval "lambert_w(a*x^n)^((n - 1)/n)") lwt-pts-np))                          ; 8.9/301
  (assert-true (lwt-dok? (math-eval "lambert_w(a*x^n)^(1 - 1/n)/(lambert_w(a*x^n) + 1)") lwt-pts-np))      ; 8.9/396
  (assert-true (lwt-dok? (math-eval "lambert_w(a*x^(1/(1 - p)))^p") lwt-pts-np))                          ; 8.9/302
  (assert-true (lwt-dok? (math-eval "lambert_w(a*x^(1/(1 - p)))^p/(lambert_w(a*x^(1/(1 - p))) + 1)") lwt-pts-np)) ; 8.9/397
  ; ответы, а не сертификаты: integrate отдаёт F (проверенную int-check), decision — (answer F)
  (for-each (lambda (in)
              (let* ((f (math-eval in)) (F (rs-lambertw-integrate f 'x)))
                (assert-true (and (not (equal? F #f)) (int-check F f 'x)))))
            (list "lambert_w(a*x^n)^((n - 1)/n)"
                  "lambert_w(a*x^n)^(1 - 1/n)/(lambert_w(a*x^n) + 1)"
                  "lambert_w(a*x^(1/(1 - p)))^p"
                  "lambert_w(a*x^(1/(1 - p)))^p/(lambert_w(a*x^(1/(1 - p))) + 1)")))

