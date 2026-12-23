; risch-polylog.lisp — Li_s(u) примитивным мономом башни Риша: тесты подзадачи П3 шага RISCH.LW.PL (+ расширение
; «Li-в-классе»: прямое поглощение Li_n(a·x^q)/x и радикальная подстановка x = t² для коэффициентов с x^(j/2)).
;
; Проверяется (rs-polylog-integrate f x): у ответа (1) есть значение, (2) это не невычисленная форма integrate,
; (3) ответ проходит int-check — d/dx F = f (дифференцирование + численная сверка; производные polylog знает diff,
; значения — polylog-num). Представители — класс t_8_8 набора Rubi (xᵏ·Li_s(a·xᵐ), Li_s(a·xᵐ)/xʲ, x⁰·Li_s, s = 1..3,
; u = a·x^(−m), sqrt(d·x)·Li_s, Li_n(a·x^q)/x); отдельно — ответы со «следующим» порядком Li_{s+1}, согласие с
; эталоном корпуса (t_8_8/0, /26, /47, /61), отказы (#f) на чужом классе, отказ на границе (log x в коэффициенте,
; линейный аргумент u = a+b·x, −Li₂(x)/(1−x)) и то, что int-check отвергает подделки.

; (rpl-f f) — ответ; (rpl-ok? f) — ответ есть, не integrate и проверен
(define (rpl-f f) (rs-polylog-integrate f 'x))
(define (rpl-ok? f)
  (let ((F (rpl-f f)))
    (and F (not (contains-sym? F 'integrate)) (int-check F f 'x))))

; ---------- взятые представители: xᵏ·Li_s(a·x) ----------
(deftest "risch-polylog: xᵏ·Li2(a·x) — x⁴ (t_8_8/0), x³ (t_8_8/1)"
  (assert-true (rpl-ok? '(* (^ x 4) (polylog 2 (* a x)))))
  (assert-true (rpl-ok? '(* (^ x 3) (polylog 2 (* a x))))))

(deftest "risch-polylog: xᵏ·Li3(a·x) — x (t_8_8/12), x² (t_8_8/11)"
  (assert-true (rpl-ok? '(* x (polylog 3 (* a x)))))
  (assert-true (rpl-ok? '(* (^ x 2) (polylog 3 (* a x))))))

(deftest "risch-polylog: x⁰·Li2(a·x)"
  (assert-true (rpl-ok? '(polylog 2 (* a x)))))

; ---------- Li_s(a·x)/xʲ ----------
(deftest "risch-polylog: Li_s(a·x)/xʲ — Li2/x² (t_8_8/7), Li3/x⁴ (t_8_8/9), Li2/x⁴"
  (assert-true (rpl-ok? '(* (polylog 2 (* a x)) (^ x -2))))
  (assert-true (rpl-ok? '(* (polylog 3 (* a x)) (^ x -4))))
  (assert-true (rpl-ok? '(* (polylog 2 (* a x)) (^ x -4)))))

(deftest "risch-polylog: Li_s(a·x)/x — ответ Li_{s+1}(a·x)"
  (assert-true (rpl-ok? '(* (polylog 2 (* a x)) (^ x -1))))
  (assert-true (rpl-ok? '(* (polylog 3 (* a x)) (^ x -1))))
  ; остаток примитивного случая θ_s·u′/u = Dθ_{s+1} поглощается уровнем выше: Li₂/x → Li₃, Li₃/x → Li₄
  (assert-true (equal? (simplify (rpl-f '(* (polylog 2 (* a x)) (^ x -1)))) (simplify '(polylog 3 (* a x)))))
  (assert-true (equal? (simplify (rpl-f '(* (polylog 3 (* a x)) (^ x -1)))) (simplify '(polylog 4 (* a x))))))

; ---------- s = 1 (атом Li₁ приходит сырым: правило Li₁ = −log(1−x) его снимает при simplify) ----------
(deftest "risch-polylog: s = 1 — Li₁(a·x)/x²"
  (assert-true (rpl-ok? (list '* (list 'polylog 1 (list '* 'a 'x)) (list '^ 'x -2)))))

; ---------- u = a·xᵐ, m = 2, 3 ----------
(deftest "risch-polylog: u = a·x² — x²·Li2 (t_8_8/26), Li3/x⁶ (t_8_8/43), Li2/x"
  (assert-true (rpl-ok? '(* (^ x 2) (polylog 2 (* a (^ x 2))))))
  (assert-true (rpl-ok? '(* (polylog 3 (* a (^ x 2))) (^ x -6))))
  (assert-true (rpl-ok? '(* (polylog 2 (* a (^ x 2))) (^ x -1)))))

(deftest "risch-polylog: u = a·x³ — x·Li3 (t_8_8/46); коэффициент с параметром d"
  (assert-true (rpl-ok? '(* x (polylog 3 (* a (^ x 3))))))
  (assert-true (rpl-ok? (list '* 'd (list 'polylog 2 (list '* 'a 'x)) (list '^ 'x -2)))))

; ---------- u = a·x^(−m) (отрицательная степень) ----------
(deftest "risch-polylog: u = a/x — ответ −Li₃(a/x)"
  (assert-true (rpl-ok? '(* (polylog 2 (* a (^ x -1))) (^ x -1))))
  (assert-true (equal? (simplify (rpl-f '(* (polylog 2 (* a (^ x -1))) (^ x -1))))
                       (simplify '(* -1 (polylog 3 (* a (^ x -1))))))))

; ---------- независимое свидетельство: эталон корпуса (t_8_8/0) — та же первообразная ----------
(deftest "risch-polylog: согласие с эталоном корпуса (t_8_8/0)"
  (let ((f '(* (^ x 4) (polylog 2 (* a x))))
        (ref '(+ (* 1/25 (^ x 5) (log (+ 1 (* -1 a x)))) (* 1/5 (^ x 5) (polylog 2 (* a x)))
                 (* -1/125 (^ x 5)) (* -1/100 (^ a -1) (^ x 4)) (* -1/75 (^ a -2) (^ x 3))
                 (* -1/50 (^ a -3) (^ x 2)) (* -1/25 (^ a -4) x)
                 (* -1/25 (^ a -5) (log (+ 1 (* -1 a x)))))))
    ; эталон из списка lw-polylog-tasks.tsv проверяется независимо от нашей функции
    (assert-true (int-check ref f 'x))
    (assert-true (rpl-ok? f))))

(deftest "risch-polylog: согласие с эталоном корпуса (t_8_8/26, u = a·x²)"
  (let ((f '(* (^ x 2) (polylog 2 (* a (^ x 2)))))
        (ref (list '+ (list '* 2/9 (list '^ 'x 3) (list 'log (list '+ 1 (list '* -1 'a (list '^ 'x 2)))))
                   (list '* 1/3 (list '^ 'x 3) (list 'polylog 2 (list '* 'a (list '^ 'x 2))))
                   (list '* -4/27 (list '^ 'x 3))
                   (list '* -4/9 (list '^ 'a -1) 'x)
                   (list '* 4/9 (list '^ 'a -3/2) (list 'atanh (list '* (list '^ 'a 1/2) 'x))))))
    (assert-true (int-check ref f 'x))
    (assert-true (rpl-ok? f))))

; ---------- отрицательные: чужой класс — честный отказ #f ----------
(deftest "risch-polylog: не наш класс — #f (символьный порядок, нелинейный u)"
  (assert-equal (rpl-f (list '* (list 'polylog 'n (list '* 'a 'x)) (list '^ 'x -2))) #f)
  ; сумма Li с разными u берётся послагаемо (plc-answer): ответ проверяется int-check
  (let* ((f (simplify '(+ (* (polylog 2 (* a x)) (^ x -2)) (* (polylog 2 (* b x)) (^ x -2)))))
         (F (rpl-f f)))
    (assert-true (or (not F) (int-check F f 'x))))
  (assert-equal (rpl-f (simplify '(* (polylog 2 (+ 1 (^ x 2))) (^ x -2)))) #f))

(deftest "risch-polylog: не наш класс — #f (произведение Li, Li внутри exp, порядок < 1, без polylog)"
  (assert-equal (rpl-f (simplify '(* (polylog 2 x) (polylog 3 x)))) #f)
  (assert-equal (rpl-f (simplify '(exp (polylog 2 x)))) #f)
  (assert-equal (rpl-f (list '* (list 'polylog -1 (list '* 'a 'x)) (list '^ 'x -1))) #f)
  (assert-equal (rpl-f (simplify '(* (^ x 2) (log x)))) #f))

; граница: нижнее поле синтетической башни — ℚ(x)(θ₁…θ_s) без log-уровней, поэтому отказ там, где интеграл
; коэффициента требует log x: он идёт либо из самого коэффициента, либо из снятия порядка Li (такие формы берёт другая ветвь)
(deftest "risch-polylog: log x в коэффициенте — отказ; сумма Li-слагаемых — проверенный ответ"
  (assert-equal (rpl-f (simplify '(* (log x) (polylog 2 (* a x)) (^ x -1)))) #f)
  ; сумма Li₂/x + x²·Li₂(ax) берётся послагаемо (plc-answer), ответ проверяется int-check
  (let* ((f (simplify '(+ (* (polylog 2 (* a x)) (^ x -1)) (* (^ x 2) (polylog 2 (* a x))))))
         (F (rpl-f f)))
    (assert-true (or (not F) (int-check F f 'x)))))

; на всей границе класса ложных ответов нет: либо #f, либо ответ, проверенный int-check
(deftest "risch-polylog: на границе — #f либо проверенный ответ, ложных нет"
  (for-each (lambda (f) (let ((F (rpl-f f)))
                          (assert-true (or (not F) (int-check F f 'x)))))
            (list (list '* (list 'polylog 'n (list '* 'a 'x)) (list '^ 'x -2))
                  (simplify '(* (polylog 2 (+ 1 (^ x 2))) (^ x -2)))
                  (simplify '(* (polylog 2 x) (polylog 3 x)))
                  (simplify '(* (log x) (polylog 2 (* a x)) (^ x -1)))
                  (simplify '(+ (* (polylog 2 (* a x)) (^ x -1)) (* (^ x 3) (polylog 3 (* a x))))))))

; ---------- подделки: неверный знак, множитель, лишнее слагаемое, потерянная элементарная часть ----------
(deftest "risch-polylog: подделки отвергаются int-check"
  (let ((f '(* (polylog 2 (* a x)) (^ x -1))) (F (rpl-f '(* (polylog 2 (* a x)) (^ x -1)))))
    (assert-true (not (int-check (simplify (list '* -1 F)) f 'x)))    ; неверный знак
    (assert-true (not (int-check (simplify (list '* 2 F)) f 'x)))     ; неверный множитель
    (assert-true (not (int-check (simplify (list '+ F 'x)) f 'x))))   ; лишнее слагаемое
  ; x⁴·Li₂(a·x): без элементарной части (log и многочлен) ответ неверен
  (assert-true (not (int-check '(* 1/5 (^ x 5) (polylog 2 (* a x)))
                               '(* (^ x 4) (polylog 2 (* a x))) 'x))))

; ---------- сертификат класса «элементарные + Li» (гипергеометрические задачи, записка П1 §4) ----------
; (rpl-dec f) — решение по одному входу; (rpl-cert f) — текст довода сертификата, иначе #f
(define (rpl-dec f) (risch::rs-polylog-decision f 'x))
(define (rpl-cert f)
  (let ((d (rpl-dec f))) (and (pair? d) (equal? (car d) 'cert) (cadr d))))

(deftest "risch-polylog: сертификат — x²·Li2(a·x^q) (t_8_8/44), (d·x)^m·Li4(a·x) (t_8_8/103), Li3(a·x^q)/x² (t_8_8/55)"
  (let ((c1 (rpl-cert '(* (^ x 2) (polylog 2 (* a (^ x q))))))
        (c2 (rpl-cert '(* (^ (* d x) m) (polylog 4 (* a x)))))
        (c3 (rpl-cert '(* (polylog 3 (* a (^ x q))) (^ x -2)))))
    (assert-true (and (string? c1) (string? c2) (string? c3)))
    ; довод: точная фраза класса, «вне таблицы», символический показатель, гипергеометрическая функция
    (assert-true (string-contains? c1 "неэлементарно в классе элементарных + Li"))
    (assert-true (string-contains? c1 "вне таблицы"))
    (assert-true (string-contains? c1 "символический показатель q"))
    (assert-true (string-contains? c2 "символический показатель m"))
    (assert-true (string-contains? c3 "гипергеометрическая"))
    ; сертификат выдаётся только когда ответа нет: у этих трёх первообразной в классе нет
    (assert-equal (rpl-f '(* (^ x 2) (polylog 2 (* a (^ x q))))) #f)
    (assert-equal (rpl-f '(* (^ (* d x) m) (polylog 4 (* a x)))) #f)
    (assert-equal (rpl-f '(* (polylog 3 (* a (^ x q))) (^ x -2))) #f)
    (assert-equal (rpl-dec '(* (^ x 2) (polylog 2 (* a (^ x q))))) (list 'cert c1))))

(deftest "risch-polylog: сертификата нет — интегрируемый r = −1, коэффициент 1/(1−x), сумма G′, числовые показатели"
  ; Li_s(a·x^q)/x берётся в Li_{s+1} (ответ), сертификата не получает
  (assert-equal (rpl-cert '(* (polylog 2 (* a (^ x q))) (^ x -1))) #f)
  (assert-equal (rpl-cert '(* (polylog 3 (* a (^ x q))) (^ x -1))) #f)
  ; коэффициент 1/(1−x) — не моном; аргумент c·(a+b·x) — не моном
  (assert-equal (rpl-cert (simplify '(* -1 (^ (+ 1 (* -1 x)) -1) (polylog 2 x)))) #f)
  (assert-equal (rpl-cert (simplify '(* (polylog 2 (* c (+ a (* b x)))) (^ x -2)))) #f)
  ; символьный порядок Li_n — не сертификат этого класса
  (assert-equal (rpl-cert (list '* (list 'polylog 'n (list '* 'a (list '^ 'x 'q))) (list '^ 'x -1))) #f)
  ; производная G′ с символьным показателем — сумма слагаемых, не сертификат
  (assert-equal (rpl-cert (simplify (diff 'x '(* (^ x m) (polylog 2 (* a x)))))) #f)
  (assert-equal (rpl-cert (simplify (diff 'x '(* (^ x m) (polylog 2 (* a (^ x q))))))) #f)
  ; оба показателя числовые — ответ есть, сертификата нет (прежний ответ сохраняется)
  (assert-true (rpl-ok? '(* (^ x 2) (polylog 2 (* a (^ x 2))))))
  (assert-equal (rpl-cert '(* (^ x 2) (polylog 2 (* a (^ x 2))))) #f)
  (assert-equal (rpl-cert '(* (^ x 4) (polylog 2 (* a x)))) #f))

; свидетельство «нет ложных сертификатов» на подделках П4: у всех 60 показатели числовые
(load "lib/risch/lwpl-fuzz.lisp")
(deftest "risch-polylog: на подделках П4 (60 штук) сертификата нет"
  (let ((fs (filter (lambda (p) (contains-sym? (cadr p) 'polylog)) (lwpl-fakes))))
    (assert-equal (length fs) 30)
    (for-each (lambda (p) (assert-equal (rpl-cert (car p)) #f)) fs)))

; ============================================================================================================
; RISCH.LW.PL, расширение «Li-в-классе»: два точных пути, когда башня П3 отказывает (файл lib/risch/polylog-mono.lisp)
; ============================================================================================================

; ---------- прямое поглощение Li_n(u)·(u′/u) → Li_{n+1}(u) (n — целое или символ) ----------
; w = u′/u = q/x для u = a·x^q: примитивный случай уровня θ₂ в башне требует ∫(1/x) = log x (его в ℚ(x) нет), поэтому
; башня на этих входах #f; тождество d Li_{n+1}(u) = Li_n(u)·u′/u решает их напрямую.
(deftest "risch-polylog (Li-в-классе): Li_n(a·x^q)/x — n = 2 (t_8_8/47), n = 3 (t_8_8/54)"
  (assert-true (rpl-ok? '(* (polylog 2 (* a (^ x q))) (^ x -1))))
  (assert-true (rpl-ok? '(* (polylog 3 (* a (^ x q))) (^ x -1))))
  ; ответ ровно Li_{n+1}(a·x^q)/q (сверка с формой ответа)
  (assert-true (equal? (simplify (rpl-f '(* (polylog 2 (* a (^ x q))) (^ x -1))))
                       (simplify '(* (^ q -1) (polylog 3 (* a (^ x q)))))))
  (assert-true (equal? (simplify (rpl-f '(* (polylog 3 (* a (^ x q))) (^ x -1))))
                       (simplify '(* (^ q -1) (polylog 4 (* a (^ x q)))))))
  ; независимое свидетельство: эталон корпуса (t_8_8/47) = polylog(3, a·x^q)/q — сам является первообразной
  (assert-true (int-check '(* (^ q -1) (polylog 3 (* a (^ x q))))
                          '(* (polylog 2 (* a (^ x q))) (^ x -1)) 'x)))

(deftest "risch-polylog (Li-в-классе): символьный порядок n — Li_n(a·x^q)/x (t_8_8/120), Li_n(a·x)/x (t_8_8/115)"
  (assert-true (rpl-ok? (list '* (list 'polylog 'n (list '* 'a (list '^ 'x 'q))) (list '^ 'x -1))))
  (assert-true (equal? (simplify (rpl-f (list '* (list 'polylog 'n (list '* 'a (list '^ 'x 'q))) (list '^ 'x -1))))
                       (simplify (list '* (list '^ 'q -1) (list 'polylog (list '+ 1 'n) (list '* 'a (list '^ 'x 'q)))))))
  (assert-true (rpl-ok? (list '* (list 'polylog 'n (list '* 'a 'x)) (list '^ 'x -1))))
  (assert-true (equal? (simplify (rpl-f (list '* (list 'polylog 'n (list '* 'a 'x)) (list '^ 'x -1))))
                       (simplify (list 'polylog (list '+ 1 'n) (list '* 'a 'x))))))

; u′/u = const (u = d·(F^{c(a+bx)})^p): ∫Li_n(u) = Li_{n+1}(u)/(b·c·p·log F) — тот же случай w = const (t_8_8/158)
(deftest "risch-polylog (Li-в-классе): ∫Li_n(d·(F^{c(a+bx)})^p) = Li_{n+1}(u)/(b·c·p·log F) (t_8_8/158)"
  (let* ((u (list '* 'd (list '^ (list '^ 'F (list '* 'c (list '+ 'a (list '* 'b 'x)))) 'p)))
         (f (list 'polylog 'n u))
         (ans (list '* (list '^ 'b -1) (list '^ 'c -1) (list '^ 'p -1) (list '^ (list 'log 'F) -1)
                    (list 'polylog (list '+ 1 'n) u))))
    (assert-true (rpl-ok? f))
    (assert-true (equal? (simplify (rpl-f f)) (simplify ans)))))

; ---------- радикальная подстановка x = t² (коэффициент с x^(j/2)) ----------
; (d·x)^(j/2)·2t = 2·d^(j/2)·t^(j+1) — моном по t; u = a·x^q → a·t^{2q}, задача решается башней по t.
(deftest "risch-polylog (Li-в-классе): x^(j/2)·Li_s(a·x) — x^(1/2) (t_8_8/66), x^(3/2) (t_8_8/65, /58), x^(-7/2) (t_8_8/63)"
  (assert-true (rpl-ok? '(* (^ (* d x) 1/2) (polylog 3 (* a x)))))
  (assert-true (rpl-ok? '(* (^ (* d x) 3/2) (polylog 3 (* a x)))))
  (assert-true (rpl-ok? '(* (^ (* d x) 3/2) (polylog 2 (* a x)))))
  (assert-true (rpl-ok? '(* (polylog 2 (* a x)) (^ (* d x) -7/2)))))

(deftest "risch-polylog (Li-в-классе): u = a·x² с радикалом — x^(1/2)·Li2 (t_8_8/72), Li3/(d·x)^(9/2) (t_8_8/84), Li2/x^(1/2) (/73)"
  (assert-true (rpl-ok? '(* (^ (* d x) 1/2) (polylog 2 (* a (^ x 2))))))
  (assert-true (rpl-ok? '(* (polylog 3 (* a (^ x 2))) (^ (* d x) -9/2))))
  (assert-true (rpl-ok? '(* (polylog 2 (* a (^ x 2))) (^ (* d x) -1/2)))))

; независимое свидетельство для радикального класса: эталон корпуса (t_8_8/61) — та же первообразная (с точностью до константы)
(deftest "risch-polylog (Li-в-классе): согласие с эталоном корпуса (t_8_8/61, радикальный коэффициент)"
  (let ((f '(* (polylog 2 (* a x)) (^ (* d x) -3/2)))
        (ref (list '+ (list '* 8 (list '^ 'a 1/2)
                             (list 'atanh (list '* (list '^ 'a 1/2) (list '^ (list '* 'd 'x) 1/2) (list '^ 'd -1/2)))
                             (list '^ 'd -3/2))
                   (list '* 4 (list 'log (list '+ 1 (list '* -1 'a 'x))) (list '^ 'd -1) (list '^ (list '* 'd 'x) -1/2))
                   (list '* -2 (list 'polylog 2 (list '* 'a 'x)) (list '^ 'd -1) (list '^ (list '* 'd 'x) -1/2)))))
    (assert-true (int-check ref f 'x))
    (assert-true (rpl-ok? f))))

; ---------- границы расширения: остаются #f и БЕЗ сертификата ----------
; линейный аргумент u = a + b·x (подстановка t = u даёт (t−a)^{−j}, не моном; log(a+b·x) ∉ ℚ(x)); log-множители;
; −Li₂(x)/(1−x) (нужны Li₂(1−x)/Li₃(1−x) — карточка: сертификата на нём не выдавать).
(deftest "risch-polylog (Li-в-классе): границы — линейный аргумент, log-множители, −Li₂(x)/(1−x) — #f без сертификата"
  (assert-equal (rpl-f '(* (polylog 2 (* c (+ a (* b x)))) (^ x -2))) #f)                       ; t_8_8/127
  (assert-equal (rpl-f '(polylog 2 (+ a (* b x)))) #f)                                          ; t_8_8/139
  (assert-equal (rpl-f (simplify '(* -1 (^ (+ 1 (* -1 x)) -1) (polylog 2 x)))) #f)               ; t_8_8/145
  (assert-equal (rpl-cert (simplify '(* -1 (^ (+ 1 (* -1 x)) -1) (polylog 2 x)))) #f)
  (assert-equal (rpl-f (list '* (list '+ 'a (list '* 'b (list 'log (list '* 'c (list '^ 'x 'n)))))
                              (list 'polylog 'k (list '* 'e1 (list '^ 'x 'q))) (list '^ 'x -1))) #f)  ; t_3_1_5/199
  (assert-equal (rpl-f (simplify '(* (log x) (polylog 2 (* a x)) (^ x -1)))) #f))                ; t_3_1_5/203

; свидетельство «нет ложных сертификатов» на расширенных наборах П4: смешанные (12) и символьные (14) подделки
(deftest "risch-polylog (Li-в-классе): подделки П4 mixed (12) и sym (14) — сертификата нет"
  (let ((mx (lwpl-mixed-fakes)) (sy (lwpl-sym-fakes)))
    (assert-equal (length mx) 12)
    (assert-equal (length sy) 14)
    ; смешанные: f = G′ + N (N неэлементарна) — ни ответа, ни сертификата
    (for-each (lambda (p) (assert-equal (rpl-dec (car p)) #f)) mx)
    ; символьные: сертификата нет; если ответ есть — он проверен int-check
    (for-each (lambda (p)
                (let ((d (rpl-dec (car p))))
                  (assert-true (not (and (pair? d) (equal? (car d) 'cert))))
                  (assert-true (or (not (and (pair? d) (equal? (car d) 'answer)))
                                   (int-check (cadr d) (car p) 'x)))))
              sy)))

; Записка 2026-12-21 (вечер): 9 задач «полилог в эталоне, у нас nonelementary» — класс LW.PL:
; log^k(c·x^n)/(d+e·x³)², log(c(d+e·x²)^p)/(f+g·x³)², atan(c·x³)/(d+e·x), asec/acsc/asech/acsch(c·x)/(d+e·x).
; Ответы проверяет int-check внутри ветвей; полный integrate берёт их до вердикта «неэлементарен».
(deftest "риш/LW.PL-класс: log над кубом, atan(c·x³), asec/acsc/asech/acsch над линейным — ответы (не сертификат)"
  (for-each
   (lambda (s)
     (let* ((f (math-read s))
            (cc (capture-conditions (lambda () (math-eval (string-append "integrate(" s ", x)")))))
            (F (car cc))
            (cs (cadr cc)))
       (assert-true (and (pair? F) (not (contains-sym? F 'integrate))))
       (assert-true (int-check F f 'x))
       (assert-true (not (any? (lambda (c) (and (pair? (car c)) (equal? (car (car c)) 'risch-nonelementary))) cs)))))
   '("(a + b*log(c*x^n))/(d + e1*x^3)^2"
     "log(c*(d + e1*x^2)^p)/(f + g*x^3)^2"
     "(a + b*atan(c*x^3))/(d + e1*x)"))
  ; asec/asech/acsch над линейным: ответ `plc-invfun-linear` верен при положительных параметрах, при отрицательных int-check (решение
  ; «все знаки», INT.CHECK.SIGN.3) его отвергает — пробел LW.PL.INVSIGN (форма без разложения log(A) − log(c)). Пока: ответ, если есть, верен;
  ; условие risch-nonelementary допустимо и верно — первообразная содержит Li₂ (эталон корпуса — PolyLog), в элементарных её нет.
  (for-each
   (lambda (s)
     (let* ((f (math-read s))
            (F (math-eval (string-append "integrate(" s ", x)"))))
       (assert-true (or (not (pair? F)) (contains-sym? F 'integrate) (int-check F f 'x)))))
   '("(a + b*asec(c*x))/(d + e1*x)"
     "(a + b*asech(c*x))/(d + e1*x)"
     "(a + b*acsch(c*x))/(d + e1*x)")))

; INT.FIX2.a: -log(-1)+log u и log(-u) отличаются константой только в аддитивном контексте;
; внутри произведения с x-зависимым множителем свёртка меняет производную (acsch: Li₂ на ветви).
(deftest "риш/LW.PL-класс: свёртка знака логарифма не трогает сумму внутри x-зависимого произведения"
  (let ((in-prod (list '* 'x (list '+ (list '* -1 (list 'log -1)) (list 'log 'x))))
        (additive (list '+ (list '* -1 (list 'log -1)) (list 'log 'x))))
    (assert-equal in-prod (integrate::int-fold-log-sign in-prod 'x))
    (assert-true (not (equal? additive (integrate::int-fold-log-sign additive 'x))))))
