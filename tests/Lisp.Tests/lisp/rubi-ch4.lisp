; RUBI.CH4: глава 4 (sec/tan/cot) — 9 833 UNKNOWN в пилоте master 4180a93. Классификация 751 задачи по журналу
; (run-режим): check 569 (76 %), rhs-no-rule 115, бюджет 67, решено 2. Первые отвергнутые проверкой ответы —
; правила 9.3 #18 (245 задач) и 9.3 #38 (218): в теле 9.3 #18/#22-#24 (и 9.4 #18/#22-#24) модульные переменные
; оставались символами, а `Set` в исходнике Rubi (`q = expr`) переводился в наш `set` — конструктор множества из
; lib/set.lisp, — поэтому ответы приходили в виде `(* q r …)` с несвязанными q, r и проверка их отвергала.
; Тест охраняет: (1) присвоение в выражении даёт значение (begin (set! X V) X); (2) тела 9.3/9.4 больше не
; содержат вызова `(set `; (3) правило 9.3 #18 даёт ответ без свободных q/r, и этот ответ проходит int-check.
; (4) ac-norm сводит csc/cot/sec к отрицательным степеням sin/tan/cos; (5) фильтр движка принимает
; головы-синонимы и показатель с обратным знаком; (6) 4.5.1.2 и csc-вариант интегрируются.

(load (string-append lib-dir "rubi/utils.lisp"))

; другие файлы тестов подменяют правила Rubi игрушечными наборами — возвращаем настоящие
(define (rch4-fresh)
  (set! rubi::*rubi-rules* '())
  (set! rubi::*rubi-ord* 0)
  (set! rubi::*rubi-loaded* #f)
  (set! rubi::*rubi-stage* 0)
  (set! rubi::*rubi-bodies* (make-hash))
  (set! rubi::*rubi-bodies-loaded* (make-hash)))

(deftest "rubi-ch4/1: присвоение в выражении — (begin (set! X V) X) отдаёт значение (в теле правила)"
  ; так генератор переводит `Set` исходника Rubi; прежний перевод в `set` давал множество и оставлял переменную символом
  (assert-equal 6 (eval '(let ((q 'q)) (begin (set! q (* 2 3)) q))))
  (assert-equal 10 (eval '(let ((r 'r)) (+ 4 (begin (set! r 6) r)))))
  ; и в условии and: (not (falseq (begin (set! r expr) r)))
  (assert-true (eval '(let ((r 'r)) (and (not (equal? (begin (set! r (+ 1 2)) r) 0)) (= r 3))))))

(deftest "rubi-ch4/2: в телах правил 9.3/9.4 нет вызова (set …) — только set!"
  (let ((t93 (read-text-file "lib/rubi/rules/9.3.body.lisp"))
        (t94 (read-text-file "lib/rubi/rules/9.4.body.lisp")))
    (assert-true (string-contains? t93 "(begin (set! "))
    (assert-true (string-contains? t94 "(begin (set! "))
    (assert-true (not (string-contains? t93 "(set r ")))
    (assert-true (not (string-contains? t93 "(set q ")))
    (assert-true (not (string-contains? t94 "(set r ")))))

(deftest "rubi-ch4/3: правило 9.3 #18 — ответ без свободных q/r и верный"
  (rch4-fresh)
  (rubi-integrate 1 'x)                       ; загрузка правил (первый вызов в процессе — долгий)
  (let* ((e (math-read "sin(x)^2/(a + b*sin(x)^2)"))
         ; TEST.DET: «должен решить» — большой бюджет, исход не зависит от скорости машины
         (r (with-rubi-limit 120 (lambda () (rubi-integrate e 'x)))))
    (assert-true (not (equal? r 'unknown)))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (not (contains-sym? r 'q)))
    (assert-true (not (contains-sym? r 'r)))
    (assert-true (int-check r e 'x))))

; RUBI.CH4: образцы 4.x написаны в csc/cot/sec (905/528/400 вхождений), а упрощатель порта сводит Sec[x] -> 1/Cos[x]
; (DeactivateTrig: cos(u)^-n). Нормализация образца в ac-norm переводит обратную голову в отрицательную степень
; прямой, а фильтр движка ослабляется в двух местах: головы csc/cot/sec считаются найденными при наличии
; sin/tan/cos (rubi-head-alias) и показатель образца принимается при наличии обратного по знаку
; (rubi-exps-subset?). Тесты 4–5 охраняют эти три места.
; RUBI.FLAGS.A: форма Rubi одна — единая (автовычисление языка правил: sec/csc/cot остаются своими
; головами, ac-trig-recip #f). with-form выставляет только флаг матчера ac-norm: #t (умолчание match.lisp)
; сводит sec/csc/cot к степеням sin/cos/tan — так проверяется сам ac-norm; флаг возвращается как был.
(define (with-form nf? f)
  (let ((saved (ac-trig-recip)))
    (ac-trig-recip! (not nf?))
    (let ((r (f)))
      (ac-trig-recip! saved)
      r)))

(deftest "rubi-ch4/4: ac-norm — старая форма сводит csc/cot/sec, единая оставляет головами"
  (with-form #f
   (lambda ()
     (assert-equal '(^ (cos x) -1) (ac-norm '(sec x)))
     (assert-equal '(^ (sin x) -1) (ac-norm '(csc x)))
     (assert-equal '(^ (tan x) -1) (ac-norm '(cot x)))
     (assert-equal '(^ (cos x) -2) (ac-norm '(^ (sec x) 2)))
     ; в произведении каждая голова нормализуется независимо
     (assert-equal '(* (^ (cos x) -1) (^ (tan x) -1)) (ac-norm '(/ (sec x) (tan x))))))
  ; единая форма: ac-norm — только автовычисление, инертные головы не переписываются
  (with-form #t
   (lambda ()
     (assert-equal '(sec x) (ac-norm '(sec x)))
     (assert-equal '(csc x) (ac-norm '(csc x)))
     (assert-equal '(cot x) (ac-norm '(cot x)))
     (assert-equal '(^ (sec x) 2) (ac-norm '(^ (sec x) 2)))
     (assert-equal '(* (sec x) (^ (tan x) -1)) (ac-norm '(/ (sec x) (tan x)))))))

(deftest "rubi-ch4/5: фильтр движка — головы-синонимы и показатель с обратным знаком"
  ; sin в выражении закрывает требование головы csc (и так же tan/cot, cos/sec)
  ; RUBI.INERT.HEADS: инертные головы — отдельные символы, поэтому синоним заодно закрывает и
  ; инертную запись (i-sin ~ i-csc), и наоборот: образец инертной главы ищет i-sec у активного sec.
  (assert-equal '(sin csc i-sin i-csc) (rubi::rubi-head-alias 'sin))
  (assert-equal '(sin csc i-sin i-csc) (rubi::rubi-head-alias 'i-sin))
  (assert-equal '(tan cot i-tan i-cot) (rubi::rubi-head-alias 'tan))
  (assert-equal '(cos sec i-cos i-sec) (rubi::rubi-head-alias 'cos))
  (assert-equal '(sec cos i-sec i-cos) (rubi::rubi-head-alias 'i-sec))
  (assert-equal '(csc sin i-csc i-sin) (rubi::rubi-head-alias 'i-csc))
  (assert-true (not (rubi::rubi-head-alias 'exp)))
  ; требование головы закрывается синонимом (префильтр движка, только ослабление)
  (assert-true (rubi::rubi-req-head-present? 'i-sec '(sec)))
  (assert-true (rubi::rubi-req-head-present? 'csc '(i-csc)))
  (assert-true (not (rubi::rubi-req-head-present? 'i-sec '(sin))))
  ; образец с показателем 2 подходит к выражению со степенью -2 (sec^2 -> cos^-2)
  (assert-true (rubi::rubi-exps-subset? (list 2) (list -2)))
  (assert-true (rubi::rubi-exps-subset? (list 2) (list 2)))
  (assert-true (not (rubi::rubi-exps-subset? (list 3) (list -2)))))

(deftest "rubi-ch4/6: 4.5.1.2 (sec^2/(a sec + a)) и csc-вариант теперь интегрируются"
  (rch4-fresh)
  ; RUBI.SYM.3: rch4-fresh перезагружает правила внутри вызова, и на холодную поиск sec-формы идёт
  ; ≈3,4 с (замер: sec^2/(a sec+a) — load 2,9 с + поиск 3,4 с), а бюджет вызова = 4 с минус загрузка.
  ; Поэтому, как в rubi-c (21k.4) и rubi-backtrack/1, бюджет движка на время теста поднимается.
  (let ((old rubi::rubi-time-limit))
    (set! rubi::rubi-time-limit 30.0)
    (rubi-integrate 1 'x)
    (let* ((e (math-read "sec(c+d*x)^2/(a*sec(c+d*x)+a)"))
           (r (rubi-integrate e 'x)))
      (assert-true (not (equal? r 'unknown)))
      (assert-true (not (contains-sym? r 'integrate)))
      (assert-true (int-check r e 'x)))
    (let* ((e (math-read "csc(c+d*x)/(a + a*csc(c+d*x))"))
           (r (rubi-integrate e 'x)))
      (assert-true (not (equal? r 'unknown)))
      (assert-true (int-check r e 'x)))
    (set! rubi::rubi-time-limit old)))

; RUBI.CH4.2: правило 9.3 #38 (/; утилита SubstForFractionalPowerOfQuotientOfLinears) раньше всегда падало:
; lib/rubi/utils.lisp давал заглушку `(define (rubi-subst-for-fractional-power-of-quotient-of-linears u x) u)`,
; и `(part lst 4)` в теле 9.3 #38 уходил за границу списка («nth: индекс 3 вне границ») — правило отсеивалось
; на каждой задаче, а интегралы с ((a+b x)/(c+d x))^(m/n) не брались вовсе. Реализовано по
; IUF.m:1724-1733 (QuotientOfLinearsQ), 1735-1760 (QuotientOfLinearsP), 1778-1795 (QuotientOfLinearsParts),
; 1831-1840 (FractionalPowerOfQuotientOfLinears), 1801-1811 (SubstForFractionalPowerOfQuotientOfLinears).
(deftest "rubi-ch4/7: QuotientOfLinearsParts/Q и SubstForFractionalPowerOfQuotientOfLinears"
  ; (a+b x)/(c+d x): коэффициенты числителя и знаменателя; свободные от x свёртки — False (b или d = 0)
  (assert-equal '(a b c d) (rubi::rubi-quotient-of-linears-parts '(/ (+ a (* b x)) (+ c (* d x))) 'x))
  (assert-equal '(2 3 4 5) (rubi::rubi-quotient-of-linears-parts '(/ (+ 2 (* 3 x)) (+ 4 (* 5 x))) 'x))
  (assert-true (rubi::rubi-quotient-of-linears-q '(/ (+ a (* b x)) (+ c (* d x))) 'x))
  (assert-true (not (rubi::rubi-quotient-of-linears-q '(+ a (* b x)) 'x)))
  (assert-true (not (rubi::rubi-quotient-of-linears-q '(* a b) 'x)))
  ; ((a+b x)/(c+d x))^(1/2): n = 2, замена та же база, свободный множитель — b*c - a*d
  (let ((s (rubi::rubi-subst-for-fractional-power-of-quotient-of-linears
            '(^ (/ (+ a (* b x)) (+ c (* d x))) 1/2) 'x)))
    (assert-true (pair? s))
    (assert-equal 2 (nth s 1))
    (assert-equal '(/ (+ a (* b x)) (+ c (* d x))) (nth s 2))
    (assert-equal '(* 1 (+ (* -1 a d) (* b c))) (nth s 3)))
  ; нет отношения линейных под дробной степенью — False (а не ошибка)
  (assert-true (not (rubi::rubi-subst-for-fractional-power-of-quotient-of-linears
                     '(^ (sin (+ a (* b x))) -1/2) 'x)))
  (assert-true (not (rubi::rubi-subst-for-fractional-power-of-quotient-of-linears
                     '(^ (+ a (* b x)) 1/2) 'x))))

(deftest "rubi-ch4/9: 4.1.0.1 #1 стоит с условием-прогрессом, непонимание != оставлено как обход"
  ; rubi-neq есть и работает (на случай, если правила начнут им пользоваться)
  (assert-equal #t (rubi::rubi-neq 'a 'b))
  (assert-equal #f (rubi::rubi-neq 'x 'x))
  ; RUBI.CH4.3: 4.1.0.1 #1 — Int[u,x] = Int[DeactivateTrig[u,x],x]; условие правила теперь «DeactivateTrig
  ; действительно меняет выражение» (иначе вложенный вызов дал бы Int того же выражения — самовызов).
  (let ((t (read-text-file "lib/rubi/rules/4.1.0.1.body.lisp")))
    (assert-true (string-contains? t "(not (equal? (rubi::rubi-deactivate-trig ?u (quote x)) ?u))")))
  ; RUBI.GEN.1: `!=`/`=!=` генератор переводит в rubi::rubi-not-equal (раньше писал несуществующее `not-equal?`
  ; и в utils.lisp держался синоним). Тест охраняет, что имя рабочее и что заглушка не вернулась.
  (let ((t (read-text-file "lib/rubi/rules/1.1.3.4.body.lisp")))
    (assert-true (string-contains? t "(rubi::rubi-not-equal k 1)"))
    (assert-true (not (string-contains? t "not-equal?")))))

(deftest "rubi-ch4/10: DeactivateTrig/FixInertTrigFunction по исходнику (IUF.m:6189-6484)"
  ; RUBI.FLAGS.DEF: условия формы C0c сняты, поэтому и голый cos проходит таблицу Unify —
  ; Cos[v] -> Sin[v+Pi/2] (IUF.m:6588-6590). RUBI.INERT.HEADS: результат в инертной записи (i-sin):
  ; таблица клауз написана инертными именами источника (строчные sin…csc). sin — канон, он не меняется.
  (assert-equal '(i-sin (+ (* 1/2 pi) x)) (rubi::rubi-deactivate-trig '(cos x) 'x))
  (assert-equal '(i-sin x) (rubi::rubi-deactivate-trig '(sin x) 'x))
  ; FixInertTrigFunction: произведение двух голов сводится к одной (6237-6309, 6312-6318);
  ; вход и выход — инертная запись (активную к ней приводит DeactivateTrig)
  (assert-equal '(* (^ (i-cos x) -3) (^ (i-sin x) -1))
                (rubi::rubi-fix-inert-trig-function '(* (^ (i-sec x) 3) (^ (i-sin x) -1)) 'x))
  ; Единая форма (RUBI.FLAGS.A: прежняя форма с ручным портом клауз Fix удалена): ac-norm не сводит sec к
  ; cos^-1, поэтому DeactivateTrig видит инертную голову, а таблица Unify (inert.lisp) активна — форма меняется.
  ; Замена идёт клаузой Unify, а не FixInertTrigFunction, поэтому rubi-inert-trig-progress? (он мерит
  ; только шаг Fix) остаётся #f: изменение проверяем самим DeactivateTrig.
  (with-form #t
   (lambda ()
     ; R175.LOSS: sec[v]^n -> csc[v+Pi/2]^n (клауза 7139 — голый sec вырождается в a=0, b=1)
     (assert-equal '(^ (i-csc (+ (* 1/2 pi) x)) 3)
                   (rubi::rubi-deactivate-trig '(^ (sec x) 3) 'x))
     (assert-true (not (rubi::rubi-inert-trig-progress? '(^ (sec x) 3) 'x)))
     (assert-true (not (equal? (rubi::rubi-deactivate-trig '(^ (sec x) 3) 'x) '(^ (sec x) 3))))
     (assert-equal '(^ (+ a (* b (i-sin (+ (* 1/2 pi) x)))) 1/2)
                   (rubi::rubi-deactivate-trig '(^ (+ a (* b (cos x))) 1/2) 'x))
     ; RUBI.SYM.4: prepared-образцы таблицы Unify кэшируются с учётом формы (inert.lisp: ключ включает
     ; флаг ac-norm), поэтому ожидания можно фиксировать точно — они больше не зависят от того, что
     ; успел скомпилировать процесс до этого блока.
     (assert-equal '(^ (i-sin x) -5)
                   (rubi::rubi-fix-inert-trig-function '(* (^ (i-csc x) 2) (^ (i-csc x) 3)) 'x))
     ; R175.LOSS: tan^2·cot = tan (инертные головы), а не sin·cos^-1 ядра
     (assert-equal '(i-tan x)
                   (rubi::rubi-fix-inert-trig-function '(* (^ (i-tan x) 2) (i-cot x)) 'x)))))



(deftest "rubi-ch4/8: интегралы ((a+b x)/(c+d x))^(m/n) берутся (правило 9.3 #38)"
  (rch4-fresh)
  (rubi-integrate 1 'x)
  (for-each
   (lambda (in)
     ; TEST.DET: «должен решить» — большой бюджет, исход не зависит от скорости машины
     (let* ((e (math-read in)) (r (with-rubi-limit 120 (lambda () (rubi-integrate e 'x)))))
       (assert-true (not (equal? r 'unknown)))
       (assert-true (not (contains-sym? r 'integrate)))
       (assert-true (int-check r e 'x))))
   (list "sqrt((a+b*x)/(c+d*x))" "1/sqrt((a+b*x)/(c+d*x))" "((a+b*x)/(c+d*x))^(1/3)")))

(deftest "rubi-ch4/11: UnifyInertTrigFunction — произведения голов (IUF.m:6566-7361)"
  ; RUBI.INERT.HEADS: клаузы таблицы написаны инертными именами источника (строчные), поэтому проверяем
  ; шлюз DeactivateTrig целиком (переименование + Fix + Unify) на активном входе. Ожидаемые формы —
  ; инертная запись; прежние ожидания (активные sin/cos/… ) закрепляли портовскую запись «инертная =
  ; активная», которой больше нет.
  ; Вся проверка — в единой форме (with-form #t, как у движка): вне неё результат зависит от глобального
  ; флага ac-norm, который выставляют другие тестовые файлы в общем процессе.
  (with-form #t
   (lambda ()
  ; (a+b (c Cos)^n)^p с csc^2 -> sin/csc-форма со сдвигом -Pi/2 (6610-6612)
  (assert-equal (quote (* (+ a (* -1 b (i-sin (+ (* -1/2 pi) x)))) (^ (i-sec (+ (* -1/2 pi) x)) 2)))
                (rubi::rubi-deactivate-trig (quote (* (^ (csc x) 2) (+ a (* b (cos x))))) (quote x)))
  ; (g Cot)^p (a+b Cos)^m -> (-g tan[x-Pi/2])^p (a - b sin[x-Pi/2])^m (6627-6631); Unify — последний шаг
  ; DeactivateTrig (IUF.m:6195), tan остаётся — правая часть клаузы 6627 как есть (прежнее ожидание tan -> sin·cos^-1
  ; держалось на вырождении обязательной переменной, FLAT.COST)
  (assert-equal (quote (* -1 (^ (+ a (* -1 b (i-sin (+ (* -1/2 pi) x)))) 3) (i-tan (+ (* -1/2 pi) x))))
                (rubi::rubi-deactivate-trig (quote (* (cot x) (^ (+ a (* b (cos x))) 3))) (quote x)))
  ; (a Cos)^m (b Cot)^n -> sin/tan-форма со сдвигом +Pi/2 (6878-6880)
  (assert-equal (quote (* (^ (+ a (* -1 b (i-tan (+ (* 1/2 pi) x)))) 2) (i-sin (+ (* 1/2 pi) x))))
                (rubi::rubi-deactivate-trig (quote (* (cos x) (^ (+ a (* b (cot x))) 2))) (quote x)))
  ; (a+b (c Cos)^n)^p -> sin-форма (6861-6863), внутренняя степень сохраняется
  (assert-equal (quote (* (+ A (* B (^ (i-sin (+ (* 1/2 pi) x)) 2)))
                         (^ (+ a (* b (^ (i-sin (+ (* 1/2 pi) x)) 2))) 3)))
                (rubi::rubi-deactivate-trig
                 (quote (* (^ (+ a (* b (^ (cos x) 2))) 3) (+ A (* B (^ (cos x) 2))))) (quote x)))
  ; произведение сумм одной головы (a+b Tan)^m (c+d Tan)^n клаузой не покрыто — форма не меняется
  (assert-equal (quote (* (^ (+ a (* b (i-tan x))) 2) (^ (+ c (* d (i-tan x))) 3)))
                (rubi::rubi-deactivate-trig
                 (quote (* (^ (+ a (* b (tan x))) 2) (^ (+ c (* d (tan x))) 3))) (quote x)))
  ; входной шлюз: произведение двух голов нормализуется, Fix+Unify сводят его к одной голове.
  ; RUBI.SYM.4: значение устойчиво (prepared-кэш ключуется формой) — проверяется точно.
  ; Fix (6266) сводит csc к sin^-1; Unify клаузу с csc после этого не находит (IUF.m:6566-6568
  ; требует именно Csc), поэтому остаётся произведение cos·sin^-1.
  (assert-equal (quote (* (i-cos x) (^ (i-sin x) -1)))
                (rubi::rubi-deactivate-trig (quote (* (cos x) (csc x))) (quote x))))))

(deftest "rubi-ch4/15: UnifyInertTrigFunction обходит аргументы, когда клауза таблицы узел не меняет"
  ; RUBI.SYM.5: таблица клауз (inert-rules.lisp) переписывает узел целиком и не рекурсирует; ручной порт
  ; это делал (ветка else). Без обхода cos[x] внутри произведения с x-зависимым нетриг-множителем не
  ; переходил в sin[x+Pi/2], шлюз DeactivateTrig не менял подзадачу ∫cos x/x, правило 4.1.10 #7 не
  ; срабатывало — под единой формой ∫log x·sin x уходил в unknown (risch: R2.3).
  ; R175.LOSS: обход аргументов произведения/суммы удалён (IUF.m:7294), остались одиночная голова/степень и первая
  ; клауза DeactivateTrig (6189-6191); тест ниже проверяет то, что осталось (и вложенную степень внутри радикала).
  ; RUBI.INERT.HEADS: результат — инертная запись (i-sin…); прежние ожидания (активные имена) закрепляли
  ; портовскую запись «инертная = активная». Единая форма: таблица Unify активна, Pi/2 — произведение 1/2·Pi.
  (with-form #t
   (lambda ()
     ; R175.LOSS: ∫cos(x)/x даёт первая клауза DeactivateTrig (IUF.m:6189-6191), а не обход аргументов Unify
     (assert-equal '(* (^ x -1) (i-sin (+ (* 1/2 pi) x)))
                   (rubi::rubi-deactivate-trig '(* (cos x) (^ x -1)) 'x))
     ; рекурсия не подменяет клаузу: узел, который таблица переписывает целиком, остаётся её ответом
     (assert-equal '(^ (i-csc (+ (* 1/2 pi) x)) 3)
                   (rubi::rubi-deactivate-trig '(^ (sec x) 3) 'x))
     ; вложенная структура: обход аргументов теперь доходит и до степени cos внутри радикала — как в
     ; старой форме (там тоже sin-форма, см. ветку #f ниже)
     (assert-equal '(^ (+ a (* b (^ (i-sin (+ (* 1/2 pi) x)) 2))) 1/2)
                   (rubi::rubi-deactivate-trig '(^ (+ a (* b (^ (cos x) 2))) (/ 1 2)) 'x))
     ; RUBI.FLAGS.DEF: условия формы C0c сняты — сумма с ОТРИЦАТЕЛЬНОЙ степенью cos унифицируется
     ; так же, как с положительной (в источнике Unify знак степени не различает: 6798-6800 —
     ; (a+b (c Cos)^n)^p с любым n). Прежнее ожидание охраняло форму правила 4.5.7 #9; что
     ; ∫√(a+b sec²) при этом берётся, проверяет rubi-ch4/13.
     (assert-equal '(^ (+ a (* b (^ (i-sin (+ (* 1/2 pi) x)) -2))) 1/2)
                   (rubi::rubi-deactivate-trig '(^ (+ a (* b (^ (cos x) -2))) (/ 1 2)) 'x)))))

(deftest "rubi-ch4/13: sqrt(a+b sec^2) — порядок нормализаций (RUBI.FLAGS.DEF)"
  ; RUBI.FLAGS.DEF: условия формы C0c сняты — DeactivateTrig применяет Fix и Unify безусловно
  ; (IUF.m:6194-6195), поэтому сумма с cos^-2 нормализуется в sin[x+Pi/2]^-2. Прежняя охрана
  ; (RUBI.CH4.5) защищала форму правила 4.5.7 #9, но интеграл берётся и без неё (проверка ниже).
  ; RUBI.INERT.HEADS: таблица пишет инертные имена источника, поэтому ответ в инертной записи.
  (assert-equal (quote (^ (+ a (* b (^ (i-sin (+ (* 1/2 pi) x)) -2))) 1/2))
                (rubi::rubi-deactivate-trig (quote (^ (+ a (* b (^ (cos x) -2))) (/ 1 2))) (quote x)))
  ; произведение голов (единая форма; прежняя форма удалена, RUBI.FLAGS.A)
  (with-form #t
   (lambda ()
     ; RUBI.SYM.4: значение устойчиво (prepared-кэш ключуется формой) — проверяется точно.
     ; R175.LOSS: произведение остаётся в форме Fix (cos^-2 · sin^-1), без сдвига фазы — как в источнике (7294)
     (assert-equal (quote (* (^ (i-cos x) -2) (^ (i-sin x) -1)))
                   (rubi::rubi-deactivate-trig (quote (* (^ (cos x) -2) (csc x))) (quote x)))))
  ; интеграл берётся (база 5f4e465: ok; ветка CH4.3/4.4: unknown). Бюджет поднят, как в rubi-ch4/6:
  ; rch4-fresh перезагружает правила внутри вызова, и загрузка съедает лимит 4 с.
  (rch4-fresh)
  (let ((old rubi::rubi-time-limit))
    (set! rubi::rubi-time-limit 30.0)
    (let* ((e (math-read "sqrt(a + b*sec(x)^2)"))
           (r (rubi-integrate e 'x)))
      (assert-true (not (equal? r 'unknown)))
      (assert-true (int-check r e 'x)))
    (set! rubi::rubi-time-limit old)))

(deftest "rubi-ch4/14: FunctionOfTrig возвращает линейный аргумент v (IUF.m:4365-4392)"
  ; раньше утилита возвращала True/#f, и правила 4.7.5 #21/#22/#47/#48/#58/#67/#70/#72 строили
  ; (tan v) из #t — 4.7.5 в журнале отказов шло как rubi-no-rule
  (assert-equal 'x (rubi::rubi-function-of-trig '(^ (+ a (* b (^ (sec x) 2))) (/ 1 2)) 'x))
  (assert-equal '(+ c (* d x)) (rubi::rubi-function-of-trig '(^ (+ a (* b (tan (+ c (* d x))))) 3) 'x))
  ; гиперболическая голова: аргумент как I*v (4384)
  (assert-equal '(* %i (* 2 x)) (rubi::rubi-function-of-trig '(+ 1 (sinh (* 2 x))) 'x))
  (assert-equal 'x (rubi::rubi-function-of-trig '(+ (sin x) (cos x)) 'x))
  ; RationalQ[b/d] — Numerator[b/d] (4377-4380): sin(x), cos(2x) -> x; нерациональное отношение — False
  (assert-equal 'x (rubi::rubi-function-of-trig '(+ (sin x) (cos (* 2 x))) 'x))
  (assert-true (not (rubi::rubi-function-of-trig '(+ (sin x) (cos (* pi x))) 'x)))
  (assert-true (not (rubi::rubi-function-of-trig '(^ x 2) 'x))))
; RUBI.GW.ORDER: шлюз DeactivateTrig (правило 4.1.0.1 #1) — в порядке Rubi, ДО перебора правил.
; В Rubi cos сводится к sin(u+pi/2) этим правилом, и оно первое в главе 4; у нас перебор успевал
; уйти в распознаватели 4.7.5/3.5 и сжечь бюджет, а под #t — получить gateway-seen.
; Ответы с эллиптическими F/E: численная проверка идёт по точкам из области вещественности
; (int-numchk-points), иначе cos(x)^(-1/2) при x = 11/5 даёт комплексный корень и верный ответ
; отвергался. Проверяем обе формы и что в ответе нет невычисленного integrate.
(deftest "rubi-ch4/16: шлюз DeactivateTrig до перебора — cos^(-k/2) и sec^(k/2)"
  (rch4-fresh)
  (let ((old rubi::rubi-time-limit)
        (cases (list "sin(x)^(-1/2)" "cos(x)^(-1/2)" "cos(x)^(-3/2)" "cos(x)^(-5/2)"
                     "sec(x)^(3/2)" "sec(x)^(5/2)" "(2 + 3*cos(x))*sec(x)^(5/2)")))
    (unwind-protect
     (begin
       (set! rubi::rubi-time-limit 120.0)
       (rubi-integrate 1 'x)                 ; загрузка правил
       (for-each
        (lambda (s)
          (let* ((e (math-read s))
                 (r (rubi-integrate e 'x)))
            (assert-true (not (equal? r 'unknown)))
            (assert-true (not (contains-sym? r 'integrate)))
            (assert-true (rubi::rubi-int-check r e 'x))))
        cases))
     (set! rubi::rubi-time-limit old))))


(deftest "rubi-ch4/12: TryPureTanSubst по исходнику (IUF.m:6099-6107)"
  ; False для ArcTan[c*(a+b*Tan[v])] с линейным v и FreeQ[{a,b,c},x]
  (assert-true (not (rubi::rubi-try-pure-tan-subst (quote (atan (* c (+ a (* b (tan x)))))) (quote x))))
  (assert-true (not (rubi::rubi-try-pure-tan-subst (quote (atan (+ a (tan (* c x))))) (quote x))))
  (assert-true (not (rubi::rubi-try-pure-tan-subst (quote (acot (* 2 (+ a (* b (cot x)))))) (quote x))))
  ; True во всех остальных случаях
  (assert-true (rubi::rubi-try-pure-tan-subst (quote (atan (+ a (* b (sin x))))) (quote x)))
  (assert-true (rubi::rubi-try-pure-tan-subst (quote (atan (+ a (* x (tan x))))) (quote x)))
  (assert-true (rubi::rubi-try-pure-tan-subst (quote (tan x)) (quote x))))


(deftest "rubi-ch4/13: CONVEYOR.4.7.6 — TrigToExp(cos), EasyDQ x^m, E^v·tan^n по простейшим дробям"
  ; Cos z = (E^(iz) + E^(-iz))/2: коэффициент 1/2, а не -i/2
  (assert-true (equal? (simplify (rubi::rubi-trig-to-exp '(cos x)))
                       (simplify '(* 1/2 (+ (^ E (* %i x)) (^ E (* (* -1 %i) x)))))))
  ; Sin z = (E^(iz) - E^(-iz))/(2i)
  (assert-true (equal? (simplify (rubi::rubi-trig-to-exp '(sin x)))
                       (simplify '(/ (+ (^ E (* %i x)) (* -1 (^ E (* (* -1 %i) x)))) (* 2 %i)))))
  ; IUF.m:7466: множитель x^m снимается — a x cos(a x) − sin(a x) легко дифференцируется
  (assert-true (rubi::rubi-easy-dq (quote (+ (* a x (cos (* a x))) (* -1 (sin (* a x))))) 'x))
  (assert-true (not (rubi::rubi-falseq (rubi::rubi-derivative-divides
                                        (quote (+ (* a x (cos (* a x))) (* -1 (sin (* a x)))))
                                        (quote (* x (sin (* a x)))) 'x))))
  ; IUF.m:3474: u (1 - z)^2/(1 + z)^2, z = E^w — сумма с 1/(1+z) и 1/(1+z)^2, а не многочлен в знаменателе
  (let ((w (rubi::rubi-expand-integrand
            (quote (* (^ E (* c x)) (^ (+ 1 (* -1 (^ E (* 2 x)))) 2) (^ (+ 1 (^ E (* 2 x))) -2))) 'x)))
    (assert-true (rubi::rubi-sumq w)))
  ; цепочка: ∫E^(x²) cos(b x), ∫E^(c x) tan(d + e x)² — по правилам 4.7.7 #45, #11
  (let ((old rubi::rubi-time-limit))
    (unwind-protect
     (begin
       (set! rubi::rubi-time-limit 120.0)
       (rubi-integrate 1 'x)
       (for-each
        (lambda (s)
          (let* ((e (math-read s))
                 (r (rubi-integrate e 'x)))
            (assert-true (not (equal? r 'unknown)))
            (assert-true (not (contains-sym? r 'integrate)))
            (assert-true (rubi::rubi-int-check r e 'x))))
        '("exp(x^2)*cos(b*x)" "exp(c*x)*tan(d + e1*x)^2" "x*sin(a*x)/(a*x*cos(a*x) - sin(a*x))^2")))
     (set! rubi::rubi-time-limit old))))

; RUBI.CH4.SLOW: образец u_*(c_.*sec[a_.+b_.*x_])^m_. (4.7.1 #9, 4.7.3 #9...) — Times плоский, u берёт все остальные множители.
; Раньше (A + C cos²)·sec^(5/2)·(a + b cos)^-2 (три множителя) не совпадало, правило 4.7.1 #9 не срабатывало, а задача 4.2.4.2/1394
; шла по запасным правилам до лимита шагов. Сейчас первое правило — 4.7.1 #9 (как в источнике), ответ берётся за ≈ 2 с.
(deftest "rubi-ch4/CH4SLOW: u_*(c sec)^m_. берёт все остальные множители; 4.2.4.2/1394 берётся"
  (let ((e '(* (+ A (* C (^ (cos (+ c (* d x))) 2))) (^ (sec (+ c (* d x))) 5/2) (^ (+ a (* b (cos (+ c (* d x))))) -2))))
    (assert-true (ac-match-prepared (ac-build-prepared '(* ?u (^ (* ?c. (sec (+ ?a. (* ?b. x)))) ?m.))) e #f))
    (assert-true (not (ac-match-prepared (ac-build-prepared '(* ?u (^ (* ?c. (sec (+ ?a. (* ?b. x)))) ?m.)))
                                         '(* (+ A (* C (^ (cos (+ c (* d x))) 2))) (^ (cos (+ c (* d x))) 5/2) (^ (+ a (* b (cos (+ c (* d x))))) -2)) #f))))
  (let ((old rubi::rubi-time-limit))
    (unwind-protect
     (begin
       (set! rubi::rubi-time-limit 120.0)
       (let ((r (math-eval "integrate_rubi((A + C*cos(c + d*x)^2)*sec(c + d*x)^(5/2)/(a + b*cos(c + d*x))^2, x)")))
         (assert-true (not (and (pair? r) (equal? (car r) 'integrate))))
         (assert-true (not (equal? r 'unknown)))))
     (set! rubi::rubi-time-limit old))))

; CONVEYOR.FAST.MIX2: у источника ArcCot[z] = ArcTan[1/z] (нечётная), eval-num считает π/2 − atan; в проверке (int-hyp-head)
; acot(u) → atan(1/u), иначе верный ответ Li₂(∓i/(a x)) правила 5.3.2 #2 отвергался точками x < 0 (5.4.1: 11 из 15 быстрых отказов).
(deftest "rubi-ch4/FMIX2-acot: acot(a x)/x берётся (ветвь источника в проверке)"
  (rubi-integrate 1 'x)
  (for-each
   (lambda (s)
     (let ((r (math-eval (string-append "integrate_rubi(" s ", x)"))))
       (assert-true (not (contains-sym? r 'integrate)))
       (assert-true (not (contains-sym? r 'unknown)))))
   '("acot(a*x)/x" "acot(c*x)/(x^2 + 1)" "acot(a*x)/(c + d*x^2)" "x*acot(x)")))

; CONVEYOR.FAST.MIX2: Plus источника сводит одинаковые Int[u, x] с противоположными знаками (4.1.10/66-69, 4.2.10/80-92):
; слагаемые, не взявшиеся порознь, ищутся парой с инертным Int друг друга (rubi-sum-int-cancel).
(deftest "rubi-ch4/FMIX2-cancel: x√sin + x/sin^(3/2) берётся сокращением инертных Int, несокращающаяся сумма — отказ"
  (rubi-integrate 1 'x)
  (for-each
   (lambda (s)
     (let ((r (math-eval (string-append "integrate_rubi(" s ", x)"))))
       (assert-true (not (contains-sym? r 'integrate)))
       (assert-true (not (contains-sym? r 'unknown)))))
   '("x*sqrt(sin(e1 + f*x)) + x/sin(e1 + f*x)^(3/2)"
     "3*x*sqrt(sin(e1 + f*x))/5 + x/sin(e1 + f*x)^(7/2)"
     "x*sqrt(cos(x)) + x/cos(x)^(3/2)"
     "polylog(-3/2, a*x) + polylog(-1/2, a*x)"))
  (let ((r (math-eval "integrate_rubi(x*sqrt(sin(e1 + f*x)) + 2*x/sin(e1 + f*x)^(3/2), x)")))
    (assert-true (or (contains-sym? r 'integrate) (contains-sym? r 'unknown)))))
