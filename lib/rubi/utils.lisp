; rubi/utils.lisp — утилиты правил Rubi (RUBI.1).
; Утилиты приватны; правые части правил вызывают их как rubi::имя (eval в глобальной области).
(module rubi)

; Учёт вызовов заглушек: сколько раз правило отсеялось из-за нереализованной утилиты.
; По этой гистограмме выбираются утилиты к реализации (этап D); сбрасывается на задачу.
(define *rubi-stub-calls* (make-hash))
(define (rubi-stub name)
  (hash-set! *rubi-stub-calls* name (+ 1 (hash-ref *rubi-stub-calls* name 0)))
  #f)

; RUBI.SPEED: кэш чистых предикатов на время одного вызова rubi-integrate (ключ — equal? аргументов).
; rubi-zero? (simplify + together) и rubi-posq/negq (TogetherSimplify и числовое значение) — самые
; дорогие проверки условий: одно и то же выражение (b c - a d, дискриминант, знак параметра) спрашивают
; десятки условий подряд, а результат зависит только от аргумента. Кэшируются только составные выражения:
; на числах ответ и так мгновенный, а записи в кэш стоили бы дороже. Сбрасываются в rubi-integrate*
; (и в teстовом стенде — rubi-poly-q делает так же).
(define *rubi-zero-cache* (make-hash))
(define *rubi-posq-cache* (make-hash))
; RUBI-41: Simplify и Together зовутся с одним и тем же выражением десятки раз — в условиях кандидатов rubi-int
; (PolyQ/Expon/ZeroQ и т. п.) и в промежуточных суммах правых частей. Замер 1.1.1.7/24 (бюджет 2 млрд шагов):
; simplify 9517 вызовов при 346 различных аргументах, together 3886 при 224; вес шагов этих двух builtin-ов —
; 40,1 и 22,6 млн из 73,1 млн. На время вызова rubi-integrate* оба имени подменяются мемоизирующей обёрткой
; (ключ — equal? аргумента, кэш сбрасывается там же, где *rubi-expand-cache*), после вызова привязки
; восстанавливаются. Обе функции чистые, маршрут и ответы не меняются.
; Исходный builtin обёртки держат в замыкании: тесты перезагружают utils.lisp, а define переменной со
; значением-builtin запрещён (проверка «имя занято встроенной функцией»).
(define *rubi-simplify-cache* (make-hash))
(define *rubi-together-cache* (make-hash))
(define *rubi-memo-miss* (gensym "miss"))
(define rubi-simplify-memo
  (let ((raw simplify))
    (lambda (e)
      (let ((hit (hash-ref *rubi-simplify-cache* e *rubi-memo-miss*)))
        (if (not (equal? hit *rubi-memo-miss*))
            hit
            (let ((v (raw e)))
              (hash-set! *rubi-simplify-cache* e v)
              v))))))
(define rubi-together-memo
  (let ((raw together))
    (lambda (e)
      (let ((hit (hash-ref *rubi-together-cache* e *rubi-memo-miss*)))
        (if (not (equal? hit *rubi-memo-miss*))
            hit
            (let ((v (raw e)))
              (hash-set! *rubi-together-cache* e v)
              v))))))
; SYMU.1: EqQ = PossibleZeroQ (IUF.m:365): кроме Simplify/Together — численный нуль константного выражения
; (вложенный радикал, log 8 - 3 log 2). symbolica-integrate src/lib.rs:19348 (zero_test), MIT. Только выражения без
; свободных символов; сравнение относительно суммы модулей слагаемых (разность близких величин не «нуль»).
(define (rubi-term-scale e)
  (if (and (pair? e) (member? (car e) '(+ -)))
      (foldl (lambda (s a) (+ s (rubi-term-scale a))) 0 (cdr e))
      (let ((v (rubi-real-value e))) (if v (if (< v 0) (- v) v) 0))))
(define (rubi-const-zero? e)
  ; символ E (основание exp в движке) исключён: (log E) здесь не сворачивается, и «1 - log(E)^2 = 0» меняет путь
  ; правил с E в образце (a_+b_.*x^n_ при a=E) — регрессия rubi-c/C0b (exp(asinh x)) при включении численного нуля
  (and (pair? e) (rubi-const-expr? e) (not (contains-sym? e 'E))
       (let ((v (rubi-real-value e)) (s (rubi-term-scale e)))
         (and v (> s 0) (< (if (< v 0) (- v) v) (* 1e-12 s))))))
; CONVEYOR.4.3.9: PossibleZeroQ источника (IUF.m:365) сворачивает (X^(1/2))^2 -> X и раскрывает вложенные суммы до нуля;
; здесь один Expand оставляет произведения сумм после подстановки X^(1/2)^2 (g, h правила 1.2.1.6 с q = Rt[...]) — до трёх проходов
(define (rubi-expand-zero? e)
  (let loop ((u e) (k 3))
    (let ((v (try (expand u) (lambda (err) #f))))
      (cond ((not v) #f)
            ((equal? v 0) #t)
            ((or (= k 1) (equal? v u)) #f)
            (else (loop v (- k 1)))))))
(define (rubi-zero-slow? e)
  (or (equal? (simplify e) 0)
      (equal? (try (together e) (lambda (err) #f)) 0)
      (rubi-const-zero? e)
      (rubi-expand-zero? e)))
(define (rubi-zero? e)
  (if (not (pair? e))
      (rubi-zero-slow? e)
      (let ((h (hash-ref *rubi-zero-cache* e 'none)))
        (if (not (equal? h 'none))
            h
            (let ((v (rubi-zero-slow? e)))
              (hash-set! *rubi-zero-cache* e v)
              v)))))

; FreeQ[u, x]: ни одно вхождение x (символа или любого из списка символов) нет нигде в u; u — выражение
; либо список выражений ((list a b m) в правых частях правил: вхождение в любом элементе дерева).
; Раньше проверялись только символы-элементы верхнего уровня, а аргументы шли в обратном смысле:
; FreeQ[{a, (d+e*x)^-21, 1}, x] давало #t (RUBI.S4: ложный ответ ∫x/(d+e1*x)^21 = x^2/(2(d+e1*x)^21)).
(define (rubi-freeq u x)
  (let ((xs (if (pair? x) x (list x))))
    (not (any? (lambda (v) (and (symbol? v) (contains-sym? u v))) xs))))

; EqQ[u]/NeQ[u] - сравнение с нулём (второй аргумент необязателен, RUBI.S12)
(define (rubi-eqq a &rest more)
  (rubi-zero? (if (null? more) a (list '- a (car more)))))
(define (rubi-neq a &rest more)
  (not (rubi-zero? (if (null? more) a (list '- a (car more))))))

; SYMU.1: числовое дерево (+ * ^ / - над числами) вычисляется до проверки: IntegerQ[Sqrt[4]] = True в исходнике Rubi,
; а `^` диалекта не берёт корень от числа ((^ 4 1/2) остаётся списком). symbolica-integrate src/lib.rs:24838
; (integer_q: expand().cancel() перед проверкой), MIT — там же числа сворачиваются ядром.
(define (rubi-numeric-tree? e)
  (cond ((number? e) #t)
        ((pair? e) (and (member? (car e) '(+ * ^ / -)) (every? rubi-numeric-tree? (cdr e))))
        (else #f)))
; Simplify источника сокращает отношение разностей ((q-n)/(n-q) -> -1), simplify порта — нет (docs/rubi-deviations.md,
; «наш simplify слабее Simplify источника»). Условия IntegerQ[Simplify[...]]/FractionQ[Simplify[...]] правил
; 1.1.4.2 #6/#7 и подобных на это опираются (Rubi 1.1.4.2/438: (m+1)/n = (q-n)/(n-q) при замене t = x^(n-q)).
; Доводим до канонической рациональной формы (Together, как TogetherSimplify в IUF.m) только формы с делением —
; на остальных не считаем: проверка целости в условиях — горячий путь.
(define (rubi-quotient-form? e)
  (cond ((not (pair? e)) #f)
        ((equal? (car e) '/) #t)
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e)) (< (caddr e) 0)) #t)
        (else (any? rubi-quotient-form? (cdr e)))))
(define (rubi-num-canon x)
  (cond ((not (pair? x)) x)
        ((rubi-numeric-tree? x) (try (simplify x) (lambda (err) x)))
        ((rubi-quotient-form? x) (try (simplify (together x)) (lambda (err) x)))
        (else x)))
; RUBI.UTIL.2: IntegerQ в исходнике Rubi ОДНОместный (IUF.m:71 — IntegersQ[__Integer] для нескольких).
; Вызов IntegerQ[p, q] не вычисляется, то есть в условии ложен; в правилах 5.1.3/5.1.4 он встречается
; 13 раз (это ошибка исходника Rubi), раньше такая форма давала «ожидает 1 аргумент» — исключение в условии.
(define (rubi-integerq x &rest more)
  (and (null? more) (integer? (rubi-num-canon x))))
(define (rubi-igtq a b) (let ((a (rubi-num-canon a)) (b (rubi-num-canon b))) (and (integer? a) (integer? b) (> a b))))
(define (rubi-iltq a b) (let ((a (rubi-num-canon a)) (b (rubi-num-canon b))) (and (integer? a) (integer? b) (< a b))))
(define (rubi-igeq a b) (let ((a (rubi-num-canon a)) (b (rubi-num-canon b))) (and (integer? a) (integer? b) (>= a b))))
(define (rubi-ileq a b) (let ((a (rubi-num-canon a)) (b (rubi-num-canon b))) (and (integer? a) (integer? b) (<= a b))))

; знак параметра: неизвестен — ложь (как в Rubi)
; сравнения: Rubi допускает цепочки (LtQ[a,b,c] = a<b<c)
(define (rubi-gtq a b &rest more)
  (and (rubi-gtq2 a b) (or (null? more) (apply rubi-gtq (cons b more)))))
(define (rubi-ltq a b &rest more)
  (and (rubi-ltq2 a b) (or (null? more) (apply rubi-ltq (cons b more)))))
(define (rubi-geq a b &rest more)
  (and (rubi-geq2 a b) (or (null? more) (apply rubi-geq (cons b more)))))
(define (rubi-leq a b &rest more)
  (and (rubi-leq2 a b) (or (null? more) (apply rubi-leq (cons b more)))))
; RUBI.S16: GtQ/LtQ/GeQ/LeQ (IUF.m:403-471): вещественное число - как есть, иначе N[Together[u]]: константное
; выражение (pi, sqrt(2), exp(2)) сравнивается по численному значению; со свободными символами - ложь.
; Раньше любое не-число (в том числе pi, 2^(1/2)) давало ложь.
(define (rubi-const-expr? u)
  (cond ((pair? u) (every? rubi-const-expr? (cdr u)))
        ((number? u) #t)
        (else (and (symbol? u) (member? u '(pi E)) #t))))
(define (rubi-real-value u)
  (cond ((number? u) u)
        ((and (pair? u) (rubi-const-expr? u))
         (let ((v (try (eval-num (rubi-restore-e u)) (lambda (err) #f))))
           (and v (number? v) v)))
        ((member? u '(pi E)) (if (equal? u 'pi) (eval-num 'pi) (eval-num '(exp 1))))
        ((pair? u) (rubi-together-number u))
        (else #f)))
; RUBI.2F1: N[Together[u]] (IUF.m:403-471) — выражение с символами, которое Together сводит к числу
; (b/(b·bc/(bc−ad) − a·bd/(bc−ad)) = 1), сравнивается как число; остальное — ложь, как и раньше.
; Together дорог (замер: +10 % к задаче у границы бюджета), поэтому сперва дешёвый отсев: значение выражения при двух
; наборах рациональных параметров; различаются или не вычисляются — не константа, ложь без Together.
(define rubi-tn-sets '((3/2 5/7 11/3 7/5 13/4 2/9 17/6) (9/4 3/11 7/3 19/8 5/3 23/7 4/13)))
(define (rubi-tn-value u syms vals)
  (let ((v (try (eval-num (foldl (lambda (acc pr) (replace-expr acc (car pr) (cadr pr))) u (map2 list syms vals)))
                (lambda (err) #f))))
    (and v (number? v) v)))
(define (rubi-together-number u)
  (let* ((syms (integrate::int-symbols u 'x))
         (v1 (and (<= (length syms) 7) (rubi-tn-value u syms (car rubi-tn-sets))))
         (v2 (and v1 (rubi-tn-value u syms (cadr rubi-tn-sets)))))
    (and v1 v2 (< (abs (- v1 v2)) (* 1e-9 (+ 1 (abs v1))))
         (let ((tg (try (together u) (lambda (err) #f))))
           (and tg (number? tg) tg)))))
(define (rubi-cmp2 f a b)
  (let ((x (rubi-real-value a)))
    (and x (let ((y (rubi-real-value b))) (and y (f x y))))))
(define (rubi-gtq2 a b) (rubi-cmp2 > a b))
(define (rubi-ltq2 a b) (rubi-cmp2 < a b))
(define (rubi-geq2 a b) (rubi-cmp2 >= a b))
(define (rubi-leq2 a b) (rubi-cmp2 <= a b))
; PosQ/NegQ (IntegrationUtilityFunctions.m, PosAux, RUBI.S12): число - по знаку; степень с нечётным
; целым показателем - по основанию (чётный/дробный - положительна); произведение - чётность числа
; отрицательных множителей; сумма - по первому члену; символ и прочее - положительно.
; NegQ = не нуль и не PosQ. Раньше обе были ложны для любого не-числа.
; RUBI.RULE d: PosQ[u] = PosAux[TogetherSimplify[u]] (IUF.m:605-606); числовое выражение (NumericQ)
; сравнивается по численному значению (N[u] > 0, IUF.m:615-621). Раньше TogetherSimplify не вызывался:
; для 1/(a*x^n+b*x^n) сумма не приводилась к (a+b)*x^n и PosQ[q-p] был ложен (1.1.1.7 #12).
(define (rubi-pos-aux u)
  (let ((rv (and (pair? u) (rubi-real-value u))))
    (cond (rv (try (> rv 0) (lambda (err) #t)))
        ((number? u) (try (> u 0) (lambda (err) #t)))
        ((not (pair? u)) #t)
        ((equal? (car u) '^)
         (if (and (integer? (caddr u)) (odd? (caddr u))) (rubi-pos-aux (cadr u)) #t))
        ((equal? (car u) '*)
         (even? (length (filter (lambda (f) (not (rubi-pos-aux f))) (cdr u)))))
        ((equal? (car u) '+) (rubi-pos-aux (cadr u)))
        (else #t))))
(define (rubi-pos-aux-cached u)
  (if (not (pair? u))
      (rubi-pos-aux u)
      (let ((h (hash-ref *rubi-posq-cache* u 'none)))
        (if (not (equal? h 'none))
            h
            (let ((v (rubi-pos-aux u)))
              (hash-set! *rubi-posq-cache* u v)
              v)))))
(define (rubi-posq x) (and (not (equal? x 0)) (rubi-pos-aux-cached (rubi-together-simplify x))))
; RUBI.UTIL.2: NegQ[u] одноместный (IUF.m:126-127). В исходнике правила 4.1.10 #5 стоит NegQ[c f fz/d, 0] —
; в исходнике Rubi такая форма не вычисляется (в условии ложна), а у нас была ошибка арности; &rest — то же «ложь».
(define (rubi-negq x &rest more)
  (and (null? more) (not (equal? x 0)) (not (rubi-pos-aux-cached (rubi-together-simplify x)))))

; RUBI.UTIL.2: RationalQ[u__] (IUF.m:96-97) — КАЖДЫЙ аргумент явное целое или дробь.
; До шага функция была одноместной, а правила зовут её с несколькими аргументами (RationalQ[a,b,c]
; в 1.2.1.5, 1.2.4.2, RationalQ[m,n] в 5.3.7 #5/#6): вызов падал с «ожидает 1 аргумент»,
; условие не проверялось — правило молча не работало.
(define (rubi-rationalq1 x)
  (let ((x (rubi-num-canon x)))
    (or (integer? x) (equal? (type-of x) 'rational))))
(define (rubi-rationalq x &rest more)
  (and (rubi-rationalq1 x) (every? rubi-rationalq1 more)))
; IUF.m:87-89: FractionQ[__Rational] — каждый аргумент дробь (не целое).
(define (rubi-fractionq1 x)
  (and (rubi-rationalq1 x) (not (integer? (rubi-num-canon x)))))
(define (rubi-fractionq x &rest more)
  (and (rubi-fractionq1 x) (every? rubi-fractionq1 more)))

(define (rubi-sumq x) (and (pair? x) (equal? (car x) '+)))
(define (rubi-productq x) (and (pair? x) (equal? (car x) '*)))
(define (rubi-powerq x) (and (pair? x) (equal? (car x) '^)))
(define (rubi-nonsum-q x) (not (rubi-sumq x)))

; PolyQ[u, x] и PolyQ[u, x, n] (многочлен ровно степени n). Вызов с 3 аргументами раньше давал ошибку арности,
; а ошибка в условии стоила ≈ 300 мс (стек ошибки) — по 6–10 таких условий на каждое подвыражение.
; RUBI.RULE c: PolyQ[u,x] = PolynomialQ[u,x] || PolynomialQ[Together[u],x] (IUF.m:501-503);
; форма с n - то же через Together (IUF.m:505-509: Exponent и Coefficient уже по Together-форме).
; Без ветви Together дробь с сократимым НОД не считалась многочленом (23 задачи, 1.1.1.6 #7, 1.3.4-2 #9).
(define (rubi-together-safe e) (if (pair? e) (try (together e) (lambda (err) e)) e))
; IUF.m:5140-5185: Subst[u, pat, v] — «умная» подстановка. Образец — не всегда символ:
; Subst[u, x^(1/k), v] (1.1.3.2 #112) повышает/понижает степени (IUF.m:5154-5176), а не сравнивает
; структуру. Без этого в ответе оставалась разложенная степень c^(1/2) x^(-1/2) вместо (c x^q)^(1/2):
; ответ верен не при всех значениях c (потери t_1_1_3_2/28xx на полном прогоне).
(define (rubi-subst-pat u pat v)
  (cond ((symbol? pat)
         ; RUBI-18: SubstAux источника (IUF.m:5192-5207, 5222-5264) при подстановке по символу: вырожденные биномы
         ; a + b*x / a + b*x^2 в переменной подстановки при v = c*F[z]^k сворачиваются в a*(1 -+ F[z]^2),
         ; как Simplify источника (см. rubi-subst-aux). Значение v не вида c*F[z]^k — прежний subst.
         (let ((vf (rubi-subst-trig-factor v pat)))
           (if vf (simplify (rubi-subst-aux u pat v vf)) (subst (list (list pat v)) u))))
        ((and (pair? pat) (equal? (car pat) '^) (= (length pat) 3))
         (simplify (rubi-subst-pow u (cadr pat) (caddr pat) v)))
        (else (rubi-subst-map u pat v))))
; RUBI-18: SubstAux (IUF.m:5192-5207). Источник в Subst (IUF.m:5140) подставляет x -> v через SubstAux: подвыражение
; a + b*x (для v = c*F[z]^2) или a + b*x^2 (для v = c*F[z]) в переменной подстановки x при
;   F из {sin, cos, sec, csc, cosh, tanh, coth, sech} и EqQ[a + b*c, 0] (степень c — 1 или 2):  a*(1 - F[z]^2),
;   F из {tan, cot, sinh, csch} и EqQ[a - b*c, 0] (степень c — 1 или 2):                        a*(1 + F[z]^2).
; Simplify источника сводит 1 - Cosh[z]^2 к -Sinh[z]^2 (и т. п. — таблица rubi-subst-ident) — здесь это сразу
; таблицей, потому что simplify порта таких тождеств не знает (docs/rubi-deviations.md).
; Без этого обратная подстановка 4.7.5 #40 (Csch^n -> x = Cosh) оставляла (Cosh^2 - 1)^-1 вместо Sinh^-2 = Csch^2,
; и подзадача x*Sech/(Cosh^2 - 1) не имела правила (t_6_7_1/513, 512, 499, 478, 479).
(define rubi-subst-minus-fs '(sin cos sec csc cosh tanh coth sech))
(define rubi-subst-plus-fs '(tan cot sinh csch))
; 1 - F^2 = sign * G^2 и 1 + F^2 = G^2 (Simplify источника); F -> (G . знак)
(define (rubi-subst-ident h)
  (cond ((equal? h 'sin) '(cos . 1)) ((equal? h 'cos) '(sin . 1))
        ((equal? h 'tan) '(sec . 1)) ((equal? h 'cot) '(csc . 1))
        ((equal? h 'sec) '(tan . -1)) ((equal? h 'csc) '(cot . -1))
        ((equal? h 'sinh) '(cosh . 1)) ((equal? h 'cosh) '(sinh . -1))
        ((equal? h 'tanh) '(sech . 1)) ((equal? h 'coth) '(csch . -1))
        ((equal? h 'sech) '(tanh . 1)) ((equal? h 'csch) '(coth . 1))
        (else #f)))
; множитель F[z] или F[z]^k (F — голова из списков, k = 1 или 2) -> (F z k) или #f
(define (rubi-subst-trig-head d)
  (let ((fs (append rubi-subst-minus-fs rubi-subst-plus-fs)))
    (cond ((and (pair? d) (member? (car d) fs) (= (length d) 2)) (list (car d) (cadr d) 1))
          ((and (pair? d) (equal? (car d) '^) (= (length d) 3)
                (member? (caddr d) '(1 2))
                (pair? (cadr d)) (= (length (cadr d)) 2)
                (member? (car (cadr d)) fs))
           (list (car (cadr d)) (cadr (cadr d)) (caddr d)))
          (else #f))))
; v = c * F[z]^k (c свободно от x, F — голова из списков, k = 1 или 2) -> (c F z k) или #f.
; Произведение и дробь c/F разносятся на множители; зависимый от x множитель F[z]^k один.
(define (rubi-subst-trig-factor v x)
  (let* ((fs (cond ((and (pair? v) (equal? (car v) '*)) (cdr v))
                   ((and (pair? v) (equal? (car v) '/) (= (length v) 3))
                    (list (cadr v) (list '^ (caddr v) -1)))
                   (else (list v))))
         (hits (filter (lambda (f) (rubi-subst-trig-head f)) fs)))
    (and (= (length hits) 1)
         (let* ((h (rubi-subst-trig-head (car hits)))
                (rest (rubi-remove-first (car hits) fs))
                (c (cond ((null? rest) 1)
                         ((null? (cdr rest)) (car rest))
                         (else (simplify (cons '* rest))))))
           (and (rubi-freeq c x) (list c (car h) (cadr h) (caddr h)))))))
; fs без первого вхождения d
(define (rubi-remove-first d fs)
  (cond ((null? fs) '())
        ((equal? (car fs) d) (cdr fs))
        (else (cons (car fs) (rubi-remove-first d (cdr fs))))))
; слагаемое b*x^e (e = 1 или 2, b не зависит от x) -> b или #f
(define (rubi-subst-x-coef t x e)
  (let ((xe (if (= e 1) x (list '^ x 2))))
    (cond ((equal? t xe) 1)
          ((and (pair? t) (equal? (car t) '*))
           (let* ((xs (filter (lambda (f) (not (rubi-freeq f x))) (cdr t)))
                  (bs (filter (lambda (f) (rubi-freeq f x)) (cdr t))))
             (and (= (length xs) 1) (equal? (car xs) xe) (not (null? bs))
                  (if (null? (cdr bs)) (car bs) (cons '* bs)))))
          (else #f))))
; a + b*x^e при v = c*F[z]^k: e = 3 - k (IUF.m:5192-5207 — a+b*x для v=c*F^2, a+b*x^2 для v=c*F)
(define (rubi-subst-aux-try a b e vf)
  (let* ((c (car vf)) (h (cadr vf)) (z (caddr vf)) (k (cadddr vf)) (id (rubi-subst-ident h)))
    (and id (= e (- 3 k))
         (let* ((ce (if (= e 1) c (list '^ c 2)))
                (plus? (member? h rubi-subst-plus-fs))
                (ok? (if plus?
                         (rubi-eqq (list '- a (list '* b ce)) 0)
                         (rubi-eqq (list '+ a (list '* b ce)) 0))))
           (and ok?
                (let ((a1 (if (and (not plus?) (= (cdr id) -1)) (list '- a) a)))
                  (simplify (list '* a1 (list '^ (list (car id) z) 2)))))))))
(define (rubi-subst-aux-pair t1 t2 x vf e)
  (let ((b (rubi-subst-x-coef t1 x e)))
    (and b (rubi-freeq t2 x) (rubi-subst-aux-try t2 b e vf))))
(define (rubi-subst-aux-node u x vf)
  (and (pair? u) (equal? (car u) '+)
       (let ((ts (cdr u)))
         (and (pair? ts) (pair? (cdr ts)) (null? (cddr ts))
              (let ((t1 (car ts)) (t2 (cadr ts)))
                (or (rubi-subst-aux-pair t1 t2 x vf 2)
                    (rubi-subst-aux-pair t2 t1 x vf 2)
                    (rubi-subst-aux-pair t1 t2 x vf 1)
                    (rubi-subst-aux-pair t2 t1 x vf 1)))))))
; обход SubstAux (IUF.m:5222-5264, ветви вырожденных биномов и подстановка символа; остальное — как subst)
(define (rubi-subst-aux u x v vf)
  (cond ((not (pair? u)) (if (equal? u x) v u))
        ((rubi-freeq u x) u)
        (else (or (rubi-subst-aux-node u x vf)
                  (cons (car u) (map (lambda (a) (rubi-subst-aux a x v vf)) (cdr u)))))))
(define (rubi-subst-map u pat v)
  (cond ((equal? u pat) v)
        ((not (pair? u)) u)
        (else (cons (car u) (map (lambda (a) (rubi-subst-map a pat v)) (cdr u))))))
; Образец (a x)^n: числитель n != 1 — понижаем степень образца (IUF.m:5156-5158);
; u = (a x)^m со свободным от x m и целым m/n — v^(m/n) (IUF.m:5160-5161), иначе рекурсия по аргументам.
; Символьный образец идёт через subst: он же упрощает результат (без simplify ответ после
; подстановки x -> x^(m+1) раздувается, и 1.1.3.8 решается в 2 раза дольше мастера).
(define (rubi-subst-pow u ax n v)
  (cond ((and (rubi-rationalq n) (not (= (numer n) 1)))
         (rubi-subst-pow u ax (/ 1 (denom n))
                         (simplify (list '/ v (list '^ ax (- n (/ 1 (denom n))))))))
        ((and (pair? u) (equal? (car u) '^) (= (length u) 3)
              (equal? (cadr u) ax) (not (contains-sym? (caddr u) 'x)))
         (let ((q (simplify (list '/ (caddr u) n))))
           (if (integer? q)
               (simplify (list '^ v q))
               (list '^ (rubi-subst-pow ax ax n v) (caddr u)))))
        ((not (pair? u)) u)
        (else (cons (car u) (map (lambda (a) (rubi-subst-pow a ax n v)) (cdr u))))))
; Together в PolyQ нужен только когда в выражении есть деление: иначе (многочлен или уже
; несократимая дробь) результат тот же, а together на больших суммах стоит сотни миллисекунд.
; SYMU.1: деление в канонической форме — степень с отрицательным числовым показателем ((^ b -1)), а не голова `/`:
; PolyQ[(x^3+x)/x, x] = True (Together, IUF.m:501-503; symbolica-integrate src/lib.rs:18160, MIT — Together при неудаче
; без условия), а проверка только головы `/` отказывала на всех упрощённых дробях.
(define (rubi-has-division? e)
  (cond ((not (pair? e)) #f)
        ((equal? (car e) '/) #t)
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e)) (< (caddr e) 0)) #t)
        (else (any? rubi-has-division? (cdr e)))))

; RUBI.RULE c: Together в условии дорог (правила спрашивают PolyQ десятки раз про одно выражение),
; поэтому результат PolyQ кэшируется на вызов rubi-integrate вместе с ветвью Together.
(define *rubi-polyq-full-cache* (make-hash))
(define (rubi-poly-q e x &rest n)
  (let* ((key (list e x n))
         (hit (hash-ref *rubi-polyq-full-cache* key #f)))
    (if hit
        (cdr hit)
        (let ((v (rubi-poly-q1 e x n)))
          (hash-set! *rubi-polyq-full-cache* key (cons #t v))
          v))))
; IUF.m:528 PolyQ[u_,v_] := False — второй аргумент не символ и не x^v (линейное v в PolyQ[Pq,v^n] правила
; 1.1.3.7 #46 при n = 1: Pq с log(c x^n) объявлялся «многочленом» от -e x, и правило зацикливало 3.1.4/291).
(define (rubi-poly-q1 e x n)
  (cond
    ((rubi-xpow-form? x) (rubi-poly-q-xv e (cadr x) (caddr x) n))
    ((not (symbol? x)) #f)
    (else
      (if (rubi-polynomialq e x)
          (or (null? n)
              (and (equal? (rubi-expon e x) (car n))
                   (not (rubi-zero? (rubi-coefficient e x (car n))))))
          (let ((w (if (rubi-has-division? e) (rubi-together-safe e) e)))
            (and (not (equal? w e))
                 (rubi-polynomialq w x)
                 (or (null? n)
                     (and (equal? (rubi-expon w x) (car n))
                          (not (rubi-zero? (rubi-coefficient w x (car n))))))))))))

; RUBI.S16: PolyQ[u, x^v] и PolyQ[u, x^v, n] (IUF.m:512-533): u - многочлен от x^v (v не сумма, свободно от x)
; с коэффициентами, свободными от x: все степени x в раскрытом u имеют вид v*k, k >= 0 целое; со степенью n -
; старший k равен n (Expon[u,x^v] = n и Coeff[u,x^v,n] != 0). Раньше второй аргумент (^ x v) считался
; символом: contains-sym? ложно, любое выражение объявлялось многочленом (1.3.3-2 #10 - «счастливая ошибка»).
(define (rubi-xpow-form? x)
  (and (pair? x) (equal? (car x) '^) (= (length x) 3) (symbol? (cadr x))))
; Слагаемые раскрытого u -> список (k/v . коэффициент) по степеням x^v; #f, если u не многочлен от x^v
(define (rubi-xv-terms e xs v)
  (and (not (rubi-sumq v)) (not (contains-sym? v xs))
       (let ((ts (rubi-bp-terms (rubi-expand-cached e) xs)))
         (and ts
              (let loop ((l ts) (acc '()))
                (if (null? l)
                    acc
                    (let ((q (simplify (list '/ (car (car l)) v))))
                      (and (integer? q) (>= q 0)
                           (not (contains-sym? (cdr (car l)) xs))   ; FreeQ[CoefficientList[u,x^v],x] (IUF.m:524)
                           (loop (cdr l) (cons (cons q (cdr (car l))) acc))))))))))
(define (rubi-poly-q-xv e xs v n)
  (or (rubi-poly-q-xv1 e xs v n)
      ; IUF.m:522-526: если u не многочлен по структуре, то же для Together[u].
      (let ((w (if (rubi-has-division? e) (rubi-together-safe e) e)))
        (and (not (equal? w e)) (rubi-poly-q-xv1 w xs v n)))))
(define (rubi-poly-q-xv1 e xs v n)
  (let ((ts (rubi-xv-terms e xs v)))
    (and ts
         (or (null? n)
             (let ((top (foldl (lambda (m p) (if (and (not (rubi-eqq (cdr p) 0)) (> (car p) m)) (car p) m)) 0 ts)))
               (and (equal? top (car n))
                    (let ((hit (assoc-by-equal top ts))) (and hit (not (rubi-eqq (cdr hit) 0))))))))))
; Кэш на один вызов rubi-integrate: полиномиальность одного и того же выражения спрашивают
; десятки правил.
(define *rubi-polyq-cache* (make-hash))
(define (rubi-polynomialq e x)
  (let ((hit (hash-ref *rubi-polyq-cache* (cons e x) #f)))
    (if hit
        (cdr hit)
        (let ((v (rubi-poly-q-struct e x)))
          (hash-set! *rubi-polyq-cache* (cons e x) (cons #t v))
          v))))

; Полиномиальность по структуре, без expand (он и был источником сотен миллисекунд в условиях):
; полиномиальность замкнута относительно суммы, произведения и неотрицательной целой степени.
(define (rubi-poly-q-struct e x)
  (cond ((not (contains-sym? e x)) #t)
        ((equal? e x) #t)
        ((not (pair? e)) #f)
        ((equal? (car e) '+)
         (every? (lambda (t) (rubi-poly-q-struct t x)) (cdr e)))
        ((equal? (car e) '*)
         (every? (lambda (f) (rubi-poly-q-struct f x)) (cdr e)))
        ((equal? (car e) '/)
         (and (= (length (cdr e)) 2)
              (rubi-poly-q-struct (cadr e) x)
              (not (contains-sym? (caddr e) x))))
        ((equal? (car e) '^)
         (and (= (length (cdr e)) 2)
              (integer? (nth e 2))
              (>= (nth e 2) 0)
              (rubi-poly-q-struct (cadr e) x)))
        (else #f)))
; Список (ListQ) в первом аргументе LinearQ/QuadraticQ (IUF.m:1373-1376, 1380-1383): каждый элемент проверяется отдельно.
; Список от выражения отличает голова: у выражения она символ-оператор, у списка (list v w) первый элемент - выражение
; (пара) или сама переменная; список, начинающийся с числа или свободного символа, ложен и так, и так.
; Раньше LinearQ[{v, w}, x] было всегда ложным (45 правил с условием на список, в том числе 2.3 #97, #98, #99).
(define (rubi-list-arg? u x)
  (and (pair? u) (or (pair? (car u)) (equal? (car u) x))))
(define (rubi-linearq u x)
  (if (rubi-list-arg? u x)
      (not (any? (lambda (v) (not (rubi-linearq v x))) u))
      (and (rubi-polynomialq u x)
           (equal? (rubi-expon u x) 1)
           (not (rubi-zero? (rubi-coefficient u x 1))))))
; MatchQ[e, pat] (RUBI.S12): образец и условие /; в правилах (rubi-matchq e (condition шаблон тест)) раньше
; вычислялись как вызов с несвязанными ?m, ?u (ошибка - условие правила ложно, ~60 правил, в том числе
; Not[MatchQ[Pq, x^m_. u_.]] в 1.1.2.x, 1.2.2.5, 1.2.3.5). Теперь макрос цитирует образец:
; (quote x) внутри шаблона - переменная интегрирования x, тест идёт в :where. Внешние ?-переменные в
; шаблоне считаются свежими (мягче исходного; ответ всё равно проходит int-check).
; RUBI.14: аргумент MatchQ в источнике вычисляется до сопоставления: в 1.4.1 #4 образец
; a_.*v_^Expon[Px,x] при Expon[Px,x] = 3 становится a_.*v_^3. Порт цитировал образец целиком, вызов
; rubi-expon оставался структурой образца и не совпадал (MatchQ -> #f, Not[MatchQ] -> #t): 1.4.1 #4
; срабатывало на (e+f*x)^3, возвращая тот же интеграл (самопетля до предела попыток: 4.1.10/336, 340,
; 344, 345). Теперь вызов rubi:: без образцовых переменных (внешние переменные условия уже без «?»)
; вычисляется при разборе; тест condition и остальные 83 места с MatchQ идут прежним путём (образец -
; константа).
(define (rubi-mq-pvar? s)
  (and (symbol? s)
       (let ((n (to-string s)))
         (and (> (string-length n) 0) (equal? (substring n 0 1) "?")))))
(define (rubi-mq-has-pvar? p)
  (cond ((rubi-mq-pvar? p) #t)
        ((pair? p) (or (rubi-mq-has-pvar? (car p)) (rubi-mq-has-pvar? (cdr p))))
        (else #f)))
(define (rubi-mq-computable? p)
  (and (pair? p) (symbol? (car p))
       (let ((h (to-string (car p))))
         (and (> (string-length h) 6) (equal? (substring h 0 6) "rubi::")))
       (not (rubi-mq-has-pvar? p))))
(define (rubi-mq-const? p)
  (cond ((rubi-mq-computable? p) #f)
        ((and (pair? p) (equal? (car p) 'condition) (pair? (cdr p)) (pair? (cddr p)))
         (rubi-mq-const? (cadr p)))
        ((pair? p) (every? rubi-mq-const? p))
        (else #t)))
(define (rubi-mq-build p test?)
  (cond ((and (not test?) (rubi-mq-computable? p)) p)
        ((pair? p)
         (if (and (not test?) (equal? (car p) 'condition) (pair? (cdr p)) (pair? (cddr p)))
             (list 'list (list 'quote 'condition) (rubi-mq-build (cadr p) #f) (list 'quote (caddr p)))
             (cons 'list (map (lambda (x) (rubi-mq-build x test?)) p))))
        (else (list 'quote p))))
(define (rubi-unquote-x p)
  (cond ((and (pair? p) (equal? (car p) 'quote) (pair? (cdr p)) (null? (cddr p))) (cadr p))
        ((pair? p) (cons (rubi-unquote-x (car p)) (rubi-unquote-x (cdr p))))
        (else p)))
(define (rubi-matchq-fn e pat)
  (let* ((cp (and (pair? pat) (equal? (car pat) 'condition) (pair? (cdr pat)) (pair? (cddr pat))))
         (p (rubi-unquote-x (if cp (cadr pat) pat)))
         (w (and cp (caddr pat))))
    (try (if (if w (ac-match p e :where w) (ac-match p e)) #t #f)
         (lambda (err) #f))))
(defmacro (rubi-matchq e pat)
  (if (rubi-mq-const? pat)
      (list 'rubi::rubi-matchq-fn e (list 'quote pat))
      (list 'rubi::rubi-matchq-fn e (rubi-mq-build pat #f))))

; Sum[f, {k, lo, hi}] (RUBI.S12): слагаемые для k = lo..hi (hi может быть дробным: floor); раньше
; неизвестный символ sum (22 правила). Макрос: тело вычисляется для каждого k.
; RUBI.RULE d: генератор передаёт список в вычисленной форме (list (quote ii) 0 hi), поэтому
; переменная цикла приходит как (quote ii) — разворачиваем её; «неверный формат bindings» (1.1.3.7 #27, 1.1.3.8 #16).
(define (rubi-unquote x) (if (and (pair? x) (equal? (car x) 'quote)) (cadr x) x))
(defmacro (rubi-sum body spec)
  (let* ((items (if (and (pair? spec) (equal? (car spec) 'list)) (cdr spec) spec))
         (k (rubi-unquote (nth items 0))))
    `(let ((%hi ,(nth items 2)))
       (let %sum-loop ((,k ,(nth items 1)) (%acc '()))
         (if (> ,k %hi)
             (if (null? %acc) 0 (cons '+ (reverse %acc)))
             (%sum-loop (+ ,k 1) (cons ,body %acc)))))))
; Sign[u]: число - знак; иначе по PosAux
(define (rubi-sign u)
  (cond ((and (number? u) (equal? u 0)) 0)
        ((number? u) (if (> u 0) 1 -1))
        (else (if (rubi-pos-aux u) 1 -1))))

(define (rubi-everyq f lst) (every? (lambda (v) (apply f (list v))) lst))
(define (rubi-trueq x) (equal? x #t))

; RUBI.UTIL.2: $UseGamma — глобальный символ Rubi. В исходнике он заводится присваиванием в начале файла
; правил (2 Exponentials/2.1 …m:4: $UseGamma = False) и читается условиями TrueQ[$UseGamma]
; (2.3 #2/#4; 2.1 #1-#3/#5 — Not[TrueQ[$UseGamma]]), а 8.6 #9 меняет его на время правила
; (Block[{$UseGamma = True}, …]). В порте символ не был определён: TrueQ давал ложь всегда, поэтому
; ветки «Not[TrueQ[$UseGamma]]» срабатывали, а ветки с TrueQ (2.3 #2/#5) были мертвы даже там,
; где исходник их включает. Значение — как в исходнике (False); динамику даёт переход Block с $ в
; set!/unwind-protect (generate.mjs, rubi-saved-UseGamma).
(define $UseGamma #f)

; RUBI.UTIL.2: Identity[u] = u (9.1 Integrand simplification rules.m:14: Int[-u_, x] := Identity[-1]*Int[u, x],
; правила 9.1-2 #10/#11). В порте функции не было — правило падало на неизвестном символе.
(define (rubi-identity x) x)
(define (rubi-falseq x) (equal? x #f))

; Simp[u] — упрощение; форма Simp[u,x] (упростить с учётом x) не поддержана: правила 1.1.1.2 #39
; и 1.1.1.4 #20 полагаются на полную машину Subst/Simp, и без неё их правая часть даёт unknown.
; Поэтому двухаргументная форма — ошибка (движок пробует следующего кандидата), а не тихое упрощение:
; замер на пяти задачах 1.1.1.3 — с тихим упрощением все пять отказывают, с ошибкой все пять берутся.
(define (rubi-simp u &rest rest)
  (if (and (pair? rest) (symbol? (car rest)))
      (rubi-simp-help u (car rest))
      (rubi-simp-guard u (simplify u))))
; RUBI.C1: Simp[u,x] = NormalizeSumFactors[SimpHelp[u,x]] (IUF.m:2265-2317): x-свободные части упрощаются
; отдельно, x-зависимые обходятся по структуре. Раньше Simp[u,x] = Simplify[u] целиком: коэффициенты
; b c/(b c - a d) после повторного применения правила 1.1.1.2 #39 не сокращались (b c1 - a d1 = b), форма росла
; на каждом шаге (205 попыток и 20 с на ∫(a+bx)^m (c+dx)^n), и защита «правило + выражение» не срабатывала.
; Тогда x-свободную часть упрощал Together (-1 b c (a d - b c)^-1 — неподвижная точка повторного шага).
; RUBI-42: FreeQ-ветвь SimpHelp (IUF.m:2275-2279) и SmartSimplify (IUF.m:2186-2195): v = Simplify[u], w = Factor[v],
; если w короче — w; затем v принимается, если LeafCount[v] <= LeafCount[u]. Шагов FactorNumericGcd и FixSimplify
; источника в порте нет. Ветвь суммы (IUF.m:2295-2306) собирает x-свободные слагаемые в один коэффициент
; (SmartSimplify) и обходит x-зависимые по структуре — без неё коэффициент произведения раскрывался Together
; обратно в слагаемые, и квадрат правой части 1.1.1.7 #16 не совпадал с образцом 1.1.1.7 #19.
; RUBI.C1 (Together в x-свободной части) заменён текстом источника: у Together сумма c + pi/2 становилась
; 1/2 (2 c + pi) — форма аргумента csc менялась, и правила 4.5.4.x переставали узнавать (4.5.4.2/969).
(define (rubi-smart-simplify u)
  (let* ((v (try (simplify u) (lambda (err) u)))
         (w (if (pair? v) (try (factor v) (lambda (err) v)) v)))
    (if (< (rubi-leaf-count w) (rubi-leaf-count v)) w v)))
(define (rubi-simp-free u)
  (if (pair? u)
      (let ((v (rubi-smart-simplify u)))
        (if (<= (rubi-leaf-count v) (rubi-leaf-count u)) v u))
      u))
; слагаемые суммы (Plus источника плоский — вложенные суммы раскрываются)
(define (rubi-simp-sum-terms u acc)
  (if (and (pair? u) (equal? (car u) '+))
      (if (null? (cdr u))
          acc
          (rubi-simp-sum-terms (cadr u) (rubi-simp-sum-terms-list (cddr u) acc)))
      (cons u acc)))
(define (rubi-simp-sum-terms-list ts acc)
  (if (null? ts) acc (rubi-simp-sum-terms-list (cdr ts) (rubi-simp-sum-terms (car ts) acc))))
; MatchQ[u, a_.+n_*Pi+b_.*x /; FreeQ[{a,b},x] && EqQ[n^2,1/16]] (IUF.m:2296): три слагаемых — свободное от x,
; кратное pi с коэффициентом ±1/4 и кратное x со свободным от x коэффициентом.
(define (rubi-simp-pi-quartic-q t)
  (and (pair? t) (equal? (car t) '*) (= (length t) 3)
       (let ((k (cond ((equal? (cadr t) 'pi) (caddr t))
                      ((equal? (caddr t) 'pi) (cadr t))
                      (else #f))))
         (and k (number? k) (rubi-eqq (list '* k k) (list '/ 1 16))))))
(define (rubi-simp-bx-term-q t x)
  (let ((fs (if (and (pair? t) (equal? (car t) '*)) (rubi-flatten-prod t) (list t))))
    (and (member? x fs)
         (let ((rest (filter (lambda (f) (not (equal? f x))) fs)))
           (cond ((null? rest) (equal? (length fs) 1))
                 ((null? (cdr rest)) (not (contains-sym? (car rest) x)))
                 (else #f))))))
(define (rubi-simp-pi-shift-q u x)
  (if (not (rubi-sumq u))
      #f
      (let ((ts (rubi-simp-sum-terms u '())))
        (if (not (= (length ts) 3))
            #f
            (let loop ((l ts) (pi-n #f) (bx #f) (fr #f))
              (if (null? l)
                  (and pi-n bx fr)
                  (let ((t (car l)))
                    (cond ((rubi-simp-pi-quartic-q t)
                           (and (not pi-n) (loop (cdr l) #t bx fr)))
                          ((rubi-simp-bx-term-q t x)
                           (and (not bx) (loop (cdr l) pi-n #t fr)))
                          ((not (contains-sym? t x))
                           (and (not fr) (loop (cdr l) pi-n bx #t)))
                          (else #f)))))))))
; v + w ветви суммы: Plus источника плоский (вложенные суммы раскрываются) и отбрасывает нули.
(define (rubi-simp-sum-join v w)
  (cond ((equal? v 0) w)
        ((equal? w 0) v)
        (else (cons '+ (append (if (rubi-sumq v) (cdr v) (list v))
                               (if (rubi-sumq w) (cdr w) (list w)))))))
; RUBI-42: ветвь суммы SimpHelp (IUF.m:2295-2306).
(define (rubi-simp-help-sum u x)
  (cond ((rubi-simp-pi-shift-q u x) u)
        ((and (rubi-polynomialq u x) (<= (rubi-exponent u x) 0))
         (rubi-simp-help (rubi-coefficient u x 0) x))
        ((and (rubi-polynomialq u x) (equal? (rubi-exponent u x) 1)
              (equal? (rubi-coefficient u x 0) 0))
         (let ((c (rubi-simp-help (rubi-coefficient u x 1) x)))
           (if (equal? c 1) x (list '* c x))))
        (else
         (let* ((ts (reverse (rubi-simp-sum-terms u '())))
                (fr (filter (lambda (t) (not (contains-sym? t x))) ts))
                (dp (filter (lambda (t) (contains-sym? t x)) ts))
                (v (cond ((null? fr) 0)
                         ((null? (cdr fr)) (rubi-smart-simplify (car fr)))
                         (else (rubi-smart-simplify (cons '+ fr)))))
                (w (cond ((null? dp) 0)
                         ((null? (cdr dp)) (rubi-simp-help (car dp) x))
                         (else (cons '+ (map (lambda (t) (rubi-simp-help t x)) dp))))))
           (rubi-simp-sum-join v w)))))
(define (rubi-simp-help u x)
  (cond ((not (pair? u)) u)
        ((not (contains-sym? u x)) (rubi-simp-free u))
        ((equal? (car u) '*)
         (let ((free (filter (lambda (f) (not (contains-sym? f x))) (cdr u)))
               (dep (filter (lambda (f) (contains-sym? f x)) (cdr u))))
           (cons '* (append (if (null? free) '() (list (rubi-simp-free (if (null? (cdr free)) (car free) (cons '* free)))))
                            (map (lambda (f) (rubi-simp-help f x)) dep)))))
        ((equal? (car u) '+) (rubi-simp-help-sum u x))
        (else (cons (car u) (map (lambda (a) (rubi-simp-help a x)) (cdr u))))))
; --- RUBI.NF.3: политика упрощений внутри Rubi (IUF.m: SimplifyIntegrand берёт результат не БОЛЬШЕ исходного,
; а Simplify исходника Rubi не возвращает раздутое; наши ответы и условия сравниваются с формой входа, поэтому
; упрощение не должно менять тригонометрическую форму: правила, записанные через Tan/Sec/Cot/Csc, иначе не
; узнают своё же выражение после Simp (главный источник класса normalized в RUBI.FUZZ).
; RUBI.NF.3: нашего simplify недостаточно, чтобы, как в источнике (Simplify там не раздувает), отдавать
; любой результат: rubi-simp-guard принимает упрощённое, только если оно не больше по форме. Флага
; *rubi-simp-policy* больше нет (RUBI.FLAGS.B) — охрана работает всегда.
(define (rubi-trig-heads-of e acc)
  (cond ((not (pair? e)) acc)
        ((and (symbol? (car e)) (member? (car e) '(tan cot sec csc)))
         (rubi-trig-heads-of-list (cdr e) (if (member? (car e) acc) acc (cons (car e) acc))))
        (else (rubi-trig-heads-of-list (cdr e) acc))))
(define (rubi-trig-heads-of-list l acc)
  (if (null? l) acc (rubi-trig-heads-of-list (cdr l) (rubi-trig-heads-of (car l) acc))))
(define (rubi-trig-head-lost? u v)
  (let ((hu (rubi-trig-heads-of u '())) (hv (rubi-trig-heads-of v '())))
    (any? (lambda (h) (not (member? h hv))) hu)))
; (rubi-simp-guard u v): принять v (упрощённое), если оно не больше u и не потеряло тригонометрическую голову
(define (rubi-simp-guard u v)
  (if (or (not (pair? u))
          (<= (rubi-form-size v) (rubi-form-size u)))
      (if (rubi-trig-head-lost? u v) u v)
      u))

; Dist[u,v,x] (IUF-4.16.1.0.m:4225-4255, ветки $ShowSteps опущены; вложенные Int у нас уже вычислены, поэтому
; IntegralFreeQ[v] всегда истинно и ветка Defer[Dist] недостижима): u = 1 -> v; u = 0 -> 0; u с отрицательным
; числовым множителем -> -Dist[-u,v,x]; сумма v — по слагаемым; иначе Simp[u*v,x]. Двухаргументная форма
; Dist[u,v] (3.1.3 #2 — одно место в правилах) в 4.16.1.0 не определена; для неё остаётся раскрытие u*v.
(define (rubi-dist u v &rest more)
  (if (null? more)
      (expand (list '* u v))
      (let ((x (car more)))
        (cond ((equal? u 1) v)
              ((equal? u 0) 0)
              ((and (< (rubi-numeric-factor u) 0)
                    (> (rubi-numeric-factor (simplify (list '* -1 u))) 0))
               (simplify (list '* -1 (rubi-dist (simplify (list '* -1 u)) v x))))
              ((rubi-sumq v) (cons '+ (map (lambda (t) (rubi-dist u t x)) (cdr v))))
              (else (rubi-simp (list '* u v) x))))))

; --- Rt[u,n]: «самый простой» корень n-й степени (Rubi/IntegrationUtilityFunctions.m, клауза Rt,
; строка 7514: Rt[u,n] = RtAux[TogetherSimplify[u],n]). Из RtAux взято существенное: корень степени
; u = v^m даёт v^(m/n), корень произведения — произведение корней, корень числа извлекается точно,
; если число — полная n-я степень; иначе остаётся выражение со степенью 1/n.
(define (rubi-rat-num-den r)
  (let ((parts (string-split (to-string r) "/")))
    (if (null? (cdr parts))
        (list (string->number (car parts)) 1)
        (list (string->number (car parts)) (string->number (cadr parts))))))

; m = k^n * rest, k наибольшее; возвращает (k . rest). Большие m и отрицательные не разбираем.
; Корень берём через exp(log m / n): ^ с вещественным показателем остаётся символьным.
(define (rubi-int-nth-split m n)
  (if (or (not (integer? m)) (< m 1) (> m 1000000000000000))
      (cons 1 m)
      (let loop ((k (floor (exp (/ (log (exact->inexact m)) (exact->inexact n))))))
        (cond ((< k 2) (cons 1 m))
              ((equal? (mod m (^ k n)) 0) (cons k (/ m (^ k n))))
              (else (loop (- k 1)))))))

(define (rubi-rt-number u n)
  (cond ((equal? u 0) 0)
        ((< u 0)
         (if (even? n)
             (list '^ u (/ 1 n))
             (let ((r (rubi-rt (- u) n)))
               (if (number? r) (- 0 r) (list '- 0 r)))))
        (else
         (let* ((nd (if (integer? u) (list u 1) (rubi-rat-num-den u)))
                (sp (rubi-int-nth-split (car nd) n))   ; числитель
                (sq (rubi-int-nth-split (cadr nd) n))  ; знаменатель
                (coef (simplify (list '/ (car sp) (car sq))))
                (rest (simplify (list '/ (cdr sp) (cdr sq)))))
           (cond ((equal? rest 1) coef)
                 ((equal? coef 1) (list '^ rest (/ 1 n)))
                 (else (list '* coef (list '^ rest (/ 1 n)))))))))

; map в диалекте одноместный — произведение корней собираем рекурсией
(define (rubi-rt-product fs n)
  (if (null? fs)
      '()
      (cons (rubi-rt (car fs) n) (rubi-rt-product (cdr fs) n))))

; RUBI.S16: Rt[u,n] = RtAux[TogetherSimplify[u],n] (IUF.m:7514, RtAux 7549-7604, предикаты 7611-7650,
; SplitProduct 7658-7668). Раньше: степень, произведение «по множителям», число - без SplitProduct/GtQ/LtQ/
; NegSumBaseQ, поэтому Rt[-b^2, 2] давал (-1)^(1/2)*b вместо (-b^2)^(1/2), а Rt[-a*(c+d x), 2] - не по Rubi.
(define (rubi-sum-base-q u)
  (or (rubi-sumq u) (and (rubi-powerq u) (rubi-odd-q (caddr u)) (rubi-sum-base-q (cadr u)))))
(define (rubi-atom-base-q u)
  (or (not (pair? u)) (and (rubi-powerq u) (rubi-odd-q (caddr u)) (rubi-atom-base-q (cadr u)))))
(define (rubi-neg-sum-base-q u)
  (or (and (rubi-sumq u) (rubi-negq (cadr u)))
      (and (rubi-powerq u) (rubi-odd-q (caddr u)) (rubi-neg-sum-base-q (cadr u)))))
(define (rubi-all-neg-term-q u)
  (cond ((and (rubi-powerq u) (rubi-odd-q (caddr u))) (rubi-all-neg-term-q (cadr u)))
        ((rubi-sumq u) (and (rubi-negq (cadr u))
                            (rubi-all-neg-term-q (if (null? (cdr (cddr u))) (caddr u) (cons '+ (cddr u))))))
        (else (rubi-negq u))))
(define (rubi-some-neg-term-q u)
  (cond ((and (rubi-powerq u) (rubi-odd-q (caddr u))) (rubi-some-neg-term-q (cadr u)))
        ((rubi-sumq u) (or (rubi-negq (cadr u))
                           (rubi-some-neg-term-q (if (null? (cdr (cddr u))) (caddr u) (cons '+ (cddr u))))))
        (else (rubi-negq u))))
(define (rubi-pred-by-name f)
  (cond ((not (symbol? f)) f)
        ((equal? f 'SumBaseQ) rubi-sum-base-q)
        ((equal? f 'AtomBaseQ) rubi-atom-base-q)
        ((equal? f 'NegSumBaseQ) rubi-neg-sum-base-q)
        ((equal? f 'AllNegTermQ) rubi-all-neg-term-q)
        ((equal? f 'SomeNegTermQ) rubi-some-neg-term-q)
        (else (lambda (v) #f))))
; Rest[u] для произведения; произведение без лишних обёрток
(define (rubi-prod-rest u) (if (null? (cdr (cddr u))) (caddr u) (cons '* (cddr u))))
(define (rubi-mul2 a b) (simplify (list '* a b)))
(define (rubi-neg-expr u) (if (number? u) (- 0 u) (simplify (list '* -1 u))))
; SplitProduct[func,u] -> (v rest) для первого множителя v с func[v]; иначе #f
(define (rubi-split-product f u)
  (let ((func (rubi-pred-by-name f)))
    (cond ((rubi-productq u)
           (if (func (cadr u))
               (list (cadr u) (rubi-prod-rest u))
               (let ((lst (rubi-split-product func (rubi-prod-rest u))))
                 (and lst (list (car lst) (rubi-mul2 (cadr u) (cadr lst)))))))
          ((func u) (list u 1))
          (else #f))))
(define (rubi-nth-root u n)
  (if (number? u) (rubi-rt-number u n) (list '^ u (/ 1 n))))
(define (rubi-rt-aux u n)
  (cond
    ((rubi-powerq u) (rubi-simp (list '^ (cadr u) (simplify (list '/ (caddr u) n)))))
    ((rubi-productq u)
     (let ((l1 (rubi-split-product (lambda (v) (rubi-gtq v 0)) u)))
       (if l1
           (rubi-mul2 (rubi-rt-aux (car l1) n) (rubi-rt-aux (cadr l1) n))
           (let ((l2 (rubi-split-product (lambda (v) (rubi-ltq v 0)) u)))
             (if l2
                 (if (equal? (car l2) -1)
                     (let ((v (cadr l2)))
                       (cond
                         ((and (rubi-powerq v) (rubi-ltq (caddr v) 0))
                          (simplify (list '/ 1 (rubi-rt-aux (rubi-neg-expr (list '^ (cadr v) (rubi-neg-expr (caddr v)))) n))))
                         ((rubi-productq v)
                          (let ((rr (lambda (l) (rubi-mul2 (rubi-rt-aux (rubi-neg-expr (car l)) n) (rubi-rt-aux (cadr l) n)))))
                            (if (rubi-split-product 'SumBaseQ v)
                                (let ((a (rubi-split-product 'AllNegTermQ v)))
                                  (if a (rr a)
                                      (let ((b (rubi-split-product 'NegSumBaseQ v)))
                                        (if b (rr b)
                                            (let ((c (rubi-split-product 'SomeNegTermQ v)))
                                              (if c (rr c) (rr (rubi-split-product 'SumBaseQ v))))))))
                                (let ((d (rubi-split-product 'AtomBaseQ v)))
                                  (if d (rr d)
                                      (rubi-mul2 (rubi-rt-aux (rubi-neg-expr (cadr v)) n)
                                                 (rubi-rt-aux (rubi-prod-rest v) n)))))))
                         ((odd? n) (rubi-neg-expr (rubi-rt-aux v n)))
                         (else (rubi-nth-root u n))))
                     (rubi-mul2 (rubi-rt-aux (rubi-neg-expr (car l2)) n) (rubi-rt-aux (rubi-neg-expr (cadr l2)) n)))
                 (let ((l3 (rubi-split-product 'AllNegTermQ u)))
                   (if (and l3 (rubi-split-product 'SumBaseQ (cadr l3)))
                       (rubi-mul2 (rubi-rt-aux (rubi-neg-expr (car l3)) n) (rubi-rt-aux (rubi-neg-expr (cadr l3)) n))
                       (let ((l4 (rubi-split-product 'NegSumBaseQ u)))
                         (if (and l4 (rubi-split-product 'NegSumBaseQ (cadr l4)))
                             (rubi-mul2 (rubi-rt-aux (rubi-neg-expr (car l4)) n) (rubi-rt-aux (rubi-neg-expr (cadr l4)) n))
                             (simplify (cons '* (map (lambda (f) (rubi-rt-aux f n)) (cdr u)))))))))))))
    ((and (odd? n) (rubi-ltq u 0)) (rubi-neg-expr (rubi-rt-aux (rubi-neg-expr u) n)))
    ((and (odd? n) (rubi-negq u) (rubi-posq (rubi-neg-expr u))) (rubi-neg-expr (rubi-rt-aux (rubi-neg-expr u) n)))
    (else (rubi-nth-root u n))))
; TogetherSimplify[u] = Together[Simplify[Together[u]]] (с защитой от ошибок; числа и символы - как есть)
; Together раскрывает произведение со скобкой (-4 (a+b x) -> -4a - 4b x), Simplify исходника Rubi так не делает:
; берём упрощённую форму, только если она не крупнее исходной по LeafCount.
(define (rubi-together-simplify u)
  (if (not (pair? u))
      u
      (let ((v (try (together (simplify (together u))) (lambda (err) u))))
        (if (< (rubi-leaf-count v) (rubi-leaf-count u)) v u))))
; CONVEYOR.6.7.1: аргументы функций (не арифметических голов) раскрываются: c (a + b x) -> a c + b c x.
(define (rubi-expand-call-args u)
  (cond ((not (pair? u)) u)
        ((member? (car u) '(+ - * / ^ quote list integrate))
         (cons (car u) (map rubi-expand-call-args (cdr u))))
        (else (cons (car u)
                    (map (lambda (a) (let ((a2 (rubi-expand-call-args a))) (try (expand a2) (lambda (err) a2))))
                         (cdr u))))))
(define (rubi-rt u n)
  (if (number? u)
      (if (< u 0)
          (if (even? n) (rubi-rt-number u n) (rubi-neg-expr (rubi-rt-number (- 0 u) n)))
          (rubi-rt-number u n))
      (rubi-rt-aux (rubi-together-simplify u) n)))

(define (rubi-unintegrable u x) 'unintegrable)
(define (rubi-cannot-integrate u x) 'unintegrable)
; ExpandToSum[u,x] и ExpandToSum[u,v,x] (IUF.m:3329-3355): второй аргумент v раскладывается в сумму
; одночленов и u распределяется по ней — это expand(u*v); форма в две аргумента — expand(u).
; Раньше арность 3 была ошибкой (1.3.3-2 #15: «Функция ожидает 2 аргументов»).
; Форма из двух аргументов, ветка PolyQ (IUF.m:3344-3345): Simp[Сумма Coeff[u,x,k] x^k, x] - коэффициенты при одной
; степени x собираются (x Log[a] + x Log[b] -> x (Log[a]+Log[b])); остальные ветви (двучлен и т. д.) - expand.
(define (rubi-expand-to-sum u x &rest more)
  (cond ((pair? more) (expand (list '* u x)))
        ((and (symbol? x) (rubi-sumq u) (rubi-poly-q u x))
         (let ((cl (rubi-coefficient-list u x)))
           (rubi-simp
            (cons '+ (let loop ((l cl) (k 0) (acc '()))
                       (cond ((null? l) (reverse acc))
                             ((rubi-eqq (car l) 0) (loop (cdr l) (+ k 1) acc))
                             ; Plus у источника плоский (Flat): свободный член-сумма a + b — слагаемые, а не вложенная сумма
                             ((and (equal? k 0) (rubi-sumq (car l)))
                              (loop (cdr l) (+ k 1) (append (reverse (cdr (car l))) acc)))
                             (else (loop (cdr l) (+ k 1)
                                         (cons (if (equal? k 0) (car l) (list '* (car l) (if (equal? k 1) x (list '^ x k)))) acc))))))
            x)))
        ; IUF.m:3346-3349: не многочлен, но двучлен a + b x^n / трёхчлен a + b x^n + c x^(2n) (n не целое или символ):
        ; слагаемые с одной степенью x собираются: b x^n + d x^n -> (b + d) x^n (E^(a + c + b x^n + d x^n), 2.3/764)
        ((and (symbol? x) (rubi-sumq u) (rubi-binomial-parts u x))
         (let ((ps (rubi-binomial-parts u x)))
           (rubi-expand-to-sum-terms (nth ps 0) (list (cons (nth ps 1) (nth ps 2))) x)))
        ((and (symbol? x) (rubi-sumq u) (rubi-trinomial-parts u x))
         (let ((ps (rubi-trinomial-parts u x)))
           (rubi-expand-to-sum-terms (nth ps 0) (list (cons (nth ps 1) (nth ps 3))
                                                      (cons (nth ps 2) (simplify (list '* 2 (nth ps 3)))))
                                     x)))
        (else (expand u))))
; a + Σ c_i x^n_i: свободный член-сумма — слагаемые (Plus плоский), нулевой пропускается
(define (rubi-expand-to-sum-terms a cn x)
  (rubi-simp
   (cons '+ (append (cond ((rubi-eqq a 0) '()) ((rubi-sumq a) (cdr a)) (else (list a)))
                    (map (lambda (p) (if (equal? (cdr p) 1) (list '* (car p) x) (list '* (car p) (list '^ x (cdr p)))))
                         cn)))
   x))
; IntPart/FracPart (IntegrationUtilityFunctions.m, RUBI.S12): число — целая/дробная часть с усечением к нулю
; (IntPart[-3/2] = -1, FracPart[-3/2] = -1/2); сумма — по слагаемым; иначе IntPart = 0, FracPart = u.
; Раньше был floor (IntPart[-3/2] = -2), символьные выражения давали FracPart = 0.
; RUBI.S15 (строки 2953-2979): второй необязательный аргумент n и рациональный множитель m*u -> (u, m*n);
; нерациональное неслагаемое: IntPart = 0, FracPart = n*u; рациональность - RationalQ (вещественные не в счёт).
(define (rubi-int-part u &rest nn)
  (let ((n (if (null? nn) 1 (car nn))))
    (cond ((rubi-rationalq u) (truncate (* n u)))
          ((and (rubi-productq u) (rubi-rationalq (cadr u)))
           (rubi-int-part (if (null? (cdr (cddr u))) (caddr u) (cons '* (cddr u))) (* n (cadr u))))
          ((rubi-sumq u) (simplify (cons '+ (map (lambda (t) (rubi-int-part t n)) (cdr u)))))
          (else 0))))
(define (rubi-frac-part u &rest nn)
  (let ((n (if (null? nn) 1 (car nn))))
    (cond ((rubi-rationalq u) (- (* n u) (truncate (* n u))))
          ((and (rubi-productq u) (rubi-rationalq (cadr u)))
           (rubi-frac-part (if (null? (cdr (cddr u))) (caddr u) (cons '* (cddr u))) (* n (cadr u))))
          ((rubi-sumq u) (simplify (cons '+ (map (lambda (t) (rubi-frac-part t n)) (cdr u)))))
          (else (simplify (list '* n u))))))
(define (rubi-integer-part u) (rubi-int-part u))
(define (rubi-fractional-part u) (rubi-frac-part u))
; IUF.m:16: IntHide[u,x] := Int[u,x] (без показа шагов). Раньше стояла заглушка «u» — правила брали подынтегральное за
; первообразную (3.3 #26, 3.1.4 #23 и др.), проверка int-check отвергала такие ответы (RUBI.CH8).
(define (rubi-int-hide u x) (rubi-int u u x))

; RUBI.S16 (IUF.m:1152-1180): v = NonfreeFactors[u,x]; целое содержание вынесено (у исходника Rubi - через
; Together), затем RemoveContentAux[u,x]: сумма с отрицательным первым членом (NegQ) меняет знак.
; Раньше брался весь u (свободные множители оставались) и знак не менялся.
(define (rubi-remove-content u x)
  (let* ((v (rubi-nonfree-factors u x))
         (c (rubi-content v x))
         (w (if (and (integer? c) (not (equal? c 0)) (not (equal? c 1)))
                (expand (list '* (list '/ 1 c) v))
                v)))
    (if (and (rubi-sumq w) (rubi-negq (cadr w)))
        (expand (list '* -1 w))
        w)))
; Coefficient[u,x,n] для нецелого n (правила спрашивают x^(1/2) и т. п.)
(define (rubi-coefficient e x n)
  (cond ((rubi-xpow-form? x) (rubi-coefficient-xv e (cadr x) (caddr x) n))
        ((and (integer? n) (>= n 0))
         (rubi-nth-or-0 (rubi-coefficient-list e x) n))
        ((and (pair? e) (equal? (car e) '^) (equal? (cadr e) x) (equal? (caddr e) n)) 1)
        (else 0)))
; RUBI.S16: Coefficient[u, x^v, n] - коэффициент при x^(v*n) в раскрытом u (IUF.m:1249-1253 вызывает его с x^v)
(define (rubi-coefficient-xv e xs v n)
  (let ((ts (rubi-bp-terms (rubi-expand-cached e) xs)))
    (if (not ts)
        0
        (let ((hit (filter (lambda (p) (rubi-eqq (list '- (car p) (list '* v n)) 0)) ts)))
          (cond ((null? hit) 0)
                ((null? (cdr hit)) (cdr (car hit)))
                (else (simplify (cons '+ (map cdr hit)))))))))
; Coeff[expr,form,n] (IUF.m:1249): Coefficient[expr,..] и Coefficient[Together[expr],..]; при расхождении
; (Simplify[coef1 - coef2] != 0) берётся второе. Together нужен только для не-многочлена.
(define (rubi-coeff e x n)
  (let ((c1 (rubi-coefficient e x n)))
    (if (or (rubi-xpow-form? x) (rubi-poly-q-struct e x))
        c1
        (let ((w (try (together e) (lambda (err) e))))
          (if (equal? w e)
              c1
              (let ((c2 (rubi-coefficient w x n)))
                (if (rubi-zero? (list '- c1 c2)) c1 c2)))))))
; Expon[expr,form] = Exponent[Together[expr],form] (IUF.m:1239): степень по списку коэффициентов — без
; отдельного degree на больших выражениях; для не-многочлена - после Together; x^v - степень по x^v
; RUBI.J2: Expon[expr,form,h] (IUF.m:1242) = Exponent[Together[expr],form,h] - h применяется к списку показателей ненулевых
; членов; в правилах встречается только h = Min (1.3.3-2 #17, 1.4.1 #24: Expon[Px,x,Min] - наименьшая степень x). Раньше
; арность 2 -> «Функция ожидает 2 аргументов, получено 3» и правило молча отказывало (76 случаев в журнале).
(define (rubi-expon e x &rest h)
  (if (and (pair? h) (equal? (car h) 'Min))
      (rubi-expon-min e x)
      (rubi-expon-max e x)))
(define (rubi-expon-min e x)
  (if (rubi-xpow-form? x)
      (let ((ts (rubi-xv-terms e (cadr x) (caddr x))))
        (let ((es (if ts (map car (filter (lambda (p) (not (rubi-eqq (cdr p) 0))) ts)) '())))
          (if (null? es) 0 (foldl (lambda (m v) (if (< v m) v m)) (car es) es))))
      (let* ((w (if (rubi-poly-q-struct e x) e (try (together e) (lambda (err) e))))
             (cl (try (rubi-coefficient-list w x) (lambda (err) '()))))
        (let loop ((l cl) (i 0))
          (cond ((null? l) 0)
                ((rubi-eqq (car l) 0) (loop (cdr l) (+ i 1)))
                (else i))))))
(define (rubi-expon-max e x)
  (if (rubi-xpow-form? x)
      (let ((ts (rubi-xv-terms e (cadr x) (caddr x))))
        (if ts (foldl (lambda (m p) (if (and (not (rubi-eqq (cdr p) 0)) (> (car p) m)) (car p) m)) 0 ts) 0))
      (let* ((w (if (rubi-poly-q-struct e x) e (try (together e) (lambda (err) e))))
             (cl (try (rubi-coefficient-list w x) (lambda (err) '()))))
        (if (null? cl) 0 (- (length cl) 1)))))
; RUBI.NF.3: IUF.m SimplifyIntegrand — «наименьший по LeafCount из {u, упрощённое}» и без смены
; тригонометрической формы (см. rubi-simp-guard)
; SYMU.2: NormalizeLeadTermSigns (IUF.m:2060-2100; symbolica-integrate src/lib.rs rubi_normalize_lead_term_signs, MIT):
; не более одного множителя-суммы (в целой степени) со старшим членом с отрицательным коэффициентом — знак уходит
; в общий множитель: -1 + x -> -(1 - x). Правила Rubi записаны для формы с положительным старшим членом.
(define (rubi-neg-sum v) (apply + (map (lambda (t) (* -1 t)) (cdr v))))
(define (rubi-absorb-minus-sign u)
  (let* ((fs (if (and (pair? u) (equal? (car u) '*)) (cdr u) (list u)))
         (plus? (lambda (f) (and (pair? f) (equal? (car f) '+))))
         (oddpow? (lambda (f) (and (pair? f) (equal? (car f) '^) (= (length f) 3) (plus? (cadr f))
                                   (integer? (caddr f)) (odd? (caddr f)))))
         (p (filter plus? fs))
         (q (filter oddpow? fs)))
    (cond ((pair? p)
           (apply * (map (lambda (f) (if (equal? f (car p)) (rubi-neg-sum f) f)) fs)))
          ((pair? q)
           (apply * (map (lambda (f) (if (equal? f (car q)) (^ (rubi-neg-sum (cadr f)) (caddr f)) f)) fs)))
          (else (* -1 u)))))
(define (rubi-sign-of-factor u)
  (cond ((and (rubi-rationalq u) (< u 0)) (cons -1 (- u)))
        ((and (rubi-sumq u) (< (rubi-numeric-factor (cadr u)) 0)) (cons -1 (rubi-neg-sum u)))
        ((and (rubi-powerq u) (= (length u) 3) (integer? (caddr u)) (rubi-sumq (cadr u))
              (< (rubi-numeric-factor (cadr (cadr u))) 0))
         (cons (^ -1 (caddr u)) (^ (rubi-neg-sum (cadr u)) (caddr u))))
        ((rubi-productq u)
         (let ((ps (map rubi-sign-of-factor (cdr u))))
           (cons (apply * (map car ps)) (apply * (map cdr ps)))))
        (else (cons 1 u))))
(define (rubi-normalize-lead-term-signs u)
  (let ((sv (rubi-sign-of-factor u)))
    (if (equal? (car sv) 1) (cdr sv) (rubi-absorb-minus-sign (cdr sv)))))
; IUF.m:2148-2157: v = NLTS[NormalizeIntegrandAux[Simplify[u],x]]; LeafCount[v] < 4/5 LeafCount[u] -> v;
; v != NLTS[u] -> v; иначе u. Simplify источника для выражения с делением — это Together[Simplify[Together[u]]]
; (Simplify источника приводит дроби к общему знаменателю и сокращает общий множитель). Порт в этом случае
; зовёт rubi-together-simplify (он же TogetherSimplify с охраной LeafCount); на формах без деления — прежний
; simplify под охраной «не больше исходного» (Together там нечего сокращать и он дорог).
; Без этого дробь вида (1-i a x)^2/(1-i a x)^2 не сокращалась, и правила 5.3.4 не узнавали форму
; (R175.K2, 5.3.4/260: узел после 1.1.2.1 #10).
; Simplify источника (IUF.m:2150) возвращает из кандидатов (в их числе Expand подвыражения-суммы) форму с
; наименьшей сложностью (LeafCount): сумма a + b (1-x^2)^2 x^-4 (16 листьев) раскрывается в
; a + b - 2 b x^-2 + b x^-4 (14) — берётся только строго меньшая форма. Без этого подстановка 4.7.5
; (SubstFor для cot·f(cot^4), IUF.m:5977) оставляла нераскрытую форму, которую правила 1.2.3 не узнают
; (4.4.7/59-63).
(define (rubi-simp-expand-sums u)
  (cond ((not (pair? u)) u)
        ((equal? (car u) '+)
         (let* ((v (cons '+ (map rubi-simp-expand-sums (cdr u))))
                (e (try (expand v) (lambda (err) v))))
           (if (< (rubi-leaf-count e) (rubi-leaf-count v)) e v)))
        (else (cons (car u) (map rubi-simp-expand-sums (cdr u))))))
; RUBI.2.3.102: Together/Simplify источника (IUF.m:2150, 2180) считают E^(-v) знаменателем: сумма
; -2 + E^(-2v) + E^(2v) в знаменателе приводится к E^(-2v) (E^(2v) - 1)^2, и дробь E^(c+dx) (E^v + E^-v) /
; (E^v - E^-v)^2 получает вид E^(..) (-1 + E^(2v))^-2, который берут правила 2.3 (₂F₁ с E^(2v)); together
; ядра E^(-v) знаменателем не считает, и сумма с отрицательными показателями оставалась в знаменателе.
; Здесь: S^n (n целое < 0, S — сумма констант и c·E^p с p, содержащими x, показатели кратны общему v, есть
; отрицательные) = E^(n·kmin·v) · (P(E^v) факторизован)^n, kmin — наименьшая кратность.
; CONV.2.3: основание bs — общее для всех показательных слагаемых (E, f, 2, …); у источника Together/Factor
; так же считают F^(c+dx) и F^(2c+2dx) степенями одного F^(c+dx)
(define (rubi-ecd-find-base s x)
  (let loop ((ts (cdr s)))
    (if (null? ts)
        #f
        (let* ((tm (car ts))
               (fs (if (and (pair? tm) (equal? (car tm) '*)) (cdr tm) (list tm)))
               (hit (filter (lambda (f) (and (pair? f) (equal? (car f) '^) (= (length f) 3)
                                             (rubi-freeq (cadr f) x) (not (rubi-freeq (caddr f) x))))
                            fs)))
          (if (pair? hit) (cadr (car hit)) (loop (cdr ts)))))))
(define (rubi-ecd-term tm x bs)
  (cond ((rubi-freeq tm x) (cons tm #f))
        ((and (pair? tm) (equal? (car tm) '^) (= (length tm) 3) (equal? (cadr tm) bs)) (cons 1 (caddr tm)))
        ((and (pair? tm) (equal? (car tm) '*))
         (let* ((ex (filter (lambda (f) (and (pair? f) (equal? (car f) '^) (= (length f) 3) (equal? (cadr f) bs)
                                             (not (rubi-freeq f x))))
                            (cdr tm)))
                (rest (filter (lambda (f) (not (member? f ex))) (cdr tm))))
           (and (pair? ex) (null? (cdr ex)) (every? (lambda (f) (rubi-freeq f x)) rest)
                (cons (if (null? rest) 1 (simplify (cons '* rest))) (caddr (car ex))))))
        (else #f)))
(define (rubi-ecd-neg-exp? p)
  (cond ((number? p) (< p 0))
        ((not (pair? p)) #f)
        ((equal? (car p) '*) (and (number? (cadr p)) (< (cadr p) 0)))
        ((equal? (car p) '+) (every? rubi-ecd-neg-exp? (cdr p)))
        (else #f)))
; целая кратность k: q = k·p (проверка раскрытием разности), k от -12 до 12, k ≠ 0; иначе #f
(define (rubi-ecd-ratio q p)
  (let loop ((k -12))
    (cond ((> k 12) #f)
          ((= k 0) (loop 1))
          ((try (equal? (expand (list '- q (list '* k p))) 0) (lambda (err) #f)) k)
          (else (loop (+ k 1))))))
(define (rubi-ecd-base parts)
  (let* ((ps (map cdr (filter (lambda (pr) (cdr pr)) parts)))
         (cands (append (filter (lambda (p) (not (rubi-ecd-neg-exp? p))) ps) (filter rubi-ecd-neg-exp? ps))))
    (let loop ((l cands))
      (cond ((null? l) #f)
            ((every? (lambda (p) (let ((r (rubi-ecd-ratio p (car l)))) (and (integer? r) (not (= r 0))))) ps) (car l))
            (else (loop (cdr l)))))))
(define (rubi-ecd-power s n x)
  (let* ((bs (rubi-ecd-find-base s x))
         (parts (if bs (map (lambda (tm) (rubi-ecd-term tm x bs)) (cdr s)) '(#f))))
    (and (every? (lambda (p) p) parts)
         (let ((v (rubi-ecd-base parts)))
           (and v
                (let* ((ks (map (lambda (pr) (if (cdr pr) (rubi-ecd-ratio (cdr pr) v) 0)) parts))
                       (kmin (apply min ks)))
                  (and (<= kmin 0)
                       (let* ((sv 'rubi-ecd-s)
                              (poly (cons '+ (let loop ((ps parts) (kk ks))
                                               (if (null? ps)
                                                   '()
                                                   (cons (list '* (car (car ps))
                                                               (list '^ sv (if (cdr (car ps)) (- (car kk) kmin) (- kmin))))
                                                         (loop (cdr ps) (cdr kk)))))))
                              (pf (try (factor (expand poly)) (lambda (err) #f))))
                         (and pf
                              (let ((res (list '* (list '^ bs (simplify (list '* n kmin v)))
                                               (list '^ (subst (list (list sv (list '^ bs v))) pf) n))))
                                ; kmin = 0 (нет отрицательных показателей): Simplify источника (IUF.m:2150)
                                ; берёт наименьшую по LeafCount форму — (1 + E^x)^2 вместо 1 + 2 E^x + E^(2x);
                                ; разложение принимается, только если форма проще
                                (if (< kmin 0)
                                    res
                                    (let ((r2 (simplify res)))
                                      (and (< (rubi-form-size r2) (rubi-form-size (list '^ s n))) r2)))))))))))))
(define (rubi-exp-clear-den e x)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) '^) (= (length e) 3) (integer? (caddr e)) (< (caddr e) 0)
              (pair? (cadr e)) (equal? (car (cadr e)) '+) (not (rubi-freeq (cadr e) x)))
         (or (rubi-ecd-power (cadr e) (caddr e) x) e))
        (else (cons (car e) (map (lambda (a) (rubi-exp-clear-den a x)) (cdr e))))))
(define (rubi-simplify-integrand u x)
  (let* ((u0 (rubi-hyp-simplify-recur u))
         (s0 (if (rubi-has-division? u0)
                 (let* ((t0 (rubi-together-simplify u0)) (t1 (rubi-exp-clear-den t0 x)))
                   (if (equal? t0 t1) t0 (simplify t1)))
                 (rubi-simp-guard u0 (simplify u0))))
         (s (rubi-simp-expand-sums s0))
         (v (rubi-normalize-lead-term-signs
             (rubi-simp-guard u0 (rubi-normalize-integrand-aux s x)))))
    (cond ((< (* 5 (rubi-form-size v)) (* 4 (rubi-form-size u))) v)
          ((not (equal? v (rubi-normalize-lead-term-signs u))) v)
          (else u))))
(define (rubi-numer e) (numer e))
(define (rubi-denom e) (denom e))
; GCD/Mod/Quotient на рациональных (RUBI.S12): Mod[3/2,1] = 1/2, Quotient = floor(a/b); раньше «целые числа» - ошибка
(define (rubi-gcd a b)
  (if (and (integer? a) (integer? b))
      (gcd a b)
      (/ (gcd (numer a) (numer b)) (lcm (denom a) (denom b)))))
(define (rubi-mod a b)
  (if (and (integer? a) (integer? b))
      (mod a b)
      (- a (* b (floor (/ a b))))))
(define (rubi-quotient a b)
  (if (and (integer? a) (integer? b))
      (quotient a b)
      (floor (/ a b))))

(define (rubi-free-factors u x)
  (if (and (pair? u) (equal? (car u) '*))
      (let ((fs (filter (lambda (f) (rubi-freeq f x)) (cdr u))))
        (cond ((null? fs) 1) ((null? (cdr fs)) (car fs)) (else (cons '* fs))))
      (if (rubi-freeq u x) u 1)))
(define (rubi-nonfree-factors u x)
  (if (and (pair? u) (equal? (car u) '*))
      (let ((fs (filter (lambda (f) (not (rubi-freeq f x))) (cdr u))))
        (cond ((null? fs) 1) ((null? (cdr fs)) (car fs)) (else (cons '* fs))))
      (if (rubi-freeq u x) 1 u)))
; RUBI.INERT.HEADS: инертные головы тригонометрии — отдельные символы порта (i-sin…i-csc). В источнике это
; неопределённые символы, которые создаёт DeactivateTrig переименованием шести имён (IUF.m:6180), а
; ActivateTrig возвращает обратно. Пока головы были одним символом, автовычисление формы источника и
; арифметика ядра переписывали инертные формы, на которые рассчитаны правила главы 4.
(define *rubi-inert-head-alist*
  '((sin . i-sin) (cos . i-cos) (tan . i-tan) (cot . i-cot) (sec . i-sec) (csc . i-csc)))
(define *rubi-active-head-alist*
  '((i-sin . sin) (i-cos . cos) (i-tan . tan) (i-cot . cot) (i-sec . sec) (i-csc . csc)))
(define (rubi-inert-head h) (let ((p (assoc h *rubi-inert-head-alist*))) (if p (cdr p) h)))
(define (rubi-active-head h) (let ((p (assoc h *rubi-active-head-alist*))) (if p (cdr p) h)))
(define (rubi-rename-trig-heads u alist)
  (cond ((not (pair? u)) u)
        ((and (symbol? (car u)) (assoc (car u) alist))
         (cons (cdr (assoc (car u) alist))
               (map (lambda (a) (rubi-rename-trig-heads a alist)) (cdr u))))
        (else (cons (car u) (map (lambda (a) (rubi-rename-trig-heads a alist)) (cdr u))))))
; RUBI.INERT.HEADS: запись выражения «как в образцах инертных глав» — шесть голов переименованы
; (sin -> i-sin, …), без сдвига фазы и без Fix/Unify. Ею пользуются движок (префильтр/индекс/матч
; инертных правил) и таблица клауз (inert.lisp): пока головы были одним символом, образец совпадал
; с активной записью напрямую. #f — если переименовывать нечего.
(define (rubi-inert-alias u)
  (let ((al (try (rubi-rename-trig-heads u *rubi-inert-head-alist*) (lambda (err) #f))))
    (and al (not (equal? al u)) al)))
; ActivateTrig[u] — IUF.m:6180: шесть инертных имён возвращаются к активным. ReplaceAll в системе источника
; вычисляет результат: Sin[I z] -> I Sinh[z], Sec[I z] -> Sech[z] и т. п. (см. rubi-hyp-from-imag), иначе,
; например, FunctionOfQ[Tanh[x], ActivateTrig[u], x] видел Sec[I x] вместо Sech[x] (4.7.5 #58: 6.5.7/168).
(define (rubi-activate-trig u)
  (let* ((a (rubi-rename-trig-heads u *rubi-active-head-alist*))
         (h (rubi-hyp-from-imag a)))
    (if (equal? h a) a (simplify h))))
; Есть ли в выражении инертная голова (i-sin…i-csc) — нужно границам активации (проверка ответа, печать).
(define (rubi-inert-head-present? u)
  (cond ((not (pair? u)) #f)
        ((member? (car u) (rubi-inert-trig-heads)) #t)
        (else (any? rubi-inert-head-present? (cdr u)))))
(define (rubi-expand-trig-reduce u x) (expand u))
; InertTrigQ[f] — IUF.m:6160: f — одна из шести (инертных) тригонометрических голов.
; InertTrigQ[f,g] — IUF.m:6162: f и g совпадают либо взаимно обратны (InertReciprocalQ, IUF.m:6170);
; InertTrigQ[f,g,h] — IUF.m:6167: InertTrigQ[f,g] && InertTrigQ[g,h].
; В порте инертных голов нет (utils-c.lisp:8): инертная тригонометрия и обычная — одно и то же,
; поэтому f может прийти и узлом (sin x) — тогда сравниваем головы.
(define (rubi-trig-head-of f) (if (pair? f) (car f) f))
(define (rubi-inert-reciprocal-q f g)
  (let ((f (rubi-trig-head-of f)) (g (rubi-trig-head-of g)))
    (or (and (equal? f 'sin) (equal? g 'csc))
        (and (equal? f 'cos) (equal? g 'sec))
        (and (equal? f 'tan) (equal? g 'cot)))))
(define (rubi-inert-trig-q f &rest more)
  (let ((f (rubi-trig-head-of f)))
    (cond ((null? more) (member? f '(sin cos tan cot sec csc)))
          ((null? (cdr more))
           (let ((g (car more)))
             (if (equal? f (rubi-trig-head-of g))
                 (rubi-inert-trig-q f)
                 (or (rubi-inert-reciprocal-q f g) (rubi-inert-reciprocal-q g f)))))
          (else (and (rubi-inert-trig-q f (car more))
                     (rubi-inert-trig-q (car more) (cadr more)))))))

(define (rubi-linear-x-factor-q t x)
  (cond ((equal? t x) #t)
        ((and (pair? t) (equal? (car t) '*))
         (let loop ((fs (cdr t)) (hit 0))
           (cond ((null? fs) (= hit 1))
                 ((equal? (car fs) x) (if (= hit 0) (loop (cdr fs) 1) #f))
                 ((rubi-freeq (car fs) x) (loop (cdr fs) hit))
                 (else #f))))
        (else #f)))

; ListQ исходника Rubi: аргументы правил приходят как (list u v) — Lisp-список выражений. Узел выражения
; начинается с символа-головы, поэтому список узнаём по «не-голове»: не символ или символ не из
; операций/функций, которые реально стоят в головах (для прочих голов, как sin, ответ и так #f —
; элементы списка-обманки не содержат x). Список из одних символов с головой-операцией неотличим
; от узла; такие сюда не доходят: условия сначала проверяют LinearQ[список], а она для списков ложна.
(define *rubi-expr-heads* '(+ - * / ^ log exp integrate))
(define (rubi-arg-list-q u)
  (and (pair? u)
       (or (not (symbol? (car u))) (not (member? (car u) *rubi-expr-heads*)))))

; LinearMatchQ[u,x] = MatchQ[u, a_.+b_.*x /; FreeQ[{a,b},x]] (IUF.m:1419-1423): синтаксический
; признак «u есть a+b*x», а не «многочлен степени <= 1». В исходнике Rubi Plus/Times плоские, а
; a_. (умолчание 0) и b_. (умолчание 1) — Optional с нейтральными элементами, поэтому x и b*x
; совпадают (a=0, b=1), а постоянная (F, 3) — нет: множитель b_.*x не может исчезнуть. Произведение
; c*(a+b*x), (a+b*x)/c, 2*(1+x) головой имеет Times, а не Plus, и не совпадает (один из множителей,
; ровно x, должен остаться) — для этого в Rubi есть правила нормализации LinearQ && Not[LinearMatchQ].
; Раньше здесь стояло «polynomialq && степень <= 1»: константы и 2*(1+x) считались линейными, из-за
; чего 9.2-2 #15 принимало v=F за линейную функцию (RUBI.WRONG.1) и правила нормализации не срабатывали.
(define (rubi-linear-match-q u x)
  (cond ((rubi-arg-list-q u) (every? (lambda (e) (rubi-linear-match-q e x)) u))
        ((and (pair? u) (equal? (car u) '+))
         (let loop ((ts (cdr u)) (hit 0))
           (cond ((null? ts) (= hit 1))
                 ((rubi-linear-x-factor-q (car ts) x)
                  (if (= hit 0) (loop (cdr ts) 1) #f))
                 ((rubi-freeq (car ts) x) (loop (cdr ts) hit))
                 (else #f))))
        (else (rubi-linear-x-factor-q u x))))
; RUBI.S8: poly-quotient/-remainder/-gcd бросают «ожидается многочлен», если коэффициенты не многочлены
; от параметров (c^-1 и т. п.); исключение в глубоком стеке сопоставителя стоит 40-180 мс, и правила
; звали это по 4-6 раз на задачу (2-4 с). poly? (одно выражение) в этих случаях ложь — отказ без броска,
; с тем же запасным значением, что давал перехват ошибки. Проверено: poly? = #f <=> ошибка у всех трёх.
(define (rubi-poly2? a b) (and (poly? a) (poly? b)))
; RUBI.C1: poly-quotient/poly-remainder отказывают на коэффициентах вида b/a (степень -1 свободного символа), а откат
; давал remainder = 0 и quotient = 1: PolynomialRemainder[1, 1 - b x/a, x] "= 0" - 1.1.1.5 #3 (Px (a+b x)^m (c+d x)^n,
; EqQ[remainder, 0]) срабатывало на ∫(1 - b x/a)^n/(1 + b x/a) и шагало m -> m+1 до исчерпания бюджета (14 задач из 93).
; Теперь деление с произвольными x-свободными коэффициентами - длинное деление по спискам коэффициентов (как в исходнике Rubi).
(define (rubi-pd-sub ra rb c)    ; ra - c*rb (рб короче или равен ра; хвост ра остаётся)
  (if (null? rb)
      ra
      (cons (simplify (list '- (car ra) (list '* c (car rb)))) (rubi-pd-sub (cdr ra) (cdr rb) c))))
(define (rubi-pd-trim l) (if (and (pair? l) (rubi-eqq (car l) 0)) (rubi-pd-trim (cdr l)) l))
; список коэффициентов по убыванию степени (k - степень первого) -> многочлен от x
(define (rubi-pd-poly desc x)
  (let loop ((l desc) (k (- (length desc) 1)) (acc '()))
    (if (null? l)
        (if (null? acc) 0 (simplify (cons '+ (reverse acc))))
        (loop (cdr l) (- k 1) (if (rubi-eqq (car l) 0) acc (cons (list '* (car l) (list '^ x k)) acc))))))
(define (rubi-poly-divide-generic a b x)    ; (q . r) или #f
  (and (rubi-polynomialq a x) (rubi-polynomialq b x)
       (let ((ra (rubi-pd-trim (reverse (rubi-coefficient-list a x))))
             (rb (rubi-pd-trim (reverse (rubi-coefficient-list b x)))))
         (and (pair? rb) (< (length ra) 40)
              (let loop ((ra ra) (q '()))
                (if (< (length ra) (length rb))
                    (cons (if (null? q) 0 (simplify (cons '+ (map (lambda (p) (list '* (cdr p) (list '^ x (car p)))) q))))
                          (rubi-pd-poly ra x))
                    (let ((c (simplify (list '/ (car ra) (car rb)))))
                      (loop (cdr (rubi-pd-sub ra rb c))
                            (cons (cons (- (length ra) (length rb)) c) q)))))))))
(define (rubi-laurent-min-exp a x)
  ; Expon[a,x,Min] источника для лорановского многочлена: min степень по раскрытым членам (bp-term знает x^-k)
  (let ((s (try (rubi-expand-to-sum a x) (lambda (err) a))))
    (try (if (rubi-sumq s)
             (apply min (map (lambda (t) (car (rubi-bp-term t x))) (cdr s)))
             (car (rubi-bp-term s x)))
         (lambda (err) 0))))
(define (rubi-laurent-q a x)
  (let ((m (rubi-laurent-min-exp a x)))
    (and (number? m) (< m 0))))
; R175.K5.5: PolynomialQuotient/Remainder источника допускают лорановский вход (1.2.2.4 #92 делит
; x^m*(d+e x^2)^q при m<0) и дают остаток-многочлен: длинное деление по словарю степень->коэффициент,
; с сокращением и нижнего конца по свободному члену b, чтобы остаток был ровно f + g*x^2.
(define (rubi-lp-terms e x)
  (let ((s (try (rubi-expand-to-sum e x) (lambda (err) e))))
    (if (rubi-sumq s)
        (apply append (map (lambda (t) (rubi-lp-term t x)) (cdr s)))
        (rubi-lp-term s x))))
(define (rubi-lp-term t x)
  (let ((bt (try (rubi-bp-term t x) (lambda (err) #f))))
    (if bt (list (cons (car bt) (cdr bt))) '())))
(define (rubi-lp-add acc e dc)          ; прибавить dc к коэффициенту при x^e
  (let* ((p (assoc e acc))
         (nc (simplify (list '+ (if p (cdr p) 0) dc))))
    (cond ((rubi-zero? nc) (filter (lambda (q) (not (equal? (car q) e))) acc))
          (p (map (lambda (q) (if (equal? (car q) e) (cons e nc) q)) acc))
          (else (cons (cons e nc) acc)))))
(define (rubi-lp-fold ts)               ; список (e . c) с повторами -> словарь
  (let loop ((l ts) (acc '()))
    (if (null? l) acc (loop (cdr l) (rubi-lp-add acc (car (car l)) (cdr (car l)))))))
(define (rubi-lp-sub-shift acc b d k)   ; acc - k*x^d*b
  (let loop ((l b) (acc acc))
    (if (null? l) acc
        (let* ((p (car l))
               (dc (simplify (list '* -1 k (cdr p)))))
          (loop (cdr l) (rubi-lp-add acc (+ (car p) d) dc))))))
(define (rubi-lp-expr l x)
  (if (null? l) 0
      (simplify (cons '+ (map (lambda (p) (list '* (cdr p) (list '^ x (car p)))) l)))))
(define (rubi-laurent-divide a b x)     ; (quo . rem), остаток без отрицательных степеней
  (let* ((A (rubi-lp-fold (rubi-lp-terms a x)))
         (B (rubi-lp-fold (rubi-lp-terms b x)))
         (bc (let ((p (assoc 0 B))) (if p (cdr p) 0))))
    (if (or (null? A) (null? B) (rubi-zero? bc))
        #f
        (let ((bmax (apply max (map car B))))
          (let loop ((A A) (Q '()) (n 0))
            (cond
              ((null? A) (cons (rubi-lp-expr Q x) 0))
              ((> n 400) (cons (rubi-lp-expr Q x) (rubi-lp-expr A x)))
              ((>= (apply max (map car A)) bmax)
               (let* ((amax (apply max (map car A)))
                      (k (simplify (list '/ (cdr (assoc amax A)) (cdr (assoc bmax B))))))
                 (loop (rubi-lp-sub-shift A B (- amax bmax) k) (rubi-lp-add Q (- amax bmax) k) (+ n 1))))
              ((< (apply min (map car A)) 0)
               (let* ((amin (apply min (map car A)))
                      (k (simplify (list '/ (cdr (assoc amin A)) bc))))
                 (if (rubi-zero? k)
                     (cons (rubi-lp-expr Q x) (rubi-lp-expr A x))
                     (loop (rubi-lp-sub-shift A B amin k) (rubi-lp-add Q amin k) (+ n 1)))))
              (else (cons (rubi-lp-expr Q x) (rubi-lp-expr A x)))))))))
(define (rubi-polynomial-remainder a b x)
  (let ((g (lambda () (let ((r (try (rubi-poly-divide-generic a b x) (lambda (err) #f)))) (if r (cdr r) 0)))))
    (if (rubi-laurent-q a x)
        (let ((r (try (rubi-laurent-divide a b x) (lambda (err) #f)))) (if r (cdr r) 0))
        (if (rubi-poly2? a b) (try (poly-remainder a b x) (lambda (err) (g))) (g)))))
(define (rubi-polynomial-quotient a b x)
  (let ((g (lambda () (let ((r (try (rubi-poly-divide-generic a b x) (lambda (err) #f)))) (if r (car r) 1)))))
    (if (rubi-laurent-q a x)
        (let ((r (try (rubi-laurent-divide a b x) (lambda (err) #f)))) (if r (car r) 1))
        (if (rubi-poly2? a b) (try (poly-quotient a b x) (lambda (err) (g))) (g)))))
; RUBI.RULE a: PolynomialDivide[u,v,x] = quo + free*monomial*rem/ExpandToSum[v,x] (IUF.m:3298-3310) —
; это СУММА (квоциент плюс остаток, делённый на v), как описано в usage (IUF.m:3296). Раньше возвращалась
; пара (quotient remainder): правило Int[PolynomialDivide[...],x] получало список и интеграл не брался
; (59 задач: x^10/(a+b*x^2), (a+b*x^2)^2/(c+d*x^2), ...). Остаток приводится к общему одночлену, как в исходнике.
(define (rubi-expon-list e x)
  (let loop ((cl (rubi-coefficient-list e x)) (k 0) (acc '()))
    (cond ((null? cl) (reverse acc))
          ((rubi-zero? (car cl)) (loop (cdr cl) (+ k 1) acc))
          (else (loop (cdr cl) (+ k 1) (cons k acc))))))
; Apply[Plus, Map[Simp[Together[Coefficient[e,x,#]*x^#/div],x]], Exponent[e,x,List]]
(define (rubi-simp-term-sum e x div)
  (let ((ts (map (lambda (k)
                   (let ((num (list '* (rubi-coefficient e x k) (list '^ x k))))
                     (rubi-simp (try (together (if (equal? div 1) num (list '/ num div)))
                                     (lambda (err) (if (equal? div 1) num (list '/ num div))))
                               x)))
                 (rubi-expon-list e x))))
    (if (null? ts) 0 (simplify (cons '+ ts)))))
(define (rubi-polynomial-divide a b x)
  (let* ((quo (rubi-polynomial-quotient a b x))
         (rem0 (rubi-polynomial-remainder a b x))
         (rem (try (together rem0) (lambda (err) rem0)))
         (quo1 (rubi-simp-term-sum quo x 1))
         (free (rubi-free-factors rem x))
         (rem2 (rubi-nonfree-factors rem x))
         (mon (list '^ x (rubi-expon-min rem2 x)))
         (mon (if (rubi-negq (try (rubi-coefficient rem x 0) (lambda (err) 1)))
                  (list '* -1 mon)
                  mon))
         (rem3 (rubi-simp-term-sum rem2 x mon))
         (div (if (rubi-binomial-q b x)
                  (rubi-expand-to-sum b x)
                  b)))
    (simplify (list '+ quo1 (list '* free mon rem3 (list '^ div -1))))))
(define (rubi-poly-divide-pair a b x)
  (list (rubi-polynomial-quotient a b x) (rubi-polynomial-remainder a b x)))
; ---------- SubstFor (IUF.m:5972-6049) ----------
; SubstFor[w,v,u,x] = SimplifyIntegrand[w*SubstFor[v,u,x],x] (IUF.m:5976-5977);
; SubstFor[v,u,x] — u (функция от v) с заменой v на x. Порядок ветвей исходника (IUF.m:5980-6000):
;   AtomQ[v] -> Subst[u,v,x] (умная подстановка: rubi-subst-pat, IUF.m:5140);
;   Not[InertTrigFreeQ[u]] -> SubstFor[v,ActivateTrig[u],x] (IUF.m:5983-5984): в порте проверяем только
;     инертные головы i-sin…i-csc (rubi-inert-head-present?); активные головы активировать не нужно —
;   FreeFactors[v,x] != 1 -> SubstFor[NonfreeFactors[v,x], u, x/FreeFactors[v,x]];
;   по голове v: Sin..Csch -> SubstForTrig/SubstForHyperbolic (замена тригонометрии аргумента
;     на x, sqrt(1-x^2) и т.п.), иначе SubstForAux.
; CH567.3 дал только часть SubstForAux (точное совпадение узла и целое отношение степеней), из-за чего
; правила, рассчитанные на тригонометрическую замену, получали неверную форму (регрессия 4.3.0/1.1.1).
; Ветвь TrigExpand для кратных аргументов (IUF.m:6028-6032) включена всегда, как в источнике: при целом
; u[[1]]/v узел F[k*v] раскрывается в многочлен от sin/cos и заменяется целиком. RUBI.FLAGS.B: флага
; *rubi-sf-expand* больше нет. Пилот r173 при включённой ветви терял 4.2.4.2 −192, 4.5.4.2 −141, 4.2.3.1 −88
; (быстрые UNKNOWN) — это дефекты главы 1 на формах после раскрытия, разбор в docs/rubi-deviations.md.

(define (rubi-subst-for a b c &rest more)
  (if (null? more)
      (rubi-subst-for-main a b c)                       ; (v u x)
      (let* ((d (car more)))                            ; (w v u x)
        ; IUF.m:5977: SimplifyIntegrand[w*SubstFor[v,u,x],x]. Приведение — в SimplifyIntegrand
        ; (NormalizeIntegrandAux, IUF.m:1999-2047), как в источнике; точечной правки FF.14 больше нет.
        (rubi-pull-x-power (rubi-simplify-integrand (list '* a (rubi-subst-for-main b c d)) d) d))))

; Simplify источника (IUF.m:2148, SimplifyIntegrand = Simplify + NormalizeIntegrand) выносит общий x^min
; из степени суммы; наш simplify этого не делает, и после подстановки 4.7.5 #32 в 6.3.x остаётся форма
; x^k*(a + b*x^-2 + c*x^-4)^p, которой нет ни у одного правила. Переписываем
;   x^k * (Bas)^p -> x^(k + p*emin) * (Bas/x^emin)^p
; по точному тождеству: (x^emin)^p = x^(p*emin), если p целое, либо emin чётное и p*emin чётное —
; тогда обе части положительны при любом знаке x (дробная степень берётся по главной ветви).
(define (rubi-pull-x-power u x)
  (define (x-power-of f)
    (and (rubi-powerq f) (equal? (cadr f) x) (not (contains-sym? (caddr f) x)) (caddr f)))
  ; есть ли в основании отрицательная степень x — только тогда стоит раскрывать сумму
  (define (neg-power-in? e)
    (cond ((not (pair? e)) #f)
          ((and (equal? (car e) '^) (equal? (cadr e) x) (number? (caddr e)) (< (caddr e) 0)) #t)
          (else (any? neg-power-in? (cdr e)))))
  ; Bas -> (сдвиг . Bas/x^emin) или #f, если вынос неприменим
  (define (pull-factor bas p)
    (and (neg-power-in? bas)
         (let ((e (try (rubi-expand-to-sum bas x) (lambda (err) bas))))
           (and (rubi-sumq e)
                (let* ((ts (cdr e))
                       (ps (map (lambda (t) (rubi-bp-term t x)) ts))
                       (emin (and (every? (lambda (q) q) ps)
                                  (apply min (map car ps))))
                       (m (and emin (simplify (list '* emin p)))))
                  (and emin (not (equal? emin 0)) (integer? emin)
                       (or (integer? p)
                           (and (even? emin) (integer? m) (even? m)))
                       (cons m
                             (simplify (list '^
                                             (simplify (cons '+ (map (lambda (t)
                                                                       (simplify (list '* t (list '^ x (- emin)))))
                                                                     ts)))
                                             p)))))))))
  (define (pull-product fs)
    (let loop ((l fs) (k 0) (kept '()) (changed #f))
      (if (null? l)
          (if (not changed)
              (simplify (cons '* (reverse kept)))
              (simplify (cons '* (cons (list '^ x k) (reverse kept)))))
          (let* ((f (car l))
                 (xp (x-power-of f))
                 (pp (and (not xp) (rubi-powerq f) (not (contains-sym? (caddr f) x)) (caddr f)))
                 (pl (and pp (pull-factor (cadr f) pp))))
            (cond (xp (loop (cdr l) (simplify (list '+ k xp)) kept #t))
                  (pl (loop (cdr l) (simplify (list '+ k (car pl))) (cons (cdr pl) kept) #t))
                  (else (loop (cdr l) k (cons f kept) changed)))))))
  (define (walk e)
    (cond ((not (pair? e)) e)
          ((equal? (car e) '*) (pull-product (map walk (cdr e))))
          (else (cons (car e) (map walk (cdr e))))))
  (walk u))


(define (rubi-sqrt1m x) (list '^ (list '- 1 (list '^ x 2)) 1/2))    ; Sqrt[1-x^2]
(define (rubi-sqrt1p x) (list '^ (list '+ 1 (list '^ x 2)) 1/2))    ; Sqrt[1+x^2]
(define (rubi-sqrtm1 x) (list '^ (list '- (list '^ x 2) 1) 1/2))    ; Sqrt[-1+x^2]

; Вид тригонометрической головы v после нормализации порта: simplify переписывает tan/cot/sec/csc
; через sin и cos (tan q = cos(q)^(-1) sin(q), cot q = cos(q) sin(q)^(-1), sec q = cos(q)^(-1),
; csc q = sin(q)^(-1)), поэтому Switch[Head[v], Sin, Cos, Tan, ...] исходника (IUF.m:5987-6000)
; по одной голове не срабатывает. Возвращает (голова аргумент) или #f.
(define (rubi-trig-up-of e h)
  (and (pair? e) (= (length e) 2) (equal? (rubi-head-down (car e)) h) (cadr e)))
(define (rubi-trig-inv-of e h)
  (and (rubi-powerq e) (= (length e) 3) (equal? (caddr e) -1) (rubi-trig-up-of (cadr e) h)))

(define (rubi-subst-for-v-trig v)
  (let ((h (and (pair? v) (= (length v) 2) (rubi-head-down (car v))))
        (a (and (pair? v) (= (length v) 2) (cadr v))))
    (cond
      ((and h a (member? h '(sin cos tan cot sec csc sinh cosh tanh coth sech csch))) (list h a))
      ((rubi-trig-inv-of v 'cos) (list 'sec (rubi-trig-inv-of v 'cos)))
      ((rubi-trig-inv-of v 'sin) (list 'csc (rubi-trig-inv-of v 'sin)))
      ((and (rubi-productq v) (= (length v) 3))
       (let ((f1 (cadr v)) (f2 (caddr v)))
         (cond ((and (rubi-trig-inv-of f1 'cos) (rubi-trig-up-of f2 'sin)
                     (rubi-eqq (rubi-trig-inv-of f1 'cos) (rubi-trig-up-of f2 'sin)))
                (list 'tan (rubi-trig-up-of f2 'sin)))
               ((and (rubi-trig-inv-of f2 'cos) (rubi-trig-up-of f1 'sin)
                     (rubi-eqq (rubi-trig-inv-of f2 'cos) (rubi-trig-up-of f1 'sin)))
                (list 'tan (rubi-trig-up-of f1 'sin)))
               ((and (rubi-trig-up-of f1 'cos) (rubi-trig-inv-of f2 'sin)
                     (rubi-eqq (rubi-trig-up-of f1 'cos) (rubi-trig-inv-of f2 'sin)))
                (list 'cot (rubi-trig-up-of f1 'cos)))
               ((and (rubi-trig-up-of f2 'cos) (rubi-trig-inv-of f1 'sin)
                     (rubi-eqq (rubi-trig-up-of f2 'cos) (rubi-trig-inv-of f1 'sin)))
                (list 'cot (rubi-trig-up-of f2 'cos)))
               (else #f))))
      (else #f))))

(define (rubi-subst-for-main v u x)
  (cond
    ((not (pair? v)) (rubi-subst-pat u v x))
    ((and (pair? u) (rubi-inert-head-present? u))
     (rubi-subst-for-main v (rubi-activate-trig u) x))
    ((not (rubi-eqq (rubi-free-factors v x) 1))
     (rubi-subst-for-main (rubi-nonfree-factors v x) u (list '/ x (rubi-free-factors v x))))
    (else
     (let ((tr (rubi-subst-for-v-trig v)))
       (if (not tr)
           (rubi-subst-for-aux u v x)
           (let ((h (car tr)) (q (cadr tr)))
             (cond
               ((equal? h 'sin) (rubi-subst-for-trig u x (rubi-sqrt1m x) q x))
               ((equal? h 'cos) (rubi-subst-for-trig u (rubi-sqrt1m x) x q x))
               ((equal? h 'tan) (rubi-subst-for-trig u (list '/ x (rubi-sqrt1p x)) (list '/ 1 (rubi-sqrt1p x)) q x))
               ((equal? h 'cot) (rubi-subst-for-trig u (list '/ 1 (rubi-sqrt1p x)) (list '/ x (rubi-sqrt1p x)) q x))
               ((equal? h 'sec) (rubi-subst-for-trig u (list '/ 1 (rubi-sqrt1m x)) (list '/ 1 x) q x))
               ((equal? h 'csc) (rubi-subst-for-trig u (list '/ 1 x) (list '/ 1 (rubi-sqrt1m x)) q x))
               ((equal? h 'sinh) (rubi-subst-for-hyperbolic u x (rubi-sqrt1p x) q x))
               ((equal? h 'cosh) (rubi-subst-for-hyperbolic u (rubi-sqrtm1 x) x q x))
               ((equal? h 'tanh) (rubi-subst-for-hyperbolic u (list '/ x (rubi-sqrt1m x)) (list '/ 1 (rubi-sqrt1m x)) q x))
               ((equal? h 'coth) (rubi-subst-for-hyperbolic u (list '/ 1 (rubi-sqrtm1 x)) (list '/ x (rubi-sqrtm1 x)) q x))
               ((equal? h 'sech) (rubi-subst-for-hyperbolic u (list '/ 1 (rubi-sqrtm1 x)) (list '/ 1 x) q x))
               (else (rubi-subst-for-hyperbolic u (list '/ 1 x) (list '/ 1 (rubi-sqrt1p x)) q x)))))))))

; SubstForInverseFunction (IUF.m:1884-1898) — отдельная утилита (12 вызовов в правилах 5.3.7/7.3.x),
; сигнатура порта (u f x): f с заменой x -> u. Не менялась в этом шаге.
(define (rubi-subst-for-inverse-function u f x) (subst (list (list x u)) f))

; TrigQ/HyperbolicQ (IUF.m:245-256) и IntegerQuotientQ (IUF.m:4910-4913)
; IUF.m:247, 256: MemberQ[$TrigFunctions, If[AtomQ[u], u, Head[u]]] — аргумент может быть и самой головой
; (правила 4.7.7 / 6.7.7 #41: TrigQ[G], HyperbolicQ[G], G — голова). Раньше ниже стояли вторые определения
; только для пар; они перекрывали эти и роняли условие HyperbolicQ[G] (6.7.7 #41 для E^(c+dx)·coth·csch).
(define (rubi-trig-q u)
  (member? (rubi-head-down (if (pair? u) (car u) u)) '(sin cos tan cot sec csc)))
(define (rubi-hyperbolic-q u)
  (member? (rubi-head-down (if (pair? u) (car u) u)) '(sinh cosh tanh coth sech csch)))
(define (rubi-integer-quotient-q u v)
  (rubi-integerq (try (simplify (list '/ u v)) (lambda (err) (list '/ u v)))))

; TrigExpand[F[q*x]] в терминах sin/cos (или sinh/cosh) от x: кратные углы — rubi-trig-multi
; (IUF.m:3362-3370); tan/cot/sec/csc — через sin/cos, гиперболические — через sinh/cosh.
; q<0: чётность (sin/tan/cot/csc нечётные, cos/sec чётные) — TrigExpand в исходнике её учитывает.
(define (rubi-subst-for-expand f q)
  (let* ((h (rubi-head-down (if (pair? f) (car f) f)))
         (q (if (integer? q) q #f)))
    (and q
         (let* ((neg (< q 0)) (k (if neg (- 0 q) q))
                (sin (try (rubi-trig-multi (if (member? h '(sinh cosh tanh coth sech csch)) 'sinh 'sin) k 'x)
                          (lambda (err) #f)))
                (cos (try (rubi-trig-multi (if (member? h '(sinh cosh tanh coth sech csch)) 'cosh 'cos) k 'x)
                          (lambda (err) #f)))
                (odd (member? h '(sin tan cot csc sinh tanh coth csch)))
                (w (cond ((not (and sin cos)) #f)
                         ((equal? h 'sin) sin) ((equal? h 'cos) cos)
                         ((equal? h 'sinh) sin) ((equal? h 'cosh) cos)
                         ((equal? h 'tan) (list '/ sin cos)) ((equal? h 'cot) (list '/ cos sin))
                         ((equal? h 'sec) (list '/ 1 cos)) ((equal? h 'csc) (list '/ 1 sin))
                         ((equal? h 'tanh) (list '/ sin cos)) ((equal? h 'coth) (list '/ cos sin))
                         ((equal? h 'sech) (list '/ 1 cos)) ((equal? h 'csch) (list '/ 1 sin))
                         (else #f))))
           (and w (if (and neg odd) (list '* -1 w) w))))))

; Map[SubstForTrig[#,sin,cos,v,x]&, w]
(define (rubi-subst-for-trig-map w sin cos v x)
  (if (pair? w)
      (cons (car w) (map (lambda (e) (rubi-subst-for-trig e sin cos v x)) (cdr w)))
      w))

; SubstForTrig[u,sin,cos,v,x] (IUF.m:6025-6035): u (функция от Sin/Cos/Tan/Cot/Sec/Csc[v])
; -> то же через sin, cos, sin/cos, cos/sin, 1/cos, 1/sin. Кратный аргумент k*v раскрывается
; (TrigExpand) в многочлен от sin/cos с последующей заменой x -> v.
; Полуугол: Cos[v/2]*Sin[v/2] = sin/2 (в исходнике множители в каноническом порядке Cos,Sin;
; в порте порядок множителей произведения свой, поэтому принимаются оба порядка — тождество симметрично).
(define (rubi-subst-for-trig u sin cos v x)
  (let ((tr (rubi-subst-for-v-trig u)))
    (cond
      ((not (pair? u)) u)
      ((and tr (member? (car tr) '(sin cos tan cot sec csc))
            (rubi-integer-quotient-q (cadr tr) v))
       (let ((h (car tr)) (q (cadr tr)))
         (if (rubi-eqq q v)
             (cond ((equal? h 'sin) sin)
                   ((equal? h 'cos) cos)
                   ((equal? h 'tan) (list '/ sin cos))
                   ((equal? h 'cot) (list '/ cos sin))
                   ((equal? h 'sec) (list '/ 1 cos))
                   (else (list '/ 1 sin)))
             ; IUF.m:6030: Simplify[u[[1]]/v] — Simplify источника сокращает (2a+2bx)/(a+bx) до 2;
             ; наш simplify частное не сокращает (оставлял (2a+2bx)*(a+bx)^-1), и кратный аргумент
             ; (Cos[2v], Tan[2v]) не раскрывался — 4.7.7/605 уходил в 100 млн шагов. TogetherSimplify
             ; источника (IUF.m:2155) даёт целое.
             (let* ((qv (try (rubi-together-simplify (list '/ q v))
                             (lambda (err) (simplify (list '/ q v)))))
                    (w (rubi-subst-for-expand h qv)))
               (if w
                   (rubi-subst-for-trig-map (try (subst (list (list 'x v)) w) (lambda (err) w))
                                            sin cos v x)
                   (cons (car u) (map (lambda (e) (rubi-subst-for-trig e sin cos v x)) (cdr u))))))))
      ((and (rubi-productq u) (>= (length u) 3)
            (pair? (cadr u)) (pair? (caddr u)) (= (length (cadr u)) 2) (= (length (caddr u)) 2)
            (let ((h1 (rubi-head-down (car (cadr u)))) (h2 (rubi-head-down (car (caddr u)))))
              (or (and (equal? h1 'cos) (equal? h2 'sin)) (and (equal? h1 'sin) (equal? h2 'cos))))
            (rubi-eqq (cadr (cadr u)) (list '/ v 2)) (rubi-eqq (cadr (caddr u)) (list '/ v 2)))
       ; Drop[u,2] (IUF.m:6034): остаток — множители после двух множителей полуугла (раньше отбрасывался один)
       (let* ((tail (cdr (cdr (cdr u))))
              (rest (cond ((null? tail) 1) ((null? (cdr tail)) (car tail)) (else (cons '* tail)))))
         (simplify (list '* (list '/ sin 2) (rubi-subst-for-trig rest sin cos v x)))))
      (else (cons (car u) (map (lambda (e) (rubi-subst-for-trig e sin cos v x)) (cdr u)))))))


; SubstForHyperbolic[u,sinh,cosh,v,x] (IUF.m:6039-6049): то же для Sinh..Csch[v]
; -> sinh, cosh, sinh/cosh, cosh/sinh, 1/cosh, 1/sinh.
; Map[SubstForHyperbolic[#,sinh,cosh,v,x]&, w] (IUF.m:6033)
(define (rubi-subst-for-hyperbolic-map w sinh cosh v x)
  (if (pair? w)
      (cons (car w) (map (lambda (e) (rubi-subst-for-hyperbolic e sinh cosh v x)) (cdr w)))
      w))
(define (rubi-subst-for-hyperbolic u sinh cosh v x)
  (cond
    ((not (pair? u)) u)
    ((and (rubi-hyperbolic-q u) (>= (length u) 2) (rubi-integer-quotient-q (cadr u) v))
     (let ((h (rubi-head-down (car u))))
       (if (rubi-eqq (cadr u) v)
           (cond ((equal? h 'sinh) sinh)
                 ((equal? h 'cosh) cosh)
                 ((equal? h 'tanh) (list '/ sinh cosh))
                 ((equal? h 'coth) (list '/ cosh sinh))
                 ((equal? h 'sech) (list '/ 1 cosh))
                 (else (list '/ 1 sinh)))
           (let* ((qv (try (simplify (list '/ (cadr u) v)) (lambda (err) (list '/ (cadr u) v))))
                  (w (rubi-subst-for-expand h qv)))
             (if w
                 ; IUF.m:6033: Map[SubstForHyperbolic[#,sinh,cosh,v,x]] — рекурсия гиперболическая,
                 ; не тригонометрическая (иначе cosh x/sinh x остаются в результате)
                 (rubi-subst-for-hyperbolic-map (try (subst (list (list 'x v)) w) (lambda (err) w))
                                                sinh cosh v x)
                 (cons (car u) (map (lambda (e) (rubi-subst-for-hyperbolic e sinh cosh v x)) (cdr u))))))))
    ((and (rubi-productq u) (>= (length u) 3)
          (pair? (cadr u)) (pair? (caddr u)) (= (length (cadr u)) 2) (= (length (caddr u)) 2)
          (let ((h1 (rubi-head-down (car (cadr u)))) (h2 (rubi-head-down (car (caddr u)))))
            (or (and (equal? h1 'cosh) (equal? h2 'sinh)) (and (equal? h1 'sinh) (equal? h2 'cosh))))
          (rubi-eqq (cadr (cadr u)) (list '/ v 2)) (rubi-eqq (cadr (caddr u)) (list '/ v 2)))
     (let ((rest (cond ((null? (cddr u)) 1) ((null? (cdddr u)) (caddr u)) (else (cons '* (cddr u))))))
       (simplify (list '* (list '/ sinh 2) (rubi-subst-for-hyperbolic rest sinh cosh v x)))))
    (else (cons (car u) (map (lambda (e) (rubi-subst-for-hyperbolic e sinh cosh v x)) (cdr u))))))

; SubstForAux[u,v,x] (IUF.m:6004-6021) — общий случай, когда v не тригонометрическая голова:
;   u===v -> x;
;   AtomQ[u]: v = база^p (p свободен от x) и u = база -> x^(1/p), иначе u;
;   u = b^q (q свободен от x): b===v -> x^q; v = b^p -> x^Simplify[q/p]; иначе SubstForAux[b,v,x]^q;
;   произведение с x-свободными множителями -> FreeFactors[u,x]*SubstForAux[NonfreeFactors[u,x],v,x];
;   произведение u и произведение v -> SubstForAux[u[[1]],v[[1]],x];
;   иначе — по аргументам.
; Показатель сравнивается при ЛЮБОМ свободном от x отношении q/p (Simplify), а не только при целом —
; именно этой ветви не хватало для правил с дробными и символьными показателями.
(define (rubi-subst-for-aux u v x)
  (cond
    ((equal? u v) x)
    ((not (pair? u))
     (if (and (rubi-powerq v) (rubi-freeq (caddr v) x) (rubi-eqq u (cadr v)))
         (simplify (list '^ x (simplify (list '/ 1 (caddr v)))))
         u))
    ((and (rubi-powerq u) (rubi-freeq (caddr u) x))
     (cond
       ((rubi-eqq (cadr u) v) (simplify (list '^ x (caddr u))))
       ((and (rubi-powerq v) (rubi-freeq (caddr v) x) (rubi-eqq (cadr u) (cadr v)))
        (simplify (list '^ x (simplify (list '/ (caddr u) (caddr v))))))
       (else (simplify (list '^ (rubi-subst-for-aux (cadr u) v x) (caddr u))))))
    ((and (rubi-productq u) (not (rubi-eqq (rubi-free-factors u x) 1)))
     (simplify (list '* (rubi-free-factors u x) (rubi-subst-for-aux (rubi-nonfree-factors u x) v x))))
    ((and (rubi-productq u) (rubi-productq v))
     (rubi-subst-for-aux (cadr u) (cadr v) x))
    (else (cons (car u) (map (lambda (e) (rubi-subst-for-aux e v x)) (cdr u))))))


(define (rubi-fractional-power-q u)
  (and (pair? u) (equal? (car u) '^)
       (number? (caddr u)) (not (integer? (caddr u)))))

; CalculusQ[u]: внутри вызов integrate/diff — подстановка дробной степени их не трогает (IUF.m, FractionalPowerOfLinear)
(define (rubi-calculus-q u)
  (and (pair? u) (member? (car u) (list 'integrate 'diff))))

; SubstForFractionalPowerAuxQ[u,v] — IUF.m:1824: есть ли внутри u дробная степень с базой v
(define (rubi-subst-for-fractional-power-aux-q u v)
  (cond ((not (pair? u)) #f)
        ((and (rubi-fractional-power-q u) (equal? (cadr u) v)) #t)
        (else (any? (lambda (e) (rubi-subst-for-fractional-power-aux-q e v)) u))))

; SubstForFractionalPowerQ[u,v,x] — IUF.m:1815: замена x=v^(1/n) не усложняет алгебраических частей u
(define (rubi-subst-for-fractional-power-q u v x)
  (cond ((or (not (pair? u)) (rubi-freeq u x)) #t)
        ((rubi-fractional-power-q u) (rubi-subst-for-fractional-power-aux-q u v))
        (else (every? (lambda (e) (rubi-subst-for-fractional-power-q e v x)) u))))

; FractionalPowerOfLinear[u,n,v,x] — IUF.m:6065: (n a+b*x) для первой дробной степени линейного,
; либо #f; состояние (n,v) протаскивается по дереву, как Scan+Throw в исходнике
(define (rubi-fpl-scan u n v x)
  (cond ((or (not (pair? u)) (rubi-freeq u x)) (list n v))
        ((rubi-calculus-q u) #f)
        ((and (rubi-fractional-power-q u) (rubi-linearq (cadr u) x)
              (or (equal? v #f) (equal? (cadr u) v)))
         (list (lcm (denom (caddr u)) n) (cadr u)))
        (else (let loop ((l (cdr u)) (st (list n v)))
                (cond ((or (not st) (null? l)) st)
                      ((not (pair? (car l))) (loop (cdr l) st))
                      (else (loop (cdr l) (rubi-fpl-scan (car l) (car st) (cadr st) x))))))))

(define (rubi-fractional-power-of-linear u n v x)
  (let ((st (rubi-fpl-scan u n v x)))
    (if st st #f)))

; SubstForFractionalPower[u,v,n,w,x] — IUF.m:1874: v^(m/n) -> x^m, x -> w
(define (rubi-subst-for-fractional-power u v n w x)
  (cond ((not (pair? u)) (if (equal? u x) w u))
        ((and (rubi-fractional-power-q u) (equal? (cadr u) v))
         (list '^ x (* n (caddr u))))
        (else (cons (car u)
                    (map (lambda (e) (rubi-subst-for-fractional-power e v n w x)) (cdr u))))))

; SubstForFractionalPowerOfLinear[u,x] — IUF.m:6057: (v n a+b*x 1/b) либо #f
(define (rubi-subst-for-fractional-power-of-linear u x)
  (let ((lst (rubi-fractional-power-of-linear u 1 #f x)))
    (if (or (not (pair? lst)) (equal? (cadr lst) #f))
        #f
        (let* ((n (car lst))
               (lin (cadr lst))
               (a (rubi-coefficient lin x 0))
               (b (rubi-coefficient lin x 1))
               ; IUF.m:6062: x заменяется на -a/b+x^n/b (раньше было -a/b+x^n — неверно при b != 1)
               (w (simplify (list '+ (list '* -1 (list '/ a b)) (list '/ (list '^ x n) b))))
               (tmp (simplify (list '* (list '^ x (list '- n 1))
                                    (rubi-subst-for-fractional-power u lin n w x)))))
          (list (rubi-nonfree-factors tmp x) n lin
                (list '/ (rubi-free-factors tmp x) b))))))

; QuotientOfLinearsParts[u,x] — IUF.m:1778-1795: u эквивалентно (a+b*x)/(c+d*x) -> (a b c d).
; Клаузы исходника: a_*u_ и a_+u_ со свободным от x множителем/слагаемым, 1/u_, линейное u
; (коэффициенты 0 и 1, знаменатель 1), u_/v_ при линейных u и v; иначе (u 0 1 0).
; Порт хранит деление и как (/ ...), и как произведение с (^ знаменатель -1) (так его даёт simplify),
; поэтому форма «числитель * знаменатель^-1» разбирается отдельно.
(define (rubi-qol-division u)
  ; u = (* f1 ... fn) с единственным множителем (^ den -1) -> (числитель . знаменатель) либо #f
  (if (and (pair? u) (equal? (car u) '*))
      (let ((invs (filter (lambda (f) (and (pair? f) (equal? (car f) '^) (= (length (cdr f)) 2)
                                           (equal? (nth f 2) -1)))
                          (cdr u))))
        (if (= (length invs) 1)
            (let ((num (filter (lambda (f) (not (equal? f (car invs)))) (cdr u))))
              (cons (cond ((null? num) 1) ((null? (cdr num)) (car num)) (else (cons '* num)))
                    (cadr (car invs))))
            #f))
      #f))

; QuotientOfLinearsP[u,x] — IUF.m:1735-1760: u линейно, либо отношение линейных, либо свободно от x
; (свободные от x множители и слагаемые снимаются, как в клаузах a_*u_ и a_+u_)
(define (rubi-quotient-of-linears-p u x)
  (cond ((and (pair? u) (member? (car u) '(* +)))
         (let ((nf (filter (lambda (f) (not (rubi-freeq f x))) (cdr u))))
           (if (null? nf)
               (rubi-freeq u x)
               (rubi-quotient-of-linears-p (if (null? (cdr nf)) (car nf) (cons (car u) nf)) x))))
        ((and (pair? u) (equal? (car u) '/) (= (length (cdr u)) 2))
         (let ((n (cadr u)) (d (caddr u)))
           (or (and (rubi-linearq n x) (rubi-linearq d x))
               (and (equal? n 1) (rubi-quotient-of-linears-p d x)))))
        ((rubi-linearq u x) #t)
        (else (or (equal? u x) (rubi-freeq u x)))))

(define (rubi-quotient-of-linears-parts u x)
  (cond ((not (pair? u)) (list u 0 1 0))
        ; произведение: свободный от x множитель выносится (IUF.m:1780)
        ((equal? (car u) '*)
         (let ((fr (filter (lambda (f) (rubi-freeq f x)) (cdr u)))
               (nf (filter (lambda (f) (not (rubi-freeq f x))) (cdr u))))
           (if (and (pair? fr) (pair? nf))
               (let ((q (rubi-quotient-of-linears-parts
                         (cond ((null? (cdr nf)) (car nf)) (else (cons '* nf))) x))
                     (k (cond ((null? (cdr fr)) (car fr)) (else (cons '* fr)))))
                 (if (pair? q) (list (* k (nth q 0)) (* k (nth q 1)) (nth q 2) (nth q 3)) #f))
               (let ((dv (rubi-qol-division u)))
                 (if dv
                     (let ((n (car dv)) (d (cdr dv)))
                       (list (rubi-coefficient n x 0) (rubi-coefficient n x 1)
                             (rubi-coefficient d x 0) (rubi-coefficient d x 1)))
                     (if (rubi-linearq u x)
                         (list (rubi-coefficient u x 0) (rubi-coefficient u x 1) 1 0)
                         #f))))))
        ; сумма: свободное слагаемое сдвигает числитель (IUF.m:1784)
        ((equal? (car u) '+)
         (let ((fr (filter (lambda (f) (rubi-freeq f x)) (cdr u)))
               (nf (filter (lambda (f) (not (rubi-freeq f x))) (cdr u))))
           (if (and (pair? fr) (pair? nf))
               (let ((q (rubi-quotient-of-linears-parts
                         (cond ((null? (cdr nf)) (car nf)) (else (cons '+ nf))) x))
                     (k (cond ((null? (cdr fr)) (car fr)) (else (cons '+ fr)))))
                 (if (pair? q) (list (+ (nth q 0) (* k (nth q 2))) (+ (nth q 1) (* k (nth q 3)))
                                     (nth q 2) (nth q 3))
                     #f))
               #f)))
        ; 1/u_ (IUF.m:1788) — числитель и знаменатель меняются местами
        ((and (equal? (car u) '/) (= (length (cdr u)) 2))
         (let ((n (cadr u)) (d (caddr u)))
           (cond ((and (rubi-linearq n x) (rubi-linearq d x))
                  (list (rubi-coefficient n x 0) (rubi-coefficient n x 1)
                        (rubi-coefficient d x 0) (rubi-coefficient d x 1)))
                 ((and (equal? n 1) (rubi-quotient-of-linears-p d x))
                  (let ((q (rubi-quotient-of-linears-parts d x)))
                    (if (pair? q) (list (nth q 2) (nth q 3) (nth q 0) (nth q 1)) #f)))
                 (else #f))))
        ((rubi-linearq u x)
         (list (rubi-coefficient u x 0) (rubi-coefficient u x 1) 1 0))
        ((equal? u x) (list 0 1 1 0))
        ((rubi-freeq u x) (list u 0 1 0))
        (else #f)))

; QuotientOfLinearsQ[u,x] — IUF.m:1724-1733: отношение линейных с b != 0 и d != 0
(define (rubi-quotient-of-linears-q u x)
  (if (pair? u)
      (let ((q (rubi-quotient-of-linears-parts u x)))
        (and (pair? q) (not (rubi-zero? (nth q 1))) (not (rubi-zero? (nth q 3)))))
      (rubi-freeq u x)))

; FractionalPowerOfQuotientOfLinears[u,n,v,x] — IUF.m:1831-1840: первая дробная степень с базой —
; отношением линейных (не просто линейным); состояние (n v) протаскивается по дереву, как Scan+Throw.
(define (rubi-fpqol-scan u n v x)
  (cond ((or (not (pair? u)) (rubi-freeq u x)) (list n v))
        ((rubi-calculus-q u) #f)
        ((and (rubi-fractional-power-q u) (rubi-quotient-of-linears-q (cadr u) x)
              (not (rubi-linearq (cadr u) x))
              (or (equal? v #f) (rubi-eqq (cadr u) v)))
         (list (lcm (denom (caddr u)) n) (cadr u)))
        (else (let loop ((l (cdr u)) (st (list n v)))
                (cond ((or (not st) (null? l)) st)
                      ((not (pair? (car l))) (loop (cdr l) st))
                      (else (loop (cdr l) (rubi-fpqol-scan (car l) (car st) (cadr st) x))))))))

(define (rubi-fractional-power-of-quotient-of-linears u n v x)
  (rubi-fpqol-scan u n v x))

(define (rubi-subst-for-fractional-power-of-quotient-of-linears u x)
  (let ((lst (rubi-fractional-power-of-quotient-of-linears u 1 #f x)))
    (if (or (not (pair? lst)) (equal? (cadr lst) #f))
        #f
        (let* ((n (car lst))
               (tmp (cadr lst))
               (q (rubi-quotient-of-linears-parts tmp x)))
          (if (not (pair? q))
              #f
              (let* ((a (nth q 0)) (b (nth q 1)) (c (nth q 2)) (d (nth q 3)))
                (if (rubi-eqq d 0)
                    #f
                    (let* ((xn (list '^ x n))
                           (den (simplify (list '- b (list '* d xn))))
                           ; x -> (-a + c*x^n)/(b - d*x^n)  (IUF.m:1806)
                           (w (simplify (list '/ (list '+ (list '* -1 a) (list '* c xn)) den)))
                           (sub (rubi-subst-for-fractional-power u tmp n w x))
                           ; x^(n-1) * подстановка / (b - d*x^n)^2  (IUF.m:1809)
                           (s (try (simplify (list '/ (list '* (list '^ x (list '- n 1)) sub)
                                                   (list '^ den 2)))
                                   (lambda (err) (list '* (list '^ x (list '- n 1)) sub)))))
                      (list (rubi-nonfree-factors s x) n tmp
                            (list '* (rubi-free-factors s x)
                                  (simplify (list '- (list '* b c) (list '* a d)))))))))))))

; PseudoBinomialParts[u,x]: u = a + b*(c+d*x)^n с целым n > 2; возвращает (a b c d n), иначе #f.
; По исходнику (IntegrationUtilityFunctions.m, клауза PseudoBinomialParts, строка 1524):
; n = степень, d = Rt[старший коэффициент, n], c = a_{n-1}/(n*d^(n-1)), остаток должен быть
; свободен от x. Степень ограничена: expand разности (c+dx)^n дорожает как n.
(define (rubi-pseudo-binomial-parts u x)
  (let ((ue (and (rubi-polynomialq u x) (rubi-expand-cached u)))
        (n (and (rubi-polynomialq u x) (rubi-safe-degree u x))))
    (if (and (integer? n) (> n 2) (<= n 8))
        (let* ((d (rubi-rt (rubi-coefficient ue x n) n))
               (d1 (simplify (list '^ d (list '- n 1))))
               (c (simplify (list '/ (rubi-coefficient ue x (- n 1))
                                  (list '* n d1))))
               (pow (list '^ (list '+ c (list '* d x)) n))
               (a (rubi-simp (expand (list '- ue pow)))))
          (if (and (not (rubi-zero? a)) (not (contains-sym? a x))
                   (not (contains-sym? c x)) (not (contains-sym? d x)))
              (list a 1 c d n)
              #f))
        #f)))

(define (rubi-pseudo-binomial-q u x)
  (if (rubi-pseudo-binomial-parts u x) #t #f))

; PseudoBinomialPairQ[u,v,x]: у u и v одна и та же часть (c+d*x)^n (сравниваем c, d, n)
(define (rubi-pseudo-binomial-pair-q u v x)
  (let ((p (rubi-pseudo-binomial-parts u x)))
    (if (not p)
        #f
        (let ((q (rubi-pseudo-binomial-parts v x)))
          (and q
               (rubi-eqq (nth p 2) (nth q 2))
               (rubi-eqq (nth p 3) (nth q 3))
               (equal? (nth p 4) (nth q 4)))))))

; NormalizePseudoBinomial[u,x] = a + b*(c+d*x)^n по тем же частям
(define (rubi-normalize-pseudo-binomial u x)
  (let ((p (rubi-pseudo-binomial-parts u x)))
    (if (not p)
        (error "rubi: u не псевдобином")
        (list '+ (nth p 0)
              (list '* (nth p 1) (list '^ (list '+ (nth p 2) (list '* (nth p 3) x))
                                       (nth p 4)))))))
; IntBinomialQ/IntQuadraticQ/IntLinearQ — применимость специальных биномиальных форм.
; Источник (Rubi 4.17.3.0, MIT), сверено с .m:
;   IntLinearQ    — IntegrationRules/1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/
;                   "1.1.1.2 (a+b x)^m (c+d x)^n.m", клауза после правил (строка 44);
;   IntBinomialQ  — .../1.1.3 General/"1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m", клауза (строка 73);
;   IntQuadraticQ — .../1.2.1 Quadratic/"1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m", клауза (строка 151).
; Смысл: «этот интеграл сводится к не-гипергеометрическим функциям»; если не сходится — правило
; из ветви AppellF1/Hypergeometric2F1 не применяем.

; IntLinearQ[a,b,c,d,m,n,x]: (a+b*x)^m*(c+d*x)^n берётся без гипергеометрических функций
(define (rubi-int-linear-q a b c d m n x)
  (or (rubi-igtq m 0)
      (rubi-igtq n 0)
      (rubi-integers-q (list (* 3 m) (* 3 n)))
      (rubi-integers-q (list (* 4 m) (* 4 n)))
      (rubi-integers-q (list (* 2 m) (* 6 n)))
      (rubi-integers-q (list (* 6 m) (* 2 n)))
      (rubi-iltq (+ m n) -1)
      (and (rubi-integerq (+ m n)) (rubi-rationalq m))))

; IntBinomialQ[a,b,c,d,n,p,q,x]: (a+b*x^n)^p*(c+d*x^n)^q — то же для двучленов по x^n
; У Rubi три определения под одним именем (в файлах правил): 7 аргументов — 1.1.3.2.m:118 (a b c n m p x),
; 8 — 1.1.3.3.m:73, 10 — 1.1.3.4.m:89 (a b c d e m n p q x); диспетчер — по числу аргументов.
(define (rubi-int-binomial-q a b c d n p q &rest more)
  (cond ((null? more) (rubi-int-binomial-q7 a b c d n p q))
        ((null? (cdr more)) (rubi-int-binomial-q8 a b c d n p q (car more)))
        ((and (pair? (cdr more)) (pair? (cddr more)) (null? (cdr (cddr more))))
         (rubi-int-binomial-q10 a b c d n p q (car more) (cadr more) (caddr more)))
        (else #f)))

; IntBinomialQ[a,b,c,n,m,p,x] (1.1.3.2.m:118): (c x)^m (a+b x^n)^p берётся без гипергеометрических функций.
; Порядок клауз и скобки — как в исходнике (&& сильнее ||).
(define (rubi-int-binomial-q7 a b c n m p x)
  (or (rubi-igtq p 0)
      (and (rubi-rationalq m) (rubi-integers-q (list n (* 2 p))))
      (rubi-integerq (+ (/ (+ m 1) n) p))
      (and (or (rubi-eqq n 2) (rubi-eqq n 4)) (rubi-integers-q (list (* 2 m) (* 4 p))))
      (and (rubi-eqq n 2) (rubi-integerq (* 6 p)) (or (rubi-integerq m) (rubi-integerq (- m p))))))

; IntBinomialQ[a,b,c,d,e,m,n,p,q,x] (1.1.3.4.m:89): (e x)^m (a+b x^n)^p (c+d x^n)^q без функций Аппеля.
(define (rubi-int-binomial-q10 a b c d e m n p q x)
  (or (rubi-integers-q (list p q))
      (rubi-igtq p 0)
      (rubi-igtq q 0)
      (and (rubi-eqq n 2) (or (rubi-integers-q (list m (* 2 p) (* 2 q)))
                             (rubi-integers-q (list (* 2 m) p (* 2 q)))
                             (rubi-integers-q (list (* 2 m) (* 2 p) q))))
      (and (rubi-eqq n 4) (or (rubi-integers-q (list m p (* 2 q)))
                             (rubi-integers-q (list m (* 2 p) q))))
      (and (rubi-eqq n 2) (rubi-integers-q (list (/ m 2) (+ p 1/3) q))
           (or (rubi-eqq (+ (* b c) (* 3 a d)) 0) (rubi-eqq (- (* b c) (* 9 a d)) 0)))
      (and (rubi-eqq n 2) (rubi-integers-q (list (/ m 2) (+ q 1/3) p))
           (or (rubi-eqq (+ (* a d) (* 3 b c)) 0) (rubi-eqq (- (* a d) (* 9 b c)) 0)))
      (and (rubi-eqq n 3) (rubi-integers-q (list (/ (- m 1) 3) q (- p 1/2)))
           (or (rubi-eqq (- (* b c) (* 4 a d)) 0) (rubi-eqq (+ (* b c) (* 8 a d)) 0)
               (rubi-eqq (- (* (^ b 2) (^ c 2)) (* 20 a b c d) (* 8 (^ a 2) (^ d 2))) 0)))
      (and (rubi-eqq n 3) (rubi-integers-q (list (/ (- m 1) 3) p (- q 1/2)))
           (or (rubi-eqq (- (* 4 b c) (* a d)) 0) (rubi-eqq (+ (* 8 b c) (* a d)) 0)
               (rubi-eqq (+ (* 8 (^ b 2) (^ c 2)) (* 20 a b c d) (* -1 (^ a 2) (^ d 2))) 0)))
      (and (rubi-eqq n 3) (or (rubi-integers-q (list m q (* 3 p))) (rubi-integers-q (list m p (* 3 q))))
           (rubi-eqq (+ (* b c) (* a d)) 0))
      (and (rubi-eqq n 3) (or (rubi-integers-q (list (/ (+ m 2) 3) (+ p 2/3) q))
                              (rubi-integers-q (list (/ (+ m 2) 3) (+ q 2/3) p))))
      (and (rubi-eqq n 3) (or (rubi-integers-q (list (/ m 3) (+ p 1/3) q))
                              (rubi-integers-q (list (/ m 3) (+ q 1/3) p))))))
(define (rubi-int-binomial-q8 a b c d n p q x)
  (or (rubi-integers-q (list p q))
      (rubi-igtq p 0)
      (rubi-igtq q 0)
      (and (or (rubi-eqq n 2) (rubi-eqq n 4))
           (or (rubi-integers-q (list p (* 4 q)))
               (rubi-integers-q (list (* 4 p) q))))
      (and (rubi-eqq n 2)
           (or (rubi-integers-q (list (* 2 p) (* 2 q)))
               (and (rubi-integers-q (list (* 3 p) q))
                    (rubi-eqq (+ (* b c) (* 3 a d)) 0))
               (and (rubi-integers-q (list p (* 3 q)))
                    (rubi-eqq (+ (* 3 b c) (* a d)) 0))))
      (and (rubi-eqq n 3)
           (or (rubi-integers-q (list (+ p 1/3) q))
               (rubi-integers-q (list (+ q 1/3) p))))
      (and (rubi-eqq n 3)
           (or (rubi-integers-q (list (+ p 2/3) q))
               (rubi-integers-q (list (+ q 2/3) p)))
           (rubi-eqq (+ (* b c) (* a d)) 0))))

; IntQuadraticQ[a,b,c,d,e,m,p,x]: (d+e*x)^m*(a+b*x+c*x^2)^p берётся без функций Аппеля
(define (rubi-int-quadratic-q a b c d e m p x)
  (or (rubi-integerq p)
      (rubi-igtq m 0)
      (rubi-integers-q (list (* 2 m) (* 2 p)))
      (rubi-integers-q (list m (* 4 p)))
      (and (rubi-integers-q (list m (+ p 1/3)))
           (or (rubi-eqq (+ (* c c d d) (* -1 b c d e) (* b b e e) (* -3 a c e e)) 0)
               (rubi-eqq (+ (* c c d d) (* -1 b c d e) (* -2 b b e e) (* 9 a c e e)) 0)))))
; LinearPairQ[u,v,x]: u и v линейны по x (и u ≠ x), а u/v не зависит от x — тогда замена x→v
; сводит интеграл к виду с одной «переменной» (Rubi/IntegrationUtilityFunctions.m, клауза
; LinearPairQ, строка 1387).
; LinearPairQ (IUF.m:1386-1388): LinearQ[u,x] && LinearQ[v,x] && NeQ[u,x] &&
; EqQ[Coefficient[u,x,0]*Coefficient[v,x,1]-Coefficient[u,x,1]*Coefficient[v,x,0],0].
; RUBI.UTIL.1: здесь стоял rubi-linear-match-q (синтаксический MatchQ), из-за чего после его
; ужесточения отказывали бы 2*(1+x) и (a+b*x)/c, которые Rubi считает линейными (LinearQ).
(define (rubi-linear-pair-q u v x)
  (and (rubi-linearq u x)
       (rubi-linearq v x)
       (not (equal? u x))
       (rubi-eqq (- (* (rubi-coefficient u x 0) (rubi-coefficient v x 1))
                    (* (rubi-coefficient u x 1) (rubi-coefficient v x 0)))
                 0)))
; SimplerQ[u,v] (Rubi 4.17.3 IntegrationUtilityFunctions.m, строки 681-728; RUBI.S15): целые - по модулю
; (при u = -v проще отрицательное v), целое проще нецелого, дроби - по знаменателю, затем числителю,
; число проще нечисла, атом проще неатома (атомы и числа - по порядку), одинаковые головы и длины - по
; LeafCount, затем по первому различному аргументу, иначе LeafCount. Отступления: комплексные числа не
; разбираются; при равном LeafCount и разных головах (Not[OrderedQ[{v,u}]]) возвращается #f (канонического
; порядка исходника Rubi у нас нет). Раньше было просто LeafCount[u] < LeafCount[v] (SimplerQ[0,-1] = #f).
(define (rubi-simpler-q u v)
  (cond ((integer? u)
         (if (integer? v)
             (cond ((= u v) #f)
                   ((= u (- v)) (< v 0))
                   (else (< (abs u) (abs v))))
             #t))
        ((integer? v) #f)
        ((rubi-fractionq u)
         (if (rubi-fractionq v)
             (if (= (rubi-denom u) (rubi-denom v))
                 (rubi-simpler-q (rubi-numer u) (rubi-numer v))
                 (< (rubi-denom u) (rubi-denom v)))
             #t))
        ((rubi-fractionq v) #f)
        ((number? u) (if (number? v) (<= u v) #t))
        ((number? v) #f)
        ((not (pair? u))
         (cond ((pair? v) #t)
               ((and (symbol? u) (symbol? v)) (not (string<? (symbol->string v) (symbol->string u))))
               (else #t)))
        ((not (pair? v)) #f)
        ((equal? (car u) (car v))
         (if (= (length u) (length v))
             (if (= (rubi-leaf-count u) (rubi-leaf-count v))
                 (let loop ((a (cdr u)) (b (cdr v)))
                   (cond ((null? a) #f)
                         ((equal? (car a) (car b)) (loop (cdr a) (cdr b)))
                         (else (rubi-simpler-q (car a) (car b)))))
                 (< (rubi-leaf-count u) (rubi-leaf-count v)))
             (< (length u) (length v))))
        (else (< (rubi-leaf-count u) (rubi-leaf-count v)))))
; SimplerSqrtQ[u,v] (RUBI.S12): Sqrt[u] проще Sqrt[v]; отрицательный v при неотрицательном u - нет, обратное - да;
; иначе числа - по модулю, прочее - по LeafCount. Правила зовут с двумя аргументами (раньше арность 3 - ошибка).
; RUBI.S16: по IUF.m:736-764 (LtQ[v,0] - только числа; Rt[.,2]; целые, рациональные, PosQ, LeafCount;
; при полном равенстве - Not[OrderedQ[{v,u}]], порядок выражений исходника Rubi заменён порядком строк;
; SimplerSqrtQ[u,u] = False).
(define (rubi-simpler-sqrt-q u v &rest more)
  (cond ((and (rubi-ltq v 0) (not (rubi-ltq u 0))) #t)
        ((and (rubi-ltq u 0) (not (rubi-ltq v 0))) #f)
        (else
         (let ((su (rubi-rt u 2)) (sv (rubi-rt v 2)))
           (cond ((integer? su) (if (integer? sv) (< su sv) #t))
                 ((integer? sv) #f)
                 ((rubi-rationalq su) (if (rubi-rationalq sv) (< su sv) #t))
                 ((rubi-rationalq sv) #f)
                 ((rubi-posq u) (if (rubi-posq v) (< (rubi-leaf-count su) (rubi-leaf-count sv)) #t))
                 ((rubi-posq v) #f)
                 ((< (rubi-leaf-count su) (rubi-leaf-count sv)) #t)
                 ((< (rubi-leaf-count sv) (rubi-leaf-count su)) #f)
                 (else (not (or (equal? v u) (string<? (to-string v) (to-string u))))))))))
; Distrib[u,v] (IUF-4.16.1.0.m:4197-4200): u умножить на каждое слагаемое суммы v
(define (rubi-distrib u v)
  (if (rubi-sumq v)
      (cons '+ (map (lambda (t) (list '* u t)) (cdr v)))
      (list '* u v)))
; DistributeDegree[u,m] (IUF-4.16.1.0.m:4263-4270): множители u, каждый в степени m (атом -> u^m, u1^k -> u1^(k m),
; произведение — по множителям, иначе u^m). В действующих правилах — только в закомментированном 1.3.1 #10.
(define (rubi-distribute-degree u m)
  (cond ((not (pair? u)) (list '^ u m))
        ((rubi-powerq u) (list '^ (cadr u) (simplify (list '* (caddr u) m))))
        ((rubi-productq u) (cons '* (map (lambda (f) (rubi-distribute-degree f m)) (cdr u))))
        (else (list '^ u m))))
; MinimumMonomialExponent[u,x]: наименьшая степень x среди одночленов многочлена u
; IUF.m:1398-1402: u - сумма одночленов; берём минимальный показатель x.
; CoefficientList здесь не годится: показатели могут быть символьными (x^n).
(define (rubi-minimum-monomial-exponent u x)
  (let* ((ts (if (rubi-sumq u) (cdr u) (list u)))
         (p0 (and (pair? ts) (rubi-bp-term (car ts) x))))
    (if (not p0)
        0
        (let loop ((rest (cdr ts)) (n (car p0)))
          (if (null? rest)
              n
              (let ((p (rubi-bp-term (car rest) x)))
                (if (and p (rubi-posq (simplify (list '- n (car p)))))
                    (loop (cdr rest) (car p))
                    (loop (cdr rest) n))))))))
; QuadraticProductQ[u,x] (IUF-4.16.1.0.m:1445-1448): NonfreeFactors[u,x] — произведение (не один множитель!), и каждый
; его множитель — Pm^m, Pm — многочлен степени <= 2, m целое (m по умолчанию 1).
(define (rubi-quadratic-product-q u x)
  (let ((nf (rubi-nonfree-factors u x)))
    (and (rubi-productq nf)
         (every? (lambda (f)
                   (let ((pm (if (rubi-powerq f) (cadr f) f))
                         (m (if (rubi-powerq f) (caddr f) 1)))
                     (and (integer? m) (rubi-poly-q pm x) (<= (rubi-expon pm x) 2))))
                 (cdr nf)))))
; Root[poly, k] (корень многочлена по номеру) не поддержан: отказ правила без исключения
(define (rubi-root &rest args) 'rubi-no-rule)
; SumSimplerQ[u,v] (IntegrationUtilityFunctions.m, SumSimplerQ/SumSimplerAuxQ, RUBI.S12): прибавление v к u
; даёт более простую сумму. Рациональные u, v: v = 0 — нет, v > 0 — u < -1, v < 0 — u >= -1;
; иначе SumSimplerAuxQ[Expand[u], Expand[v]]. Раньше было «u — сумма», и SumSimplerQ[m,1] всегда ложь
; (38 правил, 16 из них в 1.1.1).
; RUBI.S15 (строки 774-796 исходника): рациональные - v < 0 даёт u >= -v (было u >= -1); SumSimplerAuxQ
; рекурсивно по First/Rest (слагаемые - как есть: «все v», «какое-либо u» симметричны разбиению), а в базе -
; одинаковые NonnumericFactors и отношение NumericFactor[u]/NumericFactor[v] < -1/2 (или = -1/2 при
; NumericFactor[u] < 0). Раньше в базе было правило рациональных/LeafCount: SumSimplerQ[m-1,1] давал #f.
(define (rubi-sum-simpler-rat-q u v)
  (cond ((equal? v 0) #f)
        ((> v 0) (< u -1))
        (else (>= u (- v)))))
(define (rubi-sum-simpler-aux-q u v)
  (cond ((rubi-sumq v)
         (every? (lambda (t) (or (rubi-rationalq t) (rubi-sum-simpler-aux-q u t))) (cdr v)))
        ((rubi-sumq u)
         (any? (lambda (s) (rubi-sum-simpler-aux-q s v)) (cdr u)))
        (else
         (and (not (equal? v 0))
              (equal? (rubi-nonnumeric-factors u) (rubi-nonnumeric-factors v))
              (let ((nu (rubi-numeric-factor u)) (nv (rubi-numeric-factor v)))
                (and (not (equal? nv 0))
                     (let ((r (/ nu nv)))
                       (or (< r -1/2) (and (= r -1/2) (< nu 0))))))))))
; NumericFactor[u] / NonnumericFactors[u] (строки 1100-1144): вещественный числовой множитель и остальное.
; Сумма: НОД числовых множителей слагаемых (оба отрицательные - минус НОД; ветка ContentFactor при
; LeafCount < 50 даёт то же), нечисловая часть суммы - сумма, делённая на него.
(define (rubi-numeric-factor u)
  (cond ((number? u) u)
        ((not (pair? u)) 1)
        ((equal? (car u) '^)
         (if (and (rubi-rationalq (cadr u)) (rubi-fractionq (caddr u)))
             (if (> (caddr u) 0)
                 (/ 1 (rubi-denom (cadr u)))
                 (/ 1 (rubi-denom (/ 1 (cadr u)))))
             1))
        ((equal? (car u) '*) (apply * (map rubi-numeric-factor (cdr u))))
        ((equal? (car u) '+) (rubi-numeric-factor-sum (cdr u)))
        (else 1)))
(define (rubi-numeric-factor-sum ts)
  (if (null? (cdr ts))
      (rubi-numeric-factor (car ts))
      (let ((m (rubi-numeric-factor (car ts))) (n (rubi-numeric-factor-sum (cdr ts))))
        (if (and (rubi-rationalq m) (rubi-rationalq n))
            (if (and (< m 0) (< n 0)) (- (rubi-gcd (- m) (- n))) (rubi-gcd m n))
            1))))
(define (rubi-nonnumeric-factors u)
  (cond ((number? u) 1)
        ((not (pair? u)) u)
        ((equal? (car u) '^)
         (if (and (rubi-rationalq (cadr u)) (rubi-fractionq (caddr u)))
             (simplify (list '/ u (rubi-numeric-factor u)))
             u))
        ((equal? (car u) '*) (simplify (cons '* (map rubi-nonnumeric-factors (cdr u)))))
        ((equal? (car u) '+)
         (let ((n (rubi-numeric-factor u)))
           (if (or (equal? n 1) (equal? n 0)) u (expand (list '* (list '/ 1 n) u)))))
        (else u)))
(define (rubi-sum-simpler-q u v)
  (if (and (rubi-rationalq u) (rubi-rationalq v))
      (rubi-sum-simpler-rat-q u v)
      (rubi-sum-simpler-aux-q (expand u) (expand v))))
; IntegersQ[a, b, ...]: правила вызывают с несколькими аргументами, внутренние утилиты — со списком
(define (rubi-integers-q &rest l)
  (every? integer? (if (and (pair? l) (null? (cdr l)) (pair? (car l))) (car l) l)))
(define (rubi-atom-q x) (not (pair? x)))
; Неподдержанные специальные функции возвращают метку rubi-no-rule: правая часть с меткой отвергается
; (rubi-tainted?), перебор идёт к следующему правилу. Раньше здесь был error: исключение из глубокого
; стека сопоставителя стоило 150-400 мс (до 25 % бюджета задачи при 5-6 таких правилах).
; Hypergeometric2F1[a,b,c,z], AppellF1[a,b1,b2,c,x,y] — функции CAS (шаг SF.HYP, lib/specfun.lisp): порядок аргументов
; тот же, что в исходнике Rubi; производные и eval-num есть, так что ответ проходит int-check. Иная арность — отказ правила.
(define (rubi-hypergeometric2-f1 &rest args)
  (if (= (length args) 4) (apply hypergeometric-2f1 args) 'rubi-no-rule))
(define (rubi-appell-f1 &rest args)
  (if (= (length args) 6) (apply appell-f1 args) 'rubi-no-rule))
; RUBI.E1: эллиптические интегралы Rubi. Запись исходника (`EllipticF`,
; `EllipticE`, `EllipticPi`) принимает ПАРАМЕТР m = k^2: F(phi|m) = Int_0^phi dt/Sqrt[1 - m Sin[t]^2],
; E(phi|m) = Int_0^phi Sqrt[1 - m Sin[t]^2] dt, Pi(n; phi|m) = Int_0^phi dt/((1 - n Sin[t]^2) Sqrt[1 - m Sin[t]^2]).
; Наши elliptic-f/e/pi (lib/elliptic.lisp) принимают МОДУЛЬ k (проверено: (diff x (elliptic-f x k)) = (1 - k^2 sin^2 x)^(-1/2));
; n в Pi одинаков. Правые части Rubi (файлы правил, имена elliptic-f/elliptic-e/rubi-elliptic-pi) строят ДАННЫЕ с
; параметром m; внутри поиска ответ остаётся «сырым» (m), а перевод m -> k = (sqrt m) делает rubi-ell-convert -
; копией перед int-check и в итоговом ответе (так вложенные ответы не переводятся дважды).
(define (rubi-ell-modulus m)
  (cond ((equal? m 0) 0) ((equal? m 1) 1) (else (simplify (list '^ m 1/2)))))
(define (rubi-ell-convert e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'elliptic-f) (= (length e) 3))
         (list 'elliptic-f (rubi-ell-convert (cadr e)) (rubi-ell-modulus (rubi-ell-convert (caddr e)))))
        ((and (equal? (car e) 'elliptic-e) (= (length e) 3))
         (list 'elliptic-e (rubi-ell-convert (cadr e)) (rubi-ell-modulus (rubi-ell-convert (caddr e)))))
        ((and (equal? (car e) 'elliptic-pi) (= (length e) 4))
         (list 'elliptic-pi (rubi-ell-convert (cadr e)) (rubi-ell-convert (caddr e))
               (rubi-ell-modulus (rubi-ell-convert (car (cdr (cdr (cdr e))))))))
        (else (cons (car e) (map rubi-ell-convert (cdr e))))))
(define (rubi-has-ell? e)
  (and (pair? e)
       (or (equal? (car e) 'elliptic-f) (equal? (car e) 'elliptic-e) (equal? (car e) 'elliptic-pi)
           (any? rubi-has-ell? (cdr e)))))
(define (rubi-elliptic-pi &rest args)
  (if (= (length args) 3) (cons 'elliptic-pi args) 'rubi-no-rule))

; --- RUBI.3: утилиты главы 1.1.1 и общие предикаты ---
; Семантика — по Rubi/IntegrationUtilityFunctions.m. Часть далёких от главы 1.1.1
; имён дана безопасными заглушками (&rest, чтобы не падать по арности): они отсеивают
; правило, а ответ всё равно проходит int-check.

(define (rubi-safe-degree u x) (try (degree u x) (lambda (err) -1)))

; LeafCount: атом — 1, узел — 1 + сумма детей
(define (rubi-leaf-count u)
  (if (not (pair? u))
      1
      (+ 1 (foldl (lambda (a e) (+ a (rubi-leaf-count e))) 0 (cdr u)))))

(define (rubi-head u) (if (pair? u) (car u) u))
; имена исходника Rubi, переписанные движком (rubi-fix-names)
(define (rubi-not-equal a b) (not (equal? a b)))
(define (rubi-part l i) (if (pair? l) (nth l (- i 1)) #f))
; Производная по x. Мост через активную запись (был в 96c69689) убран по замеру карточки: без него
; 191 потеря r213 и контроль 240 дают тот же результат (123/191 и 234/240) — источник на инертных
; головах D не берёт (после активации в FunctionOfTrig/SubstFor путь идёт без производной i-sin).
(define (rubi-diff u x) (diff x u))
(define (rubi-simpler-integrand-q a &rest rest)
  (if (and (pair? rest) (pair? (cdr rest)))
      (rubi-simpler-integrand-q-3 a (car rest) (cadr rest))
      #f))
; RUBI.NORULE: SimplerIntegrandQ[u,v,x] — IUF.m (SimplerIntegrandQ, CancelCommonFactors): «u проще
; интегрировать по x, чем v». Гейт 9.3 #9 (Int[u] = Int[SimplifyIntegrand[u]], если результат проще)
; вызывал заглушку, то есть правило не срабатывало никогда (79 из 91 задачи выборки ch5-7 класса
; rhs-no-rule). Три клаузы исходника: (1) в 0,6 раза меньше листьев после сокращения общих множителей,
; (2) обе — рациональные функции и сумма показателей числителя/знаменателя меньше, (3) иначе #f.
(define (rubi-rest-product u)
  (cond ((null? (cddr u)) 1)
        ((null? (cdddr u)) (caddr u))
        (else (cons '* (cddr u)))))
(define (rubi-rest-sum u)
  (cond ((null? (cddr u)) 0)
        ((null? (cdddr u)) (caddr u))
        (else (cons '+ (cddr u)))))
; DeleteCases[l,x,1,1] — первый структурно равный элемент
(define (rubi-delete-one x l)
  (cond ((null? l) '())
        ((equal? (car l) x) (cdr l))
        (else (cons (car l) (rubi-delete-one x (cdr l))))))
; CancelCommonFactors[u,v] → (u' v'): общие множители сокращены (IUF.m, клаузы по ProductQ/MemberQ)
(define (rubi-cancel-common-factors u v)
  (cond ((rubi-productq u)
         (if (rubi-productq v)
             (if (member? (cadr u) (cdr v))
                 (rubi-cancel-common-factors (rubi-rest-product u) (cons '* (rubi-delete-one (cadr u) (cdr v))))
                 (let ((r (rubi-cancel-common-factors (rubi-rest-product u) v)))
                   (list (* (cadr u) (car r)) (cadr r))))
             (if (member? (cadr u) (cdr (list v)))
                 (list (rubi-rest-product u) 1)
                 (let ((r (rubi-cancel-common-factors (rubi-rest-product u) v)))
                   (list (* (cadr u) (car r)) (cadr r))))))
        ((rubi-productq v)
         (if (member? u (cdr v))
             (list 1 (rubi-rest-product v))
             (let ((r (rubi-cancel-common-factors u (rubi-rest-product v))))
               (list (car r) (* (cadr v) (cadr r))))))
        ((equal? u v) (list 1 1))
        (else (list u v))))
; сумма элементов списка (Apply[Plus, lst])
(define (rubi-sum-list l) (foldl + 0 l))
(define (rubi-simpler-integrand-q-3 u v x)
  (let* ((lst (rubi-cancel-common-factors u v))
         (u1 (car lst))
         (v1 (cadr lst)))
    (cond ((< (* 10 (rubi-leaf-count u1)) (* 6 (rubi-leaf-count v1))) #t)
          ((rubi-rational-function-q u1 x)
           (if (rubi-rational-function-q v1 x)
               (< (rubi-sum-list (rubi-rational-function-exponents u1 x))
                  (rubi-sum-list (rubi-rational-function-exponents v1 x)))
               #t))
          (else #f))))
(define (rubi-member-q lst x) (member? x lst))
(define (rubi-independent-q u x) (rubi-freeq u x))
; Divides[y,u,x] — IUF.m:7442: u/y свободно от x → частное, иначе #f
(define (rubi-divides y u x)
  (let ((v (try (simplify (list '/ u y)) (lambda (err) #f))))
    (if (and v (rubi-freeq v x)) v #f)))
; PerfectSquareQ[u] (IUF-4.16.1.0.m:662-671): рациональное u > 0 с рациональным корнем; степень — чётный показатель;
; произведение — каждый множитель; сумма — после Simplify не сумма и PerfectSquareQ; иначе ложь.
(define (rubi-perfect-square-q u)
  (cond ((rubi-rationalq1 u)
         (let ((r (rubi-num-canon u)))
           (and (> r 0)
                (try (and (integer? (sqrt (numer r))) (integer? (sqrt (denom r)))) (lambda (err) #f)))))
        ((rubi-powerq u) (and (integer? (caddr u)) (even? (caddr u))))
        ((rubi-productq u) (every? rubi-perfect-square-q (cdr u)))
        ((rubi-sumq u)
         (let ((s (simplify u)))
           (and (not (rubi-sumq s)) (rubi-perfect-square-q s))))
        (else #f)))
(define (rubi-odd-q u) (and (integer? u) (not (even? u))))

; RUBI.UTIL.2: HalfIntegerQ[u__] (IUF.m:79-80) — КАЖДЫЙ аргумент полуцелое (Rational со знаменателем 2).
; Было (a b) = «a-b = 1/2» — другой предикат: правила 5.1.3/5.1.4/7.1.3/7.1.4 зовут HalfIntegerQ[p, q]
; и получали не то, что в Rubi.
(define (rubi-half-integer-q1 u)
  (and (equal? (type-of u) 'rational) (equal? (denom u) 2)))
(define (rubi-half-integer-q &rest l) (every? rubi-half-integer-q1 l))
; IUF.m:113-114: FractionOrNegativeQ[u__] — каждый аргумент дробь или отрицательное целое.
(define (rubi-fraction-or-negative-q1 u)
  (or (rubi-fractionq1 u) (and (integer? u) (< u 0))))
(define (rubi-fraction-or-negative-q &rest l) (every? rubi-fraction-or-negative-q1 l))

; Bинoмиальные/квадратичные формы (по степени многочлена)
; RUBI.S12: по структуре (IntegrationUtilityFunctions.m, BinomialParts/TrinomialParts/MonomialQ), а не по
; степени многочлена: BinomialQ - a + b*x^n либо b*x^n (n != 0, a, b, n свободны от x), TrinomialQ -
; a + b*x^n + c*x^(2n), MonomialQ - c*x^n. Раньше BinomialQ = «степень 1», MonomialQ = тавтология.
; Слагаемое -> (степень . коэффициент) со степенью-выражением, свободным от x; иначе #f.
(define (rubi-bp-term t x)
  (cond ((not (contains-sym? t x)) (cons 0 t))
        ((equal? t x) (cons 1 1))
        ((and (pair? t) (equal? (car t) '^) (equal? (cadr t) x) (not (contains-sym? (caddr t) x)))
         (cons (caddr t) 1))
        ((and (pair? t) (equal? (car t) '*))
         (let loop ((fs (cdr t)) (n 0) (c '()))
           (cond ((null? fs) (cons n (cond ((null? c) 1) ((null? (cdr c)) (car c)) (else (cons '* (reverse c))))))
                 ((not (contains-sym? (car fs) x)) (loop (cdr fs) n (cons (car fs) c)))
                 (else (let ((p (rubi-bp-term (car fs) x)))
                         (if p (loop (cdr fs) (simplify (list '+ n (car p))) (if (equal? (cdr p) 1) c (cons (cdr p) c))) #f))))))
        (else #f)))
; сумма -> список (степень . коэффициент) со слиянием равных степеней; #f, если слагаемое не c*x^n
; слагаемые u: вложенные суммы и произведение «свободные множители * сумма» (BinomialParts: ProductQ
; со свободным First) раскрываются в слагаемые
(define (rubi-bp-flatten t x)
  (cond ((rubi-sumq t) (append-map (lambda (s) (rubi-bp-flatten s x)) (cdr t)))
        ((and (rubi-productq t) (contains-sym? t x))
         (let ((xf (filter (lambda (f) (contains-sym? f x)) (cdr t))))
           (if (and (equal? (length xf) 1) (rubi-sumq (car xf)))
               (let ((free (filter (lambda (f) (not (contains-sym? f x))) (cdr t))))
                 (append-map (lambda (s) (rubi-bp-flatten (cons '* (cons s free)) x)) (cdr (car xf))))
               (list t))))
        (else (list t))))
(define (rubi-bp-terms u x)
  (let loop ((ts (rubi-bp-flatten u x)) (acc '()))
    (if (null? ts)
        acc
        (let ((p (rubi-bp-term (car ts) x)))
          (and p
               (let ((hit (assoc-by-equal (car p) acc)))
                 (loop (cdr ts)
                       (if hit
                           (map (lambda (q) (if (equal? (car q) (car p)) (cons (car q) (simplify (list '+ (cdr q) (cdr p)))) q)) acc)
                           (append acc (list p))))))))))
(define (assoc-by-equal k l)
  (cond ((null? l) #f) ((equal? (car (car l)) k) (car l)) (else (assoc-by-equal k (cdr l)))))
; BinomialParts: (a b n) или #f
; RUBI.S16: BinomialParts/TrinomialParts начинаются с PolynomialQ[u,x] -> Exponent/Coefficient по раскрытому u
; (IUF.m:851-860): (a + b x)(a - b x) - двучлен a^2 - b^2 x^2. Структурный разбор - только если u не многочлен
; или раскрытие ничего не дало.
(define (rubi-bp-terms-poly u x)
  (or (rubi-bp-terms u x)
      (and (pair? u) (not (rubi-sumq u)) (rubi-poly-q-struct u x)
           (let ((w (rubi-expand-cached u)))
             (and (not (equal? w u)) (rubi-bp-terms w x))))))
(define (rubi-binomial-parts u x)
  (let ((ts (rubi-bp-terms-poly u x)))
    (and ts (pair? ts)
         (let ((consts (filter (lambda (p) (equal? (car p) 0)) ts))
               (vars (filter (lambda (p) (not (equal? (car p) 0))) ts)))
           (and (equal? (length vars) 1)
                (list (if (null? consts) 0 (cdr (car consts))) (cdr (car vars)) (car (car vars))))))))
; TrinomialParts: (a b c n) или #f; a может отсутствовать (0), b и c обязательны
(define (rubi-trinomial-parts u x)
  (let ((ts (rubi-bp-terms-poly u x)))
    (and ts (pair? ts)
         (let ((consts (filter (lambda (p) (equal? (car p) 0)) ts))
               (vars (filter (lambda (p) (not (equal? (car p) 0))) ts)))
           (and (equal? (length vars) 2)
                (let* ((p1 (car vars)) (p2 (cadr vars))
                       (lo (if (rubi-eqq (list '- (list '* 2 (car p1)) (car p2)) 0) p1 p2))
                       (hi (if (equal? lo p1) p2 p1)))
                  (and (rubi-eqq (list '- (list '* 2 (car lo)) (car hi)) 0)
                       (list (if (null? consts) 0 (cdr (car consts))) (cdr lo) (cdr hi) (car lo)))))))))
; RUBI.UTIL.2: BinomialQ[u,x] и BinomialQ[u,x,n] (IUF.m, BinomialParts: (a b n)): третья форма требует
; степень ровно n — её зовёт 1.4.1 #67 (BinomialQ[v, x, 2]); раньше вызов падал с ошибкой арности.
(define (rubi-binomial-q u x &rest n)
  (let ((parts (rubi-binomial-parts u x)))
    (and parts (or (null? n) (equal? (nth parts 2) (car n))))))
; RUBI.S16: QuadraticQ = PolyQ[u,x,2] && Not[Coefficient[u,x,0]===0 && Coefficient[u,x,1]===0] (IUF.m:1380-1383):
; одночлен a x^2 - не квадратный трёхчлен. Раньше - только степень 2.
(define (rubi-quadratic-q u x)
  (if (rubi-list-arg? u x)
      (not (any? (lambda (v) (not (rubi-quadratic-q v x))) u))
      (and (rubi-poly-q u x 2)
           (not (and (equal? (rubi-coefficient u x 0) 0) (equal? (rubi-coefficient u x 1) 0))))))
; RUBI.S16: TrinomialQ (IUF.m:568-571) - ещё Not[QuadraticQ[u,x]] и Not[MatchQ[u, w^2 /; BinomialQ[w,x]]]
(define (rubi-trinomial-q u x)
  (and (rubi-trinomial-parts u x)
       (not (rubi-quadratic-q u x))
       (not (and (rubi-powerq u) (equal? (caddr u) 2) (rubi-binomial-q (cadr u) x)))))
; Match-предикаты (IUF.m:1419-1475) - MatchQ по образцу, без распределения и раскрытия: слагаемые суммы
; (x-свободные склеиваются в a_.), x-зависимые - ровно вида c*x^k. Раньше BinomialMatchQ = BinomialQ,
; QuadraticMatchQ = «многочлен степени 2» ((x+1)^2 проходил, c*(a+b*x) - двучлен).
(define (rubi-match-xterms u x)
  (let loop ((ts (if (rubi-sumq u) (cdr u) (list u))) (acc '()))
    (cond ((null? ts) (reverse acc))
          ((not (contains-sym? (car ts) x)) (loop (cdr ts) acc))
          (else (let ((p (rubi-bp-term (car ts) x)))
                  (and p (loop (cdr ts) (cons p acc))))))))
(define (rubi-binomial-match-q u x)
  (let ((ps (rubi-match-xterms u x)))
    (and ps (= (length ps) 1) #t)))
(define (rubi-quadratic-match-q u x)
  (let ((ps (rubi-match-xterms u x)))
    (and ps (pair? ps) (<= (length ps) 2)
         (every? (lambda (p) (or (equal? (car p) 1) (equal? (car p) 2))) ps)
         (any? (lambda (p) (equal? (car p) 2)) ps))))
(define (rubi-trinomial-match-q u x)
  (let ((ps (rubi-match-xterms u x)))
    (and ps (= (length ps) 2)
         (or (rubi-eqq (list '- (car (cadr ps)) (list '* 2 (car (car ps)))) 0)
             (rubi-eqq (list '- (car (car ps)) (list '* 2 (car (cadr ps)))) 0)))))
; BinomialDegree[u,x] = n из BinomialParts; не двучлен - 0 (Rubi бросил бы ошибку)
(define (rubi-binomial-degree u x)
  (let ((p (rubi-binomial-parts u x))) (if p (nth p 2) 0)))
(define (rubi-monomial-q u x)
  (let ((p (and (contains-sym? u x) (rubi-bp-term u x))))
    (and p (not (equal? (car p) 0)) #t)))
(define (rubi-discriminant a b c) (list '- (list '^ b 2) (list '* 4 a c)))
; PowerOfLinearQ[u,x] / PowerOfLinearMatchQ[u,x]: u = (<линейное>)^m. Пара Q/MatchQ различается так же,
; как GeneralizedBinomialQ/GeneralizedBinomialMatchQ: Q — по LinearQ (степень 1), MatchQ — по образцу
; a+b*x (IUF.m:1373-1376 и 1419-1423; определения PowerOfLinear* в зеркале IUF.m отсутствуют — выведены
; из использования: 2.1 #17/18, 2.3 #8/9/10, 2.3 #38). Раньше обе были «MatchQ», и F^u или 2*(1+x)^u
; попадали в PowerOfLinear*.
; RUBI.LOST.UTILS: определения есть в версии 4.16.1.0 источника (в IUF.m master их нет), перенесены по ней.
; FactorSquareFree = sqfree.
; PowerOfLinearQ[u_^m_., x] (IUF-4.16.1.0.m:1459-1460): m свободно от x, u — многочлен; целое m — бесквадратная
; форма u есть w^n (n свободно от x, w линейно; одиночный множитель, не произведение), иначе LinearQ[u,x].
(define (rubi-power-of-linear-q a x)
  (let ((u (if (rubi-powerq a) (cadr a) a))
        (m (if (rubi-powerq a) (caddr a) 1)))
    (and (rubi-freeq m x)
         (rubi-polynomialq u x)
         (if (integer? m)
             (let* ((f (sqfree u))
                    (w (if (rubi-powerq f) (cadr f) f))
                    (n (if (rubi-powerq f) (caddr f) 1)))
               (and (rubi-freeq n x) (rubi-linearq w x)))
             (rubi-linearq u x)))))
; PowerOfLinearMatchQ[u,x] (IUF-4.16.1.0.m:1552-1555): список — каждый элемент; иначе u соответствует (a_.+b_.*x)^m_.
; со свободными a, b, m (u — не степень: m = 1, u = a+b x).
(define (rubi-power-of-linear-match-q u x)
  (if (rubi-list-arg? u x)
      (every? (lambda (e) (rubi-power-of-linear-match-q e x)) u)
      (if (rubi-powerq u)
          (and (rubi-freeq (caddr u) x) (rubi-linear-match-q (cadr u) x))
          (rubi-linear-match-q u x))))
(define (rubi-expand-expression u x) (simplify (expand u)))

; --- Expand[u, x] — двухаргументный (источник: Expand[expr, patt]) --------------------------------
; Места вызова в источнике: 4.1.1.1 (a+b sin)^n.m:4 — Expand[(1 - x^2)^((n - 1)/2), x];
; 4.1.7 (d trig)^m (a+b (c sin)^n)^p.m:63; 4.3.1.3 (d sin)^m (a+b tan)^n.m:5;
; 2.3 Miscellaneous exponentials.m:63 и :72. (Проверка сканером по всем .m: Expand[ с запятой верхнего
; уровня — ровно эти 5; похожие RationalFunctionExpand/ExpandTrigExpand — другие функции.)
; Семантика источника: раскрываются ТОЛЬКО те произведения и целые положительные степени, которые
; содержат patt; множители и слагаемые, свободные от x, остаются свёрнутыми:
;   Expand[(a + b)^2*(1 + x)^2, x] = (a + b)^2 + 2*(a + b)^2*x + (a + b)^2*x^2,
; а не раскрытое (a+b)^2 (форма коэффициентов в порте решающая). Отрицательные и дробные степени
; не раскрываются — знаменатели Expand не трогает; функции (sin, log, …) считаются атомами.
(define (rubi-expand-in u x)
  (cond ((not (contains-sym? u x)) u)                                  ; x-свободное — как есть
        ; вычитание и деление приводим к канонической форме (+ и *): сумму с головой - сумма-предикат
        ; не узнаёт, а Expand раскрывает и числитель дроби (знаменатель при этом не трогается)
        ((and (pair? u) (member? (car u) '(- /)))
         (let ((v (try (simplify u) (lambda (err) u))))
           (if (equal? v u) u (rubi-expand-in v x))))
        ((rubi-sumq u)                                                 ; сумма — по слагаемым
         (simplify (cons '+ (map (lambda (t) (rubi-expand-in t x)) (cdr u)))))
        ((rubi-productq u) (rubi-expand-in-product (cdr u) x))
        ((and (pair? u) (equal? (car u) '^) (integer? (caddr u)) (> (caddr u) 0))
         (rubi-expand-in-power (cadr u) (caddr u) x))
        (else u)))

; произведение: множители без x собираются в один свёрнутый множитель, произведение множителей с x
; раскрывается по слагаемым (свёрнутые коэффициенты перемножаются как атомы), затем свёрнутый
; множитель распределяется по слагаемым — как Expand
(define (rubi-expand-in-product fs x)
  (let loop ((l fs) (free 1) (acc 1))
    (cond ((null? l) (rubi-expand-in-mul free acc))
          ((contains-sym? (car l) x)
           (loop (cdr l) free (rubi-expand-in-mul acc (rubi-expand-in (car l) x))))
          (else (loop (cdr l) (simplify (list '* free (car l))) acc)))))

; (сумма)^n при целом n > 0 — обычное раскрытие (как Expand); иначе степень остаётся
(define (rubi-expand-in-power base n x)
  (let ((b (rubi-expand-in base x)))
    (if (rubi-sumq b)
        (let loop ((k 1) (acc b))
          (if (>= k n) acc (loop (+ k 1) (rubi-expand-in-mul acc b))))
        (simplify (list '^ b n)))))

; произведение двух уже раскрытых выражений: распределение по слагаемым + свёртка подобных
(define (rubi-expand-in-mul a b)
  (let ((as (if (rubi-sumq a) (cdr a) (list a)))
        (bs (if (rubi-sumq b) (cdr b) (list b))))
    (if (and (null? (cdr as)) (null? (cdr bs)))
        (simplify (list '* a b))
        (simplify (cons '+
                        (let loop ((l as) (acc '()))
                          (if (null? l)
                              (reverse acc)
                              (loop (cdr l)
                                    (let inner ((m bs) (a2 acc))
                                      (if (null? m)
                                          a2
                                          (inner (cdr m)
                                                 (cons (simplify (list '* (car l) (car m))) a2))))))))))))


; Слагаемое -> (степень . коэффициент), если это c*x^k (c не содержит x); иначе #f
(define (rubi-split-x-term t x)
  (cond ((not (contains-sym? t x)) (cons 0 t))
        ((equal? t x) (cons 1 1))
        ((and (pair? t) (equal? (car t) '^) (equal? (cadr t) x) (integer? (caddr t)))
         (cons (caddr t) 1))
        ((and (pair? t) (equal? (car t) '*))
         (let loop ((fs (cdr t)) (k 0) (rest '()))
           (cond ((null? fs)
                  (cons k (cond ((null? rest) 1)
                                ((null? (cdr rest)) (car rest))
                                (else (cons '* rest)))))
                 ((and (pair? (car fs)) (equal? (car (car fs)) '^)
                       (equal? (car (cdr (car fs))) x) (integer? (car (cdr (cdr (car fs))))))
                  (loop (cdr fs) (+ k (car (cdr (cdr (car fs))))) rest))
                 ((equal? (car fs) x) (loop (cdr fs) (+ k 1) rest))
                 (else (loop (cdr fs) k (cons (car fs) rest))))))
        (else (cons 0 t))))

; CoefficientList по x с произвольными (символьными) коэффициентами.
; expand дорог на больших выражениях, а один и тот же Px спрашивают разные предикаты — кэшируем
; результат на время одного rubi-integrate.
(define *rubi-expand-cache* (make-hash))
(define (rubi-expand-cached e)
  (let ((hit (hash-ref *rubi-expand-cache* e #f)))
    (if hit
        (cdr hit)
        (let ((v (expand e)))
          (hash-set! *rubi-expand-cache* e (cons #t v))
          v))))

(define (rubi-coefficient-list u x)
  (let* ((e (rubi-expand-cached u))
         (ts (if (rubi-sumq e) (cdr e) (list e)))
         (pairs (filter (lambda (p) p) (map (lambda (t) (rubi-split-x-term t x)) ts)))
         (mx (foldl (lambda (m p) (if (> (car p) m) (car p) m)) 0 pairs)))
    (let loop ((k 0) (acc '()))
      (if (> k mx)
          (reverse acc)
          (let ((cs (map cdr (filter (lambda (p) (equal? (car p) k)) pairs))))
            (loop (+ k 1)
                  (cons (cond ((null? cs) 0)
                              ((null? (cdr cs)) (car cs))
                              (else (simplify (cons '+ cs))))
                        acc)))))))

(define (rubi-expand-linear-product v u a b x)
  (let* ((uu (expand (subst (list (list x (list '/ (list '- x a) b))) u)))
         (lst (rubi-coefficient-list uu x))
         (base (list '+ a (list '* b x)))
         (terms
          (let loop ((k 0) (ls lst) (acc '()))
            (if (null? ls)
                (reverse acc)
                (let ((c (car ls)))
                  (loop (+ k 1) (cdr ls)
                        (if (and (number? c) (equal? c 0))
                            acc
                            (cons (simplify (list '* v c (list '^ base k))) acc))))))))
    (cond ((null? terms) v)
          ((null? (cdr terms)) (car terms))
          (else (cons '+ terms)))))
; NormalizePowerOfLinear[u,x] (IUF-4.16.1.0.m:2324-2328): v = FactorSquareFree[u]; v = w^n с линейным w и n, свободным
; от x -> ExpandToSum[w,x]^n, иначе ExpandToSum[v,x].
(define (rubi-normalize-power-of-linear u x)
  (let ((v (sqfree u)))
    (if (and (rubi-powerq v) (rubi-linearq (cadr v) x) (rubi-freeq (caddr v) x))
        (list '^ (rubi-expand-to-sum (cadr v) x) (caddr v))
        (rubi-expand-to-sum v x))))
; IUF.m:1988-1992: NormalizeIntegrand = NLTS[NormalizeIntegrandAux[u,x]];
; если форма не изменилась, возвращаем исходное u.
(define (rubi-normalize-integrand u x)
  (let ((v (rubi-normalize-lead-term-signs (rubi-normalize-integrand-aux u x))))
    (if (equal? v (rubi-normalize-lead-term-signs u)) u v)))

; IUF.m:1999-2004: суммы нормализуются по слагаемым, произведения - по множителям;
; иначе NormalizeIntegrandFactor применяется к MergeMonomials[u,x].
(define (rubi-normalize-integrand-aux u x)
  (cond ((rubi-sumq u)
         (cons '+ (map (lambda (t) (rubi-normalize-integrand-aux t x)) (cdr u))))
        ((rubi-productq (rubi-merge-monomials u x))
         (let ((v (rubi-merge-monomials u x)))
           (cons '* (map (lambda (f) (rubi-normalize-integrand-factor f x)) (cdr v)))))
        (else (rubi-normalize-integrand-factor (rubi-merge-monomials u x) x))))

; IUF.m:2007-2022: для целой степени суммы одночленов выносим минимальную
; степень x: (a*x^n+b*x^n)^p -> x^(n*p)*(a+b)^p. Это и есть шаг, который
; приводит 1/(a*x^n+b*x^n) к форме 1/(x^n*(a+b)) для правил 1.1.3.2.
(define (rubi-normalize-integrand-factor u x)
  (if (and (rubi-powerq u) (not (contains-sym? (caddr u) x)))
      (let* ((bas (rubi-normalize-integrand-factor-base (cadr u) x))
             (deg (caddr u)))
        (if (and (integer? deg) (rubi-sumq bas)
                 (every? (lambda (t) (rubi-monomial-q t x)) (cdr bas)))
            (let* ((min (rubi-minimum-monomial-exponent bas x))
                   (base (cons '+ (map (lambda (t) (simplify (list '/ t (list '^ x min)))) (cdr bas)))))
              (simplify (list '* (list '^ x (simplify (list '* min deg)))
                              (list '^ base deg))))
            (simplify (list '^ bas deg))))
      (if (and (rubi-powerq u) (not (contains-sym? (cadr u) x)))
          (simplify (list '^ (cadr u) (rubi-normalize-integrand-factor-base (caddr u) x)))
          (let ((bas (rubi-normalize-integrand-factor-base u x)))
            (if (and (rubi-sumq bas)
                     (every? (lambda (t) (rubi-monomial-q t x)) (cdr bas)))
                (let ((min (rubi-minimum-monomial-exponent bas x)))
                  (simplify (list '* (list '^ x min)
                                  (cons '+ (map (lambda (t) (simplify (list '/ t (list '^ x min)))) (cdr bas))))))
                bas)))))

; Признак нецелой (дробной) степени в выражении: TogetherSimplify источника (IUF.m:2178-2182) приводит
; к общему знаменателю и дробные степени; для сумм без них вместе с factor ничего не меняется, а factor дорог.
(define (rubi-frac-power-in? u)
  (cond ((not (pair? u)) #f)
        ((and (equal? (car u) '^) (= (length u) 3) (number? (caddr u)) (not (integer? (caddr u)))) #t)
        (else (any? rubi-frac-power-in? (cdr u)))))

; IUF.m:2025-2048: подготовка основания степени к вынесению общего x^min.
(define (rubi-normalize-integrand-factor-base u x)
  (cond ((rubi-binomial-q u x)
         (if (rubi-binomial-match-q u x) u (rubi-expand-to-sum u x)))
        ((rubi-trinomial-q u x)
         (if (rubi-trinomial-match-q u x) u (rubi-expand-to-sum u x)))
        ((rubi-productq u)
         (cons '* (map (lambda (f) (rubi-normalize-integrand-factor f x)) (cdr u))))
        ((and (rubi-polynomialq u x) (<= (rubi-exponent u x) 4))
         (rubi-expand-to-sum u x))
        ((rubi-sumq u)
         ; IUF.m:2043-2047: v = TogetherSimplify[u]; если v снова сумма, или множитель, свободный от x,
         ; умножается на сумму, или форма выросла больше чем на 2 листа — UnifySum[u,x]; иначе рекурсия по v.
         ; IUF.m:2044-2047: v = TogetherSimplify[u]; порог роста LeafCount[v] <= LeafCount[u]+2
         ; (в rubi-together-simplify он строже — только меньше; для суммы под корнем 674 together
         ; даёт ту же длину 25 и терялся, а Simplify источника дробь сохраняет).
         (let* ((w (try (together (simplify (together u))) (lambda (err) u)))
                ; IUF.m:2178-2182 TogetherSimplify: Together источника приводит и дробные степени к общему
                ; знаменателю (сумма (1+x²)^(-5/2)·(1 − 10x² + 5x⁴) → B^(-5/2)·Σ; 4.7.5 #58 для cos x/Cos 5x);
                ; together порта такие степени не собирает — factor даёт ту же сводку.
                (w (if (and (equal? w u) (rubi-frac-power-in? u))
                        (try (factor u) (lambda (err) u))
                        w))
                ; RUBI-16: плоская форма входа (Flat источника) даёт меньший LeafCount, чем прежняя
                ; перегруппированная запись, и порт-`together` без Simplify источника оставляет знаменатель
                ; неразложенным (LeafCount[v] > LeafCount[u]+2); `factor` возвращает форму с меньшим LeafCount.
                (w2 (if (<= (rubi-leaf-count w) (+ (rubi-leaf-count u) 2))
                        w
                        (let ((wf (try (factor w) (lambda (err) w))))
                          (if (< (rubi-leaf-count wf) (rubi-leaf-count w)) wf w))))
                (v (if (<= (rubi-leaf-count w2) (+ (rubi-leaf-count u) 2)) w2 u)))
           (if (or (rubi-sumq v)
                   (and (rubi-productq v)
                        (any? (lambda (f) (and (rubi-powerq f) (= (length f) 3)
                                               (equal? (cadr f) x) (not (contains-sym? (caddr f) x))))
                              (cdr v))
                        (any? (lambda (f) (rubi-sumq f)) (cdr v)))
                   (> (rubi-leaf-count v) (+ (rubi-leaf-count u) 2)))
               (rubi-unify-sum u x)
               (rubi-normalize-integrand-factor-base v x))))
        ; IUF.m:2048: последняя ветвь NormalizeIntegrandFactorBase — Map[NormalizeIntegrandFactor[#,x]&, u];
        ; без неё SimplifyIntegrand не заходил внутрь аргументов функций (sinh(b/d + ... x) оставался
        ; суммой из трёх слагаемых и правила 4.1.10 #2 с линейным аргументом e+f*x не срабатывали).
        (else (if (pair? u)
                  (cons (car u) (map (lambda (a) (rubi-normalize-integrand-factor a x)) (cdr u)))
                  u))))

; IUF.m:2135-2142: у степени с x-свободным показателем Simplify-им показатель.
(define (rubi-merge-monomials u x)
  (if (and (rubi-powerq u) (not (contains-sym? (caddr u) x)))
      (let ((e (simplify (caddr u))))
        (if (equal? e (caddr u)) u (simplify (list '^ (cadr u) e))))
      u))

; Content многочлена по x: НОД целых коэффициентов (со знаком плюс)
(define (rubi-content u x)
  (if (rubi-polynomialq u x)
      (let ((d (rubi-safe-degree u x)))
        (if (< d 0)
            1
            (let loop ((k 0) (g 0))
              (if (> k d)
                  (if (< g 0) (- g) g)
                  (let ((c (try (coeff u x k) (lambda (err) 0))))
                    (loop (+ k 1) (if (integer? c) (gcd g c) g)))))))
      1))

; Функции от тригонометрии/логарифма
(define (rubi-trig-heads)
  '(sin cos tan cot sec csc sinh cosh tanh coth sech csch))
; FunctionOfTrig[u,x] — IUF.m:4365-4392: u — функция от тригонометрии линейного аргумента; возвращается
; этот аргумент v, иначе False. Для гиперболической головы аргумент берётся как I*v (4384), при
; нескольких головах аргументы должны быть пропорциональны (4377-4380: a*d-b*c=0 и RationalQ[b/d]).
; Раньше здесь стояла проверка «голова из шести» (True/#f): правила 4.7.5 #21/#22/#47/#48/#58/#67/#70/#72
; строили (tan v) из #t и падали — в журнале отказов 4.7.5 шло как rubi-no-rule.
(define (rubi-function-of-trig u x)
  ; IUF.m:4366: FunctionOfTrig[u,x] := FunctionOfTrig[ActivateTrig[u], Null, x] — инертная запись
  ; (i-sin…i-csc) переводится в активную до разбора (4.7.5 #71 ищет FunctionOfTrig от инертного u).
  (let* ((u (if (rubi-inert-head-present? u) (rubi-activate-trig u) u))
         (w (rubi-function-of-trig-v u 'null x)))
    (and w (if (equal? w 'null) #f w))))
(define (rubi-function-of-trig-v u v x)
  (cond ((not (pair? u)) (if (equal? u x) #f v))
        ((and (member? (car u) (rubi-trig-heads)) (null? (cddr u)) (rubi-linearq (cadr u) x))
         (let ((arg (if (member? (car u) (rubi-hyperbolic-heads))
                        (list '* '%i (cadr u))
                        (cadr u))))
           (cond ((equal? v 'null) arg)
                 ((equal? v arg) v)
                 (else (rubi-linear-arg-match v arg x)))))
        ((equal? (car u) 'integrate) #f)
        (else (let loop ((ts (cdr u)) (w v))
                (cond ((null? ts) w)
                      (else (let ((r (rubi-function-of-trig-v (car ts) w x)))
                              (and r (loop (cdr ts) r)))))))))
; IUF.m:4377-4380: v = a+b*x, arg = c+d*x, EqQ[a*d-b*c,0] и RationalQ[b/d] -> a/Numerator[b/d]+b*x/Numerator[b/d]; иначе #f.
(define (rubi-linear-arg-match v arg x)
  (try (let* ((a (coeff v x 0)) (b (coeff v x 1))
              (c (coeff arg x 0)) (d (coeff arg x 1))
              (r (and (not (equal? d 0)) (simplify (/ b d)))))
         (and r (rubi-rationalq r) (equal? 0 (simplify (- (* a d) (* b c))))
              (let ((nu (rubi-numer r)))
                (simplify (list '+ (list '/ a nu) (list '/ (list '* b x) nu))))))
       (lambda (err) #f)))
; AlgebraicTrigFunctionQ[u,x] — IUF.m:4396-4407: атом (в том числе голый x) -> True; тригонометрическая
; или гиперболическая голова с линейным аргументом -> True; степень со свободным от x показателем ->
; по основанию; произведение/сумма -> все части; иначе (log, exp, …) -> False.
; Запись порта: Times/Plus исходника — это также головы / и - (a/b и a-b — отдельные головы).
(define (rubi-algebraic-trig-function-q u x)
  (cond ((not (pair? u)) #t)
        ((and (member? (car u) (rubi-trig-heads)) (rubi-linearq (cadr u) x)) #t)
        ((and (rubi-powerq u) (rubi-freeq (caddr u) x)) (rubi-algebraic-trig-function-q (cadr u) x))
        ; sqrt — это Power[..., 1/2] источника (порт держит голову sqrt до нормализации)
        ((and (equal? (car u) 'sqrt) (= (length u) 2)) (rubi-algebraic-trig-function-q (cadr u) x))
        ((or (rubi-sumq u) (rubi-productq u) (equal? (car u) '/) (equal? (car u) '-))
         (every? (lambda (e) (rubi-algebraic-trig-function-q e x)) (cdr u)))
        (else #f)))
; FunctionOfLog[u,x] — IUF.m:4944-4968: u эквивалентно f(Log[a*x^n]) -> список {f(x), a*x^n, n}, иначе #f.
; Раньше была заглушка «голова u — log» (и возвращала #t, а не список).
(define (rubi-function-of-log u x)
  (let ((lst (rubi-function-of-log4 u #f #f x)))
    (and lst (cadr lst) lst)))
; IUF.m:4952-4968: {u,v,n} для атома не x (v, n — накопленные a*x^n и n); Calculus -> #f;
; LogQ[u] с BinomialParts[u[[1]]] = {0, b, n} -> {x, u[[1]], n} (если v не задан или u[[1]] === v);
; иначе Map по аргументам с накоплением v, n (любой #f -> #f).
(define (rubi-function-of-log4 u v n x)
  (cond ((not (pair? u)) (if (equal? u x) #f (list u v n)))
        ((rubi-calculus-q u) #f)
        (else
         (let ((lst (and (equal? (car u) 'log) (= (length u) 2) (rubi-binomial-parts (cadr u) x))))
           (if (and lst (rubi-eqq (car lst) 0))
               (if (or (not v) (equal? (cadr u) v))
                   (list x (cadr u) (caddr lst))
                   #f)
               (let loop ((ts (cdr u)) (acc '()) (v v) (n n))
                 (if (null? ts)
                     (list (cons (car u) (reverse acc)) v n)
                     (let ((r (rubi-function-of-log4 (car ts) v n x)))
                       (and r (loop (cdr ts) (cons (car r) acc) (cadr r) (caddr r)))))))))))
; InverseFunctionQ[u] — IUF.m:303-304: LogQ || (InverseTrigQ && Length[u] <= 1) || InverseHyperbolicQ
; || Head === Mods || Head === PolyLog. Головы порта: log — LogQ; asin/acos/atan/acot/asec/acsc —
; InverseTrigQ (в исходнике ещё ArcSin/ArcCos/ArcTan/ArcCot/ArcSec/ArcCsc; ограничение Length[u] <= 1 —
; для одноаргументного ArcTan, у которого в исходнике Rubi есть форма с двумя аргументами);
; asinh…acsch — InverseHyperbolicQ (IUF.m:265-266, $InverseHyperbolicFunctions — ОБРАТНЫЕ гиперболические,
; не sinh…csch); Mods/PolyLog в порте — mods/polylog.
(define (rubi-inverse-function-q u)
  (and (pair? u)
       (or (equal? (car u) 'log)
           (and (member? (car u) '(asin acos atan acot asec acsc)) (<= (length (cdr u)) 1))
           (member? (car u) '(asinh acosh atanh acoth asech acsch))
           (equal? (car u) 'mods)
           (equal? (car u) 'polylog))))
; InverseFunctionFreeQ[u,x] — IUF.m:317-322: атом — True; голова обратной функции / CalculusQ /
; Hypergeometric2F1 / AppellF1 — FreeQ[u,x]; иначе рекурсия по аргументам.
; До RUBI.CH567.1 здесь проверялась только голова верхнего узла: (x*asin(x)) давало True, а asin(a) — False,
; хотя в исходнике наоборот; утилита стоит в условиях 71 правила глав 5-7.
(define (rubi-inverse-function-free-q u x)
  (cond ; метки отказа Int в порте — атомы (в источнике это Unintegrable[...,x]/Int[...,x],
        ; CalculusQ и FreeQ[x] дают False): не считать их свободными от x
        ((member? u '(unintegrable unknown rubi-no-rule rubi-eval-error)) #f)
        ((not (pair? u)) #t)
        ((or (rubi-inverse-function-q u) (rubi-calculus-q u)
             (equal? (car u) 'hypergeometric-2f1) (equal? (car u) 'appell-f1))
         (rubi-freeq u x))
        (else (every? (lambda (a) (rubi-inverse-function-free-q a x)) (cdr u)))))
; RUBI.FF.2: AlgebraicFunctionQ[u, x, flag_:False] — исходник Rubi, IntegrationUtilityFunctions.m:1681-1694:
; атом или свободное от x → True; степень с рациональным показателем (при flag — с показателем, свободным
; от x) → рекурсия по основанию; произведение/сумма (и список) → все части; иначе (atanh, log, exp, sin, …) → False.
; Запись порта: Times/Plus исходника — это также головы / , - (a/b и a-b в языке — отдельные головы),
; а Power[u, 1/2] — голова sqrt; смысл проверки от этого не меняется.
; До шага стояла заглушка «не log/exp/тригонометрия»: atanh(…), sinh(…), erf, Γ и прочие головы считались
; алгебраическими, поэтому правило 9.3 #53 (условие «u не алгебраическая») не срабатывало, а правила
; 1.4.1 #33 и 3.2.3 #19/#20, наоборот, принимали неалгебраические u. Третий аргумент — флаг исходника
; (правила 3.1.5 #30, 3.3 #32/#61 зовут с True): раньше такой вызов падал с ошибкой арности.
(define (rubi-algebraic-function-q u x &rest flag)
  (let ((fl (if (null? flag) #f (car flag))))
    (cond ((or (rubi-atom-q u) (rubi-freeq u x)) #t)
          ((or (and (rubi-powerq u) (= (length u) 3)
                    (or (rubi-rationalq (nth u 2)) (and fl (rubi-freeq (nth u 2) x))))
               (and (equal? (car u) 'sqrt) (= (length u) 2)))
           (rubi-algebraic-function-q (nth u 1) x fl))
          ; ProductQ || SumQ исходника; ветка ListQ — та же рекурсия по элементам
          ((or (rubi-productq u) (rubi-sumq u) (member? (car u) '(/ - list)))
           (every? (lambda (a) (rubi-algebraic-function-q a x fl)) (cdr u)))
          (else #f))))
(define (rubi-complex-free-q u) (not (contains-sym? u '%i)))

; RUBI.INERT.HEADS-10: обратные гиперболические головы — отношением sinh/cosh (tanh = sinh/cosh, coth = cosh/sinh,
; sech = 1/cosh, csch = 1/sinh). Simplify исходника это знает (IUF.m:7459 и др.), simplify порта — нет;
; применяется как запасной путь сокращения u/D[y,x] в rubi-derivative-divides (см. там 9.3 #7 для log(tanh x)).
(define (rubi-hyp-ratio-heads u)
  (cond ((not (pair? u)) u)
        ((equal? (car u) 'quote) u)
        ((and (= (length u) 2) (member? (rubi-head-down (car u)) '(tanh coth sech csch)))
         (let* ((h (rubi-head-down (car u))) (a (rubi-hyp-ratio-heads (cadr u))))
           (cond ((equal? h 'tanh) (list '/ (list 'sinh a) (list 'cosh a)))
                 ((equal? h 'coth) (list '/ (list 'cosh a) (list 'sinh a)))
                 ((equal? h 'sech) (list '/ 1 (list 'cosh a)))
                 (else (list '/ 1 (list 'sinh a))))))
        (else (cons (car u) (map rubi-hyp-ratio-heads (cdr u))))))

; DerivativeDivides[y,u,x] — IUF.m:7450-7462: ЧАСТНОЕ u / D[y,x], если оно свободно от x, иначе #f.
; Раньше возвращалось #t (булево), а правые части правил 9.3 #7-#24, 9.4, 4.7.5 #52-#55, 3.5, 8.8 умножают
; результат на ответ — в ответ попадал множитель #t, и int-check отвергал готовый ответ (RUBI.CH567.2:
; t_5_3_4/920, ответ (* poly #t)). Условия исходника:
;   1) y вида a_.*x с a, свободным от x → False (для линейного y подстановка не нужна);
;   2) если y многочлен по x — u тоже многочлен и Exponent[u,x] = Exponent[y,x]-1, иначе EasyDQ[y,x];
;   3) D[y,x] != 0 (в исходнике ещё Sinc[z] → Sin[z]/z), затем q = Simplify[u/D[y,x]]; FreeQ[q,x] → q, иначе False.
(define (rubi-derivative-divides y u x)
  (cond ((rubi-derivative-divides-linear? y x) #f)
        ((if (rubi-polynomialq y x)
             (and (rubi-polynomialq u x)
                  (equal? (simplify (list '- (rubi-exponent u x) (rubi-exponent y x))) -1))
             (rubi-easy-dq y x))
         ; D[E^x,x] в источнике — E^x (Log[E] = 1); здесь E — символ, и diff даёт E^x*Log[E]: сворачиваем
         (let ((dv (try (rubi-fold-log-e (diff x y)) (lambda (err) 0))))
           (if (or (not dv) (equal? (simplify dv) 0))
               #f
               ; Simplify исходника для выражения с делением — Together[Simplify[Together[…]]] (как в K2/R175):
               ; одним `simplify` общий множитель дроби не сокращается (INT.53: u/D[y,x] = -1/(2c) для
               ; y = 1-2/(1+cx), u = y/(1-c²x²) оставалось дробью, и правило 8.8 #25 не срабатывало).
               (let* ((e (list '/ u dv))
                      (q1 (try (simplify e) (lambda (err) #f)))
                      (q2 (if (and q1 (rubi-freeq q1 x)) q1 (try (rubi-together-simplify e) (lambda (err) #f))))
                      ; Simplify исходника сворачивает и кратные углы (csc(2x)·sin x·cos x -> 1/2, 4.7.5 #57 для
                      ; u = csc(2x), y = log(tan x), IUF.m:7450-7462): запасной путь — TrigExpand числителя (IUF.m:3362)
                      ; Simplify источника сворачивает произведения взаимно обратных гиперболических голов
                      ; (coth·csch⁻¹·sech -> 1, 9.3 #17 для log(coth x), u = csch x·sech x): пробуем рубку
                      ; rubi-tan-merge (та же свёртка, что в автовычислении правил).
                      (q3 (if (and q2 (not (rubi-freeq q2 x)) (rubi-productq q2))
                              (let ((r (try (simplify (rubi-tan-merge (cdr q2))) (lambda (err) #f))))
                                (if (and r (rubi-freeq r x)) r q2))
                              q2))
                      ; Simplify исходника сворачивает и кратные углы (csc(2x)·sin x·cos x -> 1/2, 4.7.5 #57 для
                      ; u = csc(2x), y = log(tan x), IUF.m:7450-7462): запасной путь — TrigExpand числителя (IUF.m:3362)
                      (ue (try (rubi-trig-expand u) (lambda (err) u)))
                      (q (if (and q3 (rubi-freeq q3 x))
                             q3
                             (if (equal? ue u)
                                 q3
                                 (try (rubi-together-simplify (list '/ ue dv)) (lambda (err) #f)))))
                      ; RUBI.INERT.HEADS-10: Simplify исходника знает и гиперболические тождества (sech = 1/cosh,
                      ; tanh = sinh/cosh): csch(2x)·sech(x)^-2·tanh(x)/cosh(x) сворачивается в 1/2 (9.3 #7 для
                      ; y = log(tanh x), u = csch(2x), IUF.m:7450-7462). Обратные гиперболические головы
                      ; переписываем в sinh/cosh и сокращаем — после TrigExpand кратного угла.
                      (q4 (if (and q (rubi-freeq q x))
                              q
                              (let* ((e (list '/ ue dv)) (ru (rubi-hyp-ratio-heads e)))
                                (if (equal? ru e)
                                    q
                                    (try (simplify ru) (lambda (err) #f)))))))
                 (if (and q4 (rubi-freeq q4 x)) q4 #f)))))
        (else #f)))

; MatchQ[y, a_.*x] с a, свободным от x (IUF.m:7452)
(define (rubi-derivative-divides-linear? y x)
  (and (pair? y) (equal? (car y) '*)
       (let ((dep (filter (lambda (f) (contains-sym? f x)) (cdr y))))
         (and (pair? dep) (null? (cdr dep)) (equal? (car dep) x)))))

; EasyDQ[u,x] — IUF.m:7465-7495: u легко дифференцируется (степени x и линейные двучлены).
; Клауза RationalFunctionQ && RationalFunctionExponents==={1,1} не перенесена: rubi-rational-function-exponents
; в порте — заглушка ('()); пропуск клаузы делает условие строже, лишних подстановок не будет.
; CONVEYOR.4.7.6: первая клауза источника (IUF.m:7466-7468) EasyDQ[u_.*x_^m_., x] = EasyDQ[u, x] при FreeQ[m, x]:
; множитель x^m снимается (x·cos(a x) — лёгкое), без неё DerivativeDivides не видел y = a x cos(a x) − sin(a x) (4.7.7/586, /595)
(define (rubi-easy-dq-x-power? f x)
  (or (equal? f x)
      (and (pair? f) (equal? (car f) '^) (= (length f) 3) (equal? (cadr f) x) (rubi-freeq (caddr f) x))))
(define (rubi-easy-dq u x)
  (cond ((not (pair? u)) #t)
        ((rubi-freeq u x) #t)
        ((rubi-easy-dq-x-power? u x) #t)
        ((and (equal? (car u) '*) (any? (lambda (f) (rubi-easy-dq-x-power? f x)) (cdr u)))
         (let* ((hit (car (filter (lambda (f) (rubi-easy-dq-x-power? f x)) (cdr u))))
                (rest (let drop ((l (cdr u)) (done #f))
                        (cond ((null? l) '())
                              ((and (not done) (equal? (car l) hit)) (drop (cdr l) #t))
                              (else (cons (car l) (drop (cdr l) done)))))))
           (rubi-easy-dq (cond ((null? rest) 1) ((null? (cdr rest)) (car rest)) (else (cons '* rest))) x)))
        ((rubi-calculus-q u) #f)
        ((null? (cdr u)) (rubi-easy-dq (car u) x))
        ((or (rubi-binomial-q u x) (rubi-product-of-linear-powers-q u x)) #t)
        ((equal? (car u) '*)
         (cond ((rubi-freeq (cadr u) x) (rubi-easy-dq (cons '* (cddr u)) x))
               ((rubi-freeq (cons '* (cddr u)) x) (rubi-easy-dq (cadr u) x))
               (else #f)))
        ((equal? (car u) '+)
         (and (rubi-easy-dq (cadr u) x) (rubi-easy-dq (cons '+ (cddr u)) x)))
        ((= (length u) 2)
         ; IUF.m:7480-7485: FreeQ[u[[1]],x] → проверяем аргумент; иначе FreeQ аргумента → проверяем голову.
         ; Для одноаргументной функции (atan …) голова — символ, значит рекурсия идёт в аргумент.
         (cond ((rubi-freeq (car u) x) (rubi-easy-dq (cadr u) x))
               ((rubi-freeq (cadr u) x) (rubi-easy-dq (car u) x))
               (else #f)))
        ; IUF.m:7489-7494: Length[u]==2 (функция двух аргументов, в том числе степень): свободен первый —
        ; проверяем второй, свободен второй — проверяем первый (x + E^x: E^x — E свободно, x — просто)
        ((= (length u) 3)
         (cond ((rubi-freeq (cadr u) x) (rubi-easy-dq (caddr u) x))
               ((rubi-freeq (caddr u) x) (rubi-easy-dq (cadr u) x))
               (else #f)))
        (else #f)))

; ProductOfLinearPowersQ[u,x] — IUF.m:7500-7503: произведение множителей (линейное по x)^n.
; Показатель в источнике необязателен (v_^n_.): голый линейный множитель a+b x — тоже степень (n = 1).
(define (rubi-product-of-linear-powers-q u x)
  (or (rubi-freeq u x)
      (rubi-linearq u x)
      (and (pair? u) (equal? (car u) '^) (rubi-linearq (cadr u) x) (rubi-freeq (caddr u) x))
      (and (pair? u) (equal? (car u) '*)
           (rubi-product-of-linear-powers-q (cadr u) x)
           (rubi-product-of-linear-powers-q (cons '* (cddr u)) x))))

(define (rubi-poly-gcd a b x)
  (if (rubi-poly2? a b) (try (poly-gcd a b) (lambda (err) 1)) 1))
; RUBI.FLAGS.A: маскировка инертных голов (rubi-inert-mask/-unmask, эксперимент шага 2, флаг был выключен)
; удалена: роль DeactivateTrig/ActivateTrig (IUF.m:6180-6195) играет правило 4.1.0.1 #1 и таблицы inert.lisp.
; --- RUBI.CH-C0c шаг 3: UnifyInertTrigFunction (IUF.m:6542-7362) и ReduceInertTrig (IUF.m:6492-6539) ---
; Задача пары: cos/cot/csc свести к sin/tan/sec, чтобы сработали правила глав 4.1/4.3/4.5 (для 4.2/4.4/4.6
; файлов правил нет и в самом Rubi), а фазу аргумента m*Pi привести к 0<=m<1/2 симметриями.
; ReduceInertTrig[func,m,u] — IUF.m:6509-6539 (все клаузы): m<0, m>=2, m>=1, m>=1/2, иначе func[m*Pi+u].
(define (rubi-inert-phase m u) (if (equal? m 0) u (list '+ (list '* m 'pi) u)))
; 6514-6519: при m<0 для этих функций знак меняется (cos и sec — нет)
(define (rubi-inert-sign-flips? func) (member? func '(sin tan cot csc)))
; RUBI.INERT.HEADS: решения клауз — по активному имени головы (IUF.m:6509-6539), а результат возвращается
; в той записи, в которой голова пришла: инертная голова порта (i-sin) остаётся инертной.
(define (rubi-reduce-inert-trig func m u)
  (let ((r (rubi-reduce-inert-trig-core (rubi-active-head func) m u)))
    (if (member? func (rubi-inert-trig-heads))
        (rubi-rename-trig-heads r *rubi-inert-head-alist*)
        r)))
(define (rubi-reduce-inert-trig-core func m u)
  (cond ((< m 0)
         (if (>= m -1/4)
             (list func (rubi-inert-phase m u))                                  ; 6511-6512: |m| мал — оставляем
             (let ((r (rubi-reduce-inert-trig func (- 0 m) (list '* -1 u))))      ; 6514-6519
               (if (rubi-inert-sign-flips? func) (list '- r) r))))
        ((>= m 2) (rubi-reduce-inert-trig func (- m 2) u))                       ; 6520-6521: Mod[m,2]
        ((>= m 1)
         (let ((r (rubi-reduce-inert-trig func (- m 1) u)))                      ; 6522-6529
           (if (member? func '(sin cos sec csc)) (list '- r) r)))
        ((>= m 1/2)
         (cond ((equal? func 'sin) (rubi-reduce-inert-trig 'cos (- m 1/2) u))    ; 6530-6537
               ((equal? func 'cos) (list '- (rubi-reduce-inert-trig 'sin (- m 1/2) u)))
               ((equal? func 'tan) (list '- (rubi-reduce-inert-trig 'cot (- m 1/2) u)))
               ((equal? func 'cot) (list '- (rubi-reduce-inert-trig 'tan (- m 1/2) u)))
               ((equal? func 'sec) (list '- (rubi-reduce-inert-trig 'csc (- m 1/2) u)))
               (else (rubi-reduce-inert-trig 'sec (- m 1/2) u))))
        (else (list func (rubi-inert-phase m u)))))                              ; 6538
; DeactivateTrigAux[u,x] — IUF.m:6198-6219: у каждой тригонометрической функции линейного аргумента фаза
; сводится (6201-6209); гиперболическая функция линейного аргумента сводится к тригонометрии мнимого
; аргумента (6210-6218): sinh z -> -I sin(I z), cosh z -> cos(I z), tanh z -> -I tan(I z),
; coth z -> I cot(I z), sech z -> sec(I z), csch z -> I csc(I z); v = ExpandToSum[I*z,x] (6211).
; Остальное — рекурсия (6219). ReduceInertTrig на мнимой фазе — тождество: клауза 6500-6502 снимает
; только слагаемые m*I*Pi, а у аргумента гиперболической функции их нет.
(define (rubi-hyperbolic-heads) '(sinh cosh tanh coth sech csch))
(define (rubi-inert-trig-heads) '(i-sin i-cos i-tan i-cot i-sec i-csc))
; RUBI.INERT.HEADS: голова узла переводится в инертный символ (IUF.m:6180), затем фаза аргумента сводится.
(define (rubi-deactivate-trig-head f arg x)
  (let ((split (rubi-inert-phase-split arg x)))
    (if split (rubi-reduce-inert-trig f (car split) (cdr split)) (list f arg))))
(define (rubi-deactivate-trig-aux u x)
  (cond ((not (pair? u)) u)
        ; активная голова шести имён становится инертным символом (DeactivateTrig, IUF.m:6180), дальше — как в 6201-6209
        ((and (null? (cddr u)) (member? (car u) '(sin cos tan cot sec csc)) (rubi-linearq (cadr u) x))
         (rubi-deactivate-trig-head (rubi-inert-head (car u)) (cadr u) x))
        ((and (null? (cddr u)) (member? (car u) (rubi-inert-trig-heads)) (rubi-linearq (cadr u) x))
         (rubi-deactivate-trig-head (car u) (cadr u) x))
        ((and (null? (cddr u)) (member? (car u) (rubi-hyperbolic-heads)) (rubi-linearq (cadr u) x))
         (rubi-deactivate-hyperbolic (car u) (cadr u) x))
        (else (cons (car u) (map (lambda (a) (rubi-deactivate-trig-aux a x)) (cdr u))))))
; 6210-6218: гиперболическая голова линейного аргумента -> инертная тригонометрия мнимого аргумента
(define (rubi-deactivate-hyperbolic f arg x)
  (let ((v (rubi-expand-to-sum (list '* '%i arg) x)))
    (cond ((equal? f 'sinh) (list '* -1 '%i (list 'i-sin v)))
          ((equal? f 'cosh) (list 'i-cos v))
          ((equal? f 'tanh) (list '* -1 '%i (list 'i-tan v)))
          ((equal? f 'coth) (list '* '%i (list 'i-cot v)))
          ((equal? f 'sech) (list 'i-sec v))
          (else (list '* '%i (list 'i-csc v))))))
; Обратный переход: его делает Simplify исходника Rubi на ответе (Rubi сам ответ не упрощает,
; пользователь видит Cosh, а не Cos[I x]). sin(I z) -> I sinh z, cos(I z) -> cosh z, tan(I z) -> I tanh z,
; cot(I z) -> -I coth z, sec(I z) -> sech z, csc(I z) -> -I csch z. Применяется к готовому ответу
; (engine.lisp, rubi-integrate*), форма ответа математически не меняется.
; z из v = I*z (с точностью до числового множителя и слагаемых I*z_k); #f — аргумент не чисто мнимый.
; Множители произведения разворачиваются (после rubi-group-free коэффициент бывает вложенным
; произведением: (* (* %i b) x)) — иначе ответ sinh(a+b x) остаётся в форме sin(I a + I b x).
(define (rubi-flatten-prod u)
  (if (and (pair? u) (equal? (car u) '*))
      (apply append (map rubi-flatten-prod (cdr u)))
      (list u)))
; Числовые множители произведения система источника перемножает сразу: (-I)·(-I·i-sin) -> -1·i-sin.
; DeactivateTrigAux строит (-I)·sinh -> (-I)·(-I·i-sin) вложенным произведением; без свёртки
; FixInertTrigFunction (клауза a_.·i-sin[v_], IUF.m:6449 и др.) связывает a только с внешним -I,
; и коэффициент -1 теряется (4.3.1.3 #3 → 6.4.2/108,110,117,119). Свёртка — только числа и %i
; (целые степени %i через simplify), остальные множители не трогаем.
(define (rubi-inert-fold-num u)
  (cond ((not (pair? u)) u)
        ((equal? (car u) 'quote) u)
        ((equal? (car u) '*)
         (let loop ((fs (map rubi-inert-fold-num (rubi-flatten-prod u))) (nums '()) (rest '()))
           (if (null? fs)
               (let* ((ns (reverse nums))
                      (cf (if (null? ns) 1 (try (simplify (cons '* ns))
                                                (lambda (err) (if (null? (cdr ns)) (car ns) (cons '* ns))))))
                      (rs (reverse rest)))
                 (cond ((null? rs) cf)
                       ((equal? cf 1) (if (null? (cdr rs)) (car rs) (cons '* rs)))
                       (else (cons '* (cons cf rs)))))
               (cond ((number? (car fs)) (loop (cdr fs) (cons (car fs) nums) rest))
                     ((equal? (car fs) '%i) (loop (cdr fs) (cons '%i nums) rest))
                     (else (loop (cdr fs) nums (cons (car fs) rest)))))))
        (else (cons (car u) (map rubi-inert-fold-num (cdr u))))))
(define (rubi-imag-arg u)
  (cond ((equal? u '%i) 1)
        ((and (pair? u) (equal? (car u) '+))
         (let ((zs (map rubi-imag-arg (cdr u))))
           (if (any? (lambda (z) (equal? z #f)) zs)
               #f
               (rubi-inert-sum-of zs))))
        ((and (pair? u) (equal? (car u) '*))
         (let loop ((fs (rubi-flatten-prod u)) (ims 0) (num 1) (rest '()))
           (cond ((null? fs)
                  (if (not (= ims 1))
                      #f
                      (let ((z (if (null? rest) num (list '* num (rubi-inert-mul-of rest)))))
                        (cond ((= num 1) (if (null? rest) 1 (rubi-inert-mul-of rest)))
                              (else z)))))
                 ((equal? (car fs) '%i) (loop (cdr fs) (+ ims 1) num rest))
                 ((and (pair? (car fs)) (equal? (car (car fs)) '^) (equal? (cadr (car fs)) '%i)
                       (integer? (caddr (car fs))))
                  (let ((k (caddr (car fs))))
                    (loop (cdr fs) (+ ims (if (= (mod k 2) 1) 1 0))
                          (* num (if (= (mod k 4) 2) -1 (if (= (mod k 4) 3) -1 1))) rest)))
                 ((number? (car fs)) (loop (cdr fs) ims (* num (car fs)) rest))
                 (else (loop (cdr fs) ims num (cons (car fs) rest))))))
        (else #f)))
; RUBI.FLAGS.A: ActivateTrig исходника подставляет активные головы, и язык правил ВЫЧИСЛЯЕТ результат:
; Sin[Pi/2 + I z] -> Cos[I z] -> Cosh[z]. Вход Unify (IUF.m:6588-6590) переводит cos[I v] в sin[I v + Pi/2],
; поэтому фаза в кратных Pi/2 при мнимом остатке снимается здесь тем же ReduceInertTrig (6509-6539), и лишь затем
; идёт переход к гиперболическим головам.
(define (rubi-hyp-phase-reduce w)
  (let ((split (and (or (member? (car w) (rubi-inert-trig-heads)) (member? (car w) (rubi-trig-heads)))
                    (= (length w) 2)
                    (rubi-inert-phase-split (cadr w) 'x))))
    (if (and split (rubi-integerq (* 2 (car split))) (rubi-imag-arg (cdr split)))
        (rubi-reduce-inert-trig (car w) (car split) (cdr split))
        #f)))
; RUBI.INERT.HEADS: ответ к этому шагу приходит в обеих записях (правые части правил дают активные головы,
; промежуточные формы — инертные), поэтому голова сравнивается по активному имени.
(define (rubi-hyp-from-imag u)
  (if (not (pair? u))
      u
      (let ((w (cons (car u) (map rubi-hyp-from-imag (cdr u)))))
        (if (and (or (member? (car w) (rubi-inert-trig-heads)) (member? (car w) (rubi-trig-heads)))
                 (= (length w) 2))
            (let ((h (rubi-active-head (car w)))
                  (red (rubi-hyp-phase-reduce w)))
              (if red
                  (rubi-hyp-from-imag red)
                  (let ((z (rubi-imag-arg (cadr w))))
                    (if z
                        ; чётность гиперболических голов (Cosh[-z] = Cosh[z] — вычисляет и язык правил источника)
                        (let* ((neg (and (pair? z) (equal? (car z) '*) (= (length z) 3) (equal? (cadr z) -1)))
                               (zz (if neg (caddr z) z))
                               (s (if neg -1 1)))
                          (cond ((equal? h 'sin) (list '* s '%i (list 'sinh zz)))
                                ((equal? h 'cos) (list 'cosh zz))
                                ((equal? h 'tan) (list '* s '%i (list 'tanh zz)))
                                ((equal? h 'cot) (list '* (- 0 s) '%i (list 'coth zz)))
                                ((equal? h 'sec) (list 'sech zz))
                                (else (list '* (- 0 s) '%i (list 'csch zz)))))
                        w))))
            w))))
; RUBI.INERT.HEADS-10: автоматическое вычисление тригонометрии чисто мнимого аргумента языком правил.
; Вычислитель исходника вычисляет Sin[I z] -> I Sinh[z], Cos[I z] -> Cosh[z], Tan[I z] -> I Tanh[z], Cot[I z] -> -I Coth[z],
; Sec[I z] -> Sech[z], Csc[I z] -> -I Csch[z] при построении выражения. Правая часть 4.7.5 #58 при
; u = Cos[Tanh[a+b x]] получает v = FunctionOfTrig[u,x] = I(a+bx) и строит Tan[v]; без этого вычисления
; Tan[I(a+bx)] остаётся собой, FreeFactors даёт 1, Tan[v]/d и SubstFor не срабатывают (потери
; 6.3.2/194–200, 6.4.2/173–179: шлюз по FunctionOfTrigOfLinearQ отсечён по источнику). Обёртки стоят
; в rubi-eval-binds (engine.lisp) так же, как sqrt/exp/log; готовый ответ переводит rubi-hyp-from-imag.
(define (rubi-eval-trig-auto h u)
  (let ((r (cond ((equal? h 'sin) (sin u))
                 ((equal? h 'cos) (cos u))
                 ((equal? h 'tan) (tan u))
                 ((equal? h 'cot) (cot u))
                 ((equal? h 'sec) (sec u))
                 (else (csc u)))))
    (if (and (pair? r) (equal? (car r) h))
        (let ((r2 (rubi-hyp-from-imag r)))
          (if (equal? r2 r) r (simplify r2)))
        r)))
(define (rubi-eval-sin u) (rubi-eval-trig-auto 'sin u))
(define (rubi-eval-cos u) (rubi-eval-trig-auto 'cos u))
(define (rubi-eval-tan u) (rubi-eval-trig-auto 'tan u))
(define (rubi-eval-cot u) (rubi-eval-trig-auto 'cot u))
(define (rubi-eval-sec u) (rubi-eval-trig-auto 'sec u))
(define (rubi-eval-csc u) (rubi-eval-trig-auto 'csc u))
; Слагаемое, кратное Pi: Pi -> 1, (* m Pi) -> m, (/ Pi n) -> 1/n, (/ (* m Pi) n) -> m/n; иначе #f.
; RUBI.FLAGS.DEF: фазу записывает само Unify — cos[v] -> sin[v+Pi/2] строит (+ v (/ Pi 2))
; (rubi-unify-trig-power), и такая запись встречается в аргументах на пути правил. Прежний split
; понимал только Pi и (* m Pi), поэтому фаза (/ Pi 2) уходила в «остаток» и не снималась: у
; cot(c+d·x)^(3/2) шлюз даёт -tan(c+d·x+Pi/2), фаза оставалась внутри аргумента, Tan-форма правила
; 4.3.2.1 #46 не находилась (F2/F3, tools/rubi/cases/trig-losses.lisp).
(define (rubi-inert-pi-multiple? t)
  (cond ((equal? t 'pi) 1)
        ((and (pair? t) (equal? (car t) '*))
         (let loop ((fs (cdr t)) (coef #f) (pi? #f))
           (cond ((null? fs) (if pi? (if coef coef 1) #f))
                 ((equal? (car fs) 'pi) (if pi? #f (loop (cdr fs) coef #t)))
                 ((number? (car fs)) (if coef #f (loop (cdr fs) (car fs) pi?)))
                 (else #f))))
        ((and (pair? t) (equal? (car t) '/) (= (length t) 3) (number? (caddr t)))
         (let ((num (rubi-inert-pi-multiple? (cadr t))))
           (if num (/ num (caddr t)) #f)))
        (else #f)))
; аргумент v = m*Pi + u с рациональным m -> (m . u); иначе #f (тогда ReduceInertTrig[func,u], IUF.m:6504)
; RUBI.FLAGS.DEF: фаза может стоять и во вложенной подсумме — при сборке коэффициентов порт даёт
; (+ (+ (* %i a) (* 1/2 pi)) (* (* %i b) x)). Такой узел разбирается рекурсивно, но структура остатка
; сохраняется: подсумма без фазы остаётся подсуммой.
(define (rubi-inert-phase-split v x)
  (if (and (pair? v) (equal? (car v) '+))
      (let loop ((ts (cdr v)) (m 0) (rest '()))
        (cond ((null? ts) (if (equal? m 0) #f (cons m (rubi-inert-sum-of (reverse rest)))))
              (else (let* ((t (car ts))
                           (c (rubi-inert-pi-multiple? t))
                           (sub (and (not c) (pair? t) (rubi-inert-phase-split t x))))
                      (cond (c (loop (cdr ts) (+ m c) rest))
                            (sub (loop (cdr ts) (+ m (car sub))
                                       (if (equal? (cdr sub) 0) rest (cons (cdr sub) rest))))
                            (else (loop (cdr ts) m (cons t rest))))))))
      #f))
(define (rubi-inert-sum-of ts)
  (cond ((null? ts) 0) ((null? (cdr ts)) (car ts)) (else (cons '+ ts))))
; UnifyInertTrigFunction[u,x] — IUF.m:6549-7362. Перенесено ядро: вынесение x-свободного множителя
; (6549-6551), cos[v] -> sin[v+Pi/2] (6588-6590), cot[v]^n -> tan[v]^(-n) и csc[v]^n -> sec[v]^(-n)
; (InertReciprocalQ, 6170), рекурсия по остальным узлам, по умолчанию u (7294).
; RUBI.CH4.4.1: перенесены клаузы для произведений голов (6566-7361) — rubi-inert-unify-product
; (общий механизм всех ~90 клауз, см. комментарий ниже); форма, к которой они применимы, узнаётся
; rubi-inert-unify-able? (по ней же расширен входной шлюз в engine.lisp).
(define (rubi-unify-inert-trig-function u x)
  ; RUBI.SYM.5: таблица клауз переписывает узел ЦЕЛИКОМ; если она его не изменила (последняя клауза
  ; IUF 7294 «u» или ни одна не подошла), нужен обход аргументов. В ручном порте он есть,
  ; в таблице его нет: без него cos[x] внутри 1/x·cos[x] не превращался в sin[x+Pi/2], шлюз
  ; DeactivateTrig не менял подзадачу ∫cos x/x, правило 4.1.10 #7 не срабатывало, и ∫log x·sin x под
  ; единой формой уходил в unknown (risch: R2.3). Условия формы (C0c/RUBI.CH4.5) проверяются в
  ; rubi-inert-normalize-trig ДО вызова — они остаются в силе.
  (let ((r (rubi-inert-apply 'unify u x)))
    (if (equal? r u) (rubi-unify-inert-trig-manual u x) r)))

; Ручной порт клауз (форма старого входа: sec/csc/cot — степени cos/sin/tan)
; RUBI.ORDER.CATCHALL: ветка «произведение голов» (rubi-inert-unify-product) отсюда убрана. Клаузы 6566-7361 уже в
; таблице (inert-rules.lisp), и если таблица форму не изменила, то по источнику сработала последняя клауза 7294
; (u_ -> u, общая — по специфичности последняя). Ручной порт сдвигал такую форму сам: sec^2/(a+b sec^2)^2 уходил в
; csc[e+Pi/2+f x] (клаузы (d sec)^m (a+b (c sec)^n)^p в источнике нет; 7305-7361 — для csc-основания), и частное
; правило 4.5.7 #27 не находилось — вместо него шла общая подстановка 4.7.5 #58.
(define (rubi-unify-inert-trig-manual u x)
  (let ((pr #f))
    (cond ((not (pair? u)) u)
          ((and (equal? (car u) '*) (pair? (cdr u)) (not (contains-sym? (cadr u) x)))
           (list '* (cadr u) (rubi-unify-inert-trig-function (rubi-inert-mul-of (cddr u)) x)))
          (pr pr)
          ((and (equal? (car u) '^) (= (length (cdr u)) 2) (pair? (cadr u))
                (null? (cddr (cadr u))) (member? (car (cadr u)) (rubi-inert-trig-heads))
                (rubi-linearq (cadr (cadr u)) x))
           (rubi-unify-trig-power (car (cadr u)) (cadr (cadr u)) (caddr u)))
          ((and (member? (car u) (rubi-inert-trig-heads)) (null? (cddr u)) (rubi-linearq (cadr u) x))
           (rubi-unify-trig-power (car u) (cadr u) 1))
          ; R175.LOSS: последняя клауза источника — UnifyInertTrigFunction[u_,x_] := u (IUF.m:7294): узел, к которому
          ; не подошла ни одна клауза (произведение двух x-зависимых множителей, сумма, функция от головы), остаётся
          ; как есть. Прежний обход аргументов (RUBI.SYM.5) превращал cos[v]^-4 рядом с (a+b sin[v])^m в
          ; sin[v+Pi/2]^-4 — смесь аргументов v и v+Pi/2, которую не берёт ни одно правило 4.1/4.5; источник оставляет
          ; cos[v]^-4, и правило 4.1.1.2 (g cos)^p (a+b sin)^m срабатывает прямо. Случай ∫cos(x)/x источник решает
          ; первой клаузой DeactivateTrig (IUF.m:6189-6191), см. rubi-deactivate-trig-lin.
          (else u))))

; DeactivateTrig[(c_.+d_.*x_)^m_.*(a_.+b_.*trig_[e_.+f_.*x_])^n_.,x_] :=
;   (c+d*x)^m*(a+b*DeactivateTrig[trig[e+f*x],x])^n /; FreeQ[{a,b,c,d,e,f,m,n},x] && (TrigQ[trig] || HyperbolicQ[trig])
; — IUF.m:6189-6191, первая клауза DeactivateTrig. Нужна для ∫(c+dx)^m·cos(e+fx): единственное произведение, где
; источник переводит cos[v] в sin[v+Pi/2], не проходя через таблицу Unify. x-свободные множители произведения
; вместе с b (Times — Flat/Orderless, b_. поглощает их). #f — клауза не подошла.
(define (rubi-lin-trig-call? t x)
  (and (pair? t) (null? (cddr t)) (member? (car t) (rubi-trig-heads)) (rubi-linearq (cadr t) x)))
; a + b*trig[w] -> (a b вызов); b поглощает x-свободные множители, a — x-свободные слагаемые
(define (rubi-lin-trig-sum t x)
  (cond ((rubi-lin-trig-call? t x) (list 0 1 t))
        ((and (pair? t) (equal? (car t) '*))
         (let ((hits (filter (lambda (f) (rubi-lin-trig-call? f x)) (cdr t)))
               (rest (filter (lambda (f) (not (rubi-lin-trig-call? f x))) (cdr t))))
           (and (= (length hits) 1)
                (every? (lambda (f) (not (contains-sym? f x))) rest)
                (list 0 (rubi-inert-mul-of rest) (car hits)))))
        ((and (pair? t) (equal? (car t) '+))
         (let ((dep (filter (lambda (f) (contains-sym? f x)) (cdr t)))
               (free (filter (lambda (f) (not (contains-sym? f x))) (cdr t))))
           (and (= (length dep) 1)
                (let ((r (rubi-lin-trig-sum (car dep) x)))
                  (and r (equal? (car r) 0) (list (rubi-inert-sum-of free) (cadr r) (caddr r)))))))
        (else #f)))
; (a+b*trig)^n или a+b*trig -> (n a b вызов)
(define (rubi-lin-trig-factor f x)
  (if (and (rubi-powerq f) (= (length f) 3) (not (contains-sym? (caddr f) x)))
      (let ((r (rubi-lin-trig-sum (cadr f) x))) (and r (cons (caddr f) r)))
      (let ((r (rubi-lin-trig-sum f x))) (and r (cons 1 r)))))
; (c+d*x)^m или c+d*x
(define (rubi-lin-pow-factor? f x)
  (or (rubi-linearq f x)
      (and (rubi-powerq f) (= (length f) 3) (not (contains-sym? (caddr f) x)) (rubi-linearq (cadr f) x))))
(define (rubi-deactivate-trig-lin u x)
  (and (pair? u) (equal? (car u) '*)
       (let* ((fs (rubi-flatten-prod u))
              (free (filter (lambda (f) (not (contains-sym? f x))) fs))
              (dep (filter (lambda (f) (contains-sym? f x)) fs)))
         (and (= (length dep) 2)
              (let scan ((ps (list (cons (car dep) (cadr dep)) (cons (cadr dep) (car dep)))))
                (cond ((null? ps) #f)
                      ((and (rubi-lin-pow-factor? (car (car ps)) x)
                            (rubi-lin-trig-factor (cdr (car ps)) x))
                       (let* ((p (car (car ps)))
                              (tf (rubi-lin-trig-factor (cdr (car ps)) x))
                              (n (car tf)) (a (cadr tf)) (b (caddr tf)) (call (cadddr tf))
                              (d (rubi-inert-normalize-trig call x))
                              (term (rubi-inert-flat-mul (list (rubi-inert-mul-of free) b d)))
                              (base (if (equal? a 0) term (list '+ a term)))
                              (tp (if (equal? n 1) base (list '^ base n))))
                         (list '* p tp)))
                      (else (scan (cdr ps)))))))))
(define (rubi-inert-mul-of ts)
  (cond ((null? ts) 1) ((null? (cdr ts)) (car ts)) (else (cons '* ts))))
(define (rubi-inert-neg n) (if (number? n) (- 0 n) (list '- n)))
(define (rubi-unify-trig-power f v n)
  (cond ((and (equal? f 'i-cos) (equal? n 1)) (list 'i-sin (list '+ v (list '/ 'pi 2))))
        ((equal? f 'i-cos) (list '^ (list 'i-sin (list '+ v (list '/ 'pi 2))) n))
        ((equal? f 'i-cot) (list '^ (list 'i-tan v) (rubi-inert-neg n)))
        ; CONVEYOR.CH6.CSCH: одиночный csc[v] (n = 1) остаётся csc (IUF.m:7294, UnifyInertTrigFunction[u_,x_] := u:
        ; клауз для одиночного csc нет; Fix 6237 сводит csc[v]^m к sin[v]^(-m) только в произведении с (c sin[w])^n).
        ; Прежнее csc -> sin^(-1) превращало I*csc[I z] от Csch (DeactivateTrig, IUF.m:6218) в sin^-1, и 4.5.10 #12 (csc)
        ; не находилось. Степень csc^n (n != 1) прежняя (RUBI.SYM.5: тест rubi-c «cos/cot/csc в sin/tan/sec»).
        ((and (equal? f 'i-csc) (equal? n 1)) (list f v))
        ((equal? f 'i-csc) (list '^ (list 'i-sin v) (rubi-inert-neg n)))
        ((equal? n 1) (list f v))
        (else (list '^ (list f v) n))))

; --- RUBI.CH4.4.1: UnifyInertTrigFunction — произведения голов (IUF.m:6566-7361) ---
; Клаузы раздела переписывают произведение множителей одной тригонометрической головы с общим
; линейным аргументом v = e+f*x: голова F заменяется «партнёрской» T со сдвигом аргумента на
; +-Pi/2, а знак уходит в коэффициент при F (при степени больше 1 — в основание степени, как в
; исходнике: (-c*tan[e+Pi/2+f*x])^n, 7069). Два набора замен:
;   +Pi/2 (6566-6590, 6638-6651, 6741-6787, 6798-6863, 6878-6880, 6905, 6918-6963, 6976-7057,
;          7061-7124, 7139-7291, 7305-7361): cos->sin, sec->csc (+) и sin->cos, csc->sec,
;          tan->cot, cot->tan (-);
;   -Pi/2 (6601-6612, 6627-6631, 6884-6898, 6928-6942, 7165-7176): sin->cos, csc->sec (+) и
;          cos->sin, sec->csc, tan->cot, cot->tan (-).
; Набор выбирается как в исходнике: -Pi/2 — если отдельно стоящая степень головы sin/csc (или cot
; в паре с суммой cos, 6627) соседствует с суммой/степенью по другой голове; иначе +Pi/2.
; F[v]^k -> (голова аргумент k); #f, если это не степень одной головы линейного аргумента
(define (rubi-inert-fpv u x)
  (cond ((and (pair? u) (null? (cddr u)) (member? (car u) (rubi-trig-heads))
              (rubi-linearq (cadr u) x))
         (list (car u) (cadr u) 1))
        ((and (rubi-powerq u) (= (length (cdr u)) 2) (pair? (cadr u)) (null? (cddr (cadr u)))
              (member? (car (cadr u)) (rubi-trig-heads)) (rubi-linearq (cadr (cadr u)) x)
              (not (contains-sym? (caddr u) x)))
         (list (car (cadr u)) (cadr (cadr u)) (caddr u)))
        (else #f)))
; произведение без 1, с раскрытыми вложенными произведениями (форма ответа — как в исходнике)
(define (rubi-inert-flat-mul fs)
  (let ((xs (append-map (lambda (f)
                          (if (and (pair? f) (equal? (car f) '*)) (cdr f) (list f)))
                        (filter (lambda (f) (not (and (number? f) (equal? f 1)))) fs))))
    (rubi-inert-mul-of xs)))
; c*F[v]^k -> (голова аргумент k коэф); #f иначе
(define (rubi-inert-unify-term t x)
  (cond ((rubi-inert-fpv t x)
         (let ((fp (rubi-inert-fpv t x))) (list (car fp) (cadr fp) (caddr fp) 1)))
        ((and (pair? t) (equal? (car t) '*))
         (let loop ((fs (cdr t)) (c '()) (hit #f))
           (cond ((null? fs)
                  (and hit (list (car hit) (cadr hit) (caddr hit) (rubi-inert-flat-mul (reverse c)))))
                 ((and (not hit) (rubi-inert-fpv (car fs) x))
                  (loop (cdr fs) c (rubi-inert-fpv (car fs) x)))
                 ((contains-sym? (car fs) x) #f)
                 (else (loop (cdr fs) (cons (car fs) c) hit)))))
        (else #f)))
; u -> (голова аргумент члены) для суммы свободный-член + c*F[v]^k; члены — ((k . коэф) ...)
(define (rubi-inert-unify-poly u x)
  (cond ((rubi-inert-fpv u x)
         (let ((fp (rubi-inert-fpv u x)))
           (list (car fp) (cadr fp) (list (cons (caddr fp) 1)))))
        ((and (pair? u) (equal? (car u) '*))
         (let ((t (rubi-inert-unify-term u x)))
           (and t (list (car t) (cadr t) (list (cons (caddr t) (cadddr t)))))))
        ((and (pair? u) (equal? (car u) '+))
         (let loop ((ts (cdr u)) (h #f) (v #f) (terms '()))
           (cond ((null? ts) (and h (list h v (reverse terms))))
                 ((not (contains-sym? (car ts) x))
                  (loop (cdr ts) h v (cons (cons 0 (car ts)) terms)))
                 (else
                  (let ((t (rubi-inert-unify-term (car ts) x)))
                    (and t
                         (or (not h) (and (equal? (car t) h) (equal? (cadr t) v)))
                         (loop (cdr ts) (car t) (cadr t)
                               (cons (cons (caddr t) (cadddr t)) terms))))))))
        (else #f)))
; множитель -> (голова аргумент внешняя-степень члены) | #f (не тригонометрия)
(define (rubi-inert-unify-factor u x)
  (cond ((and (rubi-powerq u) (= (length (cdr u)) 2) (not (contains-sym? (caddr u) x))
              (rubi-inert-unify-poly (cadr u) x))
         (let ((p (rubi-inert-unify-poly (cadr u) x)))
           (list (car p) (cadr p) (caddr u) (caddr p))))
        ((rubi-inert-unify-poly u x)
         (let ((p (rubi-inert-unify-poly u x)))
           (list (car p) (cadr p) 1 (caddr p))))
        (else #f)))

; член (k . d) -> d*(s*T[v+дельта])^k (при k=1 сворачивается в коэффициент)
(define (rubi-inert-unify-term-expr term s t nv)
  (let ((k (car term)) (d (cdr term)))
    (cond ((equal? k 0) d)
          ((equal? k 1) (rubi-inert-flat-mul (list d s (list t nv))))
          (else (rubi-inert-flat-mul (list d (list '^ (rubi-inert-flat-mul (list s (list t nv))) k)))))))
; множитель (голова аргумент q члены) -> выражение с головой T (сдвиг sh = (T . знак))
(define (rubi-inert-unify-factor-expr fac sh nv)
  (let ((q (car (cddr fac)))
        (terms (cadddr fac)))
    (let ((e (rubi-inert-sum-of
              (map (lambda (tm) (rubi-inert-unify-term-expr tm (cdr sh) (car sh) nv)) terms))))
      (if (equal? q 1) e (list '^ e q)))))
(define (rubi-inert-unify-shift-plus h)
  (cond ((equal? h 'cos) (cons 'sin 1)) ((equal? h 'sec) (cons 'csc 1))
        ((equal? h 'sin) (cons 'cos -1)) ((equal? h 'csc) (cons 'sec -1))
        ((equal? h 'tan) (cons 'cot -1)) ((equal? h 'cot) (cons 'tan -1))
        (else #f)))
(define (rubi-inert-unify-shift-minus h)
  (cond ((equal? h 'sin) (cons 'cos 1)) ((equal? h 'csc) (cons 'sec 1))
        ((equal? h 'cos) (cons 'sin -1)) ((equal? h 'sec) (cons 'csc -1))
        ((equal? h 'tan) (cons 'cot -1)) ((equal? h 'cot) (cons 'tan -1))
        (else #f)))
; первый элемент списка, удовлетворяющий предикату (#f, если нет)
(define (rubi-inert-first-if p l)
  (cond ((null? l) #f) ((p (car l)) (car l)) (else (rubi-inert-first-if p (cdr l)))))
; «отдельно стоящая степень головы»: один член ненулевой степени — (g*F[v])^q или F[v]^q
(define (rubi-inert-unify-power-factor? fac)
  (let ((terms (cadddr fac)))
    (and (= (length terms) 1) (not (equal? (car (car terms)) 0)))))
; множитель-сумма по голове: больше одного члена (a+b*F[v] и т.п.)
(define (rubi-inert-unify-sum-factor? fac) (> (length (cadddr fac)) 1))
; внутренняя степень F^k при k != 0,1 — форма (a+b*(c*F[v])^n)^p (6798-6863, 7061-7124, 7297-7361)
(define (rubi-inert-unify-genpow? fac)
  (any? (lambda (tm) (not (member? (car tm) '(0 1)))) (cadddr fac)))
; 6677-6681: при трёх множителях (g sin)^p (a+b cos)^m (c+d cos)^n сдвиг -Pi/2 только при
; p<0, 2p и 2n целых
(define (rubi-inert-unify-sin-if-ok? facs sf)
  (let ((p (car (cddr sf))))
    (or (< (length facs) 3)
        (and (number? p) (< p 0) (rubi-integerq (* 2 p))
             (every? (lambda (f) (rubi-integerq (* 2 (car (cddr f)))))
                     (filter (lambda (f) (not (equal? f sf))) facs))))))
; -Pi/2: отдельно стоящая степень sin/csc рядом с суммой cos/sec (6601-6612, 7165-7176) или со
; степенью cot (6888-6898, 6928-6942); степень cot рядом с суммой cos (6627-6631).
; +Pi/2 — все остальные пары (6566-6590: cos*csc и cos*sec; 6878-6906 cos/sec с cot; суммы;
; семейства 7.x с внутренней степенью).
(define (rubi-inert-unify-minus-shift? facs)
  (let ((hs (map car facs))
        (gen (any? rubi-inert-unify-genpow? facs))
        (sf (rubi-inert-first-if (lambda (f) (and (member? (car f) '(sin csc))
                                                  (rubi-inert-unify-power-factor? f)))
                                 facs)))
    (and (not gen)
         (not (member? 'tan hs))
         (or (and sf
                  ; все остальные множители — cot (в любой форме) или сумма по cos/sec
                  (every? (lambda (f)
                            (or (equal? (car f) 'cot)
                                (and (member? (car f) '(cos sec))
                                     (rubi-inert-unify-sum-factor? f))))
                          (filter (lambda (f) (not (member? (car f) '(sin csc)))) facs))
                  (or (not (equal? (car sf) 'sin)) (rubi-inert-unify-sin-if-ok? facs sf)))
             (and (any? (lambda (f) (and (equal? (car f) 'cot)
                                         (rubi-inert-unify-power-factor? f)))
                        facs)
                  (any? (lambda (f) (and (equal? (car f) 'cos)
                                         (rubi-inert-unify-sum-factor? f)))
                        facs))))))
; разбор множителей произведения: x-свободные -> #f (остаются как есть)
(define (rubi-inert-unify-factors fs x)
  (map (lambda (f) (if (contains-sym? f x) (rubi-inert-unify-factor f x) #f)) fs))
; пары «степень × степень», для которых в исходнике есть клауза: Cos*Csc (6566), Cos*Sec (6575),
; Cos/Csc/Sec × Cot (6878-6906). Для степеней sin*cos, cos*tan, sin*sec клауз нет — такие
; произведения не унифицируются (иначе меняется форма правил 4.1, см. регрессию C0c).
(define (rubi-inert-unify-pair-q a b)
  (or (and (member? 'cos (list a b)) (member? 'csc (list a b)))
      (and (member? 'cos (list a b)) (member? 'sec (list a b)))
      (and (member? 'sin (list a b)) (member? 'cot (list a b)))
      (and (member? 'csc (list a b)) (member? 'cot (list a b)))
      (and (member? 'cos (list a b)) (member? 'cot (list a b)))
      (and (member? 'sec (list a b)) (member? 'cot (list a b)))))
(define (rubi-inert-unify-able? u x)
  ; к форме применима клауза 6566-7361: не меньше двух тригонометрических множителей одного
  ; аргумента и либо есть множитель-сумма по cos/sec/cot (семейства 1.1-1.4, 2.x, 3.x, 7.x),
  ; либо это пара голов из rubi-inert-unify-pair-q; остальные множители — без x
  (and (pair? u) (equal? (car u) '*)
       (let* ((fs (cdr u))
              (ps (filter (lambda (p) p) (rubi-inert-unify-factors fs x)))
              (hs (map car ps)))
         (and (>= (length ps) 2)
              (every? (lambda (f) (or (not (contains-sym? f x)) (rubi-inert-unify-factor f x))) fs)
              (or (any? (lambda (f) (and (member? (car f) '(cos sec cot))
                                         (rubi-inert-unify-sum-factor? f)))
                        ps)
                  (and (= (length ps) 2) (rubi-inert-unify-pair-q (car hs) (cadr hs))))
              (let ((v (cadr (car ps))))
                (every? (lambda (p) (equal? (cadr p) v)) ps))))))
(define (rubi-inert-unify-product u x)
  (and (rubi-inert-unify-able? u x)
       (let* ((fs (cdr u))
              (ps (rubi-inert-unify-factors fs x))
              (facs (filter (lambda (p) p) ps))
              (v (cadr (car facs)))
              (plus (not (rubi-inert-unify-minus-shift? facs)))
              (nv (if plus (list '+ v (list '/ 'pi 2)) (list '- v (list '/ 'pi 2)))))
         (rubi-inert-flat-mul
          (map2 (lambda (f p)
                  (if p
                      (rubi-inert-unify-factor-expr
                       p
                       (if plus (rubi-inert-unify-shift-plus (car p))
                           (rubi-inert-unify-shift-minus (car p)))
                       nv)
                      f))
                fs ps)))))

; --- RUBI.CH4.4.2: TryPureTanSubst (IUF.m:6099-6107) ---
; False, если u = F[c*(a+b*G[v])] с F из {ArcTan,ArcCot,ArcTanh,ArcCoth}, G из {Tan,Cot,Tanh,Coth},
; LinearQ[v,x] и FreeQ[{a,b,c},x]; иначе True (закомментированный вариант 6100-6106 не переносится).
; t -> v, если t = b*G[v] или G[v] (b без x, G из {tan,cot,tanh,coth}, линейный v); #f иначе
(define (rubi-gv-arg t x)
  (let ((fs (if (and (pair? t) (equal? (car t) '*)) (cdr t) (list t))))
    (let ((g (rubi-inert-first-if
              (lambda (z) (and (pair? z) (member? (car z) '(tan cot tanh coth))
                               (null? (cddr z)) (rubi-linearq (cadr z) x)))
              fs)))
      (and g
           (every? (lambda (z) (or (equal? z g) (not (contains-sym? z x)))) fs)
           (cadr g)))))
; сумма a+b*G[v] (a,b без x) или c*(a+b*G[v]) с c без x
(define (rubi-pure-tan-sum-q w x)
  (let* ((sum (cond ((and (pair? w) (equal? (car w) '+)) w)
                    ((and (pair? w) (equal? (car w) '*))
                     (let ((ss (filter (lambda (z) (and (pair? z) (equal? (car z) '+))) (cdr w))))
                       (and (= (length ss) 1)
                            (every? (lambda (z) (or (equal? z (car ss))
                                                    (not (contains-sym? z x))))
                                    (cdr w))
                            (car ss))))
                    (else #f))))
    (and sum
         (let ((ts (cdr sum)))
           (and (= (length ts) 2)
                (let ((g1 (rubi-gv-arg (car ts) x)) (g2 (rubi-gv-arg (cadr ts) x)))
                  (or (and g1 (not (contains-sym? (cadr ts) x)))
                      (and g2 (not (contains-sym? (car ts) x)))
                      #f)))))))
(define (rubi-try-pure-tan-subst u x)
  (not (and (pair? u) (member? (car u) '(atan acot atanh acoth)) (null? (cddr u))
            (rubi-pure-tan-sum-q (cadr u) x))))




; --- RUBI.CH4.3 шаг 1: FixInertTrigFunction (IUF.m:6228-6484) ---
; В исходнике все тригонометрические головы инертны (InertTrigQ, 6160), а DeactivateTrig[u,x] =
; UnifyInertTrigFunction[FixInertTrigFunction[DeactivateTrigAux[u,x],x],x] (6194-6195). FixInertTrigFunction
; сводит множитель f[v]^m к «партнёрской» голове g[v]^(-m) (InertReciprocalQ, 6170: sin/csc, cos/sec,
; tan/cot), чтобы в произведении осталась одна голова и правило 4.x сопоставилось.
; Перенесены клаузы: 6228-6234 (x-свободный множитель; раскрытие a*(b+v)), 6237-6309 и 6372-6446
; (таблица пар «множитель f, второй тригонометрический множитель или степень тригонометрической суммы
; с головой g» -> f меняется на цель), 6312-6318 (sec^m*sec^n -> cos^(-m)*cos^(-n), csc^m*csc^n ->
; sin^(-m)*sin^(-n)), 6321-6335 (tan/cot при (a+b*sin)^n, (a+b*cos)^n), 6338-6344 (cot/tan при
; (a+b*(c*sin)^p)^n, (a+b*(c*cos)^p)^n), 6449-6463 (tan/cot/sec/csc при (a*sin[v]+b*cos[v])^n),
; 6466-6481 (f[v]^m*(A+B*g[v]+C*g[v]^2)). Клаузы 6347-6369 («вынести степень тригонометрической
; суммы») дают тот же результат таблицей 6372-6446 и отдельно не нужны.
; Как и в исходнике, за один вызов делается одно переписывание (клаузы не рекурсивны) — иначе пара
; (cos,sec)->sec и (sec,cos)->cos зациклилась бы.
; различные тригонометрические головы выражения (перенесено из engine.lisp: нужно и там, и здесь)
(define (rubi-inert-heads-of u)
  (rubi-unique-inert
   (cond ((not (pair? u)) '())
         ((member? (car u) (rubi-trig-heads)) (cons (car u) (rubi-inert-heads-of-list (cdr u))))
         (else (rubi-inert-heads-of-list (cdr u))))))
(define (rubi-inert-heads-of-list us)
  (if (null? us) '() (append (rubi-inert-heads-of (car us)) (rubi-inert-heads-of-list (cdr us)))))
(define (rubi-unique-inert l)
  (cond ((null? l) '())
        ((member? (car l) (cdr l)) (rubi-unique-inert (cdr l)))
        (else (cons (car l) (rubi-unique-inert (cdr l))))))
; FixInertTrigFunction[u,x] — IUF.m:6228-6484: одно переписывание произведения, иначе u (6484)
; RUBI.FLAGS.A: клаузы — сгенерированная таблица (inert.lisp); ручной порт клауз Fix удалён вместе с флагом.
(define (rubi-fix-inert-trig-function u x)
  (rubi-inert-apply 'fix u x))

; DeactivateTrig[u,x] — IUF.m:6189-6195: UnifyInertTrigFunction[FixInertTrigFunction[DeactivateTrigAux[u,x],x],x].
; В порте это та же нормализация тригонометрии, что делает вход (engine.lisp: rubi-inert-normalize-trig:
; фаза аргумента + FixInertTrigFunction + UnifyInertTrigFunction под условиями формы C0c). Отсюда:
; (а) правило 4.1.0.1 #1 получает уже нормализованную форму — повторный вызов её не меняет, самовызова
; нет (условие правила требует, чтобы форма изменилась); (б) подзадачи, которые правила создают внутри Int
; (они проходят только ac-norm, без инертной нормализации), действительно меняются — ради них шлюз и нужен.
; RUBI.SYM.1: кэш DeactivateTrig на один вызов rubi-integrate — аналог кэша подынтегральных выражений
; эталона (symbolica-integrate, src/lib.rs:668-690, MIT). Правило-шлюз 4.1.0.1 #1 вычисляет
; DeactivateTrig[u] в условии и ещё раз в правой части (дважды: аргумент и переменная Int), то есть
; нормализация тригонометрии шла 2–3 раза на каждое срабатывание шлюза. Ключ включает состояние формы
; (RUBI.FLAGS.A: флагов формы больше нет — ключ (выражение переменная)). Сбрасывается в rubi-integrate*
; вместе с остальными кэшами.
(define *rubi-deact-cache* (make-hash))
(define *rubi-deact-cache-max* 2048)
(define (rubi-deactivate-trig u x)
  (let* ((key (list u x (ac-trig-recip)))
         (hit (hash-ref *rubi-deact-cache* key 'none)))
    (if (not (equal? hit 'none))
        hit
        (let ((v (if *rubi-prof*
                     (let ((t0 (clock-us))
                           (r (rubi-inert-normalize-trig u x)))
                       (set! *rubi-p-deact* (+ *rubi-p-deact* (- (clock-us) t0)))
                       (set! *rubi-p-deactn* (+ *rubi-p-deactn* 1))
                       r)
                     (rubi-inert-normalize-trig u x))))
          (if (< (hash-count *rubi-deact-cache*) *rubi-deact-cache-max*)
              (hash-set! *rubi-deact-cache* key v))
          v))))

; «DeactivateTrig даёт прогресс» — не используется правилом (условие сравнивает результат целиком), но нужно
; для проверки в тестах: меняет ли шлюз форму на уже нормализованном входе (не меняет).
(define (rubi-inert-trig-progress? u x)
  (let ((v (rubi-deactivate-trig-aux u x)))
    (not (equal? (rubi-fix-inert-trig-function v x) v))))





; TrigSimplify[u] — IUF.m:2708-2709: тригонометрическое упрощение снизу вверх; рекурсия — IUF.m:2712-2717
; (атом и If не трогаем). TrigSimplifyAux — IUF.m:2719-2936; здесь реализованы клаузы базовых тождеств:
;   2740 a cos²+a sin²+v -> a+v; 2742 a sec²−a tan²+v -> a+v; 2744 a csc²−a cot²+v -> a+v;
;   2756 u+v sin²+w (u=−v) -> u cos²+w; 2759 (cos²) -> u sin²+w; 2762 u+v tan²+w (u=v) -> u sec²+w;
;   2765 (cot²) -> u csc²+w; 2768 u+v sec²+w (u=−v) -> v tan²+w; 2771 (csc²) -> v cot²+w.
; Не реализованы (см. REPORT-RUBI-C0B): 2723-2725 (базис a z^m+b z^n), 2751, 2775-2935.
; Сравнение коэффициентов — структурное, как === в исходнике (u=−v — это (* -1 u) после simplify).
(define (rubi-trig-sq-of t)
  (let ((b (and (pair? t) (equal? (car t) '^) (= (length (cdr t)) 2)
                (equal? (caddr t) 2) (cadr t))))
    (and (pair? b) (member? (car b) '(sin cos tan cot sec csc)) (= (length (cdr b)) 1) b)))
; слагаемое c*f(z)^2 -> (c f(z)) (два элемента), иначе #f
(define (rubi-trig-sq-term t)
  (let ((sq (rubi-trig-sq-of t)))
    (cond (sq (list 1 sq))
          ((and (pair? t) (equal? (car t) '*))
           (let loop ((fs (cdr t)) (coef '()) (hit #f))
             (cond ((null? fs)
                    (and hit (list (rubi-product-of (reverse coef)) hit)))
                   ((rubi-trig-sq-of (car fs))
                    (and (not hit) (loop (cdr fs) coef (rubi-trig-sq-of (car fs)))))
                   (else (loop (cdr fs) (cons (car fs) coef) hit)))))
          (else #f))))
(define (rubi-sum-of ts)
  (cond ((null? ts) 0) ((null? (cdr ts)) (car ts)) (else (cons '+ ts))))
(define (rubi-neg-struct? a b) (equal? (simplify (list '* -1 a)) b))
; замена слагаемых i и j: i выбросить, j заменить на new
(define (rubi-list-replace2 ts i j new)
  (let loop ((xs ts) (k 0) (acc '()))
    (cond ((null? xs) (rubi-sum-of (reverse acc)))
          ((equal? k i) (loop (cdr xs) (+ k 1) acc))
          ((equal? k j) (loop (cdr xs) (+ k 1) (cons new acc)))
          (else (loop (cdr xs) (+ k 1) (cons (car xs) acc))))))
; 2740/2742/2744: a*f(z)^2 + a'*g(z)^2 + v -> a + v для пар (cos,sin), (sec,tan), (csc,cot)
(define (rubi-trig-pair-clause ts)
  (let loop ((i 0))
    (and (< i (length ts))
         (let ((si (rubi-trig-sq-term (nth ts i))))
           (or (and si
                    (let inner ((j 0))
                      (and (< j (length ts))
                           (or (and (not (equal? i j))
                                    (let ((sj (rubi-trig-sq-term (nth ts j))))
                                      (and sj (rubi-trig-pair-rewrite ts i j si sj))))
                               (inner (+ j 1))))))
               (loop (+ i 1)))))))
(define (rubi-trig-pair-rewrite ts i j si sj)
  (let ((f (car (cadr si))) (g (car (cadr sj))) (a (car si)) (b (car sj))
        (z (cadr (cadr si))))
    (and (equal? z (cadr (cadr sj)))
         (cond ((and (or (and (equal? f 'cos) (equal? g 'sin))
                         (and (equal? f 'sin) (equal? g 'cos)))
                     (equal? a b))                                                  ; 2740
                (rubi-list-replace2 ts i j a))
               ((and (or (and (equal? f 'sec) (equal? g 'tan))
                         (and (equal? f 'tan) (equal? g 'sec)))
                     (rubi-neg-struct? b a))                                        ; 2742
                (rubi-list-replace2 ts i j a))
               ((and (or (and (equal? f 'csc) (equal? g 'cot))
                         (and (equal? f 'cot) (equal? g 'csc)))
                     (rubi-neg-struct? b a))                                        ; 2744
                (rubi-list-replace2 ts i j a))
               (else #f)))))
; 2756-2771: постоянное слагаемое i и v*f(z)^2 в j -> слагаемое (u или v)*g(z)^2, i выбрасываем
(define (rubi-trig-one-sq-clause ts)
  (let loop ((i 0))
    (and (< i (length ts))
         (let ((u (nth ts i)))
           (or (let inner ((j 0))
                 (and (< j (length ts))
                      (or (and (not (equal? i j))
                               (let ((sj (rubi-trig-sq-term (nth ts j))))
                                 (and sj (rubi-trig-one-sq-rewrite ts i j u sj))))
                          (inner (+ j 1)))))
               (loop (+ i 1)))))))
(define (rubi-trig-one-sq-rewrite ts i j u sj)
  (let* ((v (car sj)) (f (car (cadr sj))) (z (cadr (cadr sj)))
         (pair (cond ((equal? f 'sin) (and (rubi-neg-struct? u v) (list u 'cos)))   ; 2756
                     ((equal? f 'cos) (and (rubi-neg-struct? u v) (list u 'sin)))   ; 2759
                     ((equal? f 'tan) (and (equal? u v) (list u 'sec)))             ; 2762
                     ((equal? f 'cot) (and (equal? u v) (list u 'csc)))             ; 2765
                     ((equal? f 'sec) (and (rubi-neg-struct? u v) (list v 'tan)))   ; 2768
                     ((equal? f 'csc) (and (rubi-neg-struct? u v) (list v 'cot)))   ; 2771
                     (else #f))))
    (and pair
         (rubi-list-replace2 ts i j (rubi-trig-times (car pair) (list '^ (list (cadr pair) z) 2))))))
; TrigSimplifyAux[u] — IUF.m:2719-2936: сначала тождества с двумя квадратами, затем с одним; иначе u как есть.
; Арифметику здесь не трогаем: TrigSimplify по исходнику применяет только тригонометрические тождества,
; а simplify переупорядочивает произведение и переписывает tan² в sin²/cos², тогда как TrigSimplifyQ (2703)
; сравнивает результат с исходным u — из-за этого правило 4.7.5 #66 («u упрощается») срабатывало на любом
; нетригонометрическом входе (регрессия C0b: ∫x·e^(atanh(a·x)) переставал браться).
; Свёртка чисел в + и * — то, что в исходнике Rubi делает автоматическое вычисление (Plus/Times): результат
; клаузы строится заново, поэтому (+ 1 2) и (* 3 1) надо свернуть самим. Порядок нетригонометрических
; множителей и слагаемых сохраняется: переупорядочивать нельзя (см. комментарий выше про TrigSimplifyQ).
(define (rubi-trig-fold-sum ts)
  (let loop ((s ts) (n 0) (num? #f) (out '()))
    (cond ((null? s)
           (if (null? out)
               n
               (let ((rest (reverse out)))
                 (cons '+ (if (and num? (not (equal? n 0))) (cons n rest) rest)))))
          ((number? (car s)) (loop (cdr s) (+ n (car s)) #t out))
          (else (loop (cdr s) n num? (cons (car s) out))))))
(define (rubi-trig-fold-prod fs)
  (let loop ((s fs) (n 1) (num? #f) (out '()))
    (cond ((null? s)
           (cond ((equal? n 0) 0)
                 ((null? out) n)
                 (else (let ((rest (reverse out)))
                         (cons '* (if (and num? (not (equal? n 1))) (cons n rest) rest))))))
          ((number? (car s)) (loop (cdr s) (* n (car s)) #t out))
          (else (loop (cdr s) n num? (cons (car s) out))))))
(define (rubi-trig-times c e) (if (and (number? c) (equal? c 1)) e (list '* c e)))
(define (rubi-trig-fold u)
  (cond ((not (pair? u)) u)
        ((equal? (car u) '+) (rubi-trig-fold-sum (map rubi-trig-fold (cdr u))))
        ((equal? (car u) '*) (rubi-trig-fold-prod (map rubi-trig-fold (cdr u))))
        (else (cons (car u) (map rubi-trig-fold (cdr u))))))
; IUF.m:2868-2878: u_.*(a_.*csc[v]^m_.+b_.*sin[v]^n_.)^p_. -> u*(a*Cos[v]^2/Sin[v]^m)^p при m+n=2, a+b=0,
; иначе u*((a+b*Sin[v]^(m+n))/Sin[v]^m)^p, IntegersQ[m,n]; то же для sec/cos (2874). rh — голова степени -m, sh — голова
; второго слагаемого, oh — голова квадрата в результате (cos для csc/sin, sin для sec/cos).
; Слагаемое t -> (a m v) для головы h (a — произведение прочих множителей), иначе #f.
(define (rubi-trig-head-term t h)
  (let ((fs (if (and (pair? t) (equal? (car t) '*)) (cdr t) (list t))))
    (let loop ((rest fs) (coef '()) (hit #f))
      (cond ((null? rest) (and hit (list (rubi-product-of (reverse coef)) (car hit) (cadr hit))))
            (else
             (let* ((f (car rest))
                    (m (cond ((and (pair? f) (equal? (car f) h) (= (length f) 2)) (list 1 (cadr f)))
                             ((and (pair? f) (equal? (car f) '^) (= (length f) 3) (pair? (cadr f))
                                   (equal? (car (cadr f)) h) (= (length (cadr f)) 2) (integer? (caddr f)))
                              (list (caddr f) (cadr (cadr f))))
                             (else #f))))
               (if m
                   (and (not hit) (loop (cdr rest) coef m))
                   (loop (cdr rest) (cons f coef) hit))))))))
(define (rubi-trig-recip-sum s rh sh oh)
  (and (pair? s) (equal? (car s) '+) (= (length s) 3)
       (let try-order ((t1 (cadr s)) (t2 (caddr s)) (again #t))
         (let ((r (rubi-trig-head-term t1 rh)) (q (rubi-trig-head-term t2 sh)))
           (or (and r q (equal? (caddr r) (caddr q)) (integer? (cadr q))
                    (let* ((a (car r)) (b (car q)) (m (cadr r)) (n (cadr q)) (v (caddr r))
                           (den (list '^ (list sh v) (- m))))
                      (if (and (equal? (+ m n -2) 0) (equal? (simplify (list '+ a b)) 0))
                          (list '* a (list '^ (list oh v) 2) den)
                          (list '* (list '+ a (list '* b (list '^ (list sh v) (+ m n)))) den))))
               (and again (try-order t2 t1 #f)))))))
(define (rubi-trig-recip-clause u rh sh oh)
  (let ((fs (if (and (pair? u) (equal? (car u) '*)) (cdr u) (list u))))
    (let loop ((i 0))
      (and (< i (length fs))
           (let* ((f (nth fs i))
                  (pw (and (pair? f) (equal? (car f) '^) (= (length f) 3)))
                  (r (rubi-trig-recip-sum (if pw (cadr f) f) rh sh oh)))
             (if r
                 (let* ((nf (if pw (list '^ r (caddr f)) r))
                        (out (let rep ((xs fs) (k 0))
                               (cond ((null? xs) '())
                                     ((equal? k i) (cons nf (rep (cdr xs) (+ k 1))))
                                     (else (cons (car xs) (rep (cdr xs) (+ k 1))))))))
                   (if (null? (cdr out)) (car out) (cons '* out)))
                 (loop (+ i 1))))))))
(define (rubi-trig-simplify-aux u)
  (rubi-trig-fold
   (or (and (pair? u) (equal? (car u) '+)
            (or (rubi-trig-pair-clause (cdr u)) (rubi-trig-one-sq-clause (cdr u))))
       (rubi-trig-recip-clause u 'csc 'sin 'cos)
       (rubi-trig-recip-clause u 'sec 'cos 'sin)
       u)))
(define (rubi-trig-simplify-recur u)
  (if (or (not (pair? u)) (equal? (car u) 'if))
      u
      (rubi-trig-simplify-aux (map rubi-trig-simplify-recur u))))
; RUBI.FLAGS.A: прежний перевод cos^-n -> sec перед разбором (RUBI.TRIG.4, форма ядра) удалён: головы остаются головами
(define (rubi-trig-simplify u)
  (let ((r (rubi-trig-simplify-recur u)))
    (if (equal? r u) (rubi-activate-trig u) (rubi-activate-trig r))))
; TrigSimplifyQ[u] — IUF.m:2703-2704: TrigSimplify действительно меняет u
(define (rubi-trig-simplify-q u)
  (not (equal? (rubi-activate-trig u) (rubi-activate-trig (rubi-trig-simplify-recur u)))))

; RUBI.INERT.HEADS (часть 7): SimplifyIntegrand источника опирается на Simplify, которая знает
; гиперболические тождества (1 - tanh² = sech² и т. п.). Обычный simplify порта их не сводит, поэтому
; 7.3.7 #71 на exp(x)*atanh(tanh(x)) оставлял E^x*sech²x/(1-tanh²x) невзятым. Сводим только точные
; квадратичные пары/константы — без перестановки остальных множителей (как trig-simplify выше).
(define (rubi-hyp-sq-of t)
  (let ((b (and (pair? t) (equal? (car t) '^) (= (length (cdr t)) 2)
                (equal? (caddr t) 2) (cadr t))))
    (and (pair? b) (member? (car b) '(sinh cosh tanh coth sech csch)) (= (length (cdr b)) 1) b)))
(define (rubi-hyp-sq-term t)
  (let ((sq (rubi-hyp-sq-of t)))
    (cond (sq (list 1 sq))
          ((and (pair? t) (equal? (car t) '*))
           (let loop ((fs (cdr t)) (coef '()) (hit #f))
             (cond ((null? fs) (and hit (list (rubi-product-of (reverse coef)) hit)))
                   ((rubi-hyp-sq-of (car fs))
                    (and (not hit) (loop (cdr fs) coef (rubi-hyp-sq-of (car fs)))))
                   (else (loop (cdr fs) (cons (car fs) coef) hit)))))
          (else #f))))
(define (rubi-hyp-pair-clause ts)
  (let loop ((i 0))
    (and (< i (length ts))
         (let ((si (rubi-hyp-sq-term (nth ts i))))
           (or (and si
                    (let inner ((j 0))
                      (and (< j (length ts))
                           (or (and (not (equal? i j))
                                    (let ((sj (rubi-hyp-sq-term (nth ts j))))
                                      (and sj (rubi-hyp-pair-rewrite ts i j si sj))))
                               (inner (+ j 1))))))
               (loop (+ i 1)))))))
(define (rubi-hyp-pair-rewrite ts i j si sj)
  (let ((f (car (cadr si))) (g (car (cadr sj))) (a (car si)) (b (car sj))
        (z (cadr (cadr si))))
    (and (equal? z (cadr (cadr sj)))
         (cond ((and (or (and (equal? f 'cosh) (equal? g 'sinh))
                         (and (equal? f 'sinh) (equal? g 'cosh)))
                     (rubi-neg-struct? b a))
                (rubi-list-replace2 ts i j a))
               ((and (or (and (equal? f 'tanh) (equal? g 'sech))
                         (and (equal? f 'sech) (equal? g 'tanh)))
                     (equal? a b))
                (rubi-list-replace2 ts i j a))
               ((and (or (and (equal? f 'coth) (equal? g 'csch))
                         (and (equal? f 'csch) (equal? g 'coth)))
                     (rubi-neg-struct? b a))
                (rubi-list-replace2 ts i j a))
               (else #f)))))
(define (rubi-hyp-one-sq-clause ts)
  (let loop ((i 0))
    (and (< i (length ts))
         (let ((u (nth ts i)))
           (or (let inner ((j 0))
                 (and (< j (length ts))
                      (or (and (not (equal? i j))
                               (let ((sj (rubi-hyp-sq-term (nth ts j))))
                                 (and sj (rubi-hyp-one-sq-rewrite ts i j u sj))))
                          (inner (+ j 1)))))
               (loop (+ i 1)))))))
(define (rubi-hyp-one-sq-rewrite ts i j u sj)
  (let* ((v (car sj)) (f (car (cadr sj))) (z (cadr (cadr sj)))
         (pair (cond ((equal? f 'tanh) (and (rubi-neg-struct? u v) (list u 'sech)))
                     ((equal? f 'coth) (and (rubi-neg-struct? u v) (list (simplify (list '* -1 u)) 'csch)))
                     ((equal? f 'sinh) (and (equal? u v) (list u 'cosh)))
                     ((equal? f 'cosh) (and (rubi-neg-struct? u v) (list (simplify (list '* -1 u)) 'sinh)))
                     ((equal? f 'sech) (and (rubi-neg-struct? u v) (list u 'tanh)))
                     ((equal? f 'csch) (and (equal? u v) (list u 'coth)))
                     (else #f))))
    (and pair
         (rubi-list-replace2 ts i j (rubi-trig-times (car pair) (list '^ (list (cadr pair) z) 2))))))
(define (rubi-hyp-simplify-aux u)
  (if (and (pair? u) (equal? (car u) '+))
      (let ((r (or (rubi-hyp-pair-clause (cdr u)) (rubi-hyp-one-sq-clause (cdr u)))))
        (if r (rubi-trig-fold r) u))
      u))
(define (rubi-hyp-simplify-recur u)
  (if (or (not (pair? u)) (equal? (car u) 'if))
      u
      (rubi-hyp-simplify-aux (map rubi-hyp-simplify-recur u))))
; ---------- RUBI.MATCH.3: ExpandTrig / ExpandTrigReduce / ExpandTrigExpand / ExpandTrigToExp ----------
; Источник: IUF.m:3362-3370 (ExpandTrig), 4036-4041 (ExpandTrigExpand), 4047-4075 (ExpandTrigReduce и
; NormalizeTrigReduce), 4084-4090 (ExpandTrigToExp). Недостающие в порте примитивы языка правил Rubi —
; TrigReduce (произведение → сумма по формулам произведения), TrigExpand (кратные углы), TrigToExp —
; реализованы ниже; sin/cos разбираются в нижнем регистре, головы правил приходят заглавными (Sin, Cos, Cosh),
; поэтому перед разбором голова приводится к нижнему регистру.
(define (rubi-head-down h)
  (cond ((equal? h 'Sin) 'sin) ((equal? h 'Cos) 'cos) ((equal? h 'Tan) 'tan) ((equal? h 'Cot) 'cot)
        ((equal? h 'Sec) 'sec) ((equal? h 'Csc) 'csc) ((equal? h 'Sinh) 'sinh) ((equal? h 'Cosh) 'cosh)
        ((equal? h 'Tanh) 'tanh) ((equal? h 'Coth) 'coth) ((equal? h 'Sech) 'sech) ((equal? h 'Csch) 'csch)
        (else h)))

; атом-тригонометрия: (sin u), (cosh u)... — степень 1
(define (rubi-trig-atom? e)
  (and (pair? e) (= (length e) 2)
       (member? (rubi-head-down (car e)) '(sin cos sinh cosh))))

; u → список атомов (повторение по целой положительной степени) либо #f (не чистое произведение)
(define (rubi-trig-atoms u)
  (cond ((rubi-trig-atom? u) (list u))
        ((and (pair? u) (equal? (car u) '*) (every? (lambda (f) (rubi-trig-atoms f)) (cdr u)))
         (append-map rubi-trig-atoms (cdr u)))
        ((and (pair? u) (equal? (car u) '^) (integer? (caddr u)) (> (caddr u) 0)
              (rubi-trig-atom? (cadr u)))
         (let loop ((k (caddr u)) (acc '()))
           (if (= k 0) acc (loop (- k 1) (cons (cadr u) acc)))))
        (else #f)))

(define (rubi-trig-repeat e k acc)
  (if (= k 0) acc (rubi-trig-repeat e (- k 1) (cons e acc))))

; пара атомов → два слагаемых (коэффициент . список атомов) или #f, если формулы произведения нет
; знак ведущего числового множителя аргумента: (знак . аргумент) с положительным ведущим числом;
; нужно, чтобы sin(-u) свернулось к -sin u, а cos(-u) — к cos u (иначе слагаемые не собираются)
(define (rubi-trig-arg-sign d)
  (cond ((and (number? d) (< d 0)) (cons -1 (* -1 d)))
        ((and (pair? d) (equal? (car d) '*) (number? (cadr d)) (< (cadr d) 0))
         (cons -1 (simplify (cons '* (cons (* -1 (cadr d)) (cddr d))))))
        (else (cons 1 d))))

; пара атомов → два слагаемых (коэффициент . список атомов) или #f, если формулы произведения нет
; (тригонометрия с гиперболикой не смешивается). Cos четно, sin нечётно — знак уходит в коэффициент.
; слаг «коэффициент × атом» с учётом вырождения: sin 0 = 0 (слагаемое выбрасывается), cos 0 = 1
(define (rubi-trig-mk-term h arg coef)
  (if (equal? arg 0)
      (if (member? h '(sin sinh)) #f (cons coef '()))
      (cons coef (list (list h arg)))))

; пара атомов → 0..2 слагаемых (коэффициент . список атомов) или #f, если формулы произведения нет
; (тригонометрия с гиперболикой не смешивается). Cos четно, sin нечётно — знак уходит в коэффициент.
(define (rubi-trig-pair->terms a b)
  (let* ((fa (rubi-head-down (car a))) (ua (cadr a))
         (fb (rubi-head-down (car b))) (ub (cadr b))
         (s (try (simplify (list '+ ua ub)) (lambda (err) #f)))
         (d (try (simplify (list '- ua ub)) (lambda (err) #f))))
    (and s d
         (let* ((sn (rubi-trig-arg-sign s)) (dn (rubi-trig-arg-sign d))
                (ss (car sn)) (sx (cdr sn)) (sd (car dn)) (dx (cdr dn)))
           (rubi-trig-pair-choice fa fb ss sx sd dx)))))

(define (rubi-trig-pair-choice fa fb ss sx sd dx)
  (let ((t1 (lambda (h arg c) (rubi-trig-mk-term h arg c)))
        (clean (lambda (l) (filter (lambda (x) x) l))))
    (cond
      ((and (equal? fa 'sin) (equal? fb 'sin))
       (clean (list (t1 'cos dx 1/2) (t1 'cos sx -1/2))))
      ((and (equal? fa 'cos) (equal? fb 'cos))
       (clean (list (t1 'cos dx 1/2) (t1 'cos sx 1/2))))
      ((and (equal? fa 'sin) (equal? fb 'cos))
       (clean (list (t1 'sin sx (* 1/2 ss)) (t1 'sin dx (* 1/2 sd)))))
      ((and (equal? fa 'cos) (equal? fb 'sin))
       (clean (list (t1 'sin sx (* 1/2 ss)) (t1 'sin dx (* -1/2 sd)))))
      ((and (equal? fa 'sinh) (equal? fb 'sinh))
       (clean (list (t1 'cosh sx 1/2) (t1 'cosh dx -1/2))))
      ((and (equal? fa 'cosh) (equal? fb 'cosh))
       (clean (list (t1 'cosh sx 1/2) (t1 'cosh dx 1/2))))
      ; cosh u * sinh v = 1/2 (sinh(u+v) - sinh(u-v)): знак разности обратный (у sinh u * cosh v — плюс).
      ; Общая ветка давала плюс и для cosh*sinh: sinh y * cosh^2 y сворачивалось в 3/4 sinh y + 1/4 sinh 3y
      ; (проверка правила 6.7.6 #3 отвергала ответ — t_6_7_1/264).
      ((and (equal? fa 'sinh) (equal? fb 'cosh))
       (clean (list (t1 'sinh sx (* 1/2 ss)) (t1 'sinh dx (* 1/2 sd)))))
      ((and (equal? fa 'cosh) (equal? fb 'sinh))
       (clean (list (t1 'sinh sx (* 1/2 ss)) (t1 'sinh dx (* -1/2 sd)))))
      (else #f))))

; первое слагаемое с парой атомов для свёртки (слагаемые с 'final больше не трогаются)
(define (rubi-trig-first-pair terms)
  (let loop ((l terms))
    (cond ((null? l) #f)
          ((and (>= (length (cdr (car l))) 2) (not (member? 'final (cdr (car l))))) (car l))
          (else (loop (cdr l))))))

; произведение атомов → слагаемые (коэффициент . список атомов); пары, к которым формулы нет,
; остаются произведением (результат всё равно тождественен входу)
(define (rubi-trig-reduce-atoms atoms)
  (let loop ((terms (list (cons 1 atoms))))
    (let ((term (rubi-trig-first-pair terms)))
      (if (not term)
          (map (lambda (t) (cons (car t) (filter (lambda (a) (not (equal? a 'final))) (cdr t)))) terms)
          (let* ((a (car (cdr term))) (b (cadr (cdr term))) (others (cddr (cdr term)))
                 (pair (try (rubi-trig-pair->terms a b) (lambda (err) #f))))
            (if (not pair)
                (loop (map (lambda (x) (if (equal? x term) (cons (car term) (cons 'final (cdr term))) x)) terms))
                (loop (append (map (lambda (p) (cons (* (car term) (car p)) (append (cdr p) others))) pair)
                              (filter (lambda (x) (not (equal? x term))) terms)))))))))


(define (rubi-trig-reduce-term u)
  (let* ((fs (if (and (pair? u) (equal? (car u) '*)) (cdr u) (list u)))
         (trig (filter (lambda (f) (rubi-trig-atoms f)) fs))
         (other (filter (lambda (f) (not (rubi-trig-atoms f))) fs)))
    (if (null? trig)
        u
        (let ((atoms (append-map rubi-trig-atoms trig))
              (coef (cond ((null? other) 1)
                          ((null? (cdr other)) (car other))
                          (else (cons '* other)))))
          (simplify
           (cons '+
                 (map (lambda (t) (simplify (cons '* (cons (* (car t) coef) (cdr t)))))
                      (rubi-trig-reduce-atoms atoms))))))))

; TrigReduce[u]: раскрыть (как в исходнике Rubi) и свернуть каждое слагаемое; сумма — почленно
(define (rubi-trig-reduce u)
  (let ((e (try (expand u) (lambda (err) u))))
    (if (rubi-sumq e)
        (simplify (cons '+ (map rubi-trig-reduce-term (cdr e))))
        (rubi-trig-reduce-term e))))

; NormalizeTrigReduce[a_.*F_[u_]^n_.,x] (IUF.m:4071-4075): a*F[ExpandToSum[u,x]]^n при F, a, n без x
; и многочлене u по x положительной степени; иначе u как есть.
(define (rubi-normalize-trig-reduce v x)
  (cond
    ((and (pair? v) (equal? (car v) '*))
     (let ((a (cadr v)) (inner (cond ((null? (cddr v)) 1) ((null? (cdddr v)) (caddr v)) (else (cons '* (cddr v))))))
       (if (rubi-freeq a x)
           (let ((n (rubi-normalize-trig-reduce inner x)))
             (if (equal? n inner) v (simplify (list '* a n))))
           v)))
    ((and (pair? v) (equal? (car v) '^) (= (length v) 3) (pair? (cadr v)) (= (length (cadr v)) 2)
          (rubi-freeq (caddr v) x) (rubi-freeq (car (cadr v)) x)
          (try (and (polynomial? (cadr (cadr v)) x) (> (degree (cadr (cadr v)) x) 0)) (lambda (err) #f)))
     (list '^ (list (car (cadr v)) (rubi-expand-to-sum (cadr (cadr v)) x)) (caddr v)))
    (else v)))

; ---------- TrigExpand: кратные углы ----------
; sin(k u), cos(k u) при целом k >= 1 — многочлен от sin u, cos u:
;   sin(k u) = sin((k-1)u)cos u + cos((k-1)u)sin u,  cos(k u) = cos((k-1)u)cos u - sin((k-1)u)sin u;
; гиперболические — без смены знака (sinh(k u) = sinh((k-1)u)cosh u + cosh((k-1)u)sinh u,
; cosh(k u) = cosh((k-1)u)cosh u + sinh((k-1)u)sinh u).
(define (rubi-trig-multi h k u)
  (let ((h (rubi-head-down h)))
    (if (<= k 1)
        (list h u)
        (let* ((trig (member? h '(sin cos)))
               (sk (if trig 'sin 'sinh)) (ck (if trig 'cos 'cosh))
               (pn (rubi-trig-multi sk (- k 1) u))
               (qn (rubi-trig-multi ck (- k 1) u))
               (p (list sk u)) (q (list ck u))
               (s (if trig -1 1)))
          (if (member? h '(sin sinh))
              (expand (simplify (list '+ (list '* pn q) (list '* qn p))))
              (expand (simplify (list '+ (list '* qn q) (list '* s pn p)))))))))

; ---------- TrigExpand (встроенная функция языка правил Rubi) ----------
; TrigExpand[u] раскрывает тригонометрические и гиперболические функции СУММ и ЦЕЛЫХ КРАТНЫХ
; аргументов в многочлены от sin/cos (sinh/cosh) отдельных аргументов и раскрывает произведения
; (по документации функции `TrigExpand`):
;   Sin[2 x] -> 2 Cos[x] Sin[x],  Cos[a+b] -> Cos[a] Cos[b] - Sin[a] Sin[b],
;   Sin[3 x] -> 3 Cos[x]^2 Sin[x] - Sin[x]^3,  Cos[2 x] -> Cos[x]^2 - Sin[x]^2;
; tan/sec/csc/cot (и tanh/coth/sech/csch) — отношение sin и cos той же суммы/кратного:
;   Tan[2 x] -> 2 Cos[x] Sin[x]/(Cos[x]^2 - Sin[x]^2). Минус аргумента — по чётности головы
;   (Sin[-2 x] -> -2 Cos[x] Sin[x], Cos[-2 x] -> Cos[x]^2 - Sin[x]^2). Прочее (другие головы,
;   аргумент без сумм и целых кратных) — без изменений.
; Это не утилита IUF.m, а встроенная функция: в правилах её зовут ExpandTrigExpand (IUF.m:4033-4037)
; и правые части (a sin(m x) + b cos(n x))^p.m — Simplify[TrigExpand[a Sin[m ArcTan[x]]+b Sin[n ArcTan[x]]]]^p/(1+x^2).
; Sin[ArcTan[x]], Cos[ArcTan[x]] и т. п. исходник Rubi ВЫЧИСЛЯЕТ правилом вычислителя (x/(1+x^2)^(1/2),
; (1+x^2)^(-1/2)) ещё до TrigExpand; ядро порта так не делает (sin(atan x) остаётся символом), и
; вложенный Int правила получал неберущийся интеграл — поэтому значения тех же композиций подставлены
; здесь (rubi-trig-inverse-value); это единственное отличие от «чистого TrigExpand» (REPORT-RUBI-CASE2.md).
(define *rubi-trig-expand-heads*
  '(sin cos tan sec csc cot sinh cosh tanh coth sech csch))
; нечётные головы: F[-u] = -F[u] (косинус, секанс и их гиперболические пары — чётные)
(define *rubi-trig-expand-odd* '(sin tan csc cot sinh tanh csch coth))

; Отношение для tan/cot/sec/csc и гиперболических пар: (числитель . знаменатель), #f — числитель 1.
(define (rubi-trig-ratio-heads h)
  (cond ((equal? h 'tan) (cons 'sin 'cos))
        ((equal? h 'cot) (cons 'cos 'sin))
        ((equal? h 'sec) (cons #f 'cos))
        ((equal? h 'csc) (cons #f 'sin))
        ((equal? h 'tanh) (cons 'sinh 'cosh))
        ((equal? h 'coth) (cons 'cosh 'sinh))
        ((equal? h 'sech) (cons #f 'cosh))
        ((equal? h 'csch) (cons #f 'sinh))
        (else #f)))

; Аргумент n*u с целым n != 0, 1 -> (n . u); иначе #f.
(define (rubi-trig-angle-multiple w)
  (and (pair? w) (equal? (car w) '*) (>= (length w) 2)
       (number? (cadr w)) (integer? (cadr w))
       (not (equal? (cadr w) 0)) (not (equal? (cadr w) 1))
       (cons (cadr w) (cond ((null? (cddr w)) 1)
                            ((null? (cdddr w)) (caddr w))
                            (else (cons '* (cddr w)))))))

(define (rubi-trig-mul2 a b) (try (simplify (list '* a b)) (lambda (err) (list '* a b))))
(define (rubi-trig-pow-1 a) (try (simplify (list '^ a -1)) (lambda (err) (list '^ a -1))))

; Sin[ArcTan[u]], Cos[ArcTan[u]], Sin[ArcCot[u]], Cos[ArcSin[u]], … — значения, которые исходник Rubi
; получает автовычислением. Корень записан степенью 1/2 — так его держит форма ядра (nf-ex: sqrt -> ^1/2),
; и произведения таких множителей сразу складываются: Sin[2 ArcTan[u]] -> 2 u (1+u^2)^(-1) = 2 u/(1+u^2).
;   Sin[ArcTan[u]] = u (1+u^2)^(-1/2),  Cos[ArcTan[u]] = (1+u^2)^(-1/2),  Tan[ArcTan[u]] = u,
;   Sin[ArcCot[u]] = (1+u^2)^(-1/2),    Cos[ArcCot[u]] = u (1+u^2)^(-1/2),
;   Sin[ArcSin[u]] = u,                 Cos[ArcSin[u]] = (1-u^2)^(1/2),
;   Cos[ArcCos[u]] = u,                 Sin[ArcCos[u]] = (1-u^2)^(1/2).
; #f — композиция не из таблицы (в т. ч. гиперболические головы: их исходник Rubi здесь не вычисляет).
(define (rubi-trig-inverse-value h w)
  (if (and (pair? w) (= (length w) 2))
      (let* ((ih (rubi-head-down (car w))) (u (cadr w))
             (p1 (list '^ (list '+ 1 (list '^ u 2)) -1/2))     ; (1+u^2)^(-1/2)
             (q1 (list '^ (list '+ 1 (list '^ u 2)) 1/2))      ; (1+u^2)^(1/2)
             (p2 (list '^ (list '- 1 (list '^ u 2)) 1/2)))     ; (1-u^2)^(1/2)
        (cond
          ((equal? ih 'atan)
           (cond ((equal? h 'sin) (rubi-trig-mul2 u p1))
                 ((equal? h 'cos) p1)
                 ((equal? h 'tan) u)
                 ((equal? h 'cot) (rubi-trig-pow-1 u))
                 ((equal? h 'sec) q1)
                 ((equal? h 'csc) (rubi-trig-mul2 q1 (rubi-trig-pow-1 u)))
                 (else #f)))
          ((equal? ih 'acot)
           (cond ((equal? h 'sin) p1)
                 ((equal? h 'cos) (rubi-trig-mul2 u p1))
                 ((equal? h 'tan) (rubi-trig-pow-1 u))
                 ((equal? h 'cot) u)
                 ((equal? h 'sec) q1)
                 ((equal? h 'csc) (rubi-trig-mul2 q1 u))
                 (else #f)))
          ((equal? ih 'asin)
           (cond ((equal? h 'sin) u)
                 ((equal? h 'cos) p2)
                 ((equal? h 'tan) (rubi-trig-mul2 u (rubi-trig-pow-1 p2)))
                 (else #f)))
          ((equal? ih 'acos)
           (cond ((equal? h 'cos) u)
                 ((equal? h 'sin) p2)
                 ((equal? h 'tan) (rubi-trig-mul2 p2 (rubi-trig-pow-1 u)))
                 (else #f)))
          (else #f)))
      #f))

; (sin суммы . cos суммы) для семейства h (sin — тригонометрическое, sinh — гиперболическое):
;   sin(u+R) = sin u cos R + cos u sin R,  cos(u+R) = cos u cos R - sin u sin R
; (у гиперболических знак «+» в обоих); произведения раскрываются (Expand).
(define (rubi-trig-sum-sc h terms)
  (if (null? terms)
      (cons 0 1)
      (let* ((u (car terms))
             (r (rubi-trig-sum-sc h (cdr terms)))
             (sr (car r)) (cr (cdr r))
             (su (rubi-trig-expand-fn h u))
             (cu (rubi-trig-expand-fn (if (equal? h 'sin) 'cos 'cosh) u))
             (sg (if (equal? h 'sin) -1 1))
             (ps (list '+ (list '* su cr) (list '* cu sr)))
             (pc (list '+ (list '* cu cr) (list '* sg su sr))))
        (cons (try (expand (simplify ps)) (lambda (err) ps))
              (try (expand (simplify pc)) (lambda (err) pc))))))

; F[u+v+…]: sin/cos/sinh/cosh — многочлен от sin/cos слагаемых; tan/sec/csc/cot (и гиперболические
; пары) — отношение таких многочленов (как у исходника Rubi: дробь не раскрывается).
(define (rubi-trig-expand-sum h terms)
  (cond ((null? terms) (if (member? h '(cos sec cosh sech)) 1 0))
        ((null? (cdr terms)) (rubi-trig-expand-fn h (car terms)))
        (else
         (let* ((fam (if (member? h '(sinh cosh tanh coth sech csch)) 'sinh 'sin))
                (sc (rubi-trig-sum-sc fam terms)))
           (cond ((equal? h fam) (car sc))                                ; sin / sinh
                 ((equal? h (if (equal? fam 'sin) 'cos 'cosh)) (cdr sc))  ; cos / cosh
                 (else
                  (let* ((r (rubi-trig-ratio-heads h))
                         (num (if (car r) (car sc) 1))
                         (den (cdr sc)))
                    (rubi-trig-mul2 num (rubi-trig-pow-1 den)))))))))

; F[n*u] при целом n (в т.ч. отрицательном): кратный угол — rubi-trig-multi, для tan/sec/… — через
; sin и cos того же кратного; знак отрицательного аргумента — по чётности головы. В результате
; остаются sin/cos исходного аргумента (например (atan x)) — их дораскрывает rubi-trig-expand.
(define (rubi-trig-expand-multiple h k u)
  (let* ((n (abs k))
         (r (rubi-trig-ratio-heads h))
         (v (if r
                (let ((num (if (car r) (rubi-trig-multi (car r) n u) 1))
                      (den (rubi-trig-multi (cdr r) n u)))
                  (rubi-trig-mul2 num (rubi-trig-pow-1 den)))
                (rubi-trig-multi h n u)))
         (v (if (and (< k 0) (member? h *rubi-trig-expand-odd*))
                (rubi-trig-mul2 -1 v)
                v)))
    ; в v остались sin/cos исходного аргумента (например (atan x)) — дораскрыть их (и сложить
    ; одинаковые множители: Sin[2 ArcTan[u]] -> 2 u (1+u^2)^(-1))
    (try (simplify (rubi-trig-expand v)) (lambda (err) v))))

; F[w] для одной тригонометрической головы: сумма, целое кратное или композиция с обратной
; тригонометрией (см. шапку раздела); иначе — как есть (аргумент всё равно обходится).
(define (rubi-trig-expand-fn h w)
  (let ((iv (try (rubi-trig-inverse-value h w) (lambda (err) #f)))
        (m (try (rubi-trig-angle-multiple w) (lambda (err) #f))))
    (cond (iv iv)
          ((rubi-sumq w) (rubi-trig-expand-sum h (cdr w)))
          (m (rubi-trig-expand-multiple h (car m) (cdr m)))
          (else (list h (rubi-trig-expand w))))))

; множители произведения после раскрытия: вложенные произведения вкладываются (у исходника Rubi
; TrigExpand раскрывает и произведения: TrigExpand[3 Sin[2 x]] -> 6 Cos[x] Sin[x])
(define (rubi-trig-expand-factors fs)
  (cond ((null? fs) '())
        ((and (pair? (car fs)) (equal? (car (car fs)) '*))
         (append (rubi-trig-expand-factors (cdr (car fs)))
                 (rubi-trig-expand-factors (cdr fs))))
        (else (cons (car fs) (rubi-trig-expand-factors (cdr fs))))))

(define (rubi-trig-expand u)
  (cond ((not (pair? u)) u)
        ((equal? (car u) 'quote) u)
        ((and (member? (rubi-head-down (car u)) *rubi-trig-expand-heads*) (= (length u) 2))
         (rubi-trig-expand-fn (rubi-head-down (car u)) (cadr u)))
        ((equal? (car u) '*)
         (let ((fs (rubi-trig-expand-factors (map rubi-trig-expand (cdr u)))))
           (cond ((null? fs) 1)
                 ((null? (cdr fs)) (car fs))
                 (else (try (simplify (cons '* fs)) (lambda (err) (cons '* fs)))))))
        (else (cons (car u) (map rubi-trig-expand (cdr u))))))

; TrigToExp: sin u = (e^(i u) - e^(-i u))/(2 i), cos u = (e^(i u) + e^(-i u))/2,
; sinh u = (e^u - e^(-u))/2, cosh u = (e^u + e^(-u))/2. Прочие головы (tan, sec, обратные) не трогаются.
; CONVEYOR.6.7.1: TrigToExp вычисляет и tan, cot, sec, csc, tanh, coth, sech, csch (у источника TrigToExp[Coth[z]] =
; (E^-z + E^z)/(-E^-z + E^z)); раньше эти головы оставались как есть, и 6.7.7 #41 / 4.7.7 #43 для
; E^(c+dx)·coth·csch (G, H — любые головы) возвращали подынтегральное без изменений (петля до бюджета).
(define (rubi-trig-to-exp u)
  (cond ((not (pair? u)) u)
        ((and (= (length u) 2) (member? (rubi-head-down (car u)) '(tan cot sec csc tanh coth sech csch)))
         (let* ((h (rubi-head-down (car u))) (a (cadr u)))
           (rubi-trig-to-exp
            (case h
              ((tan) (list '/ (list 'sin a) (list 'cos a)))
              ((cot) (list '/ (list 'cos a) (list 'sin a)))
              ((sec) (list '/ 1 (list 'cos a)))
              ((csc) (list '/ 1 (list 'sin a)))
              ((tanh) (list '/ (list 'sinh a) (list 'cosh a)))
              ((coth) (list '/ (list 'cosh a) (list 'sinh a)))
              ((sech) (list '/ 1 (list 'cosh a)))
              (else (list '/ 1 (list 'sinh a)))))))
        ((and (= (length u) 2) (member? (rubi-head-down (car u)) '(sin cos sinh cosh)))
         (let* ((h (rubi-head-down (car u))) (w (cadr u))
                (trig (member? h '(sin cos)))
                (ex (list '^ 'E (list '* (if trig '%i 1) w)))
                (em (list '^ 'E (list '* (if trig (list '* -1 '%i) -1) w)))
                (num (if (member? h '(sin sinh)) (list '- ex em) (list '+ ex em)))
                ; CONVEYOR.4.7.6: 2i только у sin (Cos z = (E^(iz)+E^(-iz))/2): раньше и у cos — ответ вдвое мнимый
                (den (if (equal? h 'sin) (list '* 2 '%i) 2)))
           (try (simplify (list '/ num den)) (lambda (err) u))))
        (else (cons (car u) (map rubi-trig-to-exp (cdr u))))))

; ExpandTrigExpand[u,F,v,m,n,x] (IUF.m:4036-4041):
;   w = ReplaceAll[Expand[TrigExpand[F[n x]]^m, x], x -> v]; сумма — почленно с множителем u, иначе u*w.
; Неподдерживаемая голова или нецелое n — поведение до шага (u без изменений).
(define (rubi-expand-trig-expand u f v m n x)
  (let* ((h (rubi-head-down (if (pair? f) (car f) f)))
         ; TrigExpand[F[n x]] — общая функция (rubi-trig-expand), а не только кратный угол: при n = 1
         ; аргумент F раскрывать нечего (rubi-trig-angle-multiple ждёт n != 1)
         (w0 (and (member? h '(sin cos sinh cosh)) (integer? n) (> n 0)
                  (try (rubi-trig-expand (list h (if (equal? n 1) x (list '* n x))))
                       (lambda (err) #f)))))
    (if (not w0)
        u
        (let ((w (try (expand (simplify (list '^ w0 m))) (lambda (err) #f))))
          (if (not w)
              u
              (let ((wr (try (subst (list (list 'x v)) w) (lambda (err) #f))))
                (if (not wr)
                    u
                    (if (rubi-sumq wr)
                        (simplify (cons '+ (map (lambda (t) (list '* u t)) (cdr wr))))
                        (simplify (list '* u wr))))))))))

; ExpandTrigToExp[внутр,u,x] (IUF.m:4087-4090): w = TrigToExp[u]; множители внутр*u приводятся
; SimplifyIntegrand, затем ExpandIntegrand[FreeFactors[w,x], NonfreeFactors[w,x], x].
(define (rubi-expand-trig-to-exp-3 a u v x)
  (let* ((w (try (rubi-trig-to-exp v) (lambda (err) v)))
         (w (if (rubi-sumq w)
                (simplify (cons '+ (map (lambda (t) (rubi-simplify-integrand (list '* a u t) x)) (cdr w))))
                (rubi-simplify-integrand (list '* a u w) x)))
         ; RUBI.SYM.4: ExpandTrigToExp в исходнике раскрывает скобки (ExpandTrigToExpAux заканчивается
         ; ExpandIntegrand, а тот в исходнике Rubi раскрывает произведение по сумме). Здесь ExpandIntegrand
         ; возвращал (* (* 1/2 E^x) (+ E^x E^-x)) — произведение, НЕ раскрытое по сумме, и вложенный Int
         ; не мог его взять: ∫E^x cosh x и ∫exp(asinh x) (через 7.1.6 #15) уходили в unknown.
         (r (try (rubi-expand-integrand (rubi-free-factors w x) (rubi-nonfree-factors w x) x)
                 (lambda (err) w))))
    (try (expand r) (lambda (err) r))))

; ExpandTrigReduce[u,x] (IUF.m:4060-4075): ExpandTrigReduceAux = Expand[TrigReduce[u]] с NormalizeTrigReduce;
; ExpandTrigReduce[внутр,v,x] (IUF.m:4047-4051): w = ExpandTrigReduce[v,x], сумма — почленно с множителем внутр.
; Служебная клауза 4055 (Sinh/Cosh с числовым сдвигом) не нужна: свёртка не переводит гиперболические
; в экспоненты, она сразу даёт формулы произведения.
(define (rubi-expand-trig-reduce-aux u x)
  (let* ((v (try (expand (rubi-trig-reduce u)) (lambda (err) u))))
    (if (rubi-sumq v)
        (simplify (cons '+ (map (lambda (t) (rubi-normalize-trig-reduce t x)) (cdr v))))
        (rubi-normalize-trig-reduce v x))))

; ExpandTrig[u,x] (IUF.m:3362) = ActivateTrig[ExpandIntegrand[u,x]];
; ActivateTrig в порте переводит i-sin…i-csc в активные sin…csc (и мнимый аргумент — в гиперболический).
(define (rubi-expand-trig-1 u x)
  (try (rubi-activate-trig (rubi-expand-integrand u x))
       (lambda (err) (try (rubi-activate-trig u) (lambda (e2) u)))))

; ExpandTrig[u,x] (2 аргумента) и ExpandTrig[u,v,x] (3) — диспетчер по числу аргументов;
; 3-аргументная форма IUF.m:3365-3369: z = ActivateTrig[u], w = ExpandTrig[v,x].
(define (rubi-expand-trig u v &rest more)
  (if (null? more)
      (rubi-expand-trig-1 u v)
      (let ((w (rubi-expand-trig-1 v (car more)))
            (z (rubi-activate-trig u)))
        (if (rubi-sumq w)
            (simplify (cons '+ (map (lambda (t) (list '* z t)) (cdr w))))
            (simplify (list '* z w))))))

; ExpandTrigReduce[u,x] (2) и ExpandTrigReduce[u,v,x] (3)
(define (rubi-expand-trig-reduce u v &rest more)
  (if (null? more)
      (rubi-expand-trig-reduce-aux u v)
      (let ((w (rubi-expand-trig-reduce-aux v (car more))))
        (if (rubi-sumq w)
            (simplify (cons '+ (map (lambda (t) (list '* u t)) (cdr w))))
            (simplify (list '* u w))))))

; ExpandTrigToExp[u,x] (2) и ExpandTrigToExp[u,v,x] (3)
(define (rubi-expand-trig-to-exp u v &rest more)
  (if (null? more)
      (rubi-expand-trig-to-exp-3 1 1 u v)
      (rubi-expand-trig-to-exp-3 1 u v (car more))))
(define (rubi-function-expand u x) u)
; RationalFunctionExpand[u,x] — IUF.m:1644-1660. Раньше была заглушка (возвращала u), из-за неё
; 9.3 #46/#49 (u/(a+b*x^n) при IGtQ[n,0]) и 1.2.3.5 #18 не раскладывали рациональный множитель
; (t_1_3_2/167, t_3_3/289).
(define (rubi-rational-function-expand u x)
  (let ((fr (rubi-rfe-fraction-factor u x)))
    (if fr
        ; u_*v_^n_ при FractionQ[n] && v=!=x: раскладывается остаток, множитель v^n распределяется.
        (let* ((v (car fr)) (n (cadr fr)) (rest (caddr fr))
               (w (rubi-rational-function-expand rest x))
               (vn (list '^ v n)))
          (if (rubi-sumq w)
              (cons '+ (map (lambda (t) (simplify (list '* t vn))) (cdr w)))
              (simplify (list '* w vn))))
        (let ((v (rubi-expand-integrand u x)))
          (if (and (not (equal? v u)) (not (rubi-rfe-special-q u x)))
              v
              (let ((v (rubi-expand-integrand (rubi-rational-function-factors u x) x))
                    (w (rubi-nonrational-function-factors u x)))
                (if (rubi-sumq v)
                    (cons '+ (map (lambda (t) (simplify (list '* t w))) (cdr v)))
                    (simplify (list '* v w)))))))))

; первый образец RationalFunctionExpand: u_*v_^n_ с FractionQ[n] и v =!= x -> (v n остаток) или #f
(define (rubi-rfe-fraction-factor u x)
  (if (rubi-productq u)
      (let loop ((fs (cdr u)) (i 0))
        (if (null? fs)
            #f
            (let ((f (car fs)))
              (if (and (pair? f) (equal? (car f) '^) (equal? (length f) 3)
                       (rubi-fractionq (caddr f)) (not (equal? (cadr f) x)))
                  (list (cadr f) (caddr f) (rubi-ei-prod-of (rubi-remove-nth fs i)))
                  (loop (cdr fs) (+ i 1))))))
      #f))

; MatchQ[u, x^m_.*(c_+d_.*x)^p_/(a_+b_.*x^n_) /; FreeQ[{a,b,c,d,p},x] && IntegersQ[m,n] && m==n-1]
; — форму, ради которой RationalFunctionExpand не раскрывает u (IUF.m:1654).
(define (rubi-rfe-special-q u x)
  (let* ((fs (if (rubi-productq u) (cdr u) (list u)))
         ; x^m (m целое; голый x — степень 1)
         (m (let loop ((l fs) (acc #f))
              (cond ((null? l) acc)
                    ((equal? (car l) x) (if acc acc 1))
                    ((and (pair? (car l)) (equal? (car (car l)) '^) (equal? (length (car l)) 3)
                          (equal? (cadr (car l)) x) (integer? (caddr (car l))))
                     (if acc acc (caddr (car l))))
                    (else (loop (cdr l) acc)))))
         ; (c+d*x)^p, p свободен от x, основание линейно
         (lin (let loop ((l fs))
                (cond ((null? l) #f)
                      ((and (pair? (car l)) (equal? (car (car l)) '^) (equal? (length (car l)) 3)
                            (not (contains-sym? (caddr (car l)) x))
                            (rubi-linear-match-q (cadr (car l)) x))
                       #t)
                      (else (loop (cdr l))))))
         ; (a+b*x^n)^(-1), n целое
         (bin (let loop ((l fs))
                (cond ((null? l) #f)
                      ((and (pair? (car l)) (equal? (car (car l)) '^) (equal? (length (car l)) 3)
                            (equal? (caddr (car l)) -1)
                            (let ((abn (rubi-binomial-parts (cadr (car l)) x)))
                              (and abn (integer? (caddr abn))
                                   (not (contains-sym? (car abn) x))
                                   (not (contains-sym? (cadr abn) x)))))
                       (rubi-binomial-parts (cadr (car l)) x))
                      (else (loop (cdr l)))))))
    (and m lin bin (equal? m (- (caddr bin) 1)))))
(define (rubi-rational-function-q u x) (and (rubi-polynomialq (numer u) x) (rubi-polynomialq (denom u) x)))
; IntegerPowerQ[u]: u = v^n при целом n
(define (rubi-integer-power-q u)
  (and (pair? u) (equal? (car u) '^) (integer? (caddr u))))
; RationalFunctionExponents[u,x] — IUF.m: (показатель числителя, показатель знаменателя) для
; многочлена/рациональной функции; рекурсия по ^ с целым показателем, произведению и сумме (через Together).
; Было заглушкой '() — вторая клауза SimplerIntegrandQ всегда сравнивала 0 с 0.
(define (rubi-rational-function-exponents u x)
  (cond ((rubi-polynomialq u x) (list (rubi-safe-degree u x) 0))
        ; a/b в порте может остаться делением (в исходнике Rubi это Times[a, Power[b,-1]])
        ((and (pair? u) (equal? (car u) '/) (equal? (length u) 3))
         (rubi-rational-function-exponents (list '* (cadr u) (list '^ (caddr u) -1)) x))
        ((rubi-integer-power-q u)
         (let ((n (caddr u))
               (e (rubi-rational-function-exponents (cadr u) x)))
           (if (> n 0)
               (list (* n (car e)) (* n (cadr e)))
               (list (* (- n) (cadr e)) (* (- n) (car e))))))
        ((rubi-productq u)
         (let ((e1 (rubi-rational-function-exponents (cadr u) x))
               (e2 (rubi-rational-function-exponents (rubi-rest-product u) x)))
           (list (+ (car e1) (car e2)) (+ (cadr e1) (cadr e2)))))
        ((rubi-sumq u)
         (let ((v (try (together u) (lambda (err) #f))))
           (cond ((not v) (list 0 0))
                 ((rubi-sumq v)
                  (let ((e1 (rubi-rational-function-exponents (cadr u) x))
                        (e2 (rubi-rational-function-exponents (rubi-rest-sum u) x)))
                    (list (max (+ (car e1) (cadr e2)) (+ (car e2) (cadr e1)))
                          (+ (cadr e1) (cadr e2)))))
                 (else (rubi-rational-function-exponents v x)))))
        (else (list 0 0))))
; PiecewiseLinearQ[u,x]: производная u по x не зависит от x (IntegrationUtilityFunctions.m,
; клауза PiecewiseLinearQ, строка 7433). Три случая по исходнику: линейность, Log[c*F^v]
; с F и c, свободными от x, и v линейным, и пара F[G[v]] из таблицы обратных функций.
(define (rubi-prod-free-part fs x)
  (if (null? fs)
      1
      (let ((f (car fs)))
        (if (contains-sym? f x)
            (rubi-prod-free-part (cdr fs) x)
            (let ((r (rubi-prod-free-part (cdr fs) x)))
              (cond ((equal? r 1) f) (else (list '* f r))))))))

(define (rubi-piecewise-linear-pair-q f g)
  ; Пары {F,G} — ровно таблица IUF.m:7436-7439: {ArcTanh,Tanh},{ArcTanh,Coth},{ArcCoth,Coth},
  ; {ArcCoth,Tanh},{ArcTan,Tan},{ArcTan,Cot},{ArcCot,Cot},{ArcCot,Tan}. Пары с acot и coth/tanh
  ; (смешение ArcCoth с ArcCot) в источнике нет — acot(coth u) кусочно-линейной не считается.
  (member? (list f g) '((atanh tanh) (atanh coth) (acoth coth) (acoth tanh)
                        (atan tan) (atan cot) (acot cot) (acot tan))))

; Первая клауза исходника — LinearQ, а не LinearMatchQ: LinearQ[u,x] = PolyQ[u,x,1] (степень ровно 1),
; постоянная (символ F, число) линейной НЕ считается. Это принципиально: 9.2-2 #15/#16 берут
; u^m*v^n по PiecewiseLinearQ[u,v,x], и с мягким признаком (степень <= 1) правило принимало v=F за
; "линейную" функцию, после чего интеграл t_2_3/350 считался как интеграл от степени по x при
; постоянном F^(a+b/(c+d*x)^3) — неверный ответ.
(define (rubi-piecewise-linear1-q u x)
  (or (rubi-linearq u x)
      (and (pair? u) (equal? (car u) 'log) (equal? (length u) 2)
           (let ((w (cadr u)))
             (cond
               ((and (pair? w) (equal? (car w) '^))
                (and (not (contains-sym? (cadr w) x))
                     (rubi-linearq (caddr w) x)))
               ((and (pair? w) (equal? (car w) '*))
                (let ((xp (let loop ((fs (cdr w)) (acc '()))
                            (cond ((null? fs) (cond ((null? acc) #f)
                                                    ((null? (cdr acc)) (car acc))
                                                    (else (cons '* acc))))
                                  ((contains-sym? (car fs) x) (loop (cdr fs) (cons (car fs) acc)))
                                  (else (loop (cdr fs) acc))))))
                  (and xp (pair? xp) (equal? (car xp) '^)
                       (not (contains-sym? (cadr xp) x))
                       (not (contains-sym? (rubi-prod-free-part (cdr w) x) x))
                       (rubi-linearq (caddr xp) x))))
               (else #f))))
      (and (pair? u) (pair? (cadr u)) (equal? (length u) 2) (equal? (length (cadr u)) 2)
           (rubi-piecewise-linear-pair-q (car u) (car (cadr u)))
           (rubi-linearq (cadr (cadr u)) x))))

; Двух- и трёхаргументная формы: PiecewiseLinearQ[u,x] и PiecewiseLinearQ[u,v,x]
(define (rubi-piecewise-linear-q u &rest rest)
  (let ((x (cond ((equal? (length rest) 1) (car rest))
                 ((equal? (length rest) 2) (cadr rest))
                 (else #f))))
    (and x
         (rubi-piecewise-linear1-q u x)
         (if (equal? (length rest) 2) (rubi-piecewise-linear1-q (car rest) x) #t))))
(define (rubi-inverse-function-of-linear u x)
  (cond ((or (not (pair? u)) (rubi-calculus-q u) (rubi-freeq u x)) #f)
        ((and (rubi-inverse-function-q u) (pair? (cdr u)) (rubi-linearq (cadr u) x)) u)
        (else (let loop ((ts (cdr u)))
                (cond ((null? ts) #f)
                      (else (let ((r (rubi-inverse-function-of-linear (car ts) x)))
                              (if r r (loop (cdr ts))))))))))
; FunctionOfInverseLinear[u,x] — IUF.m:4234-4256: функция от обратного линейного двучлена 1/(a+b*x);
; возвращает список (a b) числителя (c d) двучлена, иначе False. Второй аргумент — накопленный список.
(define (rubi-function-of-inverse-linear u x) (rubi-function-of-inverse-linear-1 u 'null x))
(define (rubi-function-of-inverse-linear-1 u lst x)
  (cond ((rubi-freeq u x) lst)
        ((equal? u x) #f)
        ((rubi-quotient-of-linears-q u x)
         (let* ((q (rubi-quotient-of-linears-parts u x))
                (tmp (and (pair? q) (cddr q))))
           (cond ((not tmp) #f)
                 ((rubi-zero? (cadr tmp)) #f)                                  ; 4245: b^2 = 0
                 ((equal? lst 'null) tmp)                                      ; 4247-4248
                 (else (if (equal? 0 (simplify (- (* (car lst) (cadr tmp))
                                                 (* (cadr lst) (car tmp)))))   ; 4249
                           lst
                           #f)))))
        ((rubi-calculus-q u) #f)
        (else (let loop ((ts (cdr u)) (w lst))
                (cond ((null? ts) w)
                      (else (let ((r (rubi-function-of-inverse-linear-1 (car ts) w x)))
                              (if (equal? r #f) #f (loop (cdr ts) r)))))))))
; ---------- KnownTrigIntegrandQ[u,x] — IUF.m:7384-7391 ----------
; u — «известный» тригонометрический подынтеграл над головами heads:
;   u === 1 (7385);
;   (a_.+b_.*f[e_.+f_.*x])^m_. (7386);
;   (a_.+b_.*f[..])^m_.*(A_.+B_.*f[..]) (7387);
;   A_.+C_.*f[..]^2 (7388);  A_.+B_.*f[..]+C_.*f[..]^2 (7389);
;   (a_.+b_.*f[..])^m_.*(A_.+C_.*f[..]^2) (7390);
;   (a_.+b_.*f[..])^m_.*(A_.+B_.*f[..]+C_.*f[..]^2) (7391);
; где f — голова из heads, а все прочие буквы (a,b,A,B,C,e,f,m) свободны от x.
; Как считаем: находим в u единственное тригонометрическое ядро k=(f арг) с линейным (или свободным
; от x) аргументом, подставляем k -> rubi-zz и смотрим на форму результата: клаузы 7388/7389 — это
; многочлен по zz степени ≤ 2 со свободными от x коэффициентами, 7386 — (линейный по zz)^m, а
; 7387/7390/7391 — произведение (линейного по zz)^m на такой многочлен (7387 — степень ≤ 1,
; частный случай). Допущение порта: свободный от x множитель считается многочленом степени 0
; (в исходнике клауза требует плюс A_+...), т.е. 3*(1+sin x)^2 у нас тоже «известный»; ответ
; всё равно проверяется сертификатом, поэтому расширение безопасно и снимает гонку с simplify.
;
; ядро: первый сверху вниз узел (f арг), f из heads, арг = e+f*x (e, f свободны от x)
(define (rubi-trig-kernel-in u heads x)
  (cond ((not (pair? u)) #f)
        ((and (member? (car u) heads)
              (null? (cddr u))
              (or (rubi-freeq (cadr u) x) (rubi-linearq (cadr u) x)))
         u)
        (else (let loop ((fs (cdr u)))
                (cond ((null? fs) #f)
                      (else (or (rubi-trig-kernel-in (car fs) heads x)
                                (loop (cdr fs)))))))))
; слагаемое b*zz (b свободно от x) или само zz
(define (rubi-zz-linear-term-q t zz x)
  (cond ((equal? t zz) #t)
        ((and (pair? t) (equal? (car t) '*))
         (cond ((and (= (length (cdr t)) 2) (equal? (cadr t) zz)) (rubi-freeq (caddr t) x))
               ((and (= (length (cdr t)) 2) (equal? (caddr t) zz)) (rubi-freeq (cadr t) x))
               (else #f)))
        (else #f)))
; v = a+b*zz, оба слагаемых свободны от x (база клаузы 7386)
(define (rubi-zz-lin-pair-q v zz x)
  (and (pair? v) (equal? (car v) '+) (= (length (cdr v)) 2)
       (let ((t1 (cadr v)) (t2 (caddr v)))
         (or (and (rubi-freeq t1 x) (rubi-zz-linear-term-q t2 zz x))
             (and (rubi-freeq t2 x) (rubi-zz-linear-term-q t1 zz x))))))
; v = (a+b*zz)^m, m свободно от x (клауза 7386)
(define (rubi-zz-pow-linear-q v zz x)
  (and (pair? v) (equal? (car v) '^) (= (length (cdr v)) 2)
       (rubi-freeq (caddr v) x)
       (rubi-zz-lin-pair-q (cadr v) zz x)))
; многочлен по zz степени 0..d со свободными от x коэффициентами (клаузы 7388/7389)
(define (rubi-zz-poly-q v zz x d)
  (and (rubi-polynomialq v zz)
       (let ((deg (rubi-safe-degree v zz)))
         (and (>= deg 0) (<= deg d)
              (let loop ((i 0))
                (cond ((> i deg) #t)
                      ; ошибка coeff (не многочлен) — считаем коэффициент зависящим от x, т.е. отказ
                      ((rubi-freeq (try (coeff v zz i) (lambda (err) x)) x) (loop (+ i 1)))
                      (else #f)))))))
; множители произведения; деление — умножение на отрицательную степень (Times/Power в исходнике Rubi):
; 1/(a+b sec x)^2 — это (a+b sec x)^(-2), а не ((a+b sec x)^2)^(-1)
(define (rubi-negate-exponent f)
  (if (and (pair? f) (equal? (car f) '^) (= (length (cdr f)) 2))
      (let ((e (caddr f)))
        (list '^ (cadr f) (if (number? e) (- 0 e) (list '- e))))
      (list '^ f -1)))
(define (rubi-product-factors v)
  (cond ((and (pair? v) (equal? (car v) '*)) (cdr v))
        ((and (pair? v) (equal? (car v) '/) (= (length (cdr v)) 2))
         (append (rubi-product-factors (cadr v))
                 (map rubi-negate-exponent (rubi-product-factors (caddr v)))))
        (else (list v))))
(define (rubi-product-of xs)
  (cond ((null? xs) 1) ((null? (cdr xs)) (car xs)) (else (cons '* xs))))
(define (rubi-product-without fs i)
  (let loop ((xs fs) (k 0) (acc '()))
    (cond ((null? xs) (rubi-product-of (reverse acc)))
          ((equal? k i) (loop (cdr xs) (+ k 1) acc))
          (else (loop (cdr xs) (+ k 1) (cons (car xs) acc))))))
; v после подстановки ядра: клаузы 7386-7391
(define (rubi-known-trig-shape-q v zz x)
  (or (rubi-zz-lin-pair-q v zz x)      ; 7386 при m = 1
      (rubi-zz-pow-linear-q v zz x)    ; 7386
      (rubi-zz-poly-q v zz x 2)        ; 7388/7389
      (let ((fs (rubi-product-factors v)))
        (and (pair? (cdr fs))
             (let loop ((i 0))
               (and (< i (length fs))
                    (or (and (or (rubi-zz-pow-linear-q (nth fs i) zz x)
                                 (rubi-zz-lin-pair-q (nth fs i) zz x))
                             (let ((rest (rubi-product-without fs i)))
                               (or (rubi-zz-lin-pair-q rest zz x)     ; 7387
                                   (rubi-zz-poly-q rest zz x 2))))    ; 7390/7391
                        (loop (+ i 1)))))))))
; структурная замена подвыражения: subst из PolyBuiltins работает по многочленам и тригонометрический
; узел не заменяет, а simplify после подстановки переписывает tan² в sin²/cos² — здесь ни того, ни другого
(define (rubi-subst-tree u old new)
  (cond ((equal? u old) new)
        ((pair? u) (cons (rubi-subst-tree (car u) old new)
                         (rubi-subst-tree (cdr u) old new)))
        (else u)))
(define (rubi-known-trig-integrand-q heads u x)
  (or (equal? u 1)
      (let ((k (rubi-trig-kernel-in u heads x)))
        (and k (rubi-known-trig-shape-q (rubi-subst-tree u k 'rubi-zz) 'rubi-zz x)))))
; четыре обёртки — IUF.m:7368/7372/7376/7380. В источнике списки голов — строчные (инертные) имена: эти
; утилиты вызываются из клауз инертных глав (4.7.1 #9 и др.), т.е. на инертной записи. Индексы бывают в
; обеих записях, поэтому наборы включают и активные имена (RUBI.INERT.HEADS).
(define (rubi-known-sine-integrand-q u x) (rubi-known-trig-integrand-q '(sin cos i-sin i-cos) u x))
(define (rubi-known-tangent-integrand-q u x) (rubi-known-trig-integrand-q '(tan i-tan) u x))
(define (rubi-known-cotangent-integrand-q u x) (rubi-known-trig-integrand-q '(cot i-cot) u x))
(define (rubi-known-secant-integrand-q u x) (rubi-known-trig-integrand-q '(sec csc i-sec i-csc) u x))
; EulerIntegrandQ[u,x] — IUF.m:5017-5039: True, если к u применима подстановка Эйлера.
; Было заглушкой: правила 9.3 #55-#57 отсеивались всегда, а в журнале глав 5-7 первым ложным конъюнктом
; шло именно rubi-euler-integrand-q (см. research/rubi/ch567-classes.md).
; Разбор структуры вместо сопоставителя (три клаузы исходника).
; слагаемое t -> (коэффициент . ядро), ядро — x или степень от x; иначе #f
(define (rubi-euler-term-split t x)
  (let* ((fs (if (rubi-productq t) (cdr t) (list t)))
         (fr (filter (lambda (f) (rubi-freeq f x)) fs))
         (nf (filter (lambda (f) (not (rubi-freeq f x))) fs)))
    (and (= (length nf) 1)
         (list (cond ((null? fr) 1) ((null? (cdr fr)) (car fr)) (else (cons '* fr)))
               (car nf)))))
; ядро -> (база степень); x -> (x 1), (^ U n) -> (U n); иначе #f
(define (rubi-euler-core c x)
  (cond ((equal? c x) (list x 1))
        ((and (pair? c) (equal? (car c) '^) (= (length (cdr c)) 2)) (list (cadr c) (caddr c)))
        (else #f)))
; сумма a*x + b*U^n (в любом порядке) -> (a b U n); иначе #f
(define (rubi-euler-sum-split w x)
  (and (rubi-sumq w) (= (length (cdr w)) 2)
       (let ((s1 (rubi-euler-term-split (cadr w) x))
             (s2 (rubi-euler-term-split (caddr w) x)))
         (and s1 s2
              (let ((c1 (rubi-euler-core (cadr s1) x))
                    (c2 (rubi-euler-core (cadr s2) x)))
                (and c1 c2
                     (cond ((and (equal? (car c1) x) (not (equal? (car c2) x)))
                            (list (car s1) (car s2) (car c2) (cadr c2)))
                           ((and (equal? (car c2) x) (not (equal? (car c1) x)))
                            (list (car s2) (car s1) (car c1) (cadr c1)))
                           (else #f))))))))
; IntegerQ[n + 1/2]: 2n — нечётное целое
(define (rubi-euler-half-power-q n)
  (and (number? n) (integer? (* 2 n)) (not (integer? n))))
; (Not[RationalQ[p]] || (ILtQ[p,0] && Not[BinomialQ[u,x]])) — 5019/5024
(define (rubi-euler-p-ok? p uu x)
  (or (not (rubi-rationalq p))
      (and (rubi-iltq p 0) (not (rubi-binomial-q uu x)))))
; 5017: (a x + b U^n)^p
(define (rubi-euler-q-one u x)
  (and (pair? u) (equal? (car u) '^) (= (length (cdr u)) 2)
       (let* ((p (caddr u)) (s (rubi-euler-sum-split (cadr u) x)))
         (and s
              (let ((a (car s)) (b (cadr s)) (uu (caddr s)) (n (cadddr s)))
                (and (rubi-freeq a x) (rubi-freeq b x) (rubi-euler-half-power-q n)
                     (rubi-quadratic-q uu x) (rubi-euler-p-ok? p uu x)))))))
; произведение двух степеней -> (V m W p); иначе #f
(define (rubi-euler-pair-split u x)
  (and (pair? u) (equal? (car u) '*) (= (length (cdr u)) 2)
       (let ((f1 (cadr u)) (f2 (caddr u)))
         (and (pair? f1) (equal? (car f1) '^) (= (length (cdr f1)) 2)
              (pair? f2) (equal? (car f2) '^) (= (length (cdr f2)) 2)
              (list (cadr f1) (caddr f1) (cadr f2) (caddr f2))))))
; 5022/5028: V^m (a x + b U^n)^p с EqQ[U,V] и IntegersQ[2m, n+1/2];
; 5034: U^n V^p с ILtQ[p,0], IntegerQ[n+1/2], QuadraticQ[U,V] и Not[BinomialQ[V]]
(define (rubi-euler-q-two u x)
  (let ((sp (rubi-euler-pair-split u x)))
    (and sp
         (let ((v (car sp)) (m (cadr sp)) (w (caddr sp)) (p (cadddr sp)))
           (or (let ((s (rubi-euler-sum-split w x)))
                 (and s
                      (let ((a (car s)) (b (cadr s)) (uu (caddr s)) (n (cadddr s)))
                        (and (rubi-freeq a x) (rubi-freeq b x) (equal? uu v)
                             (integer? (* 2 m)) (rubi-euler-half-power-q n)
                             (rubi-quadratic-q uu x) (rubi-euler-p-ok? p uu x)))))
               (and (rubi-iltq p 0) (rubi-euler-half-power-q m)
                    (rubi-quadratic-q v x) (rubi-quadratic-q w x)
                    (not (rubi-binomial-q w x))))))))
(define (rubi-euler-integrand-q u x)
  (or (rubi-euler-q-one u x) (rubi-euler-q-two u x)))
(define (rubi-calculus-free-q u x) #t)
; RUBI.UTIL.2: IntegralFreeQ[u] — IUF.m; правило 3.3 #60 зовёт с ОДНИМ аргументом (IntegralFreeQ[IntHide[...]]),
; второй (x) остаётся для совместимости с внутренними вызовами.
(define (rubi-integral-free-q u &rest x) (not (contains-sym? u 'integrate)))
; PolynomialInQ[u,v,x] (IUF.m:3223-3238): u — многочлен от v[x]; v берётся как NonfreeFactors[NonfreeTerms[v,x],x].
(define (rubi-polynomial-in-aux-q u v x)
  (cond ((equal? u v) #t)
        ((not (pair? u)) (not (equal? u x)))
        ((rubi-powerq u)
         (if (and (rubi-powerq v) (equal? (cadr u) (cadr v)))
             (rubi-igtq (/ (caddr u) (caddr v)) 0)
             (and (rubi-igtq (caddr u) 0) (rubi-polynomial-in-aux-q (cadr u) v x))))
        ((or (rubi-sumq u) (rubi-productq u))
         (every? (lambda (t) (rubi-polynomial-in-aux-q t v x)) (cdr u)))
        (else #f)))
(define (rubi-polynomial-in-q u v x)
  (rubi-polynomial-in-aux-q u (rubi-nonfree-factors (rubi-nonfree-terms v x) x) x))
; PolynomialInSubst[u,v,x] (IUF.m:3275-3289): u как многочлен по x при v[x] -> x.
(define (rubi-polynomial-in-subst-aux u v x)
  (cond ((equal? u v) x)
        ((not (pair? u)) u)
        ((rubi-powerq u)
         (if (and (rubi-powerq v) (equal? (cadr u) (cadr v)))
             (^ x (/ (caddr u) (caddr v)))
             (^ (rubi-polynomial-in-subst-aux (cadr u) v x) (caddr u))))
        (else (simplify (cons (car u) (map (lambda (t) (rubi-polynomial-in-subst-aux t v x)) (cdr u)))))))
(define (rubi-polynomial-in-subst u v x)
  (let ((w (rubi-nonfree-terms v x)))
    (subst (list (list x (/ (- x (rubi-free-terms v x)) (rubi-free-factors w x))))
           (rubi-polynomial-in-subst-aux u (rubi-nonfree-factors w x) x))))
; Слагаемое c*x^k (c не содержит x, k — число) → (k . c); иначе #f.
(define (rubi-x-monomial-term t x)
  (cond ((number? t) (cons 0 t))
        ((equal? t x) (cons 1 1))
        ((and (pair? t) (equal? (car t) '^) (equal? (cadr t) x) (number? (caddr t)))
         (cons (caddr t) 1))
        ; свободный от x множитель-символ или выражение — нулевая степень
        ((not (contains-sym? t x)) (cons 0 t))
        ((and (pair? t) (equal? (car t) '*))
         (let loop ((fs (cdr t)) (k 0) (rest '()))
           (cond ((null? fs)
                  (cons k (cond ((null? rest) 1)
                                ((null? (cdr rest)) (car rest))
                                (else (cons '* rest)))))
                 ((equal? (car fs) x) (loop (cdr fs) (+ k 1) rest))
                 ((and (pair? (car fs)) (equal? (car (car fs)) '^)
                       (equal? (cadr (car fs)) x) (number? (caddr (car fs))))
                  (loop (cdr fs) (+ k (caddr (car fs))) rest))
                 ((contains-sym? (car fs) x) #f)
                 (else (loop (cdr fs) k (cons (car fs) rest))))))
        (else #f)))

; Сумма по x → список (k . c) по возрастанию степени; #f, если хоть один член не моном
(define (rubi-x-monomial-sum u x)
  (if (and (pair? u) (equal? (car u) '+))
      (let loop ((ts (cdr u)) (acc '()))
        (cond ((null? ts)
               (sort acc (lambda (a b) (< (car a) (car b)))))
              (else (let ((p (rubi-x-monomial-term (car ts) x)))
                      (if p (loop (cdr ts) (cons p acc)) #f)))))
      #f))

; GeneralizedBinomialQ[u,x]: u = a*x^q + b*x^n, все коэффициенты и n-q ненулевые, n>q
; (IntegrationUtilityFunctions.m, клауза GeneralizedBinomialQ, строка 579)
(define (rubi-generalized-binomial-q u x)
  (let ((ts (rubi-x-monomial-sum u x)))
    (and ts
         (equal? (length ts) 2)
         (let* ((q (car (car ts))) (a (cdr (car ts)))
                (n (car (cadr ts))) (b (cdr (cadr ts))))
           (and (not (rubi-eqq a 0)) (not (rubi-eqq b 0))
                (rubi-posq (- n q)))))))

; GeneralizedTrinomialQ[u,x]: u = a*x^q + b*x^n + c*x^(2n-q), коэффициенты ненулевые
; (IntegrationUtilityFunctions.m, клауза GeneralizedTrinomialParts, строка 1058)
(define (rubi-generalized-trinomial-q u x)
  (let ((ts (rubi-x-monomial-sum u x)))
    (and ts
         (equal? (length ts) 3)
         (let* ((q (car (car ts))) (a (cdr (car ts)))
                (n (car (cadr ts))) (b (cdr (cadr ts)))
                (r (car (caddr ts))) (c (cdr (caddr ts))))
           (and (not (rubi-eqq a 0)) (not (rubi-eqq b 0)) (not (rubi-eqq c 0))
                (rubi-eqq r (- (* 2 n) q)))))))
(define (rubi-generalized-binomial-match-q u x) (rubi-generalized-binomial-q u x))
(define (rubi-generalized-trinomial-match-q u x) (rubi-generalized-trinomial-q u x))
(define (rubi-generalized-trinomial-degree a &rest rest) -1)
(define (rubi-exponent e x) (rubi-safe-degree e x))
; RUBI.SUM.1: IntSum/IntTerm (IUF.m:7693-7713) — у суммы x-свободные слагаемые интегрируются как c*x,
; остальные раскладываются на c*(a+b*x)^m и интегрируются по линейному аргументу, а всё прочее уходит
; во вложенный Int. Была заглушка «u»: правило 9.1-2 #13 возвращало подынтегральное как первообразную,
; проверка его отвергала, и сумма с общим линейным аргументом (asin((h0+kx-R)/R) + (h0+kx-R)*sqrt(R^2-(h0+kx-R)^2))
; оставалась невычисленной, хотя каждое слагаемое берётся.
(define (rubi-free-terms u x)
  (let* ((ts (if (rubi-sumq u) (cdr u) (list u)))
         (fs (filter (lambda (t) (rubi-freeq t x)) ts)))
    (cond ((null? fs) 0) ((null? (cdr fs)) (car fs)) (else (cons '+ fs)))))
(define (rubi-nonfree-terms u x)
  (let* ((ts (if (rubi-sumq u) (cdr u) (list u)))
         (fs (filter (lambda (t) (not (rubi-freeq t x))) ts)))
    (cond ((null? fs) 0) ((null? (cdr fs)) (car fs)) (else (cons '+ fs)))))
; Star[u,v] (IUF.m:4101-4135): произведение с распределением по сумме и нулём; знак не переставляем —
; в порте NumericFactor/IntegralFreeQ не нужны, произведение и так нормализуется.
(define (rubi-int-star u v)
  (cond ((rubi-eqq u 0) 0)
        ((rubi-eqq u 1) v)
        ((rubi-eqq v 1) u)
        ((and (pair? v) (equal? (car v) '+)) (cons '+ (map (lambda (t) (rubi-int-star u t)) (cdr v))))
        (else (* u v))))
; части c, v, m для образца c_.*v_^m_. (m по умолчанию 1, c по умолчанию 1); #f — форма не та
(define (rubi-int-term-parts u x)
  (cond ((and (pair? u) (equal? (car u) '^) (= (length u) 3)) (list 1 (cadr u) (caddr u)))
        ((and (pair? u) (equal? (car u) '*))
         (let* ((fs (cdr u))
                (free (filter (lambda (f) (rubi-freeq f x)) fs))
                (dep (filter (lambda (f) (not (rubi-freeq f x))) fs))
                (c (cond ((null? free) 1) ((null? (cdr free)) (car free)) (else (cons '* free)))))
           (cond ((and (pair? dep) (null? (cdr dep))
                       (pair? (car dep)) (equal? (car (car dep)) '^) (= (length (car dep)) 3))
                  (list c (cadr (car dep)) (caddr (car dep))))
                 ((and (pair? dep) (null? (cdr dep))) (list c (car dep) 1))
                 (else #f))))
        ((rubi-freeq u x) #f)
        (else (list 1 u 1))))
(define (rubi-int-term-linear c v m x)
  (let ((vv (cancel v)))
    (cond ((rubi-eqq m -1)
           (rubi-simp (* c (/ (log (rubi-remove-content vv x)) (rubi-coeff vv x 1))) x))
          ((and (rubi-eqq m 1) (rubi-eqq c 1) (rubi-sumq vv)) (rubi-int-sum vv x))
          (else (rubi-simp (/ (* c (^ vv (+ m 1))) (* (rubi-coeff vv x 1) (+ m 1))) x)))))
(define (rubi-int-term u x)
  (cond ((rubi-eqq u 0) 0)
        ((rubi-sumq u) (cons '+ (map (lambda (t) (rubi-int-term t x)) (cdr u))))
        (else
         (let ((p (rubi-int-term-parts u x)))
           (if (and p (rubi-linearq (cadr p) x) (rubi-freeq (caddr p) x))
               (rubi-int-term-linear (car p) (cadr p) (caddr p) x)
               (rubi-int-star (rubi-free-factors u x)
                              (rubi-int (rubi-nonfree-factors u x) (rubi-nonfree-factors u x) x)))))))
(define (rubi-int-sum u x)
  (+ (rubi-simp (* (rubi-free-terms u x) x) x) (rubi-int-term (rubi-nonfree-terms u x) x)))
; SubstPower[u, x, k]: подстановка x -> x^k в алгебраической функции u; (x^a)^r сводится к x^(a*r) (x > 0, как в Rubi)
(define (rubi-pow-of-pow e x)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) (quote ^)) (= (length e) 3) (pair? (cadr e)) (equal? (car (cadr e)) (quote ^))
              (equal? (cadr (cadr e)) x) (number? (caddr (cadr e))) (number? (caddr e)))
         (list (quote ^) x (* (caddr (cadr e)) (caddr e))))
        (else (cons (car e) (map (lambda (a) (rubi-pow-of-pow a x)) (cdr e))))))
(define (rubi-subst-power u x k)
  (simplify (rubi-pow-of-pow (subst (list (list x (list (quote ^) x k))) u) x)))
(define (rubi-split-product-at u x) (list u 1))

; Обёртки голов Rubi: инертная тригонометрия и служебные функции
(define (rubi-sin u) (list 'sin u))
(define (rubi-cos u) (list 'cos u))
(define (rubi-tan u) (list 'tan u))
(define (rubi-cot u) (list 'cot u))
(define (rubi-sec u) (list 'sec u))
(define (rubi-csc u) (list 'csc u))
(define (rubi-f u) (list 'f u))
(define (rubi-g u) (list 'g u))
(define (rubi-h u) (list 'h u))
(define (rubi-product-log u) (list 'lambert_w u))
(define (rubi-integral u x) (list 'integrate u x))
; RUBI.CH8: головы PolyLog/Zeta/Erf в правых частях правил генератор оставил голыми именами (polylog, zeta, erf),
; а таких функций в диалекте нет ("Неизвестный символ"): правила 8.8 (189 задач гл. 8), 8.7 и 8.1 #1 падали с error.
; Движок переписывает их в эти обёртки (rubi-fix-names).
(define (rubi-polylog n u) (simplify (list 'polylog n u)))   ; источник вычисляет PolyLog[1,z] = -Log[1-z], PolyLog[0,z] = z/(1-z) сразу (8.8 #1: n=2 -> 1 -> 0)
(define (rubi-zeta s &rest more) (cons 'zeta (cons s more)))   ; Zeta[s] и Zeta[s, a] (Гурвиц)
(define (rubi-erf u) (list 'erf u))
(define (rubi-erfi u) (list 'erfi u))
(define (rubi-erfc u) (list 'erfc u))
(define (rubi-fresnel-s u) (list 'fresnel_s u))
(define (rubi-fresnel-c u) (list 'fresnel_c u))
(define (rubi-sin-integral u) (list 'sin_integral u))
(define (rubi-cos-integral u) (list 'cos_integral u))
(define (rubi-sinh-integral u) (list 'sinh_integral u))
(define (rubi-cosh-integral u) (list 'cosh_integral u))
(define (rubi-exp-integral-e n u) (list 'exp_integral_e n u))   ; ExpIntegralE[n, z]: два аргумента (было один — ошибка арности)
(define (rubi-exp-integral-ei u) (list 'exp_integral_ei u))
(define (rubi-log-integral u) (list 'log_integral u))
(define (rubi-log-gamma u) (list 'log_gamma u))
(define (rubi-poly-gamma a b &rest more) (cons 'poly_gamma (cons a (cons b more))))   ; PolyGamma[z] / PolyGamma[n, z]
(define (rubi-hypergeometric-pfq a b c) (list 'hypergeometric_pfq a b c))
(define rubi-undefined 'undefined)

; --- ExpandIntegrand по первоисточнику (Rubi/IntegrationUtilityFunctions.m) ---
; Реализовано подмножество для произведений степеней линейных: правила
; ExpandIntegrand[u*(a+b*x)^m] (стр. 3558) и ExpandLinearProduct (стр. 4023).
; Всё остальное возвращается без изменений (как fallback первоисточника), чтобы
; правило Rubi не срабатывало на форме, которую мы не умеем раскрыть.

; (a+b*x) -> (a b); #f, если форма другая или a,b зависят от x
; MatchQ[u, a_.+b_.*x_] источника (IUF.m:1419-1423) над плоским Times: b может быть
; подпроизведением, например (+ d (* c d x)) -> (d (* c d)); образец ac-match такого
; связывания не даёт, поэтому второе слагаемое разбирается здесь.
(define (rubi-binom-parts-pair a p x)
  (and (not (contains-sym? a x))
       (pair? p) (equal? (car p) '*)
       (let ((xs (filter (lambda (f) (equal? f x)) (cdr p)))
             (rs (filter (lambda (f) (not (equal? f x))) (cdr p))))
         (and (equal? (length xs) 1) (pair? rs)
              (not (contains-sym? (cons '* rs) x))
              (list a (if (null? (cdr rs)) (car rs) (cons '* rs)))))))

(define (rubi-binom-parts-flat base x)
  (and (pair? base) (equal? (car base) '+) (equal? (length base) 3)
       (or (rubi-binom-parts-pair (cadr base) (caddr base) x)
           (rubi-binom-parts-pair (caddr base) (cadr base) x))))

(define (rubi-binom-parts base x)
  (let ((m (ac-match (quote (+ ?a (* ?b x))) base :identities #t)))
    (if m
        (let ((a (cadr (assoc (quote ?a) m)))
              (b (cadr (assoc (quote ?b) m))))
          (and (not (contains-sym? a x)) (not (contains-sym? b x))
               (not (equal? b 0))
               (list a b)))
        (rubi-binom-parts-flat base x))))

(define (rubi-sum-length u)
  (if (rubi-sumq u) (length (cdr u)) 0))

; ExpandIntegrand[u*(a+b*x)^m, x] — выбор между разложением по (a+b*x) и Expand
(define (rubi-ei-binom u base m x)
  (let ((ab (rubi-binom-parts base x)))
    (if (not ab)
        (list '* u (list '^ base m))
        (let* ((a (car ab)) (b (cadr ab))
               (occ (list (quote ^) base m))
               (sum1 (rubi-expand-linear-product occ u a b x)))
          (if (or (not (integer? m)) (and (> m 2) (rubi-linear-match-q u x)))
              sum1
              (let ((sum2 (rubi-expand-expression (list (quote *) u occ) x)))
                (cond ((not (rubi-sumq sum2)) sum1)
                      ((> m 0)
                       (if (or (<= (rubi-sum-length sum2) (+ (rubi-safe-degree u x) 2))
                               (<= (rubi-leaf-count sum2) (* 2/3 (rubi-leaf-count sum1))))
                           sum2 sum1))
                      (else (if (<= (rubi-leaf-count sum2) (+ (rubi-leaf-count sum1) 2))
                                sum2 sum1)))))))))

; обход произведения: множитель-степень линейного + полиномиальный остаток u
(define (rubi-remove-nth l i)
  (let loop ((l l) (k 0) (acc '()))
    (cond ((null? l) (reverse acc))
          ((equal? k i) (loop (cdr l) (+ k 1) acc))
          (else (loop (cdr l) (+ k 1) (cons (car l) acc))))))

; PolynomialQuotientRemainder[u,v,x] -> (частное . остаток); #f, если деление не вышло
(define (rubi-poly-qr u v x)
  (and (rubi-poly2? u v)
       (try (cons (poly-quotient u v x) (poly-remainder u v x)) (lambda (err) #f))))

; множитель (^ v n) с целым n < 0 и полиномом v: (индекс v n) или #f
(define (rubi-ei-neg-power fs x)
  (let loop ((l fs) (i 0))
    (cond ((null? l) #f)
          ((and (pair? (car l)) (equal? (car (car l)) '^) (equal? (length (car l)) 3)
                (integer? (car (cdr (cdr (car l))))) (< (car (cdr (cdr (car l)))) 0)
                (rubi-polynomialq (car (cdr (car l))) x))
           (list i (car (cdr (car l))) (car (cdr (cdr (car l))))))
          (else (loop (cdr l) (+ i 1))))))

; второй бином (^ cbase n): (индекс cbase n) или #f
(define (rubi-ei-binom-at fs x skip)
  (let loop ((l fs) (i 0))
    (cond ((null? l) #f)
          ((equal? i skip) (loop (cdr l) (+ i 1)))
          ((and (pair? (car l)) (equal? (car (car l)) '^) (equal? (length (car l)) 3)
                (rubi-binom-parts (car (cdr (car l))) x))
           (list i (car (cdr (car l))) (car (cdr (cdr (car l))))))
          (else (loop (cdr l) (+ i 1))))))

(define (rubi-ei-prod-of fs)
  (cond ((null? fs) 1)
        ((null? (cdr fs)) (car fs))
        (else (cons '* fs))))

; ExpandIntegrand[u,v,x]: u * ExpandIntegrand[v,x] с распределением по несвободным членам
(define (rubi-ei-distribute u v x)
  (let* ((vv (rubi-expand-integrand v x))
         (ts (if (rubi-sumq vv) (cdr vv) (list vv)))
         (free (filter (lambda (t) (not (contains-sym? t x))) ts))
         (non (filter (lambda (t) (contains-sym? t x)) ts))
         (fp (cond ((null? free) 0) ((null? (cdr free)) (car free)) (else (cons '+ free)))))
    (simplify (expand
               (cons '+ (cons (list '* u fp)
                              (map (lambda (t) (list '* u t)) non)))))))

; u * v^n * (a+bx)^m при нецелом m (первоисточник, правила 3577 и 3584)
(define (rubi-ei-neg-m u v n base m x)
  (let* ((ab (rubi-binom-parts base x))
         (a (car ab)) (b (cadr ab))
         (occ (list '^ base m))
         (ip (if (number? m) (floor m) 0))
         (fp (if (number? m) (simplify (list '- m (floor m))) 0)))
    (cond
      ; 3577: m < -1 — делим на v^(-n)*(a+bx)^(-IntegerPart[m])
      ((and (number? m) (< m -1))
       (let* ((den (list '* (list '^ v (- n)) (list '^ base (- ip))))
              (qr (rubi-poly-qr u den x)))
         (and qr (not (equal? (car qr) 0))
              (simplify
               (list '+
                     (rubi-expand-integrand (list '* (car qr) (list '^ base fp)) x)
                     (if (equal? (cdr qr) 0) 0
                         (rubi-expand-integrand (list '* (cdr qr) (list '^ v n) occ) x)))))))
      ; 3584: Exponent[u] >= -n*Exponent[v]
      ((and (> (rubi-safe-degree v x) 0)
            (>= (rubi-safe-degree u x) (* (- n) (rubi-safe-degree v x))))
       (let* ((den (list '^ v (- n)))
              (qr (rubi-poly-qr u den x)))
         (and qr (not (equal? (car qr) 0))
              (simplify
               (list '+
                     (rubi-expand-integrand (list '* (car qr) occ) x)
                     (if (equal? (cdr qr) 0) 0
                         (rubi-expand-integrand (list '* (cdr qr) (list '^ v n) occ) x)))))))
      (else #f))))

; IUF.m:3505-3507: ExpandIntegrand[u*(a+b*Log[c*(d*(e+f*x)^p)^q])^n, x] = ExpandLinearProduct[(a+b*Log[..])^n, u, e, f, x],
; FreeQ[{a,b,c,d,e,f,n,p,q},x] && PolynomialQ[u,x]. (e f) — линейное основание в аргументе логарифма (не более двух
; уровней степеней: c*(d*(e+f*x)^p)^q); #f, если аргумент другой формы.
(define (rubi-ei-log-base w x depth)
  (let* ((fs (if (and (pair? w) (equal? (car w) '*)) (cdr w) (list w)))
         (non (filter (lambda (f) (contains-sym? f x)) fs)))
    (and (equal? (length non) 1)
         (let ((g (car non)))
           (or (rubi-binom-parts g x)
               (and (> depth 0) (pair? g) (equal? (car g) '^) (equal? (length g) 3)
                    (not (contains-sym? (caddr g) x))
                    (rubi-ei-log-base (cadr g) x (- depth 1))))))))
(define (rubi-ei-log-linear u x)
  (let loop ((i 0))
    (and (< i (length (cdr u)))
         (let* ((f (nth (cdr u) i))
                (hit
                 (and (pair? f) (equal? (car f) '^) (equal? (length f) 3)
                      (not (contains-sym? (caddr f) x))
                      (let* ((w (cadr f))
                             (ts (if (and (pair? w) (equal? (car w) '+)) (cdr w) (list w)))
                             (lg (filter (lambda (t) (contains-sym? t x)) ts))
                             (lg1 (and (equal? (length lg) 1)
                                       (let ((t (car lg)))
                                         (if (and (pair? t) (equal? (car t) '*))
                                             (let ((l2 (filter (lambda (y) (contains-sym? y x)) (cdr t))))
                                               (and (equal? (length l2) 1) (car l2)))
                                             t)))))
                        (and lg1 (pair? lg1) (equal? (car lg1) 'log) (equal? (length lg1) 2)
                             (rubi-ei-log-base (cadr lg1) x 2))))))
           (if hit
               (let ((rest (rubi-ei-prod-of (rubi-remove-nth (cdr u) i))))
                 (if (and (contains-sym? rest x) (rubi-polynomialq rest x))
                     (rubi-expand-linear-product f rest (car hit) (cadr hit) x)
                     (loop (+ i 1))))
               (loop (+ i 1)))))))

(define (rubi-ei-prod u x)
  (let ((fs (cdr u)))
    (let loop ((i 0))
      (if (>= i (length fs))
          u
          (let ((f (nth fs i)))
            (if (and (pair? f) (equal? (car f) '^) (equal? (length f) 3)
                     (rubi-binom-parts (cadr f) x))
                (let* ((rest (rubi-remove-nth fs i))
                       (m (caddr f))
                       (uu (rubi-ei-prod-of rest))
                       (np (rubi-ei-neg-power rest x))
                       (res
                        (cond
                          ; 3553: второй бином (c+dx)^n, m не целое, n-m целое > 0
                          ((and (not (integer? m))
                                (let ((sb (rubi-ei-binom-at rest x -1)))
                                  (and sb (integer? (- (caddr sb) m)) (> (- (caddr sb) m) 0))))
                           (let* ((sb (rubi-ei-binom-at rest x -1))
                                  (rest2 (rubi-remove-nth rest (car sb)))
                                  (uu2 (list '* (rubi-ei-prod-of rest2) (list '^ (cadr f) m))))
                             (rubi-ei-distribute uu2 (list '^ (cadr sb) (caddr sb)) x)))
                          ; 3577/3584: дробное или отрицательное m при u * v^n
                          ((and np (not (integer? m)))
                           (let* ((u2 (rubi-ei-prod-of (rubi-remove-nth rest (car np)))))
                             (rubi-ei-neg-m u2 (cadr np) (caddr np) (cadr f) m x)))
                          ; 3558: полиномиальный остаток
                          ((rubi-polynomialq uu x) (rubi-ei-binom uu (cadr f) m x))
                          (else #f))))
                  (if res res (loop (+ i 1))))
                (loop (+ i 1))))))))

; (a + b*x^n) с целым n < 0: (a b n) или #f
(define (rubi-neg-power-parts base x)
  (let ((m (ac-match '(+ ?a (* ?b (^ x ?n))) base)))
    (and m
         (let ((a (cadr (assoc '?a m)))
               (b (cadr (assoc '?b m)))
               (n (cadr (assoc '?n m))))
           (and (integer? n) (< n 0)
                (not (contains-sym? a x)) (not (contains-sym? b x))
                (list a b n))))))

; Верно ли, что в e только целые степени символов (нет дробных вроде a^(8/3))?
; RUBI-19: после подстановки кубического корня (задача 130/131:
; x^4/((b x^2+3a)^3 + 27 a^2 c x^3) -> 3 квадратичных множителя с коэффициентами a^(8/3), (-1)^(1/3))
; rubi-apart с quad на таком знаменателе надолго увязает в solve (6 неизвестных с дробными
; степенями; 8 с не хватает). Там — как до RUBI-19: без quad (двучлены степени >= 3 не делятся).
(define (rubi-int-powers? e)
  (cond ((not (pair? e)) #t)
        ((equal? (car e) '^) (and (integer? (caddr e)) (rubi-int-powers? (cadr e))))
        ((or (rubi-sumq e) (rubi-productq e)) (every? rubi-int-powers? (cdr e)))
        (else #t)))

(define (rubi-apart-int-coeffs? u x)
  (every? rubi-int-powers? (rubi-coefficient-list (expand (denom u)) x)))

; рациональные дроби: разложение на простейшие (свой Apart, символьные коэффициенты)
(define (rubi-ei-apart u x)
  (let ((d (try (denom u) (lambda (err) 1))))
    (if (or (equal? d 1) (not (contains-sym? d x)))
        #f
        ; RUBI-19: ExpandExpression источника (IUF.m:3780-3798) зовёт SmartApart (Apart) по всем
        ; множителям знаменателя; rubi-apart-deg-ok? при quad разрешает и двучлен степени >= 3
        ; ((a + c x^4)^k): 1/((a+c x^4)^3 (d+e x)^2) раскладывается на 5 простых дробей за 0.4 с,
        ; иначе ExpandIntegrand строит неразложенные дроби и их интегрирование упирается в шаги.
        ; Дробные степени в коэффициентах — без quad (см. rubi-apart-int-coeffs?).
        (let ((a (try (rubi-apart u x (rubi-apart-int-coeffs? u x)) (lambda (err) u))))
          (and (rubi-sumq a) a)))))

; c*x^m, где c свободен от x
(define (rubi-monomial-x? e x)
  (let ((p (rubi-split-x-term (expand e) x)))
    (and p (integer? (car p)) (>= (car p) 0)
         (not (contains-sym? (cdr p) x)))))

; 3428: x^m*(a + b*x^(-n))^p —> x^(m+n*p)*(b + a*x^n)^p (n < 0 целое, p целое)
(define (rubi-ei-neg-base u x)
  (let ((fs (cdr u)))
    (let loop ((i 0))
      (if (>= i (length fs))
          #f
          (let ((f (nth fs i)))
            (if (and (pair? f) (equal? (car f) '^) (equal? (length f) 3)
                     (integer? (caddr f))
                     (pair? (cadr f)) (equal? (car (cadr f)) '+)
                     (rubi-neg-power-parts (cadr f) x))
                (let* ((abn (rubi-neg-power-parts (cadr f) x))
                       (a (car abn)) (b (cadr abn)) (n (caddr abn)) (p (caddr f))
                       (rr (rubi-ei-prod-of (rubi-remove-nth fs i)))
                       (m (rubi-safe-degree rr x)))
                  (if (and (>= m 0) (rubi-monomial-x? rr x))
                      (rubi-expand-integrand
                       (list '* (list '^ x (+ m (* n p)))
                             (list '^ (list '+ b (list '* a (list '^ x (- n)))) p))
                       x)
                      #f))
                (loop (+ i 1))))))))

; RUBI.CASE.2.8: общий ExpandExpression (IUF.m:3780-3798) целиком за выключателем.
; По умолчанию #f: общий вариант проверяется на цепочках и trig-control, пока не доказано,
; что ничего не ломает. При #f работает прежний путь (fallback Expand[u,x] и узкая ветвь
; 1/(x^k*(a+c*x^n)), IUF.m:3785-3791). Сама функция — rubi-expand-expression-general в utils.lisp.

; ExpandIntegrand — две формы, как в первоисточнике: ExpandIntegrand[u,x] раскладывает u по x,
; ExpandIntegrand[u,v,x] раскладывает произведение u*v «по v» (правила 1.1.1.5 #4 и другие зовут
; именно трёхаргументную). Трёхаргументная форма раскрывает произведение и отдаёт сумму, если она вышла.
; остаток произведения без множителя f (произведение без обёрток)
(define (rubi-other-factor fs f)
  (rubi-ei-prod-of (filter (lambda (g) (not (equal? g f))) fs)))
; числитель ExpandIntegrand: c + d*x^m (c может быть 0) -> (c d m) или #f; c,d свободны от x, m целое
(define (rubi-ei-monomial-num e x)
  (let ((m1 (ac-match '(+ ?c (* ?d (^ x ?m))) e)))
    (cond
      (m1 (let ((c (cadr (assoc '?c m1))) (d (cadr (assoc '?d m1))) (m (cadr (assoc '?m m1))))
            (and (integer? m) (not (contains-sym? c x)) (not (contains-sym? d x)) (list c d m))))
      ((equal? e x) (list 0 1 1))
      (else
       (let ((m2 (ac-match '(* ?d (^ x ?m)) e)))
         (cond
           (m2 (let ((d (cadr (assoc '?d m2))) (m (cadr (assoc '?m m2))))
                 (and (integer? m) (not (contains-sym? d x)) (list 0 d m))))
           (else (let ((m3 (ac-match '(^ x ?m) e)))
                   (and m3 (integer? (cadr (assoc '?m m3)))
                        (list 0 1 (cadr (assoc '?m m3))))))))))))

; IUF.m:3747-3749: ExpandIntegrand[u/v] = PolynomialDivide[u,v,x] при PolynomialQ[u,v] и
; Exponent[u,x] >= Exponent[v,x]. В порте знаменатель — единственный множитель-степень с
; полиномиальным основанием: 1/(x^2*(a+b*x^3)), x^5/(a+b*x^3) и т. п. (t_3_3/282, /308).
(define (rubi-ei-poly-divide u x)
  (let ((fs (cdr u)))
    (let loop ((i 0))
      (if (>= i (length fs))
          #f
          (let ((f (nth fs i)))
            (if (and (pair? f) (equal? (car f) '^) (equal? (length f) 3)
                     (integer? (caddr f)) (< (caddr f) 0)
                     (rubi-polynomialq (cadr f) x))
                (let* ((vv (cadr f))
                       (nn (- (caddr f)))
                       (num (rubi-other-factor fs f)))
                  (if (and (rubi-polynomialq num x)
                           (>= (rubi-safe-degree num x) (* nn (rubi-safe-degree vv x)))
                           (equal? nn 1))
                      (rubi-polynomial-divide num vv x)
                      (loop (+ i 1))))
                (loop (+ i 1))))))))

; Sqrt[w] источника — степень w^(1/2); правая часть правила, считанная Lisp (1/Sqrt[aa+bb x^2+cc x^4] в 1.2.2.3 #86),
; отдаёт голову sqrt, и разложение склеивало множители с sqrt в раскрытый знаменатель (1/(25 (5x^2+7) sqrt S) ->
; 1/(125 x^2 sqrt S + 175 sqrt S)); вложенные правила такую форму не узнавали. Головы sqrt приводятся к степени 1/2.
(define (rubi-sqrt-heads-to-pow u)
  (cond ((not (pair? u)) u)
        ((and (equal? (car u) 'sqrt) (= (length u) 2)) (list '^ (rubi-sqrt-heads-to-pow (cadr u)) 1/2))
        (else (cons (car u) (map rubi-sqrt-heads-to-pow (cdr u))))))
(define (rubi-expand-integrand u0 &rest rest0)
  (let ((u (if (contains-sym? u0 'sqrt) (simplify (rubi-sqrt-heads-to-pow u0)) u0))
        (rest (map (lambda (r) (if (contains-sym? r 'sqrt) (simplify (rubi-sqrt-heads-to-pow r)) r)) rest0)))
    (rubi-expand-integrand-top u rest)))
(define (rubi-expand-integrand-top u rest)
  (cond ((equal? (length rest) 1) (rubi-expand-integrand-2 u (car rest)))
        ((equal? (length rest) 2)
         ; IUF.m:3384-3385 ExpandIntegrand[u,v,x] = DistributeOverTerms[u, ExpandIntegrand[v,x], x]:
         ; раскладывается только v, u остаётся множителем каждого слагаемого.
         ; RUBI-36: порядок источника — сначала ExpandIntegrand[v,x]. Прежний запасной путь (раскрытие u*v,
         ; apart) брался ПЕРВЫМ, если давал сумму: для 1.2.2.3 #98 v = (d/(d^2-e^2 x^4) - e x^2/(d^2-e^2 x^4))
         ; после d=1,e=-1 сворачивался в 1/(1-x^2), apart давал -1/2/(x-1) + 1/2/(x+1), и исходные слагаемые
         ; с (1-x^4) терялись (185/186/187 — класс Appell F1). Теперь ExpandExpression полон
         ; (с ExpandCleanup/CollectReciprocals), ExpandIntegrand[v,x] возвращает исходные два слагаемых.
         (let* ((v (car rest)) (x (cadr rest)) (w (rubi-expand-integrand-2 v x)))
           (if (rubi-sumq w)
               (rubi-distribute-over-terms u w x)
               (rubi-expand-integrand-2 (list '* u v) x))))
        (else u)))

; DistributeOverTerms[u,v,x] (IUF.m:3388-3392): u*FreeTerms[v] + u*Nonfree-слагаемые. MergeMonomials не применяется
; (в Rubi склеивает u*слагаемое при одинаковых линейных основаниях).
(define (rubi-distribute-over-terms u v x)
  (if (rubi-sumq v)
      (let ((free (filter (lambda (t) (not (contains-sym? t x))) (cdr v)))
            (dep (filter (lambda (t) (contains-sym? t x)) (cdr v))))
        (cons '+ (append (if (null? free) '() (list (list '* u (if (null? (cdr free)) (car free) (cons '+ free)))))
                         (map (lambda (t) (list '* u t)) dep))))
      (list '* u v)))

; INT.LI.36: IUF.m:3730-3733 — (d + e·(f + g·u^n))/(a + b·u^n + c·u^(2n)) по корням трёхчлена, q = Sqrt[b²−4ac],
; r = TogetherSimplify[(2c(d+ef) − b·e·g)/q]:  (e·g + r)/(b − q + 2c·u^n) + (e·g − r)/(b + q + 2c·u^n).
; В порте: u = N·(трёхчлен)^-1, N = α + β·x^n (rubi-ei-monomial-num), α = d+ef, β = e·g. Без этой ветви x/(a+b·x+c·x²) при
; символьных a, b, c оставалась дробью, и правила 3.1.5 #28 / 3.3 #28 / 3.3 #30 (Log·RFx) возвращали тот же интеграл.
(define (rubi-ei-quad-num u x)
  (and (pair? u) (equal? (car u) '*) (= (length (cdr u)) 2)
       (let* ((fs (cdr u))
              (den (let find ((l fs))
                     (cond ((null? l) #f)
                           ((and (pair? (car l)) (equal? (car (car l)) '^) (= (length (car l)) 3)
                                 (equal? (caddr (car l)) -1)
                                 (rubi-trinomial-parts (cadr (car l)) x))
                            (car l))
                           (else (find (cdr l)))))))
         (and den
              (let* ((tp (rubi-trinomial-parts (cadr den) x))
                     (a (car tp)) (b (cadr tp)) (c (caddr tp)) (n (cadddr tp))
                     (num (rubi-other-factor fs den))
                     (cdm (rubi-ei-monomial-num num x)))
                (and cdm (integer? n) (> n 0) (equal? (caddr cdm) n)
                     (not (contains-sym? a x)) (not (contains-sym? b x)) (not (contains-sym? c x))
                     (rubi-neq (list '- (list '^ b 2) (list '* 4 a c)) 0)
                     (let* ((al (car cdm)) (be (cadr cdm))
                            (q (rubi-rt (list '- (list '^ b 2) (list '* 4 a c)) 2))
                            (r (rubi-together-simplify (list '/ (list '- (list '* 2 c al) (list '* b be)) q)))
                            (un (if (equal? n 1) x (list '^ x n))))
                       (simplify (list '+ (list '/ (list '+ be r) (list '+ b (list '* -1 q) (list '* 2 c un)))
                                       (list '/ (list '+ be (list '* -1 r)) (list '+ b q (list '* 2 c un))))))))))))

; INT.LI.36: IUF.m:3677-3680 — (a + c·u^n)^p, EvenQ[n], ILtQ[p,0]: a + c·z² = (c·z − q)(c·z + q)/c, q = Sqrt[−a·c];
; ExpandIntegrand[1/c^p, (−q+c·x)^p·(q+c·x)^p, x] с заменой q → Rt[−a c, 2], x → u^(n/2). Случай p = −1 ведёт
; ветвь IUF.m:3604, здесь p ≤ −2 (ветвь 3604 стоит выше).
(define (rubi-ei-binom-neg-even-parts u x)
  (and (pair? u) (equal? (car u) '^) (= (length u) 3) (integer? (caddr u)) (< (caddr u) -1)
       (let ((abn (rubi-binomial-parts (cadr u) x)))
         (and abn (not (equal? (car abn) 0))
              (not (contains-sym? (car abn) x)) (not (contains-sym? (cadr abn) x))
              (integer? (caddr abn)) (> (caddr abn) 0) (integer? (/ (caddr abn) 2))
              abn))))
(define (rubi-ei-binom-neg-even u x)
  (let* ((abn (rubi-ei-binom-neg-even-parts u x))
         (a (car abn)) (c (cadr abn)) (n (caddr abn)) (p (caddr u))
         (qs 'rubi-qq)
         (w (rubi-expand-integrand-2
             (list '* (list '^ (list '+ (list '* -1 qs) (list '* c x)) p) (list '^ (list '+ qs (list '* c x)) p)) x)))
    (if (rubi-sumq w)
        (let* ((qv (rubi-rt (list '* -1 a c) 2))
               (xv (if (equal? (/ n 2) 1) x (list '^ x (/ n 2))))
               (terms (map (lambda (tm)
                             (subst (list (list qs qv) (list x xv)) (simplify (list '* (list '^ c (- p)) tm))))
                           (cdr w))))
          (simplify (cons '+ terms)))
        u)))

; CONVEYOR.4.7.6: IUF.m:3474-3478 — u_.*(a+b*F^v)^m_.*(c+d*F^v)^n_, FreeQ[{F,a,b,c,d},x], IntegersQ[m,n], n<0:
;   w = ReplaceAll[ExpandIntegrand[(a+b*t)^m*(c+d*t)^n, t], t -> F^v]; если w — сумма, то слагаемые w умножаются на u.
; Без ветви знаменатель (1+E^(2 i v))^n раскрывался как многочлен (4.7.7 #11/#12: E^(c(a+bx))·tan^2 -> 1/(1+2z+z^2)),
; а у источника — простейшие дроби по z: 1/(1+z), 1/(1+z)^2 (ответ ₂F₁).
(define (rubi-exp-pow? f x)
  (and (pair? f) (equal? (car f) '^) (= (length f) 3) (not (contains-sym? (cadr f) x)) (contains-sym? (caddr f) x)))
(define (rubi-exp-term-parts t x)
  (cond ((rubi-exp-pow? t x) (list 1 t))
        ((and (pair? t) (equal? (car t) '*))
         (let ((ex (filter (lambda (f) (rubi-exp-pow? f x)) (cdr t)))
               (fr (filter (lambda (f) (not (contains-sym? f x))) (cdr t))))
           (and (= (length ex) 1) (= (+ 1 (length fr)) (length (cdr t)))
                (list (cond ((null? fr) 1) ((null? (cdr fr)) (car fr)) (else (cons '* fr))) (car ex)))))
        (else #f)))
; (a + c*F^v) -> (a c F^v), слагаемые в любом порядке; a и c свободны от x
(define (rubi-exp-binomial-parts b x)
  (and (pair? b) (equal? (car b) '+) (= (length b) 3)
       (let ((try1 (lambda (a t)
                     (and (not (contains-sym? a x))
                          (let ((m (rubi-exp-term-parts t x))) (and m (list a (car m) (cadr m))))))))
         (or (try1 (cadr b) (caddr b)) (try1 (caddr b) (cadr b))))))
(define (rubi-ei-exp-binomials u x)
  (and (pair? u) (equal? (car u) '*)
       (let ((den (filter (lambda (f) (and (pair? f) (equal? (car f) '^) (= (length f) 3)
                                           (integer? (caddr f)) (< (caddr f) 0)
                                           (rubi-exp-binomial-parts (cadr f) x)))
                          (cdr u))))
         (and (pair? den)
              (let* ((f2 (car den))
                     (p2 (rubi-exp-binomial-parts (cadr f2) x))
                     (fv (caddr p2))
                     (f1 (let find ((l (cdr u)))
                           (cond ((null? l) #f)
                                 ((equal? (car l) f2) (find (cdr l)))
                                 (else
                                  (let* ((f (car l))
                                         (pw (and (pair? f) (equal? (car f) '^) (= (length f) 3) (integer? (caddr f))))
                                         (bs (if pw (cadr f) f))
                                         (p (rubi-exp-binomial-parts bs x)))
                                    (if (and p (equal? (caddr p) fv)) f (find (cdr l)))))))))
                (and f1
                     (let* ((pw1 (and (pair? f1) (equal? (car f1) '^) (= (length f1) 3) (integer? (caddr f1))))
                            (m (if pw1 (caddr f1) 1))
                            (p1 (rubi-exp-binomial-parts (if pw1 (cadr f1) f1) x))
                            (t 'rubi-et)
                            (w (rubi-expand-integrand-2
                                (list '* (list '^ (list '+ (car p1) (list '* (cadr p1) t)) m)
                                      (list '^ (list '+ (car p2) (list '* (cadr p2) t)) (caddr f2)))
                                t)))
                       (and (rubi-sumq w)
                            (let* ((rest (filter (lambda (f) (not (or (equal? f f1) (equal? f f2)))) (cdr u)))
                                   (uu (cond ((null? rest) 1) ((null? (cdr rest)) (car rest)) (else (cons '* rest)))))
                              (simplify (cons '+ (map (lambda (tm) (list '* uu (subst (list (list t fv)) tm)))
                                                      (cdr w)))))))))))))

; IUF.m:3437-3441 — ExpandIntegrand[(a_.+b_.*F_^u_)^p_.*(c_.+d_.*F_^v_)^q_., x], FreeQ[{F,a,b,c,d},x], IntegersQ[p,q]:
;   k = Simplify[u/v] рационально -> ReplaceAll[ExpandIntegrand[(a+b*y^Numerator[k])^p*(c+d*y^Denominator[k])^q, y], y -> F^(v/Denominator[k])].
; Показатели u и v могут быть разными (f^(3x) (b + a f^(2x))^-3: k = 3/2, y = f^x); a_. = 0 и p_. = 1 — множитель-степень F^u
; (свободные от x множители произведения уходят в b). Ветвь 3474 (rubi-ei-exp-binomials) берёт только одинаковый F^v,
; и x f^(3x)/(b + a f^(2x))^3 (правило 2.3 #62, t_2_3/62, /63) оставался произведением -> no-rule.
(define (rubi-ei-expk-factor f x)
  ; -> (a b F w p) или #f: f = (a + b F^w)^p, p целое, или f = b F^w (a = 0, p = 1)
  (let* ((pw (and (pair? f) (equal? (car f) '^) (= (length f) 3) (integer? (caddr f))
                  (rubi-sumq (cadr f))))
         (bs (if pw (cadr f) f))
         (p (if pw (caddr f) 1)))
    (if (rubi-sumq bs)
        (let ((bp (rubi-exp-binomial-parts bs x)))
          (and bp (list (car bp) (cadr bp) (cadr (caddr bp)) (caddr (caddr bp)) p)))
        (let ((tp (rubi-exp-term-parts bs x)))
          (and tp (list 0 (car tp) (cadr (cadr tp)) (caddr (cadr tp)) 1))))))
(define (rubi-ei-exp-binomials-k u x)
  (and (rubi-productq u)
       (let* ((dep (filter (lambda (f) (contains-sym? f x)) (cdr u)))
              (free (filter (lambda (f) (not (contains-sym? f x))) (cdr u))))
         (and (= (length dep) 2)
              (let ((f1 (rubi-ei-expk-factor (car dep) x))
                    (f2 (rubi-ei-expk-factor (cadr dep) x)))
                (and f1 f2
                     (equal? (nth f1 2) (nth f2 2))           ; одно основание F
                     (rubi-freeq (nth f1 2) x)
                     ; свободные множители уходят в b одночлена F^u (a = 0, p = 1); у двух двучленов им места нет
                     (or (null? free) (equal? (car f1) 0) (equal? (car f2) 0))
                     (let ((k (try (simplify (list '/ (nth f1 3) (nth f2 3))) (lambda (err) #f))))
                       (and k (rubi-rationalq k) (not (equal? k 0))
                            (let* ((use1 (or (null? free) (equal? (car f1) 0)))
                                   (ff (if use1 f1 f2))
                                   (gg (if use1 f2 f1))
                                   ; u/v для (ff, gg): числитель — показатель при y у ff, знаменатель — у gg
                                   (kk (if use1 k (/ 1 k)))
                                   (nk (numer kk)) (dk (denom kk))
                                   (y 'rubi-ey)
                                   (bf (if (null? free) (nth ff 1) (simplify (cons '* (cons (nth ff 1) free)))))
                                   (w (rubi-expand-integrand-2
                                       (list '* (list '^ (list '+ (car ff) (list '* bf (list '^ y nk))) (nth ff 4))
                                             (list '^ (list '+ (car gg) (list '* (nth gg 1) (list '^ y dk))) (nth gg 4)))
                                       y))
                                   (yv (list '^ (nth gg 2) (simplify (list '/ (nth gg 3) dk)))))
                              (and (rubi-sumq w)
                                   (simplify (rubi-replace-sub w y yv))))))))))))

; знаменатель a*x^n + b*Sqrt[c + d*x^j] (IUF.m:3519), EqQ[j,2n] -> (a n b c d) или #f; члены в любом порядке
(define (rubi-ei-xsqrt-ord x t1 t2)
  (let ((s1 (rubi-euler-term-split t1 x)) (s2 (rubi-euler-term-split t2 x)))
    (and s1 s2
         (let ((c1 (rubi-euler-core (cadr s1) x)) (c2 (rubi-euler-core (cadr s2) x)))
           (and c1 c2 (equal? (car c1) x) (rubi-freeq (cadr c1) x)
                (equal? (cadr c2) 1/2)
                (let ((abn (rubi-binomial-parts (car c2) x)))
                  (and abn (not (equal? (car abn) 0))
                       (rubi-freeq (car abn) x) (rubi-freeq (cadr abn) x)
                       (rubi-eqq (caddr abn) (* 2 (cadr c1)))
                       (list (car s1) (cadr c1) (car s2) (car abn) (cadr abn)))))))))
(define (rubi-ei-xsqrt-den x den)
  (and (rubi-sumq den) (= (length (cdr den)) 2)
       (or (rubi-ei-xsqrt-ord x (cadr den) (caddr den))
           (rubi-ei-xsqrt-ord x (caddr den) (cadr den)))))
; u = u0/(a*x^n + b*Sqrt[c + d*x^(2n)]) -> (u0 a n b c d) или #f
(define (rubi-ei-xsqrt-split u x)
  (let* ((fs (if (rubi-productq u) (cdr u) (list u)))
         (dfs (filter (lambda (f) (and (pair? f) (equal? (car f) '^) (= (length f) 3) (equal? (caddr f) -1)
                                       (rubi-ei-xsqrt-den x (cadr f))))
                      fs)))
    (and (pair? dfs)
         (let* ((den (car dfs)) (p (rubi-ei-xsqrt-den x (cadr den))))
           (cons (rubi-other-factor fs den) p)))))
; ExpandBinomial[a,b,m,n,u,x] — IUF.m:3860-3873: u^m/(a+b*u^n) по корням с сокращением
; показателей на GCD[m,n]; 1/(r +- s*u^g), а не по n корням исходной степени.
(define (rubi-ei-expand-binomial a b m n u x)
  (let* ((g (rubi-gcd m n))
         (ng (/ n g))
         (pos (and (odd? ng) (rubi-posq (simplify (list '/ a b)))))
         (val (if pos
                  (simplify (list '/ a b))
                  (simplify (list '/ (list '* -1 a) b))))
         (q (rubi-rt val ng))
         (r (if (number? q) (numer q) q))
         (s (if (number? q) (denom q) 1))
         (ug (if (equal? g 1) u (list '^ u g))))
    (if (equal? ng 2)
        (simplify (list '- (list '/ s (list '* 2 b (list '+ r (list '* s ug))))
                        (list '/ s (list '* 2 b (list '- r (list '* s ug))))))
        (let* ((cop (equal? (rubi-gcd (+ m g) n) 1))
               (ratio (simplify (if pos
                                    (list '/ (list '* -1 r) s)
                                    (list '/ r s))))
               (rp (list '^ ratio (/ m g)))
               (terms
                (let loop ((k 1) (acc '()))
                  (if (> k ng)
                      (reverse acc)
                      (let* ((sign (list '^ -1 (if cop
                                                  (/ (* -2 k m) n)
                                                  (/ (* 2 k (+ m g)) n))))
                             (sg (list '^ -1 (/ (* 2 k g) n)))
                             (den (if pos
                                      (if cop
                                          (list '+ r (list '* sg s ug))
                                          (list '+ (list '* sg r) (list '* s ug)))
                                      (if cop
                                          (list '- r (list '* sg s ug))
                                          (list '- (list '* sg r) (list '* s ug)))))
                             (term (simplify
                                    (list '/ (list '* r rp sign)
                                          (list '* a n den)))))
                        (loop (+ k 1) (cons term acc)))))))
          (simplify (cons '+ terms))))))

; CONVEYOR.4.1.2.2: IUF.m:3757-3759 ExpandIntegrand[u_.*v_^p_,x] := ExpandIntegrand[NormalizeIntegrand[v^p,x],u,x] /;
; Not[IntegerQ[p]] — множитель с нецелым показателем выносится, раскладывается остальное (DistributeOverTerms, IUF.m:3384).
; Так ExpandTrig правила 4.1.2.2.m:97 раскладывает (g cos)^p/((a+b sin)(c+d sin)) на два слагаемых (4.1.2.2/1531).
; Суммы нет — #f (у источника результат тот же u). NormalizeIntegrand здесь тождество.
(define (rubi-ei-nonint-power u x)
  (let ((f (let find ((l (cdr u)))
             (cond ((null? l) #f)
                   ((and (pair? (car l)) (equal? (car (car l)) '^) (= (length (car l)) 3)
                         (not (integer? (caddr (car l)))) (contains-sym? (cadr (car l)) x))
                    (car l))
                   (else (find (cdr l)))))))
    (and f
         (let* ((rest (rubi-times-of (filter (lambda (g) (not (equal? g f))) (cdr u))))
                (w (and (contains-sym? rest x) (rubi-expand-integrand-2 rest x))))
           (and w (rubi-sumq w) (rubi-distribute-over-terms f w x))))))
(define (rubi-expand-integrand-2 u x)
  (cond ((not (contains-sym? u x)) u)
        ((rubi-ei-binom-neg-even-parts u x) (rubi-ei-binom-neg-even u x))
        ; IUF.m:3412-3416: ExpandIntegrand[u^p, x] = ExpandCleanup[Expand[u^p, x]] при SumQ[u] && IGtQ[p, 0].
        ; RUBI-36: (d/(d^2-e^2 x^4) - e x^2/(d^2-e^2 x^4))^(-q) при q = -2, -3 (1.2.2.3 #98, задачи 186/187)
        ; — степень суммы; без ветви ExpandIntegrand[v,x] раскладывал 1/(1-x^2)^k по (x±1) и терял (1-x^4).
        ((and (pair? u) (equal? (car u) '^) (= (length u) 3)
              (integer? (caddr u)) (> (caddr u) 0)
              (pair? (cadr u)) (equal? (car (cadr u)) '+))
         (rubi-expand-cleanup (rubi-expand-expression u x) x))
        ; IUF.m:3604-3607: 1/(a+b*u^n) по корням двучлена: при r/s=Sqrt[-a/b]
        ;   1/(a+b*z^n) = r/(2*a*(r-s*z^(n/2))) + r/(2*a*(r+s*z^(n/2))), FreeQ[{a,b},x] && IGtQ[n/2,0].
        ; Без этой ветви ExpandIntegrand не раскладывал 1/(a+c*x^2): /365 (e+f*x)^n/(x*(a+c*x^2))
        ; шёл по 1.2.1.3-2 #20, ExpandIntegrand возвращал дробь как есть и Int отдавал unintegrable.
        ((and (pair? u) (equal? (car u) '^) (equal? (length (cdr u)) 2)
              (equal? (caddr u) -1)
              (let ((abn (rubi-binomial-parts (cadr u) x)))
                (and abn
                     (not (contains-sym? (car abn) x))
                     (not (contains-sym? (cadr abn) x))
                     (integer? (/ (caddr abn) 2))
                     (> (/ (caddr abn) 2) 0))))   ; IGtQ[n/2,0]: строго больше нуля
         (let* ((abn (rubi-binomial-parts (cadr u) x))
                (a (car abn)) (b (cadr abn)) (n (caddr abn))
                (q (rubi-rt (list '/ (list '* -1 a) b) 2))
                (r (if (number? q) (numer q) q))
                (s (if (number? q) (denom q) 1))
                (t1 (list '^ x (/ n 2))))
           (simplify
            (list '+ (list '/ r (list '* 2 a (list '- r (list '* s t1))))
                  (list '/ r (list '* 2 a (list '+ r (list '* s t1))))))))

        ; IUF.m:3633-3637: 1/(a+b*u^n) по n-м корням двучлена:
        ;   1/(a+b*z^n) = Sum[r/(a*n*(r-(-1)^(2*k/n)*s*z)), {k,1,n}], r/s=Rt[-a/b,n];
        ; условия FreeQ[{a,b},x] && IGtQ[n,1]. Без этой ветви ExpandIntegrand не раскладывал 1/(a+b*x^3),
        ; и правило 3.3 #30 (RFx*Log) возвращало no-rule (t_3_3/289).
        ((and (pair? u) (equal? (car u) '^) (equal? (length (cdr u)) 2)
              (equal? (caddr u) -1)
              (let ((abn (rubi-binomial-parts (cadr u) x)))
                (and abn
                     (not (contains-sym? (car abn) x))
                     (not (contains-sym? (cadr abn) x))
                     (integer? (caddr abn))
                     (> (caddr abn) 1))))           ; IGtQ[n,1]
         (let* ((abn (rubi-binomial-parts (cadr u) x))
                (a (car abn)) (b (cadr abn)) (n (caddr abn))
                (q (rubi-rt (list '/ (list '* -1 a) b) n))
                (r (if (number? q) (numer q) q))
                (s (if (number? q) (denom q) 1))
                (terms (let loop ((k 1) (acc '()))
                         (if (> k n)
                             (reverse acc)
                             (loop (+ k 1)
                                   (cons (simplify
                                          (list '/ r
                                                (list '* a n
                                                      (list '- r
                                                            (list '* (list '^ -1 (/ (* 2 k) n)) s 'x)))))
                                         acc))))))
           (simplify (cons '+ terms))))

        ; IUF.m:3644-3648 (и 3768-3770): (c+d*u^m)/(a+b*u^n), IntegersQ[m,n] && 0<m<n —
        ;   Sum[(r*c+r*d*(r/s)^m*(-1)^(-2*k*m/n))/(a*n*(r-(-1)^(2*k/n)*s*u)), {k,1,n}], r/s=Rt[-a/b,n].
        ; Так Rubi раскладывает x^m/(a+b*x^n) (t_3_3/288, /283, /296 после 3604); без ветви
        ; 3.3 #30/#31 возвращали no-rule.
        ((and (pair? u) (equal? (car u) '*) (equal? (length (cdr u)) 2)
              (let* ((fs (cdr u))
                     (df (filter (lambda (f) (and (pair? f) (equal? (car f) '^) (equal? (length f) 3)
                                                  (equal? (caddr f) -1)
                                                  (let ((abn (rubi-binomial-parts (cadr f) x)))
                                                    (and abn (integer? (caddr abn)) (> (caddr abn) 0)
                                                         (not (contains-sym? (car abn) x))
                                                         (not (contains-sym? (cadr abn) x))))))
                                 fs)))
                (and (equal? (length df) 1)
                     (let* ((den (car df))
                            (abn (rubi-binomial-parts (cadr den) x))
                            (a (car abn)) (b (cadr abn)) (n (caddr abn))
                            (num (rubi-other-factor (cdr u) den))
                            (cdm (rubi-ei-monomial-num num x)))
                       (and cdm (integer? (caddr cdm)) (> (caddr cdm) 0)
                            (< (caddr cdm) n)
                            (not (contains-sym? (car cdm) x))
                            (not (contains-sym? (cadr cdm) x)))))))
         (let* ((fs (cdr u))
                (den (car (filter (lambda (f) (and (pair? f) (equal? (car f) '^) (equal? (length f) 3)
                                                   (equal? (caddr f) -1)
                                                   (rubi-binomial-parts (cadr f) x))) fs)))
                (abn (rubi-binomial-parts (cadr den) x))
                (a (car abn)) (b (cadr abn)) (n (caddr abn))
                (num (rubi-other-factor fs den))
                (cdm (rubi-ei-monomial-num num x))
                (cc (car cdm)) (dd (cadr cdm)) (m (caddr cdm)))
           (if (and (equal? cc 0) (equal? dd 1))
               (rubi-ei-expand-binomial a b m n x x)
               (let* ((q (rubi-rt (list '/ (list '* -1 a) b) n))
                (r (if (number? q) (numer q) q))
                (s (if (number? q) (denom q) 1))
                (rs (simplify (list '/ r s)))
                (terms (let loop ((k 1) (acc '()))
                         (if (> k n)
                             (reverse acc)
                             (loop (+ k 1)
                                   (cons (simplify
                                          (list '/ (list '+
                                                         (list '* r cc)
                                                         (list '* r dd (list '^ rs m)
                                                               (list '^ -1 (/ (* -2 k m) n))))
                                                (list '* a n
                                                      (list '- r
                                                            (list '* (list '^ -1 (/ (* 2 k) n)) s 'x)))))
                                         acc))))))
           (simplify (cons '+ terms))))))


        ; IUF.m:3704-3707: 1/(a+b*x+c*x^2) по корням трёхчлена:
        ;   (b-q+2*c*x)*(b+q+2*c*x)/(4*c), q=Sqrt[b^2-4*a*c],
        ; затем простейшие дроби (2*c/q)*(1/(b-q+2*c*x)-1/(b+q+2*c*x)).
        ; Без этой ветви ExpandIntegrand возвращал исходную дробь и правило 1.2.1.2 #86
        ; (исходник 1.2.1.2, стр. 98) не могло свести (e+f*x)^n/(a+b*x+c*x^2) к 1.1.1.2.
        ((and (pair? u) (equal? (car u) '^) (equal? (length (cdr u)) 2)
              (equal? (caddr u) -1)
              (let ((p (rubi-trinomial-parts (cadr u) x)))
                ; IUF.m:3707 NeQ[b^2-4*a*c,0]: при нулевом дискриминанте q = 0 — деления на q нет
                (and p (equal? (nth p 3) 1)
                     (rubi-neq (list '- (list '^ (nth p 1) 2) (list '* 4 (nth p 0) (nth p 2))) 0))))
         (let* ((p (rubi-trinomial-parts (cadr u) x))
                (a (nth p 0)) (b (nth p 1)) (c (nth p 2))
                (q (rubi-rt (list '- (list '^ b 2) (list '* 4 a c)) 2))
                (u1 (list '+ b (list '* -1 q) (list '* 2 c x)))
                (u2 (list '+ b q (list '* 2 c x))))
           (simplify
            (list '+ (list '* (list '/ (* 2 c) q) (list '^ u1 -1))
                  (list '* (list '/ (* -2 c) q) (list '^ u2 -1))))))
        ; IUF.m:3519-3521: u/(a*x^n + b*Sqrt[c + d*x^(2n)]) = u*(a*x^n - b*Sqrt[c+d*x^(2n)])/(-b^2*c + (a^2-b^2*d)*x^(2n))
        ((rubi-ei-xsqrt-split u x)
         (let* ((sp (rubi-ei-xsqrt-split u x))
                (u0 (car sp)) (a (nth sp 1)) (n (nth sp 2)) (b (nth sp 3)) (c (nth sp 4)) (d (nth sp 5))
                (xn (^ x (* 2 n))))
           (rubi-expand-integrand
            (list '* u0 (list '+ (list '* a (^ x n)) (list '* -1 b (list '^ (list '+ c (list '* d xn)) 1/2)))
                  (list '^ (list '+ (list '* -1 (^ b 2) c) (list '* (- (^ a 2) (* (^ b 2) d)) xn)) -1))
            x)))
        ; 3423: (a + b*x^(-n))^p, p целое —> x^(-n*p)*(b + a*x^n)^p
        ((and (pair? u) (equal? (car u) '^) (integer? (caddr u))
              (pair? (cadr u)) (equal? (car (cadr u)) '+)
              (rubi-neg-power-parts (cadr u) x))
         (let* ((abn (rubi-neg-power-parts (cadr u) x))
                (a (car abn)) (b (cadr abn)) (n (caddr abn)) (p (caddr u)))
           (rubi-expand-integrand
            (list '* (list '^ x (* n p))
                  (list '^ (list '+ b (list '* a (list '^ x (- n)))) p))
            x)))
        ((and (pair? u) (equal? (car u) (quote *)))
         (or (rubi-ei-exp-binomials-k u x)
             (rubi-ei-exp-binomials u x)
             (rubi-ei-log-linear u x)
             (rubi-ei-neg-base u x)
             (let ((p (rubi-ei-prod u x))) (if (equal? p u) #f p))
             (rubi-ei-poly-divide u x)
             (rubi-ei-apart u x)
             (rubi-ei-quad-num u x)
             (rubi-ei-nonint-power u x)
             ; IUF.m:3762-3765: общий fallback ExpandIntegrand[u,x] = ExpandExpression[u,x], если сумма.
             ; Без него произведение x^m*(a+b*x^n)^3 не раскрывалось (правило 1.1.3.2 #12 возвращало
             ; тот же интеграл, и задача уходила в no-rule).
             ; ExpandExpression берётся целиком (IUF.m:3780-3798): прежний узкий вариант
             ; (1/(x^k*(a+c*x^n)) для линейного основания) удалён вместе с флагом.
             (let ((v (rubi-expand-expression-general u x))) (and (rubi-sumq v) v))
             u))
        ((and (pair? u) (equal? (car u) (quote ^))
              (integer? (caddr u)) (> (caddr u) 0) (rubi-linear-match-q (cadr u) x))
         (expand u))
        (else
         ; IUF.m:3762-3773: ExpandIntegrand[u,x] = ExpandExpression[u,x], если сумма; иначе u.
         ; RUBI-36: ExpandExpression берётся целиком (с ExpandCleanup/CollectReciprocals внутри):
         ; прежний обход через сырой rubi-ei-apart возвращал сумму до ExpandCleanup, и пара
         ; -1/2/(x-1) + 1/2/(x+1) не сворачивалась обратно в 1/(1-x^2) — ExpandIntegrand терял
         ; исходные слагаемые с (1-x^4) (185/186/187 и др. класс Appell F1).
         (let ((v (rubi-expand-expression-general u x)))
           (if (rubi-sumq v) v u)))))
; --- SmartApart (Rubi/IntegrationUtilityFunctions.m, стр. 3897) ---
; Встроенный apart не раскладывает дроби с символьными коэффициентами (a, b), поэтому
; разложение на простейшие сделано своим методом неопределённых коэффициентов:
; знаменатель раскладывается factor'ом на ЛИНЕЙНЫЕ по x множители, неизвестные находятся solve'ом.

(define (rubi-atom? u) (not (pair? u)))

(define (rubi-zip2 f a b)
  (if (or (null? a) (null? b))
      '()
      (cons (f (car a) (car b)) (rubi-zip2 f (cdr a) (cdr b)))))

; INT.LI.36: допустимый блок знаменателя Apart: линейный (d = 1); при quad — квадратный и неприводимый двучлен a + b·x^n,
; n ≥ 3 (x^k/(a+b x^3) и т. п.). Любой неприводимый множитель степени ≥ 3 Apart источника раскладывает, но общий случай
; меняет путь поиска в подзадачах тригонометрических глав (замер slice-4: 4.5.2.1/47, /61 теряли ответ), поэтому — только двучлен.
(define (rubi-apart-deg-ok? f d quad x)
  (or (equal? d 1)
      (and quad (number? d)
           (or (equal? d 2)
               (and (>= d 3)
                    (or (let ((abn (rubi-binomial-parts f x)))
                          (and abn (not (equal? (car abn) 0))
                               (not (contains-sym? (car abn) x)) (not (contains-sym? (cadr abn) x))))
                        ; a + b x^n + c x^(2n) (четвёртая степень по x^2 и т. п.): Apart источника раскладывает и его
                        ; (1.2.2.3 #98/#99: 1/((d+e x^2)(a+b x^2+c x^4)))
                        (let ((tp (rubi-trinomial-parts f x)))
                          (and tp (not (equal? (car tp) 0))
                               (not (contains-sym? (car tp) x)) (not (contains-sym? (cadr tp) x))
                               (not (contains-sym? (caddr tp) x))
                               (number? (cadddr tp)) (equal? (* 2 (cadddr tp)) d)))))))))

; знаменатель -> список (множитель . кратность); при quad допускаются и неприводимые квадратные
; множители: Apart исходника Rubi раскладывает и их (1/(x*(a+c x^2)) -> 1/(a x) - c x/(a(a+c x^2))).
; Третий аргумент skip: множители без x (d³ в d³·x²·(1+c x)³) идут в коэффициенты, как в Apart источника;
; без него (прежнее поведение) такой множитель отменял разложение.
(define (rubi-den-factors den x &rest more)
  (let ((quad (and (pair? more) (car more)))
        (skip (and (pair? more) (pair? (cdr more)) (cadr more))))
    (let ((f (factor den)))
      (let loop ((fs (if (rubi-productq f) (cdr f) (list f))) (acc '()))
        (cond ((null? fs) (reverse acc))
              ((and skip (not (contains-sym? (car fs) x))) (loop (cdr fs) acc))
              ((and (pair? (car fs)) (equal? (car (car fs)) '^))
               (let ((b (cadr (car fs))) (m (caddr (car fs)))
                     (d (rubi-safe-degree (cadr (car fs)) x)))
                 (if (and (integer? m) (> m 0)
                          (rubi-apart-deg-ok? b d quad x))
                     (loop (cdr fs) (cons (cons b m) acc))
                     #f)))
              (else
               (let ((d (rubi-safe-degree (car fs) x)))
                 (if (rubi-apart-deg-ok? (car fs) d quad x)
                     (loop (cdr fs) (cons (cons (car fs) 1) acc))
                     #f))))))))

; список (множитель . кратность) -> базис (множитель степень степень-множителя): f, f^2, ... по каждому
(define (rubi-apart-basis facs x)
  (let loop ((fs facs) (acc '()))
    (if (null? fs)
        (reverse acc)
        (let ((f (car (car fs))) (m (cdr (car fs)))
              (d (rubi-safe-degree (car (car fs)) x)))
          (let inner ((k 1) (a acc))
            (if (> k m) (loop (cdr fs) a)
                (inner (+ k 1) (cons (list f k d) a))))))))

(define (rubi-first-n l n) (if (or (null? l) (<= n 0)) '() (cons (car l) (rubi-first-n (cdr l) (- n 1)))))
(define (rubi-drop-n l n) (if (or (null? l) (<= n 0)) l (rubi-drop-n (cdr l) (- n 1))))
(define (rubi-nth-or-0 l i)
  (if (or (< i 0) (>= i (length l))) 0 (nth l i)))

; коэффициент при x^j многочлена e (0, если степень меньше j)
(define (rubi-coeff-at e x j) (rubi-nth-or-0 (rubi-coefficient-list e x) j))

; solve возвращает множество решений; берём первый набор уравнений
(define (rubi-solve-pairs sol)
  (let ((l (if (equal? (type-of sol) 'set) (set->list sol)
               (if (pair? sol) sol (list sol)))))
    (if (and (pair? l) (pair? (car l)) (equal? (car (car l)) '=))
        l
        (if (pair? l) (car l) l))))

; разложение рациональной функции на простейшие; quad — учитывать квадратные множители
; (числитель A+B*x). Без quad — только линейные множители (прежнее поведение).
; Множители знаменателя по записи u: (^ b -n) с b степени 1 (при quad и 2). Нужны, когда `factor` не раскладывает
; развёрнутый знаменатель с мнимыми коэффициентами ((1 + i·c·x)³·x²), а Apart источника раскладывает.
(define (rubi-den-factors-from-u u x quad)
  (let loop ((fs (if (rubi-productq u) (cdr u) (list u))) (acc '()))
    (cond ((null? fs) (and (pair? acc) (reverse acc)))
          ((and (pair? (car fs)) (equal? (car (car fs)) '^) (equal? (length (car fs)) 3)
                (integer? (caddr (car fs))) (< (caddr (car fs)) 0))
           (let ((d (rubi-safe-degree (cadr (car fs)) x)))
             (and (rubi-apart-deg-ok? (cadr (car fs)) d quad x)
                  (loop (cdr fs) (cons (cons (cadr (car fs)) (- (caddr (car fs)))) acc)))))
          (else (loop (cdr fs) acc)))))

; множители, по записи u, дают знаменатель den с точностью до множителя без x (иначе разложение было бы ложным)
(define (rubi-den-factors-check facs den x)
  (and facs
       (let* ((p (expand (cons '* (map (lambda (f) (list '^ (car f) (cdr f))) facs))))
              (q (try (poly-quotient den p x) (lambda (err) #f)))
              (r (try (poly-remainder den p x) (lambda (err) #f))))
         (and q r (equal? (simplify r) 0) (not (contains-sym? q x)) facs))))

; --- RUBI-25: знаменатель Apart как многочлен от x над полем коэффициентов-выражений ---
; Apart источника (IUF.m:3897) работает с параметрами как коэффициентами поля: после KernelSubst переменная
; разложения — ядро (rubi-kv), свободный от неё множитель — коэффициент. Квадратный множитель (K + M·x)²
; распознаётся без factor над %i: квадрат-свободное разложение Юна (НОД с производной по x, арифметика
; коэффициентов — выражения, simplify). 4.3.10 #19: (K + M·T)², K = a²+b², M = (a−i·b)².
; Списки коэффициентов — по возрастанию степени.
; равенство нулю коэффициента: simplify не сводит разность раскрытых многочленов — раскрываем общую дробь
(define (rubi-pl-coeff-zero? c)
  (equal? (try (expand (together c)) (lambda (err) c)) 0))
(define (rubi-pl-trim l)
  (let loop ((l (reverse l)))
    (cond ((null? l) '())
          ((rubi-pl-coeff-zero? (car l)) (loop (cdr l)))
          (else (reverse l)))))
(define (rubi-pl-pad l n) (if (>= (length l) n) l (rubi-pl-pad (append l (list 0)) n)))
(define (rubi-pl-lead a) (let ((l (rubi-pl-trim a))) (if (null? l) 0 (nth l (- (length l) 1)))))
(define (rubi-pl-deg a) (- (length (rubi-pl-trim a)) 1))
(define (rubi-pl-zero? a) (null? (rubi-pl-trim a)))
(define (rubi-pl-add a b)
  (let* ((n (max (length a) (length b))) (pa (rubi-pl-pad a n)) (pb (rubi-pl-pad b n)))
    (rubi-pl-trim (rubi-zip2 (lambda (u w) (simplify (list '+ u w))) pa pb))))
(define (rubi-pl-sub a b)
  (let* ((n (max (length a) (length b))) (pa (rubi-pl-pad a n)) (pb (rubi-pl-pad b n)))
    (rubi-pl-trim (rubi-zip2 (lambda (u w) (simplify (list '- u w))) pa pb))))
(define (rubi-pl-scale a c)
  (if (rubi-pl-zero? (list c)) '() (rubi-pl-trim (map (lambda (u) (simplify (list '* c u))) a))))
(define (rubi-pl-shift a k)
  (if (or (null? a) (<= k 0)) a (rubi-pl-shift (cons 0 a) (- k 1))))
(define (rubi-pl-mul a b)
  (let loop ((l a) (k 0) (acc '()))
    (if (null? l) (rubi-pl-trim acc)
        (loop (cdr l) (+ k 1) (rubi-pl-add acc (rubi-pl-shift (rubi-pl-scale b (car l)) k))))))
(define (rubi-pl-deriv a)
  (let loop ((l (cdr a)) (k 1) (acc '()))
    (if (null? l) (rubi-pl-trim (reverse acc))
        (loop (cdr l) (+ k 1) (cons (simplify (list '* k (car l))) acc)))))
(define (rubi-pl-divmod a b)
  (let* ((b (rubi-pl-trim b)) (db (rubi-pl-deg b)) (lb (rubi-pl-lead b)))
    (if (<= db 0)
        (cons '() (rubi-pl-trim a))
        (let loop ((r (rubi-pl-trim a)) (q '()) (guard 0))
          (if (or (> guard 64) (< (rubi-pl-deg r) db))
              (cons (rubi-pl-trim q) r)
              (let* ((dr (rubi-pl-deg r)) (c (simplify (list '/ (rubi-pl-lead r) lb))) (sh (- dr db)))
                (loop (rubi-pl-sub r (rubi-pl-shift (rubi-pl-scale b c) sh))
                      (rubi-pl-add q (rubi-pl-shift (list c) sh))
                      (+ guard 1))))))))
(define (rubi-pl-quot a b) (car (rubi-pl-divmod a b)))
(define (rubi-pl-rem a b) (cdr (rubi-pl-divmod a b)))
(define (rubi-pl-exact-quot a b)
  (let ((qr (rubi-pl-divmod a b)))
    (and (rubi-pl-zero? (cdr qr)) (car qr))))
(define (rubi-pl-monic a)
  (let* ((a (rubi-pl-trim a)) (l (length a)))
    (if (<= l 1) '(1)
        (let ((lc (rubi-pl-lead a)))
          (if (equal? (try (simplify lc) (lambda (err) lc)) 1) a
              (map (lambda (c) (simplify (list '/ c lc))) a))))))
(define (rubi-pl-gcd a b)
  (let loop ((a (rubi-pl-trim a)) (b (rubi-pl-trim b)) (guard 0))
    (cond ((> guard 32) '(1))
          ((null? b) (rubi-pl-monic a))
          ((null? a) (rubi-pl-monic b))
          ((or (<= (rubi-pl-deg a) 0) (<= (rubi-pl-deg b) 0)) '(1))
          (else (loop b (rubi-pl-rem a b) (+ guard 1))))))

; Юн: a = c·Π g_i^i (g_i монические); #f, если деление не точное
(define (rubi-pl-sqfree-facs a)
  (let ((a (rubi-pl-trim a)))
    (if (<= (rubi-pl-deg a) 0)
        '()
        (let ((g0 (rubi-pl-gcd a (rubi-pl-deriv a))))
          (if (<= (rubi-pl-deg g0) 0)
              (list (cons (rubi-pl-monic a) 1))
              (let ((w0 (rubi-pl-exact-quot a g0)) (y0 (rubi-pl-exact-quot (rubi-pl-deriv a) g0)))
                (and w0 y0
                     (let loop ((w w0) (y y0) (i 1) (acc '()))
                       (if (<= (rubi-pl-deg w) 0)
                           (reverse acc)
                           (if (> i 16) #f
                           (let* ((z (rubi-pl-sub y (rubi-pl-deriv w)))
                                  (g (rubi-pl-gcd w z)))
                             (if (<= (rubi-pl-deg g) 0)
                                 (loop w z (+ i 1) acc)
                                 (let ((w1 (rubi-pl-exact-quot w g)) (y1 (rubi-pl-exact-quot z g)))
                                   (and w1 y1 (loop w1 y1 (+ i 1) (cons (cons g i) acc))))))))))))))))
(define (rubi-pl->expr a x)
  (let ((a (rubi-pl-trim a)))
    (if (null? a) 0
        (simplify (cons '+ (let loop ((l a) (k 0) (acc '()))
                             (if (null? l) (reverse acc)
                                 (loop (cdr l) (+ k 1)
                                       (cons (cond ((equal? (car l) 0) 0)
                                                   ((equal? k 0) (car l))
                                                   ((equal? k 1) (simplify (list '* (car l) x)))
                                                   (else (simplify (list '* (car l) (list '^ x k)))))
                                             acc)))))))))
; очистка коэффициентов фактора от знаменателей (общий множитель без x — как в исходной записи K + M·x)
(define (rubi-pl-clear-denoms a)
  (let* ((ds (map (lambda (c) (try (denom (together c)) (lambda (err) 1))) a))
         (d (foldl (lambda (acc x) (if (and (number? x) (equal? x 1)) acc (simplify (list '* acc x)))) 1 ds)))
    (if (equal? (try (simplify d) (lambda (err) 1)) 1)
        a
        (rubi-pl-trim (map (lambda (c) (simplify (list '* d c))) a)))))
(define (rubi-den-factors-field den x quad)
  (let ((cs (try (rubi-coefficient-list den x) (lambda (err) #f))))
    (and cs (>= (rubi-pl-deg cs) 1) (<= (rubi-pl-deg cs) 3)
         (let* ((pl (try (rubi-pl-sqfree-facs cs) (lambda (err) #f)))
                (facs (and pl (map (lambda (p) (cons (rubi-pl->expr (rubi-pl-clear-denoms (car p)) x) (cdr p))) pl))))
           (and facs (pair? facs)
                (every? (lambda (f) (rubi-apart-deg-ok? (car f) (rubi-safe-degree (car f) x) quad x)) facs)
                (every? (lambda (f)
                          (try (let ((r (poly-remainder den (car f) x)))
                                 (and r (rubi-pl-coeff-zero? r)))
                               (lambda (err) #f)))
                        facs)
                facs)))))

; Apart источника (Together над Q(I)): квадратный множитель, делящийся на линейный (1 + c²x² на 1 + i·c·x),
; раскладывается: B = L·M, кратность L растёт на кратность B. Нужен при мнимой единице в знаменателе:
; `factor` ядра раскладывает только над целыми, и базис (1+icx)², (1+c²x²) не взаимно прост.
(define (rubi-gauss-split facs x)
  (let loop ((fs facs))
    (let ((hit (let find ((l fs))
                 (cond ((null? l) #f)
                       ((equal? (rubi-safe-degree (car (car l)) x) 2)
                        (let ((lin (let f2 ((k fs))
                                     (cond ((null? k) #f)
                                           ((and (equal? (rubi-safe-degree (car (car k)) x) 1)
                                                 (let ((r (try (poly-remainder (car (car l)) (car (car k)) x)
                                                               (lambda (err) #f))))
                                                   (and r (equal? (simplify r) 0))))
                                            (car k))
                                           (else (f2 (cdr k)))))))
                          (if lin (list (car l) lin) (find (cdr l)))))
                       (else (find (cdr l)))))))
      (if (not hit)
          fs
          (let* ((b (car hit)) (lin (cadr hit))
                 ; частное (1 + c²x²)/(d + i·c·d·x) = (1 − i·c·x)/d: множитель без x (d^-1) убираем — блок Apart
                 ; определён с точностью до постоянной, а poly-quotient не принимает делитель с d^-1
                 ; (иначе разложение (d + i·c·d·x)^-2/(1 + c²x²) не строилось: 5.3.4/114, правило 5.3.3 #11)
                 (mq (let ((m (expand (poly-quotient (car b) (car lin) x))))
                       (let ((n (try (expand (numer (together m))) (lambda (err) m))))
                         (if (contains-sym? n x) n m))))
                 (rest (filter (lambda (e) (and (not (equal? e b)) (not (equal? e lin)))) fs)))
            (loop (cons (cons mq (cdr b))
                        (cons (cons (car lin) (+ (cdr lin) (cdr b))) rest))))))))

; в u нет нецелых степеней x-зависимого основания (корней по x): Apart источника раскладывает знаменатель,
; в числителе допустимы функции (atanh(c x)), но не радикалы от x — для них прежнее поведение (знаменатель с
; множителем без x не раскладывается): иначе разложение числителя с корнями уводит вложенный Int в бюджет
; (4.2.4.2/1195, 1302 терялись).
(define (rubi-rational-in? e x)
  (cond ((not (contains-sym? e x)) #t)
        ((not (pair? e)) #t)
        ((and (equal? (car e) '^) (equal? (length e) 3))
         (and (integer? (caddr e)) (rubi-rational-in? (cadr e) x)))
        (else (every? (lambda (a) (rubi-rational-in? a x)) (cdr e)))))

; Apart источника (IUF.m:3897-3901) раскладывает любые знаменатели над рациональными числами. Свой метод (rubi-apart-1)
; ограничен линейными/квадратными/двучленными блоками (см. rubi-apart-deg-ok?); для рациональной функции с числовыми
; коэффициентами, которую он не разложил, берётся встроенный apart (1/((2x^2-1)(16x^4-16x^2+1)), t_4_7_7/108).
(define (rubi-numeric-rational-in? u x)
  (cond ((equal? u x) #t)
        ((number? u) #t)
        ((and (pair? u) (member? (car u) '(+ * ^)))
         (and (every? (lambda (e) (rubi-numeric-rational-in? e x)) (cdr u))
              (or (not (equal? (car u) '^)) (integer? (caddr u)))))
        (else #f)))
; x входит только степенями x^(k n), n — свободный символ: Apart источника раскладывает по y = x^n
; (1/((a+c x^(2n))(d+e x^n)) — 1.2.3.3 #47, у источника ответ через 2F1 по каждому слагаемому).
; n — показатель первой степени x с нечисловым показателем; #f, если x входит иначе.
(define (rubi-xn-gen u x)
  (cond ((not (pair? u)) #f)
        ((and (equal? (car u) '^) (= (length u) 3) (equal? (cadr u) x)
              (not (number? (caddr u))) (rubi-freeq (caddr u) x))
         (let ((e (caddr u)))
           (if (and (pair? e) (equal? (car e) '*) (= (length e) 3) (number? (cadr e))) (caddr e) e)))
        (else (let loop ((l (cdr u)))
                (if (null? l)
                    #f
                    (or (rubi-xn-gen (car l) x) (loop (cdr l))))))))
(define (rubi-xn-exp-ratio e n)
  (cond ((equal? e n) 1)
        ((and (pair? e) (equal? (car e) '*) (= (length e) 3) (number? (cadr e)) (equal? (caddr e) n)) (cadr e))
        (else #f)))
(define (rubi-xn-subst u x n y)
  (cond ((equal? u x) #f)
        ((not (pair? u)) u)
        ((and (equal? (car u) '^) (= (length u) 3) (equal? (cadr u) x))
         (let ((r (rubi-xn-exp-ratio (caddr u) n)))
           (and r (if (equal? r 1) y (list '^ y r)))))
        (else (let ((xs (map (lambda (e) (rubi-xn-subst e x n y)) (cdr u))))
                (and (not (member? #f xs)) (cons (car u) xs))))))
(define (rubi-apart-in-xn u x)
  (let ((n (rubi-xn-gen u x)))
    (and n
         (let ((uy (rubi-xn-subst u x n 'rubi-y)))
           (and uy
                (let ((a (rubi-apart-1 uy 'rubi-y #t)))
                  (and (rubi-sumq a)
                       (simplify (subst (list (list 'rubi-y (list '^ x n))) a)))))))))
(define (rubi-apart u x &rest more)
  (let ((r (apply rubi-apart-1 (cons u (cons x more)))))
    (cond ((and (equal? r u) (rubi-numeric-rational-in? u x) (contains-sym? (try (denom u) (lambda (err) 1)) x))
           (let ((a (try (apart u x) (lambda (err) u))))
             (if (rubi-sumq a) a r)))
          ((equal? r u) (or (try (rubi-apart-in-xn u x) (lambda (err) #f)) r))
          (else r))))
(define (rubi-apart-1 u x &rest more)
  (let* ((quad (and (pair? more) (car more)))
         (num (expand (numer u)))
         (den (expand (denom u)))
         (rat (rubi-rational-in? u x))
         (facs (cond ((not rat) (rubi-den-factors den x quad))
                     ((contains-sym? u '%i)
                      (or (let ((g (rubi-den-factors-from-u u x quad)))
                            (and g (rubi-den-factors-check (rubi-gauss-split g x) den x)))
                          ; RUBI-25: квадрат (K+M·kv)² factor не берёт (коэффициенты с %i) — один блок степени ≥ 2 → Юн
                          (let ((f0 (rubi-den-factors den x quad #t)))
                            (or (and (pair? f0) (= (length f0) 1) (equal? (cdr (car f0)) 1)
                                     (number? (rubi-safe-degree (car (car f0)) x))
                                     (>= (rubi-safe-degree (car (car f0)) x) 2)
                                     (rubi-den-factors-field den x quad))
                                f0))))
                     (else
                      (let ((f0 (or (rubi-den-factors den x quad #t)
                                    (rubi-den-factors-check (rubi-den-factors-from-u u x quad) den x))))
                        ; RUBI-25: factor не разложил (один блок степени ≥ 2) — квадрат-свободное разложение Юна
                        (or (and (pair? f0) (= (length f0) 1) (equal? (cdr (car f0)) 1)
                                 (number? (rubi-safe-degree (car (car f0)) x))
                                 (>= (rubi-safe-degree (car (car f0)) x) 2)
                                 (let ((ff (rubi-den-factors-field den x quad)))
                                   (and ff (or (> (length ff) 1) (> (cdr (car ff)) 1)) ff)))
                            f0))))))
    (if (not facs)
        u
        (let* ((basis (rubi-apart-basis facs x))
               (n (foldl + 0 (map (lambda (bk) (caddr bk)) basis)))
               (vars (let loop ((i 1) (acc '()))
                       (if (> i n) (reverse acc)
                           (loop (+ i 1)
                                 (cons (string->symbol (string-append "rubi-c" (to-string i))) acc)))))
               (q (try (poly-quotient num den x) (lambda (err) 0)))
               (r (try (poly-remainder num den x) (lambda (err) num)))
               (dens (map (lambda (bk)
                            (try (poly-quotient den (list '^ (car bk) (cadr bk)) x)
                                 (lambda (err) #f)))
                          basis))
               ; INT.LI.36: неприводимый множитель степени dg (dg ≥ 2) — числитель степени dg−1 с dg неизвестными
               ; (Apart источника раскладывает любые знаменатели; прежний код — только dg ≤ 2, а x^k/(a+b·x^3) и
               ; x^k/(a+b·x^4) оставались неразложенными, правило 3.3 #28/#30 не продвигалось)
               (slots (let loop ((bs basis) (vs vars) (acc '()))
                        (if (null? bs) (reverse acc)
                            (let ((dg (caddr (car bs))))
                              (loop (cdr bs) (rubi-drop-n vs dg) (cons (rubi-first-n vs dg) acc))))))
               (entries (let loop ((bs basis) (ds dens) (ss slots) (acc '()))
                          (if (null? bs) (reverse acc)
                              (loop (cdr bs) (cdr ds) (cdr ss)
                                    (cons (list (car ds) (car ss) (caddr (car bs))) acc))))))
          (if (member? #f dens)
              u
              (let* ((rc (rubi-coefficient-list r x))
                     (eqs
                      (let loop ((j 0) (acc '()))
                        (if (>= j n)
                            (reverse acc)
                            (let ((lhs (cons '+ (map (lambda (en)
                                                       (let ((d (car en)) (sl (cadr en)) (dg (caddr en)))
                                                         (if (equal? dg 1)
                                                             (simplify (list '* (car sl) (rubi-coeff-at d x j)))
                                                             (simplify (cons '+ (let tl ((tt 0) (s sl) (a '()))
                                                                                  (if (null? s) (reverse a)
                                                                                      (tl (+ tt 1) (cdr s)
                                                                                          (cons (list '* (car s) (rubi-coeff-at d x (- j tt))) a)))))))))
                                                     entries))))
                              (loop (+ j 1)
                                    (cons (list '= lhs (rubi-nth-or-0 rc j)) acc))))))
                     (sol (try (solve eqs vars) (lambda (err) #f))))
                (if (or (not sol) (null? sol))
                    u
                    (let* ((pairs (rubi-solve-pairs sol))
                           (val (lambda (v)
                                  (let ((es (filter (lambda (eq) (and (pair? eq) (pair? (cdr eq)) (equal? (cadr eq) v))) pairs)))
                                    (and (pair? es) (caddr (car es)))))))
                      (if (not (every? (lambda (v) (val v)) vars))
                          u
                          (let ((terms
                                 (rubi-zip2 (lambda (bk sl)
                                              (let ((denom (list '^ (car bk) (cadr bk))))
                                                (if (equal? (caddr bk) 1)
                                                    (simplify (list '/ (val (car sl)) denom))
                                                    (simplify (list '/ (cons '+ (let nl ((tt 0) (s sl) (a '()))
                                                                                  (if (null? s) (reverse a)
                                                                                      (nl (+ tt 1) (cdr s)
                                                                                          (cons (if (equal? tt 0) (val (car s))
                                                                                                    (list '* (val (car s)) (if (equal? tt 1) x (list '^ x tt))))
                                                                                                a)))))
                                                                    denom)))))
                                            basis slots)))
                            (simplify (cons '+ (cons q terms)))))))))))))

; SmartApart: ядра, не зависящие от x (не атомы, не целые степени/суммы/произведения),
; заменяются на свежие символы, чтобы Apart не «рационализировал» их; затем замена обратно.
(define (rubi-kernel-list u x)
  (cond ((rubi-atom? u) '())
        ((and (pair? u) (equal? (car u) '^) (integer? (caddr u)))
         (rubi-kernel-list (cadr u) x))
        ((or (rubi-sumq u) (rubi-productq u))
         (let loop ((fs (cdr u)) (acc '()))
           (if (null? fs) acc
               (loop (cdr fs) (rubi-kernel-list-merge (rubi-kernel-list (car fs) x) acc)))))
        ((not (contains-sym? u x)) (list u))
        (else '())))

(define (rubi-kernel-list-merge a b)
  (let loop ((a a) (acc b))
    (cond ((null? a) acc)
          ((member? (car a) acc) (loop (cdr a) acc))
          (else (loop (cdr a) (cons (car a) acc))))))

(define (rubi-kernel-subst u x alst)
  (cond ((rubi-atom? u)
         (let ((p (assoc u alst))) (if p (cadr p) u)))
        ((and (pair? u) (equal? (car u) '^) (integer? (caddr u)))
         (list '^ (rubi-kernel-subst (cadr u) x alst) (caddr u)))
        ((or (rubi-sumq u) (rubi-productq u))
         (cons (car u) (map (lambda (e) (rubi-kernel-subst e x alst)) (cdr u))))
        ((not (contains-sym? u x))
         (let ((p (assoc u alst))) (if p (cadr p) u)))
        (else u)))

(define (rubi-ungensym u x alst)
  (cond ((rubi-atom? u)
         (let ((p (assoc u alst))) (if p (cadr p) u)))
        ((and (pair? u) (equal? (car u) '^) (integer? (caddr u)))
         (let ((b (rubi-ungensym (cadr u) x alst)) (m (caddr u)))
           (if (and (< m 0) (equal? b 0)) #f (list '^ b m))))
        ((or (rubi-sumq u) (rubi-productq u))
         (let ((xs (map (lambda (e) (rubi-ungensym e x alst)) (cdr u))))
           (if (member? #f xs) #f (cons (car u) xs))))
        ((not (contains-sym? u x))
         (let ((p (assoc u alst))) (if p (cadr p) u)))
        (else u)))

; Apart источника рационализирует знаменатели с дробными степенями (комментарий IUF.m:3896: «Apart[u,x] rationalizes
; denominators involving fractional powers»): 1/(a x^n + b Sqrt[w]), 1/(1 + Sqrt[1+x^2]) и т. п. раскладываются в сумму
; с знаменателем без корня — так Rubi берёт ∫1/(x - Sqrt[1-x^2]) и ∫(x-1)/(1+Sqrt[1+x^2]) (t_1_3_2/705, /778).
; u = F * s^m * (P + Q s)^-k, s = Sqrt[w], F, P, Q — рациональные по x: (P + Q s)^-k = (P - Q s)^k/(P^2 - Q^2 w)^k,
; s^2 = w. Результат — сумма F c0/N^k + F c1 s/N^k (c0, c1 — чётная и нечётная части по s); рациональные части — rubi-apart.
(define (rubi-has-sub? u s)
  (cond ((equal? u s) #t)
        ((not (pair? u)) #f)
        (else (any? (lambda (e) (rubi-has-sub? e s)) (cdr u)))))
(define (rubi-find-sqrt u x)
  (cond ((not (pair? u)) #f)
        ((and (equal? (car u) '^) (= (length u) 3) (equal? (caddr u) 1/2)
              (not (rubi-freeq (cadr u) x)) (rubi-sumq (cadr u)))
         u)
        (else (let loop ((l (cdr u)))
                (if (null? l) #f (or (rubi-find-sqrt (car l) x) (loop (cdr l))))))))
; слагаемое знаменателя -> (p q): t = p (без s) или t = q*s (s — прямой множитель один раз)
(define (rubi-sqrt-term-split t s)
  (cond ((not (rubi-has-sub? t s)) (list t 0))
        ((equal? t s) (list 0 1))
        ((and (rubi-productq t) (member? s (cdr t)))
         (let ((rest (filter (lambda (f) (not (equal? f s))) (cdr t))))
           (and (= (length rest) (- (length t) 2))
                (not (rubi-has-sub? (cons '* rest) s))
                (list 0 (rubi-ei-prod-of rest)))))
        (else #f)))
(define (rubi-sqrt-den-split d s)
  (and (rubi-sumq d)
       (let loop ((ts (cdr d)) (p '()) (q '()))
         (if (null? ts)
             (and (pair? q)
                  (list (if (null? p) 0 (simplify (cons '+ p))) (simplify (cons '+ q))))
             (let ((sp (rubi-sqrt-term-split (car ts) s)))
               (and sp
                    (loop (cdr ts)
                          (if (equal? (car sp) 0) p (cons (car sp) p))
                          (if (equal? (cadr sp) 0) q (cons (cadr sp) q)))))))))
; множитель числителя: ('sq 1 f) — нечётная степень s (w^e, e полуцелое; f — оставшаяся целая степень w) или сам s;
; ('lin (P Q)) — сумма P + Q s; ('free f) — рациональный по x множитель; иначе #f
(define (rubi-sqrt-classify f s w x)
  (cond ((equal? f s) (list 'sq 1 1))
        ((and (pair? f) (equal? (car f) '^) (= (length f) 3) (equal? (cadr f) w)
              (number? (caddr f)) (not (integer? (caddr f))) (integer? (* 2 (caddr f))))
         (list 'sq 1 (list '^ w (- (caddr f) 1/2))))
        ((and (rubi-sumq f) (rubi-has-sub? f s))
         (let ((pq (rubi-sqrt-den-split f s))) (and pq (list 'lin pq))))
        ((or (rubi-freeq f x) (rubi-rational-function-q f x)) (list 'free f))
        (else #f)))
(define (rubi-rationalize-sqrt-denom u x)
  (let ((s (rubi-find-sqrt u x)))
    (and s
         (let* ((w (cadr s))
                (fs (if (rubi-productq u) (cdr u) (list u)))
                (dfs (filter (lambda (f) (and (pair? f) (equal? (car f) '^) (= (length f) 3)
                                              (integer? (caddr f)) (< (caddr f) 0)
                                              (rubi-has-sub? (cadr f) s)))
                             fs)))
           (and (= (length dfs) 1)
                (let* ((df (car dfs)) (k (- 0 (caddr df)))
                       (pq (rubi-sqrt-den-split (cadr df) s))
                       (rest (filter (lambda (f) (not (equal? f df))) fs)))
                  (and pq (<= k 3)
                       (not (member? #f (map (lambda (f) (rubi-sqrt-classify f s w x)) rest)))
                       (let* ((cls (map (lambda (f) (rubi-sqrt-classify f s w x)) rest))
                              (m (foldl + 0 (map (lambda (c) (if (equal? (car c) 'sq) (cadr c) 0)) cls)))
                              (free (rubi-times-of (map (lambda (c) (cond ((equal? (car c) 'lin) 1) ((equal? (car c) 'sq) (caddr c)) (else (cadr c)))) cls)))
                              (lins (map (lambda (c) (list '+ (car (cadr c)) (list '* (cadr (cadr c)) 'rubi-rs)))
                                         (filter (lambda (c) (equal? (car c) 'lin)) cls)))
                              (p (car pq)) (q (cadr pq))
                              (nn (expand (list '- (list '^ p 2) (list '* (list '^ q 2) w)))))
                         (and (not (rubi-eqq nn 0))
                              (let* ((poly (expand (cons '* (cons (list '^ (list '- p (list '* q 'rubi-rs)) k)
                                                                  (cons (list '^ 'rubi-rs m) lins)))))
                                     (cl (rubi-coefficient-list poly 'rubi-rs))
                                     (parts (let loop ((l cl) (j 0) (c0 '()) (c1 '()))
                                              (if (null? l)
                                                  (list (if (null? c0) 0 (cons '+ c0)) (if (null? c1) 0 (cons '+ c1)))
                                                  (if (even? j)
                                                      (loop (cdr l) (+ j 1) (cons (list '* (car l) (list '^ w (/ j 2))) c0) c1)
                                                      (loop (cdr l) (+ j 1) c0 (cons (list '* (car l) (list '^ w (/ (- j 1) 2))) c1))))))
                                     (c0 (expand (car parts)))
                                     (c1 (expand (cadr parts)))
                                     (t0 (simplify (list '* free c0 (list '^ nn (- 0 k)))))
                                     (t1 (simplify (list '* free c1 s (list '^ nn (- 0 k)))))
                                     (r0 (if (equal? c0 0) 0 (let ((a (rubi-apart t0 x #t))) a)))
                                     (r1 (if (equal? c1 0) 0 (let ((a (rubi-apart t1 x #t))) a)))
                                     (res (simplify (list '+ r0 r1))))
                                (and (rubi-sumq res) res)))))))))))
; SmartApart источника (IUF.m:3897-3905): двухместная форма зовёт Apart[u] БЕЗ переменной, трёхместная —
; Apart[u, v] с явной переменной v (v = x в ветви 3 ExpandExpression, IUF.m:3788).
(define (rubi-smart-apart u x)
  (let ((rz (try (rubi-rationalize-sqrt-denom u x) (lambda (err) #f))))
    (if rz rz
        (let ((k (rubi-apart-variable u x)))
          (if (equal? k x)
              ; RUBI-28: Apart по x; если x входит ТОЛЬКО внутрь ядер (4.7.7/917: sin x, cos x, E^(-x) — при замене
              ; ядер x исчезает, Apart[x] возвращает u), переменная — последнее ядро (rubi-apart-last-kernel, RUBI-24).
              (if (rubi-x-in-kernels-only? u x)
                  (let ((k2 (rubi-apart-last-kernel u x)))
                    (if (equal? k2 x) (rubi-smart-apart-1 u x) (rubi-smart-apart-kernel u x k2)))
                  (rubi-smart-apart-1 u x))
              (rubi-smart-apart-kernel u x k))))))
(define (rubi-smart-apart-v u v x)
  (let ((rz (try (rubi-rationalize-sqrt-denom u x) (lambda (err) #f))))
    (if rz rz
        (if (equal? v x)
            (rubi-smart-apart-1 u x)
            (rubi-smart-apart-kernel u x v)))))

; SmartApart[u,x] источника зовёт Apart[u] БЕЗ переменной (IUF.m:3897-3900): переменной разложения служит ядро
; выражения, а не обязательно x. Если x входит в u только через одно ядро k (не сумму, не произведение, не целую
; степень, не сам x: sin(c+d x), E^(c+d x), …), u — рациональная функция от k, и Apart раскладывает её по k:
; Sin^2/(b + a Sin)^2 = 1/a^2 - 2 b/(a^2 (b + a Sin)) + b^2/(a^2 (b + a Sin)^2). Так ExpandIntegrand раскладывает
; правую часть 4.5.10 #12 / 4.6.10 (x^m Sin^(-n)/(b + a Sin)^(-n)); без этого произведение не раскладывалось и
; Int[x Sin^2/(b + a Sin)^2] уходил в no-rule (t_4_5_11/24, t_4_6_11/24, t_4_5_10/40).
; Несколько ядер (sin(a x) и cos(a x) — 4.7.7/{581..592}) — Apart по x: выбор переменной см. rubi-apart-variable
; (RUBI-28: ядро — только если оно одно).
; Ядро — применение функции (sin, log, …) или F^v с F, свободным от x. Сам x и степень x-зависимого основания с
; нецелым показателем (алгебраика: Sqrt[x], (a+b x)^(1/3)) помечаются: алгебраика не становится переменной Apart
; (её разбирают ExpandAlgebraicFunction и rubi-rationalize-sqrt-denom), голый x — только если ядер от x нет.
(define (rubi-x-kernels u x acc)
  (cond ((equal? u x) (rubi-kernel-list-merge (list x) acc))
        ((rubi-atom? u) acc)
        ((not (contains-sym? u x)) acc)
        ((and (equal? (car u) '^) (= (length u) 3) (integer? (caddr u)))
         (rubi-x-kernels (cadr u) x acc))
        ((and (equal? (car u) '^) (= (length u) 3) (contains-sym? (cadr u) x))
         (rubi-kernel-list-merge (list x) acc))
        ((member? (car u) '(+ * - /))
         (let loop ((fs (cdr u)) (acc acc))
           (if (null? fs) acc (loop (cdr fs) (rubi-x-kernels (car fs) x acc)))))
        (else (rubi-kernel-list-merge (list u) acc))))
; RUBI-28: #t, если x входит в u только внутрь ядер (голого x вне ядер нет): тогда Apart по x после замены ядер
; gensym-ами возвращает u, и переменной Apart служит ядро (rubi-apart-last-kernel).
(define (rubi-x-in-kernels-only? u x)
  (cond ((rubi-atom? u) (not (equal? u x)))
        ((not (contains-sym? u x)) #t)
        ((and (equal? (car u) '^) (= (length u) 3) (integer? (caddr u)))
         (rubi-x-in-kernels-only? (cadr u) x))
        ((member? (car u) '(+ * - /))
         (let loop ((fs (cdr u)))
           (if (null? fs) #t (and (rubi-x-in-kernels-only? (car fs) x) (loop (cdr fs))))))
        (else #t)))
; ---- RUBI-28: переменная Apart[expr] без второго аргумента (SmartApart, IUF.m:3897-3900) ----
; MakeAssocList/GensymSubst/KernelSubst (IUF.m:3909-3945) заменяют gensym-ами только СВОБОДНЫЕ от x ядра (не атомы, не
; целые степени, не суммы/произведения) — всё x-зависимое Apart видит своими «переменными»: сам символ x и ядра
; от x (sin(c+d x), E^(2i(e+f x)), …).
; Если x входит в u через ОДНО ядро k (не через сумму, произведение, целую степень и не голым x), u — рациональная
; функция от k, и Apart раскладывает её по k: 4.1.10/244–249 — частичные дроби по sin(c+d x) с (e1+f x) в
; коэффициенте; 4.3.10/58–60 — по E^(2i(e+f x)) (правило #19: ExpandIntegrand[(c+d x)^m, (…E^(2i(e+f x))…)^n]).
; При НЕСКОЛЬКИХ ядрах (sin(a x) и cos(a x) — 4.7.7/{581..592}; x и sin, x и E; …) Apart раскладывает по x:
;   u = sin(a x)^4/(x²(a x cos(a x) − sin(a x))²) → дроби по x с ядрами в коэффициенте; ответ корпуса 4.7.7/583
;   (Si(2 a x) и sin³/(x³(a x cos − sin))) получается за 1,7 с.
; RUBI-24 выбирал при нескольких ядрах последнее по каноническому порядку (sin(a x) после cos(a x) и x) —
; разложение по sin(a x) уводило 4.7.7/{581..592} в 9.3 #67 unintegrable / бюджет (unknown); RUBI-23 (rubi-sole-x-kernel)
; брал ядро только когда оно одно, а при нескольких — Apart по x (rubi-smart-apart-1: ядра → gensym, Apart[x]).
; Правило: ядро — переменная, только если оно одно; иначе x. Списка голов нет.
; Если x входит ТОЛЬКО внутрь ядер (4.7.7/917: sin x, cos x, E^(-x); после замены ядер x исчезает),
; rubi-x-in-kernels-only? → переменная — последнее ядро (rubi-apart-last-kernel, RUBI-24): 917 — логарифм по sin x.
(define (rubi-apart-variable u x)
  (let ((ks (filter (lambda (k) (and (pair? k) (not (equal? k x)))) (rubi-x-kernels u x '()))))
    (if (and (pair? ks) (null? (cdr ks)))
        (car ks)
        x)))
; RUBI-24: последнее по каноническому порядку ядро от x (символы раньше выражений, выражения — по голове, длине,
; аргументам). Им пользуется rubi-smart-apart, когда Apart по x не разложил (x входит только внутрь ядер).
(define (rubi-canon<? a b)
  (cond ((equal? a b) #f)
        ((and (number? a) (number? b)) (< a b))
        ((number? a) #t)
        ((number? b) #f)
        ((rubi-atom? a) (if (rubi-atom? b) (string<? (to-string a) (to-string b)) #t))
        ((rubi-atom? b) #f)
        ((not (equal? (car a) (car b))) (rubi-canon<? (car a) (car b)))
        ((not (= (length a) (length b))) (< (length a) (length b)))
        (else (let loop ((p (cdr a)) (q (cdr b)))
                (cond ((null? p) #f)
                      ((equal? (car p) (car q)) (loop (cdr p) (cdr q)))
                      (else (rubi-canon<? (car p) (car q))))))))
(define (rubi-apart-last-kernel u x)
  (let ((ks (filter (lambda (k) (and (pair? k) (not (equal? k x)))) (rubi-x-kernels u x '()))))
    (if (null? ks)
        x
        (let loop ((l (cdr ks)) (best (car ks)))
          (if (null? l)
              best
              (loop (cdr l) (if (rubi-canon<? best (car l)) (car l) best)))))))
(define (rubi-replace-sub u from to)
  (cond ((equal? u from) to)
        ((rubi-atom? u) u)
        (else (cons (car u) (map (lambda (e) (rubi-replace-sub e from to)) (cdr u))))))
; --- RUBI-25: параметры Apart как символы ---
; Apart источника не раскрывает коэффициенты-параметры (a²+b², (a−i b)², … — для него это «числа поля»);
; в порте numer/denom (RatFun) отдают их РАСКРЫТЫМИ по a, b, %i: у 4.3.10/58 знаменатель —
; (a²+b²+(a−i b)²·T)², раскрыто — степени 6 по a,b, и любой дальнейший factor/НОД раздувается (степени 14–16
; в ответе rubi-apart-1). Поэтому свободные от переменной разложения составные подвыражения (не атомы, не
; целые степени, не суммы/произведения с x-зависимыми частями) на время Apart заменяются символами rubi-pN —
; эмуляция того, что Apart источника видит параметры как символы (MakeAssocList/GensymSubst, IUF.m:4020-4050).
(define (rubi-param-list u x acc)
  (cond ((rubi-atom? u) acc)
        ((not (contains-sym? u x)) (rubi-kernel-list-merge (list u) acc))
        ((member? (car u) '(+ * - /))
         (let loop ((fs (cdr u)) (a acc))
           (if (null? fs) a (loop (cdr fs) (rubi-param-list (car fs) x a)))))
        ((and (equal? (car u) '^) (= (length u) 3) (integer? (caddr u)))
         (rubi-param-list (cadr u) x acc))
        (else acc)))
(define (rubi-param-subst u x alst)
  (cond ((rubi-atom? u) u)
        ((not (contains-sym? u x)) (let ((p (assoc u alst))) (if p (cadr p) u)))
        ((member? (car u) '(+ * - /))
         (cons (car u) (map (lambda (e) (rubi-param-subst e x alst)) (cdr u))))
        ((and (equal? (car u) '^) (= (length u) 3) (integer? (caddr u)))
         (list '^ (rubi-param-subst (cadr u) x alst) (caddr u)))
        (else u)))
(define (rubi-param-alist u x)
  (let loop ((l (rubi-param-list u x '())) (i 1) (acc '()))
    (if (null? l)
        (reverse acc)
        (loop (cdr l) (+ i 1)
              (cons (list (car l) (string->symbol (string-append "rubi-p" (to-string i)))) acc)))))
(define (rubi-smart-apart-kernel u x k)
  (let* ((y 'rubi-kv)
         (uy (rubi-replace-sub u k y))
         (pairs (rubi-param-alist uy y))
         (up (if (null? pairs) uy (rubi-param-subst uy y pairs)))
         (r (try (rubi-smart-apart-1 up y) (lambda (err) up)))
         (r1 (if (and (pair? pairs) (rubi-sumq r))
                 (rubi-ungensym r y (map (lambda (p) (list (cadr p) (car p))) pairs))
                 r)))
    (if (and r1 (rubi-sumq r1))
        (rubi-replace-sub r1 y k)
        u)))
(define (rubi-smart-apart-1 u x)
  (let ((kernels (rubi-kernel-list u x)))
    (if (null? kernels)
        (rubi-apart u x #t)
        (let* ((alst (let loop ((ks kernels) (i 1) (acc '()))
                       (if (null? ks) (reverse acc)
                           (loop (cdr ks) (+ i 1)
                                 (cons (list (car ks)
                                             (string->symbol (string-append "rubi-g" (to-string i))))
                                       acc)))))
               (t (rubi-apart (rubi-kernel-subst u x alst) x #t))
               ; обратная замена: символ -> ядро (alst хранит пары ядро -> символ)
               (r (rubi-ungensym t x (map (lambda (p) (list (cadr p) (car p))) alst))))
          (if r r u)))))

; --- RUBI.CASE.2.8: ExpandExpression целиком (IUF.m:3780-3798) ---
; Порядок ветвей — как в первоисточнике:
;   1) ExpandAlgebraicFunction, если u алгебраическая и не рациональная функция;
;   2) SmartApart[u,x];
;   3) SmartApart[RationalFunctionFactors[u,x],x,x] + NonrationalFunctionFactors;
;   4) Expand[u,x], затем Expand[u];
; между ветвями результат приводится ExpandCleanup (CollectReciprocals + SimplifyTerm + UnifySum).
; Вызывается только при *rubi-expand-general* = #t.

; RationalFunctionFactors[u,x] — IUF.m:1593-1598 (Map по множителям сохраняет голову Times).
; Times в исходнике Rubi автоматически убирает 1 (OneIdentity); в порте (* 1 z) оставался списком
; и ExpandIntegrand[RFF] не видел в нём степень-знаменатель (9.3 #46 на t_1_3_2/167).
(define (rubi-times-of fs)
  (let ((gs (filter (lambda (g) (not (equal? g 1))) fs)))
    (cond ((null? gs) 1) ((null? (cdr gs)) (car gs)) (else (cons '* gs)))))
(define (rubi-rational-function-factors u x)
  (if (rubi-productq u)
      (rubi-times-of (map (lambda (f) (if (rubi-rational-function-q f x) f 1)) (cdr u)))
      (if (rubi-rational-function-q u x) u 1)))

; NonrationalFunctionFactors[u,x] — IUF.m:1606-1611.
(define (rubi-nonrational-function-factors u x)
  (if (rubi-productq u)
      (rubi-times-of (map (lambda (f) (if (rubi-rational-function-q f x) 1 f)) (cdr u)))
      (if (rubi-rational-function-q u x) 1 u)))

; ExpandAlgebraicFunction[u,x] — IUF.m:3980-3988. Возвращает сумму или 0 (первоисточник: v=... или 0).
;   u_Plus*v_                -> Map[#*v&,u]             (Not[FreeQ[u,x]])
;   u_Plus^n_*v_ (IGtQ[n,0]) -> Map[#*v&, Expand[u^n,x]] (SumQ[Expand[u^n,x]])
(define (rubi-expand-algebraic-function u x)
  (if (rubi-productq u)
      (let* ((fs (cdr u))
             ; первая клауза: множитель-сумма, не свободный от x
             (si (let loop ((l fs) (i 0))
                   (cond ((null? l) #f)
                         ((and (rubi-sumq (car l)) (not (rubi-freeq (car l) x))) i)
                         (else (loop (cdr l) (+ i 1)))))))
        (if si
            (let ((s (nth fs si))
                  (v (rubi-ei-prod-of (rubi-remove-nth fs si))))
              (cons '+ (map (lambda (t) (simplify (list '* t v))) (cdr s))))
            ; вторая клауза: (Plus)^n * v, n — целое > 0
            (let ((pp (let loop ((l fs) (i 0))
                        (cond ((null? l) #f)
                              ((and (pair? (car l)) (equal? (car (car l)) '^)
                                    (equal? (length (car l)) 3)
                                    (rubi-sumq (cadr (car l)))
                                    (integer? (caddr (car l))) (> (caddr (car l)) 0)
                                    (not (rubi-freeq (cadr (car l)) x)))
                               (list i (cadr (car l)) (caddr (car l))))
                              (else (loop (cdr l) (+ i 1)))))))
              (if pp
                  (let* ((i (car pp)) (base (cadr pp)) (n (caddr pp))
                         (v (rubi-ei-prod-of (rubi-remove-nth fs i)))
                         (w (try (rubi-expand-expression (list '^ base n) x) (lambda (err) #f))))
                    (if (rubi-sumq w)
                        (cons '+ (map (lambda (t) (simplify (list '* t v))) (cdr w)))
                        0))
                  0))))
      0))

; ExpandExpression[u,x] — IUF.m:3780-3798.
(define (rubi-expand-expression-general u x)
  (let ((v (if (and (rubi-algebraic-function-q u x) (not (rubi-rational-function-q u x)))
               (rubi-expand-algebraic-function u x)
               0)))
    (if (rubi-sumq v)
        (rubi-expand-cleanup v x)
        (let ((v (rubi-smart-apart u x)))
          (if (rubi-sumq v)
              (rubi-expand-cleanup v x)
              (let ((v (rubi-smart-apart-v (rubi-rational-function-factors u x) x x)))  ; SmartApart[RationalFunctionFactors[u,x],x,x]
                (if (rubi-sumq v)
                    (let ((w (rubi-nonrational-function-factors u x)))
                      (rubi-expand-cleanup
                       (cons '+ (map (lambda (t) (simplify (list '* t w))) (cdr v)))
                       x))
                    (let ((v (rubi-expand-expression u x)))   ; Expand[u,x]
                      (if (rubi-sumq v)
                          (rubi-expand-cleanup v x)
                          (let ((v (try (simplify (expand u)) (lambda (err) u))))  ; Expand[u]
                            (if (rubi-sumq v)
                                (rubi-expand-cleanup v x)
                                u)))))))))))


; ExpandCleanup[u,x] — IUF.m:3810-3817.
(define (rubi-expand-cleanup u x)
  (let ((v (rubi-collect-reciprocals u x)))
    (if (rubi-sumq v)
        (let ((w (cons '+ (map (lambda (t) (rubi-simplify-term t x)) (cdr v)))))
          (if (rubi-sumq w) (rubi-unify-sum w x) w))
        v)))

; SimplifyTerm[u,x] — IUF.m:2168-2171: NormalizeIntegrand[Together[Simplify[u]]].
; Together[u] источника не раскрывает множители общего знаменателя: (a+b)^-1 (b+(a+b) x^2)^-2 остаётся произведением
; (IUF.m:2168-2171). Наш together перемножает знаменатель в многочлен (квартика с «собранными» символьными
; коэффициентами из одного квадрата — подзадача 9.3 #63 в 4.5.7/200 исчерпывала бюджет). Вид «уже над общим
; знаменателем» (множители — атомы, суммы без отрицательных степеней и их степени) оставляем как есть.
(define (rubi-has-neg-power? u)
  (and (pair? u)
       (or (and (equal? (car u) '^) (= (length u) 3) (number? (caddr u)) (< (caddr u) 0))
           (any? rubi-has-neg-power? (cdr u)))))
(define (rubi-together-form-q u)
  (cond ((not (pair? u)) #t)
        ((equal? (car u) '+) (not (rubi-has-neg-power? u)))
        ; RUBI.13: тригонометрическая/гиперболическая голова — атом для Together источника: Together не
        ; раскрывает (a+b·sin)^-3 в (a^3+3·a·b^2·sin^2+…)^-1; с раскрытым знаменателем ExpandTrig
        ; (ActivateTrig) давал форму, которую не узнавали 4.7.6 #19 и др. (4.1.10/323).
        ((or (member? (car u) (rubi-trig-heads)) (member? (car u) (rubi-inert-trig-heads))
             (member? (car u) (rubi-hyperbolic-heads))) #t)
        ; RUBI-37: степень с НЕчисловым показателем (x^(2 n), (a+c x^(2 n))^p) — атом для Together источника:
        ; Together[3 d e^2 x^(2 n)/(d^2 - e^2 x^(2 n))^3] показатель (d^2 - e^2 x^(2 n))^3 не раскрывает
        ; (дробь не рациональна по x при символьном n). Наш together раскрывал знаменатель в
        ; (d^6 + 3 d^2 e^4 x^(4 n) - 3 d^4 e^2 x^(2 n) - e^6 x^(6 n))^-1 — и слагаемые ExpandCleanup
        ; переставали быть (c + d x^n)^q: 1.2.3.3 #48 (стр. 52) -> 1.1.3.4 #78 (AppellF1) не срабатывал,
        ; шёл цикл 9.3 #12/#63 (1.2.3.3/64, 90, 91 — условие #82 «EqQ[mn,-n]» отказывало только на
        ; раскрытой форме). Проверяем только основание — оно тоже должно быть «чистым».
        ((and (equal? (car u) '^) (= (length u) 3)) (rubi-together-form-q (cadr u)))
        ; RUBI.2.3.102: E^v (v не число) — атом для Together источника; together ядра раскрывал степень суммы
        ; в знаменателе ((1 - E^(2v))^-2 -> 1 - 2 E^(2v) + E^(4v)), а Together источника её сохраняет
        ((and (equal? (car u) '^) (= (length u) 3) (equal? (cadr u) 'E)) #t)
        ((equal? (car u) 'exp) #t)
        ((equal? (car u) '*) (every? rubi-together-form-q (cdr u)))
        (else #f)))
(define (rubi-simplify-term u x)
  (let* ((v (try (simplify u) (lambda (err) u)))
         (w (if (rubi-together-form-q v) v (try (together v) (lambda (err) v)))))
    (try (rubi-normalize-integrand w x) (lambda (err) w))))

; CollectReciprocals — IUF.m:3824-3832: e/(a+b x)+f/(c+d x) при b c+a d=0
; сворачивается обратно в дробь со знаменателем a c+b d x^2.
; RUBI.DIST.SPEED: FreeQ[{a,b,c,d,e,f},x] (IUF.m:3951, 3955) — числитель e тоже свободен от x. Без этого условия
; слагаемое x^-1 * log(...) считалось дробью e/(0+1*x) с x-зависимым e, и EqQ над парой таких коэффициентов
; (zero-test по точкам) в сумме из 10 слагаемых — 45 пар — занимал минуты (3.3/371 после Dist по 4.16.1.0).
(define (rubi-recip-linear-parts t x)
  (if (rubi-productq t)
      ; i — номер множителя в ПОЛНОМ списке (cdr t): fs укорачивается, а rubi-remove-nth берёт номер в полном
      (let loop ((fs (cdr t)) (i 0))
        (cond ((null? fs) #f)
              ((and (pair? (car fs)) (equal? (car (car fs)) '^)
                    (equal? (length (car fs)) 3) (equal? (caddr (car fs)) -1)
                    (let ((bp (rubi-binomial-parts (cadr (car fs)) x)))
                      (and bp (equal? (caddr bp) 1)
                           (rubi-freeq (list (car bp) (cadr bp)
                                             (rubi-ei-prod-of (rubi-remove-nth (cdr t) i))) x))))
               (let ((bp (rubi-binomial-parts (cadr (car fs)) x)))
                 (list (rubi-ei-prod-of (rubi-remove-nth (cdr t) i)) (car bp) (cadr bp))))
              (else (loop (cdr fs) (+ i 1)))))
      #f))

; CollectReciprocals — IUF.m:3805, 3824-3832: e/(a+b x) + f/(c+d x) при b c+a d=0 сворачивается обратно
; в дробь со знаменателем a c+b d x^2. RUBI-36: два исправления по источнику:
; (1) образец u_ + e_/(a_+b_.*x_) + f_/(c_+d_.*x_) при u = 0 (Plus сопоставляется с нулём на месте
;     отсутствующего слагаемого) применим и к ДВУМ слагаемым — прежняя ограда (< n 3) пару не сворачивала;
; (2) поиск пары (loop2) возвращает найденное (j, новый член), а не уходит во внешний цикл изнутри ветви
;     cond — прежняя вложенная структура теряла значение свёртки.
; Зачем (185: (b x^4+1)^p/(1-x^2)): Apart даёт -1/2/(x-1) + 1/2/(x+1), ExpandCleanup обязан свернуть пару
; обратно в 1/(1-x^2) — тогда ExpandExpression отдаёт не-сумму, ExpandIntegrand оставляет исходные два
; слагаемых с (1-x^4) → 1.1.3.3 #61 (стр. 68) и 1.1.3.4 #78 (стр. 82) → appell-f1 (эталон корпуса).
(define (rubi-collect-reciprocals u x)
  (if (not (rubi-sumq u))
      u
      (let* ((ts (cdr u)) (n (length ts)))
        (let loop ((i 0))
          (if (>= i (- n 1))
              u
              (let ((pi (rubi-recip-linear-parts (nth ts i) x)))
                (if (not pi)
                    (loop (+ i 1))
                    (let ((hit (let loop2 ((j (+ i 1)))
                                 (if (>= j n)
                                     #f
                                     (let ((pj (rubi-recip-linear-parts (nth ts j) x)))
                                       (if (not pj)
                                           (loop2 (+ j 1))
                                           (let* ((e (car pi)) (a (cadr pi)) (b (caddr pi))
                                                  (f (car pj)) (c (cadr pj)) (d (caddr pj)))
                                             (cond
                                               ; EqQ[b c+a d,0] && EqQ[d e+b f,0]
                                               ((and (rubi-eqq (list '+ (list '* b c) (list '* a d)) 0)
                                                     (rubi-eqq (list '+ (list '* d e) (list '* b f)) 0))
                                                (list j (list '/ (list '+ (list '* c e) (list '* a f))
                                                              (list '+ (list '* a c)
                                                                    (list '* b d (list '^ x 2))))))
                                               ; EqQ[b c+a d,0] && EqQ[c e+a f,0]
                                               ((and (rubi-eqq (list '+ (list '* b c) (list '* a d)) 0)
                                                     (rubi-eqq (list '+ (list '* c e) (list '* a f)) 0))
                                                (list j (list '/ (list '* (list '+ (list '* d e) (list '* b f)) x)
                                                              (list '+ (list '* a c)
                                                                    (list '* b d (list '^ x 2))))))
                                               (else (loop2 (+ j 1)))))))))))
                      (if (not hit)
                          (loop (+ i 1))
                          (rubi-cr-continue ts i (car hit) (cadr hit) x))))))))))

(define (rubi-cr-continue ts i j newterm x)
  (let ((others (let loop ((l ts) (k 0) (acc '()))
                  (cond ((null? l) (reverse acc))
                        ((or (= k i) (= k j)) (loop (cdr l) (+ k 1) acc))
                        (else (loop (cdr l) (+ k 1) (cons (car l) acc)))))))
    (rubi-collect-reciprocals
     (simplify (cons '+ (cons (simplify newterm) others)))
     x)))

; UnifySum/UnifyTerms/UnifyTerm — IUF.m:3996-4015: слагаемые с одинаковыми
; несвободными от x множителями собираются в одно.
(define (rubi-unify-sum u x)
  (if (rubi-sumq u)
      (simplify (cons '+ (rubi-unify-terms (cdr u) x)))
      (rubi-simplify-term u x)))

(define (rubi-unify-terms lst x)
  (if (null? lst)
      '()
      (rubi-unify-term (car lst) (rubi-unify-terms (cdr lst) x) x)))

(define (rubi-unify-term term lst x)
  (if (null? lst)
      (list term)
      (let ((tmp (try (simplify (list '/ (car lst) term)) (lambda (err) #f))))
        (if (and tmp (rubi-freeq tmp x))
            (cons (simplify (list '* (simplify (list '+ 1 tmp)) term)) (cdr lst))
            (cons (car lst) (rubi-unify-term term (cdr lst) x))))))
