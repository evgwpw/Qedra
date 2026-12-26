; prelude.lisp — библиотека на Lisp, загружается при создании глобального окружения
; (каталог lib\ копируется в выходной каталог сборки). Здесь живут CAS-типы,
; написанные на Lisp поверх механизма Шага 14 (объекты, векторы, deftype, defmethod).
; Шаг 15: базовые списочные функции и тензор (tensor.lisp).

; Шаг 21h': модуль prelude — базовые списочные и векторные функции (экспорт); вспомогательные «-acc»/«-onto»/«-from» приватны.
; Остальные библиотеки загружаются отсюда, каждая — своим модулем (первая форма файла: (module имя (export ...)))
(module prelude
  (export prelude-loaded range
          take drop last butlast member? append-map sort vector-map vector-map2
          when unless for-each while do defderiv gensym delay force cons-stream stream-car stream-cdr
          stream-null? stream-take stream-map stream-filter
          caar cdar caaar caadr cadar cdaar cdadr cddar cdddr caaaar caaadr caadar caaddr cadaar cadadr caddar cadddr cdaaar cdaadr cdadar cdaddr cddaar cddadr cdddar cddddr))

(define prelude-loaded #t)

; LANG.3 (2026-11-11): все c[ad]r до 4 уровней, как в Scheme (R7RS, (scheme cxr)) и Common Lisp;
; car cdr cadr cddr caddr — встроенные. Модели пишут cdddr/cadddr по привычке.
(define (caar l) (car (car l)))
(define (cdar l) (cdr (car l)))
(define (caaar l) (car (car (car l))))
(define (caadr l) (car (car (cdr l))))
(define (cadar l) (car (cdr (car l))))
(define (cdaar l) (cdr (car (car l))))
(define (cdadr l) (cdr (car (cdr l))))
(define (cddar l) (cdr (cdr (car l))))
(define (cdddr l) (cdr (cdr (cdr l))))
(define (caaaar l) (car (car (car (car l)))))
(define (caaadr l) (car (car (car (cdr l)))))
(define (caadar l) (car (car (cdr (car l)))))
(define (caaddr l) (car (car (cdr (cdr l)))))
(define (cadaar l) (car (cdr (car (car l)))))
(define (cadadr l) (car (cdr (car (cdr l)))))
(define (caddar l) (car (cdr (cdr (car l)))))
(define (cadddr l) (car (cdr (cdr (cdr l)))))
(define (cdaaar l) (cdr (car (car (car l)))))
(define (cdaadr l) (cdr (car (car (cdr l)))))
(define (cdadar l) (cdr (car (cdr (car l)))))
(define (cdaddr l) (cdr (car (cdr (cdr l)))))
(define (cddaar l) (cdr (cdr (car (car l)))))
(define (cddadr l) (cdr (cdr (car (cdr l)))))
(define (cdddar l) (cdr (cdr (cdr (car l)))))
(define (cddddr l) (cdr (cdr (cdr (cdr l)))))

; --- LANG.2: управляющие формы (макросы; тела — с TCO) ---

; (when условие тело...) — тело, если условие истинно, иначе (); unless — наоборот
(defmacro (when c &rest body) `(if ,c (begin ,@body) '()))
(defmacro (unless c &rest body) `(if ,c '() (begin ,@body)))

; (for-each f l ...) — применить f к элементам (коротчайший список), ради эффекта; → ()
(defmacro (for-each f l &rest more)
  (if (null? more)
      `(begin (map ,f ,l) '())
      `(begin (map2 ,f ,l ,(car more)) '())))

; (while условие тело...) — повторять, пока условие истинно; → ()
; имя цикла — gensym при раскрытии: имена пользователя не захватываются
(defmacro (while c &rest body)
  (let ((loop (gensym "while-")))
    `(let ,loop ()
       (if ,c (begin ,@body (,loop)) '()))))

; (do ((var init [step]) ...) (тест [результат]) тело...) — как в Scheme: связывает переменные,
; пока тест ложен — выполняет тело и сдвигает переменные (step не указан — переменная не меняется);
; тест истинен → результат (по умолчанию ())
(defmacro (do vars exit &rest body)
  (let ((loop (gensym "do-")))
    (let ((test (car exit))
          (result (if (null? (cdr exit)) '(begin) (cadr exit)))
          (steps (map (lambda (v) (if (or (null? (cddr v)) (null? (caddr v))) (car v) (caddr v))) vars)))
      `(let ,loop ,(map (lambda (v) (list (car v) (cadr v))) vars)
         (if ,test
             ,result
             (begin ,@body (,loop ,@steps)))))))

; (gensym [префикс]) — свежий символ вида g1, g2… (глобальный счётчик; для макросов без захвата имён)
(define *gensym-counter* 0)
(define (gensym &rest args)
  (set! *gensym-counter* (+ *gensym-counter* 1))
  (let ((prefix (if (null? args) "g" (car args))))
    (string->symbol (string-append (if (string? prefix) prefix (to-string prefix))
                                    (number->string *gensym-counter*)))))

; --- LANG.2: delay/force и потоки ---

; Обещание: пара ('promise . замыкание) с мемоизацией; ячейки — gensym при раскрытии (имена пользователя не захватываются)
(defmacro (delay expr)
  (let ((done (gensym "promise-done-")) (val (gensym "promise-val-")) (r (gensym "promise-r-")))
    `(cons 'promise
           (let ((,done #f) (,val #f))
             (lambda ()
               (if ,done ,val (let ((,r ,expr)) (set! ,done #t) (set! ,val ,r) ,r)))))))

; (force p) — вычислить обещание (мемоизирует); прочее значение — как есть
(define (force p)
  (if (and (pair? p) (equal? (car p) 'promise))
      ((cdr p))
      p))

; (cons-stream a b) — поток: голова строгая, хвост — обещание (b НЕ вычисляется при построении)
(defmacro (cons-stream a b)
  `(cons ,a (delay ,b)))
(define (stream-car s) (car s))
(define (stream-cdr s) (force (cdr s)))
(define (stream-null? s) (null? s))
(define (stream-take s n)
  (if (or (= n 0) (stream-null? s))
      '()
      (cons (stream-car s) (stream-take (stream-cdr s) (- n 1)))))
(define (stream-map f s)
  (if (stream-null? s)
      '()
      (cons-stream (f (stream-car s)) (stream-map f (stream-cdr s)))))
(define (stream-filter p? s)
  (if (stream-null? s)
      '()
      (let ((h (stream-car s)))
        (if (p? h)
            (cons-stream h (stream-filter p? (stream-cdr s)))
            (stream-filter p? (stream-cdr s))))))

; --- Списки (все функции хвосторекурсивны через накопитель — TCO в eval) ---

; Шаг 21i' (e): reverse, map, map2, filter, foldl, any?, every? — builtin на F# (ListBuiltins.fs): быстрое применение
; лямбды без списка аргументов. Ниже — оставшиеся списочные функции на Lisp (используют reverse из builtin)
; (reverse-onto l acc) — перевёрнутый l поверх acc (нужен sort-merge)
(define (reverse-onto l acc)
  (if (null? l) acc (reverse-onto (cdr l) (cons (car l) acc))))

; (range n) — (0 1 ... n-1)
(define (range-acc i acc)
  (if (< i 0) acc (range-acc (- i 1) (cons i acc))))
(define (range n) (range-acc (- n 1) '()))

; (take l n), (drop l n), (last l), (butlast l), (member? x l) — вспомогательные
(define (take-acc l n acc)
  (if (or (<= n 0) (null? l)) (reverse acc) (take-acc (cdr l) (- n 1) (cons (car l) acc))))
(define (take l n) (take-acc l n '()))
(define (drop l n) (if (or (<= n 0) (null? l)) l (drop (cdr l) (- n 1))))
(define (last l) (if (null? (cdr l)) (car l) (last (cdr l))))
(define (butlast l) (take l (- (length l) 1)))
(define (member? x l)
  (cond ((null? l) #f)
        ((equal? x (car l)) #t)
        (else (member? x (cdr l)))))
(define (append-map f l) (apply append (map f l)))
;
; (sort l less?) — устойчивая сортировка слиянием (шаг 21i; раньше сортировки в библиотеке не было — модули писали
; вставки сами): (sort '(3 1 2) <) → (1 2 3); less? — строгий порядок, равные элементы сохраняют исходный порядок
(define (sort-merge a b less? acc)
  (cond ((null? a) (reverse-onto acc b))
        ((null? b) (reverse-onto acc a))
        ((less? (car b) (car a)) (sort-merge a (cdr b) less? (cons (car b) acc)))
        (else (sort-merge (cdr a) b less? (cons (car a) acc)))))
(define (sort-split l n acc)                    ; первые n элементов (в обратном порядке) и остаток
  (if (= n 0) (cons acc l) (sort-split (cdr l) (- n 1) (cons (car l) acc))))
(define (sort l less?)
  (let ((n (length l)))
    (if (< n 2)
        l
        (let ((h (sort-split l (quotient n 2) '())))
          (sort-merge (sort (reverse (car h)) less?) (sort (cdr h) less?) less? '())))))

; --- Векторы-массивы ---

; (vector-map f v) — новый вектор из (f компонент) для каждого компонента v
(define (vector-map-from f v r i)
  (if (< i (vlength v))
      (begin (vset! r i (f (vref v i))) (vector-map-from f v r (+ i 1)))
      r))
(define (vector-map f v) (vector-map-from f v (make-vector (vlength v) 0) 0))

; (vector-map2 f u v) — покомпонентно по двум векторам одинаковой длины
(define (vector-map2-from f u v r i)
  (if (< i (vlength r))
      (begin (vset! r i (f (vref u i) (vref v i))) (vector-map2-from f u v r (+ i 1)))
      r))
(define (vector-map2 f u v) (vector-map2-from f u v (make-vector (vlength u) 0) 0))

; LL.2a+: (defderiv имя (голова арг... x) формула [условие] [:title "…"]) — производная головы по её последнему аргументу x
; одной формулой; формула записывается обычными именами (n, a, x), макрос порождает ДВА правила defrule с теми же опциями:
;   имя-var — «по той же переменной»: (diff (голова ?арг... ?v) ?v) → формула[x → ?v];
;   имя     — общее с цепным множителем: (diff (голова ?арг... ?u) ?v) → формула[x → ?u] · (diff ?u ?v)
; (если формула — произведение (* …), множитель (diff ?u ?v) дописывается в него последним). Правило имя-var идёт первым.
; Определён здесь, до загрузки модулей: после (load …) модуля макрос стал бы приватным и rules.lisp его не увидел бы.
(defmacro (defderiv name head formula &rest opts)
  (let* ((hd (car head))
         (rargs (reverse (cdr head)))
         (x (car rargs))
         (params (reverse (cdr rargs)))
         (pv (lambda (s) (string->symbol (string-append "?" (symbol->string s)))))
         (sub (lambda (xs env)
                (letrec ((walk (lambda (e1)
                                 (cond ((symbol? e1) (let ((p (assoc e1 env))) (if p (cdr p) e1)))
                                       ((pair? e1) (map walk e1))
                                       (else e1)))))
                  (walk xs)))))
    (if (not (and (symbol? x) (null? (filter (lambda (s) (not (symbol? s))) params))))
        (error "defderiv: (defderiv имя (голова арг... x) формула [условие] [:title \"…\"]) — аргументы головы — символы")
        (let* ((penv (map (lambda (s) (cons s (pv s))) params))
               (var-body (sub formula (cons (cons x '?v) penv)))
               (gen-body (sub formula (cons (cons x '?u) penv)))
               (chain '(diff ?u ?v))
               (gen-full (if (and (pair? gen-body) (equal? (car gen-body) '*))
                             (append gen-body (list chain))
                             (list '* gen-body chain)))
               (pats (map pv params)))
          `(begin
             (defrule ,(string->symbol (string-append (symbol->string name) "-var"))
               (diff (,hd ,@pats ?v) ?v) ,var-body ,@opts)
             (defrule ,name (diff (,hd ,@pats ?u) ?v) ,gen-full ,@opts))))))

; Тензор (Шаг 15) — написан на Lisp поверх объектов, векторов и defmethod
(load (string-append lib-dir "tensor.lisp"))

; Шаг 16: трёхзначная логика, конечные множества, домены с декларациями, условные правила упрощения.
; Порядок важен: logic → set → domain → rules (набор join-strings для печати множеств — из tensor.lisp)
(load (string-append lib-dir "logic.lisp"))
(load (string-append lib-dir "set.lisp"))
(load (string-append lib-dir "domain.lisp"))
(load (string-append lib-dir "rules.lisp"))

; Шаг AC.1: AC-сопоставление с образцом (+ и * — мультимножества, сегментные переменные ?r...); только builtins
(load (string-append lib-dir "match.lisp"))

; Шаг 17: обёртки над многочленами и рациональными функциями (builtins — на F#)
(load (string-append lib-dir "poly.lisp"))

; Шаг A1: поле ℚ(α) = ℚ[t]/(m) — арифметика, минимальный многочлен, примитивный элемент (21m A1.1–A1.2)
(load (string-append lib-dir "algnum.lisp"))
(load (string-append lib-dir "puiseux.lisp"))

; Шаг NT.1: теория чисел на целых числах (модулярная арифметика, КТО, простота, факторизация) с сертификатами
(load (string-append lib-dir "numtheory.lisp"))

; Шаг NT.3: конечные поля GF(pⁿ) (арифметика с сертификатами, неприводимость по Рабину, разложение Кантора–Цассенхауса)
(load (string-append lib-dir "gf.lisp"))

; Шаг FLD.1: алгоритмы один раз для любого поля (после algnum, numtheory, gf)
(load (string-append lib-dir "field.lisp"))

; Шаг A3.1/A3.2: плоские кривые: особые точки, род, параметризация (после puiseux и field)
(load (string-append lib-dir "curves.lisp"))

; Шаг A3′.3: головы эллиптических интегралов (конструкторы; численные значения — в F#)
(load (string-append lib-dir "elliptic.lisp"))

; Шаг A1.5: денестинг радикалов глубины 2 и нормальная форма ℚ(α) (после algnum)
(load (string-append lib-dir "denest.lisp"))
; (alg-equal? e1 e2) — точное равенство выражений с радикалами (2 арг);
; прежняя функция поля (alg-equal? F a b) из algnum работает через 3 аргумента
(define alg-equal-field? alg-equal?)
(set! alg-equal?
      (lambda (a b &rest rest)
        (if (null? rest)
            (alg-equal-expr? a b)
            (alg-equal-field? a b (car rest)))))

; Шаг S.1: пошаговые решения — макросы with-step и steps (до модулей, которые пишут шаги: макрос раскрывается при
; компиляции вызывающей функции)
(load (string-append lib-dir "steps.lisp"))

; Шаг 18: решение уравнений (после rules и poly: опирается на домены, множества, factor-list, real-roots)
(load (string-append lib-dir "solve.lisp"))
; Шаг LA.1: линейная алгебра (после solve: solve::rref-step, factor-list, solve; тензор загружен выше)
(load (string-append lib-dir "linalg.lisp"))
; Шаг RE.1: C-конечные последовательности (после linalg: свёрка с mat-power в тестах)
(load (string-append lib-dir "cfinite.lisp"))
  ; Шаг LP.1: линейное программирование (двухфазный симплекс, правило Бленда)
  (load (string-append lib-dir "lp.lisp"))
; Шаг DP.1: динамическое программирование с сертификатами (после lp)
(load (string-append lib-dir "dp.lisp"))
; Шаг CN.1: интервальная арифметика с точными рациональными концами
(load (string-append lib-dir "interval.lisp"))
; Шаг R4: нуль замкнутых констант (интервалы + тождества + unknown; после interval, denest, numtheory; до risch)
(load (string-append lib-dir "constzero.lisp"))
; Шаг PL: полилогарифм Li_s и функция Ламберта W (численные значения; тождества — в rules.lisp)
(load (string-append lib-dir "polylog.lisp"))
; Шаг ZETA.HURWITZ: дзета Гурвица ζ(s, a) — связь с полигаммой, численное значение (производная и eval-num — в F#-ядре)
(load (string-append lib-dir "hurwitz.lisp"))
; Шаг CHECK.DUAL: значение и производная в точке через дуальные числа (независимая сверка первообразной; после polylog)
(load (string-append lib-dir "dual.lisp"))
; Шаг CHECK.DUAL: общий тест нуля zero-test 'zero|'nonzero|'unknown (после constzero; до risch и integrate)
(load (string-append lib-dir "zerotest.lisp"))
; Шаг DIM.1: величины с единицами, перевод, проверка размерности
(load (string-append lib-dir "units.lisp"))
; Шаг OPT.1: критические точки, гессиан, множители Лагранжа (после solve и linalg)
(load (string-append lib-dir "optimize.lisp"))
; Шаг 21i: базисы Грёбнера (после solve: rational-number?; solve вызывает groebner для нелинейных систем)
(load (string-append lib-dir "groebner.lisp"))

; Шаг N1: финальная тригонометрическая нормализация (trigsimp; до integrate — его финальная доводка использует)
(load (string-append lib-dir "trigsimp.lisp"))

; Шаг 19: символьное интегрирование (после solve: использует x-free?, replace-expr, numeric-poly?, real-roots)
; Шаг 21h': integrate разрезан на части (каталог integrate\); порядок = порядок регистрации стратегий каскада
(load (string-append lib-dir "integrate/core.lisp"))
; Шаг PL: интегралы через Li_s и W (первой в каскаде: узкие формы, ответ проверяется дифференцированием)
(load (string-append lib-dir "integrate/polylog.lisp"))
(load (string-append lib-dir "integrate/rational.lisp"))
; Шаг MIT.FAST: кратные углы — лорановы многочлены от exp(i·x/L) (до trig.lisp: стратегия int-trig-multi стоит раньше степеней sin/cos)
(load (string-append lib-dir "integrate/trigmulti.lisp"))
; Шаг MIT.FAST: N dx = dg, знаменатель — многочлен от g = ∫N (стратегия int-poly-usub)
(load (string-append lib-dir "integrate/polyusub.lisp"))
; Шаг MIT.FAST: сумма произведений — полная производная V·B (запасная ступень int-prod-fallback)
(load (string-append lib-dir "integrate/prodguess.lisp"))
(load (string-append lib-dir "integrate/trig.lisp"))
; Шаг A3′.1: теорема Чебышёва о биномиальном дифференциале (после trig — общий каскад)
(load (string-append lib-dir "integrate/chebyshev.lisp"))
; Шаг A3′.3: приведение к эллиптическим формам Лежандра (F/E), численная проверка
(load (string-append lib-dir "integrate/elliptic.lisp"))
; Шаг A3′.2: интегралы на кривых рода 0 (после эллиптики)
(load (string-append lib-dir "integrate/genus0.lisp"))
; Шаг A4.1a: целый базис и алгебраический Эрмит для y^n = P
(load (string-append lib-dir "integrate/algebraic.lisp"))
; Шаг A4.2: целый базис общей кривой (ван Хуй через Пюизё)
(load (string-append lib-dir "integrate/intbasis.lisp"))
; Шаг A5.1: места, ряды и вычеты гиперэллиптической кривой y² = P
(load (string-append lib-dir "integrate/divisor.lisp"))
; Шаг R5.3a: арифметика Кантора якобиана y² = P(x), deg P нечётна
(load (string-append lib-dir "integrate/cantor.lisp"))
; Шаг R1-хвост: места над ℚ(α) степени ≥ 3 в логарифмической части y² = P
(load (string-append lib-dir "integrate/placesnf.lisp"))
; Шаг R3: гладкие коники рода 0 и смешанный случай Риша (после алгебраической стратегии, до parts)
(load (string-append lib-dir "integrate/mixed.lisp"))
(load (string-append lib-dir "integrate/parts.lisp"))
(load (string-append lib-dir "integrate/check.lisp"))
; параметры в интегралах: разбор случаев по знаку/нулю параметра, piecewise
(load (string-append lib-dir "integrate/param.lisp"))
; Шаг INT.ANSATZ.1: интегрирование анзацем (последняя ступень каскада после Rubi)
(load (string-append lib-dir "integrate/ansatz.lisp"))
; Шаг INT.ANSATZ.7: метод Блейка (псевдоэллиптические интегралы), ступень после Rubi, до анзаца
(load (string-append lib-dir "integrate/blake.lisp"))
(load (string-append lib-dir "integrate/subst.lisp"))
; Шаг INT.HEUR: приёмы «как у модели» (e^(обратная гиперболическая), подстановка обратной функцией, анзац по структуре)
(load (string-append lib-dir "integrate/heur.lisp"))
; Шаг INT.SUBST.1: вложенный радикал от линейного — рационализирующая подстановка t = (a + b·(c+dx)^(1/m))^(1/n)
(load (string-append lib-dir "integrate/nested.lisp"))
; Шаг INT.ANSATZ.8: строгая часть метода Блейка (эрмитова форма, сертификат неэлементарности) для S(x)·√q(x)
(load (string-append lib-dir "integrate/ansatz-cert.lisp"))
; Шаг INT.SF.2: кирпичики Ei(c·(x − ρ)) по полюсам знаменателя (Ei/Si/Ci/Shi/Chi для Σ R(x)·e^(cx+d), в том числе с параметрами)
(load (string-append lib-dir "integrate/sf-poles.lisp"))
; Шаг INT.DFIN: первообразная D-конечной функции в ℚ(x)-модуле её производных (прототип; в каскад не включён)
(load (string-append lib-dir "integrate/dfin.lisp"))
; Шаг INT.OWN.B9: определённые интегралы с параметрами через размерности + квадратура + PSLQ (эксперимент, до api)
(load (string-append lib-dir "integrate/dimensional.lisp"))
; Шаг INT.FLOOR: определённые интегралы с floor/ceiling — разбиение по точкам скачков (до api: int-definite зовёт ifl-definite)
(load (string-append lib-dir "integrate/floor.lisp"))
; Шаг MIT.BEE.OFF: определённые интегралы с abs — разбиение по нулям аргумента (после floor: использует ifl-)
(load (string-append lib-dir "integrate/pwabs.lisp"))
; Шаг MIT.BEE.OFF: симметрия x ↔ a + b − x (f(x) + f(a+b−x) = const)
(load (string-append lib-dir "integrate/king.lisp"))
; Шаг MIT.BEE.OFF: интегралы Валлиса sin^p·cos^q между кратными π/2
(load (string-append lib-dir "integrate/trigpow.lisp"))
; Шаг ZETA.HURWITZ: ∫ Σ c·x^m·ζ(σ, a+bx) — интегрирование по частям по сумме целиком (до api: ступень int-hz-fallback)
(load (string-append lib-dir "integrate/hurwitz.lisp"))
; Шаг INT.UNINT.3 (ступень S): подстановка t = обратная функция линейного аргумента, затем Риш по t (до api: int-invsub-fallback)
(load (string-append lib-dir "integrate/invsub.lisp"))
; Шаг INT.UNINT.2a (A1): подстановка x = t^q для дробных степеней x (int-powsubst-fallback)
(load (string-append lib-dir "integrate/powsubst.lisp"))
; Шаг RISCH.ALG.TRIG (маршрут 1): θ = tg(w/2), алгебраический Риш по θ для дробных степеней тригонометрии (int-trigalg-fallback)
(load (string-append lib-dir "integrate/trigq3.lisp"))
(load (string-append lib-dir "integrate/trigq3-solve.lisp"))
(load (string-append lib-dir "integrate/trigalg.lisp"))
(load (string-append lib-dir "integrate/mixedlog.lisp"))
(load (string-append lib-dir "integrate/mixedtrig.lisp"))
; Шаг INT.UNINT.3 (ступень P): частичный ответ по частям с остатком строго проще, отделение берущейся части суммы (int-partial-fallback)
(load (string-append lib-dir "integrate/partial.lisp"))
(load (string-append lib-dir "integrate/api.lisp"))

; RUBI.ATAN2: двухаргументный atan (ArcTan[a,b]) — нужен правым частям правил 4.1.5–4.1.7
(load (string-append lib-dir "atan2.lisp"))
; RUBI.1: правила Rubi как данные (утилиты и движок; сами правила грузятся лениво)
; RUBI.NF: одна нормальная форма выражения (автовычисление языка правил Rubi) — до утилит и движка
(load (string-append lib-dir "rubi/nf.lisp"))
(load (string-append lib-dir "rubi/utils.lisp"))
; RUBI.STUBS: девять утилит, бывших заглушками (FunctionOfQ, FunctionOfExponential*, FunctionOfLinear, ...)
(load (string-append lib-dir "rubi/utils-s.lisp"))
(load (string-append lib-dir "rubi/engine.lisp"))
; RUBI.NF.2: инертная тригонометрия — сгенерированные из IUF.m клаузы Fix/UnifyInertTrigFunction
; (после движка: применятелю нужны ac-match и rubi-eval-подобное вычисление правых частей)
(load (string-append lib-dir "rubi/inert.lisp"))
(load (string-append lib-dir "rubi/inert-rules.lisp"))

; Шаг ODE.0: каркас ОДУ (после integrate/solve/linalg)
(load (string-append lib-dir "ode/core.lisp"))
; Шаг ODE.1: первый порядок
(load (string-append lib-dir "ode/first-order.lisp"))
; Шаг ODE.2: точные уравнения, интегрирующий множитель, Риккати, Клеро/Лагранж
(load (string-append lib-dir "ode/exact.lisp"))

; Шаг G1: перестановочные группы (Шрайер — Симс, смежные классы, Тодд — Коксетер)
(load (string-append lib-dir "group.lisp"))
; Шаг GAL: группа Галуа (транзитивные группы ≤ 7, Дедекинд, дискриминант)
(load (string-append lib-dir "galois.lisp"))
; Шаг ODE.3: линейные с постоянными коэффициентами
(load (string-append lib-dir "ode/linear.lisp"))
; Шаг ODE.4a: уравнение Эйлера–Коши
(load (string-append lib-dir "ode/euler.lisp"))
; Шаг ODE.4a: задача Коши (условия в dsolve)
(load (string-append lib-dir "ode/cauchy.lisp"))
; Шаг ODE.5a: системы x′ = A·x + f, ОДУ ↔ система
(load (string-append lib-dir "ode/systems.lisp"))
; Шаг ODE.5b: понижение порядка, уравнения без y и автономные
(load (string-append lib-dir "ode/reduction.lisp"))
; Шаг ODE.7: ряды — обыкновенная точка (Тейлор) и метод Фробениуса
(load (string-append lib-dir "ode/series.lisp"))
; Шаг ODE.8a: алгоритм Ковачича (нормальная форма, условия, случай 1)
(load (string-append lib-dir "ode/kovacic.lisp"))
; Шаг ODE.9: ответы dsolve через головы Бесселя/Эйри/Лежандра/₂F₁ (после Ковачича и голов SFn.2)
(load (string-append lib-dir "ode/specfun-ode.lisp"))
; Шаг WEB.PLOT: численное решение задачи Коши (RK45) и проверка по невязке
(load (string-append lib-dir "ode/numeric.lisp"))
; Шаг PDE.0: каркас УрЧП — классификатор, диспетчер, pdsolve-check (после ОДУ, limit, domain)
(load (string-append lib-dir "pde/core.lisp"))

; Шаг 21k: алгоритм Риша — арифметика K[θ] над башней exp-log (подшаг 21k.1; дальше tower/reduce/driver/rde)
(load (string-append lib-dir "risch/field.lisp"))
(load (string-append lib-dir "risch/tower.lisp"))
(load (string-append lib-dir "risch/reduce.lisp"))
(load (string-append lib-dir "risch/rde.lisp"))
(load (string-append lib-dir "risch/prde.lisp"))
(load (string-append lib-dir "risch/tan.lisp"))
(load (string-append lib-dir "risch/driver.lisp"))
(load (string-append lib-dir "risch/special.lisp"))
; Шаг RISCH.LW.PL (П3): полилогарифм Li_s(u) примитивным мономом башни — rs-polylog-integrate (в каскад подключает П5)
(load (string-append lib-dir "risch/polylog-mono.lisp"))
; Шаг RISCH.LW.PL (П2): интегралы с W(u(x)) подстановкой v = W(u) поверх существующего Риша
(load (string-append lib-dir "risch/lambertw.lisp"))

; Шаг DF.1: внешнее исчисление — дифференциальные формы и векторный анализ (после integrate)
(load (string-append lib-dir "forms.lisp"))
; Шаг MINT.a: кратные интегралы, замена переменных с якобианом, интегралы первого рода (после forms и integrate)
(load (string-append lib-dir "multiint.lisp"))
; Шаг PROB: вероятность и статистика — распределения как данные, pdf/cdf/моменты, выборка, Байес (после integrate и summation)
(load (string-append lib-dir "prob.lisp"))
; Шаг PROB.b: математическая статистика — квантили с заявленной точностью, оценки, интервалы, критерии (после prob)
(load (string-append lib-dir "stats.lisp"))
; Шаг PROB.2.1: конечные марковские цепи — классы, периоды, стационарное распределение, поглощение, P^n (после linalg/solve)
(load (string-append lib-dir "markov.lisp"))
; Шаг PROB.2.2: процессы рождения и гибели и очереди M/M — стационар, Эрланг C, подбор серверов (после markov)
(load (string-append lib-dir "queue.lisp"))
; Шаг DG: дифференциальная геометрия кривых и поверхностей (после multiint: знаки корней, интегралы)
(load (string-append lib-dir "diffgeom.lisp"))
; Шаг AG: кривые и поверхности второго порядка — тип по инвариантам, канонический вид, элементы, сертификат (после linalg и domain)
(load (string-append lib-dir "conics.lisp"))
; Шаг TEN: метрика и кривизна — Кристоффель, Риман, Риччи, Эйнштейн, ковариантная производная, сертификат (после tensor, trigsimp)
(load (string-append lib-dir "curvature.lisp"))
; Шаг DG.3a: абстрактные тензорные выражения — индексы, g/δ/ε, симметрии слотов (после curvature, group; вызывает их во время работы)
(load (string-append lib-dir "tensorabs.lisp"))
; Шаг PDE.6: Лаплас–Бельтрами, градиент и дивергенция по метрике в криволинейных координатах (после forms и curvature)
(load (string-append lib-dir "curvilinear.lisp"))
; Шаг DG.2.1: реперы и структурные уравнения Картана (после forms и curvature)
(load (string-append lib-dir "cartan.lisp"))
; Шаг DG.2.2: формализм Ньюмена — Пенроуза (после cartan и curvature)
(load (string-append lib-dir "np.lisp"))
; Шаг DG.2.3: производная Ли, уравнения и векторы Киллинга, алгебра, интегралы геодезических (после curvature, forms)
(load (string-append lib-dir "killing.lisp"))
; Шаг HOM: нормальная форма Смита и гомологии симплициальных комплексов над Z
(load (string-append lib-dir "homology.lisp"))
; Шаг REP: классы сопряжённости, таблица характеров (Диксон — Шнайдер), разложение представлений, сертификат (после group)
(load (string-append lib-dir "repr.lisp"))
; Шаг FS: ряды Фурье на отрезке (коэффициенты символьно по n, Парсеваль, значение в разрыве)
(load (string-append lib-dir "fourier.lisp"))

; Шаг 20: ряды Тейлора/Лорана (после integrate: значения функций в точке считает simplify)
(load (string-append lib-dir "series.lisp"))
; Шаг 21j.1: пределы exp-log-функций по Грунцу (MRV) — после series (ряды по ω), до limit; в limit пока не встроен
(load (string-append lib-dir "gruntz.lisp"))
; Шаг 20: пределы (ряды, Лопиталь, арифметика с ±inf)
(load (string-append lib-dir "limit.lisp"))
; Шаг CA: ТФКП — вычеты, ряд Лорана, тип особой точки, интеграл по окружности, ∫R(x)dx по ℝ через вычеты (после series)
(load (string-append lib-dir "complex-analysis.lisp"))

; Шаг 15b: мини-фреймворк тестов (deftest, assert-equal, assert-true, assert-error)
(load (string-append lib-dir "test.lisp"))

; Шаг 21l.1: символьное суммирование (диспетчер sum-symbolic для sum с символьными границами;
; каскад sum-strategies L0–L2: линейность, Карр, Фаульхабер, геометрическая, harmonic)
(load (string-append lib-dir "summation/core.lisp"))
; Шаг 21l.2: классификатор гипергеометрических термов (hyper-ratio), poly-shift, дисперсия
(load (string-append lib-dir "summation/hyper.lisp"))
; Шаг 21l.3: алгоритм Госпера — gosper-normal/gosper-term/gosper-sum;
; стратегия подключается к каскаду sum-strategies внутри самого модуля (gosper.lisp)
(load (string-append lib-dir "summation/gosper.lisp"))
; Шаг 21l.4: рациональное суммирование по Абрамову — abramov-decompose/abramov-sum;
; стратегия подключается к каскаду внутри модуля (abramov.lisp), после Госпера
(load (string-append lib-dir "summation/abramov.lisp"))
(load (string-append lib-dir "summation/zeilberger.lisp"))
(load (string-append lib-dir "summation/hyper-solve.lisp"))
(load (string-append lib-dir "summation/product.lisp"))
; Шаг MBO.SUM.MAXMIN: бесконечные суммы (геометрические, экспоненциальные, биномиальные, с sin/cos) в замкнутой форме
(load (string-append lib-dir "summation/infinite.lisp"))

; Шаг 21: вычислитель входного математического языка (после всех библиотек: вызывает solve/integrate/limit/series/...)
(load (string-append lib-dir "mathlang/runtime.lisp"))
(load (string-append lib-dir "mathlang/compiler.lisp"))

; Шаг P1: двумерные графики в SVG (plot-sample, plot-svg, plot, plot-info)
(load (string-append lib-dir "plot.lisp"))

; Шаг TR.1: преобразование Лапласа (laplace, inverse-laplace, laplace-check, convolve, heaviside, dirac)
(load (string-append lib-dir "laplace.lisp"))

; Шаг TR.3: Z-преобразование, разностные уравнения, преобразование Фурье
(load (string-append lib-dir "transforms.lisp"))

; Шаг SOS: неравенства многочленов — суммы квадратов, AM-GM, сертификаты (prove-nonneg, sos-check)
(load (string-append lib-dir "sos.lisp"))
; Шаг DI.1: несобственные определённые интегралы (definite-integral, definite-check, definite-convergence)
(load (string-append lib-dir "definite.lisp"))
; Шаг DEF.PARAM: дифференцирование по параметру под знаком интеграла (последняя ступень integrate с пределами)
(load (string-append lib-dir "definite-param.lisp"))
; Шаг CV: вариационное исчисление (euler-lagrange, var-first-integrals, variational-solve, …)
(load (string-append lib-dir "variational.lisp"))
; Шаг SFn.1: Γ, B, ψ, гипергеометрические ₚFq, hyperexpand, сертификаты (specfun-simplify, hyperexpand, specfun-check)
(load (string-append lib-dir "specfun.lisp"))
; Шаг DIFF.N: n-я производная при символьном n (diff-n, diff-n-check) — после specfun (Эрмит)
(load (string-append lib-dir "diffn.lisp"))
; Шаг LL.5a: угловой момент — Клебш — Гордан, 3j/6j/9j, D-функции Вигнера, сертификаты (после specfun: legendre-p)
(load (string-append lib-dir "angmom.lisp"))
; Шаг PDE.1: задача Штурма–Лиувилля, нули Бесселя, собственные функции (после fourier и specfun)
(load (string-append lib-dir "pde/sl.lisp"))
; Шаг PDE.2: разделение переменных (декарт): тепло, волна, Лаплас на прямоугольнике, сертификат ряда
(load (string-append lib-dir "pde/sep.lisp"))
; Шаг PDE.3: характеристики (1-й порядок, Бюргерс), канонический вид 2-го порядка, Даламбер
(load (string-append lib-dir "pde/char.lisp"))
; Шаг PDE.4: преобразования Лапласа/Фурье — тепло на полупрямой и прямой, волна на полупрямой, Пуассон в полуплоскости
(load (string-append lib-dir "pde/transform.lisp"))
; Шаг PDE.6: Лаплас в круге/шаре (Пуассон, Лежандр, Y_lm), тепло в круге (J₀), цилиндр; сертификат рядов Бесселя
(load (string-append lib-dir "pde/curv.lisp"))
; Шаг PDE.5: функции Грина — каталог фундаментальных решений, отражения, Грин Штурма — Лиувилля, билинейный ряд
(load (string-append lib-dir "pde/green.lisp"))
; Шаг PDE.7: автомодельные решения (масштабная группа → ОДУ), комплексная амплитуда (Стокс), бигармоническое (многочлены, радиальные, Эри)
(load (string-append lib-dir "pde/similar.lisp"))

; Шаг LEAN.L1: генератор .lean для проверки первообразных (после всех библиотек: math-print, conditions)
(load (string-append lib-dir "lean/emit.lisp"))
; Шаг LEAN.NE.8: генератор отрицательных сертификатов (простой полюс e^(x^2)·r)
(load (string-append lib-dir "lean/ne.lisp"))
; Шаг LEAN.KERNEL.3: генератор связей (rels) и коэффициентов для ядра
(load (string-append lib-dir "lean/rel.lisp"))
