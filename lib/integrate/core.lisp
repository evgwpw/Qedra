; integrate/core.lisp — Шаг 19: символьное интегрирование. Каскад эвристик в духе Derive
; поверх F#-примитивов (simplify, diff, together, apart, factor, coeff/degree, solve, subst).
; Алгоритм Риша и интегралы специальных функций — вне рамок: «не умею» даёт НЕВЫЧИСЛЕННУЮ форму.
;
; Шаг 21h': бывший lib\integrate.lisp разрезан на каталог lib\integrate\ (порядок загрузки — в prelude.lisp):
;   core.lisp     — вспомогательное, приведение входа, таблица интегралов, стратегии (линейность, подстановка), каскад
;   rational.lisp — рациональные функции: простейшие дроби и Эрмит + ЛРТ
;   trig.lisp     — степени sin/cos, корни квадратного трёхчлена, произведения sin/cos
;   parts.lisp    — по частям (LIATE), раскрытие скобок
;   check.lisp    — проверка дифференцированием, численные вспомогательные
;   api.lisp      — публичный интерфейс integrate, определённые и несобственные интегралы
;
; API:
;   (integrate e x)       — неопределённый интеграл по x (без константы интегрирования)
;   (integrate e x a b)   — определённый: F(b) − F(a); если подынтегральная функция имеет особенность
;                           в [a, b] (вещественный корень знаменателя) — невычисленная форма (несобственные вне рамок)
;   Устаревший порядок (integrate 'x выражение) (шаги 7–18) принимается: если первый аргумент — символ,
;   а второй — не символ, аргументы меняются местами.
;   Объекты (тензоры): диспетчеризация по методу integrate (defmethod integrate (тип) (obj x) ...).
;   (int-check F e x)     — F' − e равно нулю (точно через simplify/together, иначе численно в нескольких точках).
;
; Соглашения: ∫ 1/x = (log x) без модуля (как в исходнике Rubi); константы интегрирования нет;
;   параметры (символы без x) считаются положительными там, где это нужно (a в 1/(x²+a²), sqrt(a²−x²));
;   ∫ 1/sqrt(x²+c) = log(x + sqrt(x²+c)) (для любого c; asinh не используется).
;
; Каскад int-go: константа → x → таблица → стратегии (список int-strategies, расширяемый через int-add-strategy).
; Все внутренние имена имеют префикс int- (все определения lib\*.lisp глобальные).
; Зависимости: x-free?, op-expr?, replace-expr, real-numeric?, rational-number?, numeric-poly? — из domain/solve.lisp.

; Шаг 21h': модуль integrate из шести файлов (в каждом — (module integrate ...); экспорт накапливается).
; Экспорт: integrate, int-check, int-rule, int-add-strategy (документированный API) и int-num, int-guard (их использует
; limit). Остальные int-... приватны; тесты обращаются к ним как integrate::int-...
(module integrate
  (export int-rule int-add-strategy int-guard))

; ---------- вспомогательное ----------

(define int-catch? #t)            ; #f — ошибки внутри интегратора не скрываются (отладка)
(define int-max-depth 8)        ; общий предел глубины каскада (подстановки, по частям, повторные редукции)

; размер выражения (число узлов) — для упорядочивания кандидатов
(define (int-size e)
  (if (op-expr? e) (+ 1 (foldl (lambda (acc t) (+ acc (int-size t))) 0 (cdr e))) 1))

(define (int-first f l)
  (cond ((null? l) #f)
        (else (or (f (car l)) (int-first f (cdr l))))))

(define (int-dedupe l)
  (foldl (lambda (acc a) (if (member? a acc) acc (append acc (list a)))) '() l))

; сортировка по убыванию размера (вставками)
(define (int-insert a l)
  (cond ((null? l) (list a))
        ((>= (int-size a) (int-size (car l))) (cons a l))
        (else (cons (car l) (int-insert a (cdr l))))))
(define (int-sort-by-size l) (foldl (lambda (acc a) (int-insert a acc)) '() l))

; подстановочная переменная для глубины d: %u0, %u1, ...
(define (int-uvar d) (string->symbol (string-append "%u" (to-string d))))

; наклон a линейного по x выражения u = a·x + b (a без x, не 0); иначе #f
(define (int-slope u x)
  (if (and (not (x-free? u x)) (polynomial? u x) (equal? (degree u x) 1))
      (coeff u x 1)
      #f))

; ---------- шаги (Шаг S.3) ----------
; Каждая стратегия каскада — рамка with-step (rule int-...): неудача (#f) отбрасывает рамку вместе с вложенными шагами.
; «До» — невычисленный интеграл (int/dx f) (печатается «∫ f dx», определённый — (int/dx f a b), «∫_a^b f dx»; голова
; кодирует переменную). Вспомогательные переменные подстановок %u0, %u1, ... в шагах переименовываются в u, v, w, ... (int-p);
; все аргументы with-step вычисляются лишь при включённом журнале (нулевая стоимость при выключенном).

(define int-avoid '())                          ; символы входа (переменная и параметры): новые имена u, v, ... не должны совпасть
(define int-pnames '(u v w t s p q r))

(define (int-pname k)
  (let ((cs (filter (lambda (s) (not (member? s int-avoid))) int-pnames)))
    (if (< k (length cs)) (nth cs k) (int-uvar k))))

(define (int-p-from k e)
  (if (>= k 8)
      e
      (let ((s (int-uvar k)))
        (int-p-from (+ k 1) (if (contains-sym? e s) (replace-expr e s (int-pname k)) e)))))

; выражение с красивыми именами подстановочных переменных (только для шагов)
(define (int-p e) (int-p-from 0 e))

(define (int-head x) (string->symbol (string-append "int/d" (to-string (int-p x)))))
(define (int-form e x) (list (int-head x) (int-p e)))
(define (int-form-def e x a b) (list (int-head x) (int-p e) a b))
(define (int-mp e) (math-print (int-p e)))      ; строка для пояснений

; производная для внутренних нужд интегратора: шаги дифференцирования в журнал не пишутся
(define (int-diff x e)
  (let ((d (if (step-log-enabled?) (call-quietly (lambda () (diff x e))) (diff x e))))
    ; шаг PL: остатки (diff u v) после правила полилогарифма (двуарная голова) — вычисляем (pl-resolve, polylog.lisp)
    (if (contains-sym? d 'diff) (simplify (pl-resolve d)) d)))

; Ключевые шаги алгебраического, смешанного, параметрического путей и рода 0 (шаг «Шаги алгебраического Риша»).
; Расчёт идёт под call-quietly (alg-run): внутренности — diff, simplify, int-check, разложения, поиск функций, внутренние
; integrate — журнал не пишут (как в risch/driver.lisp). Ключевые шаги алгоритм сообщает макросом
; (alg-step 'имя-приёма "Заголовок" "пояснение" до после) — они копятся в alg-notes (только если журнал был включён при входе,
; alg-log?) и переносятся в журнал после расчёта (alg-flush-notes!) внутрь рамки пути. rule ключевых шагов начинаются
; с alg-/mx-/gn-/pc-: такие main-шаги видны и в 'brief (StepLog.isKeyRule), остальное — только в 'full.
(define alg-log? #f)
(define alg-notes '())
(define alg-refused #f)                  ; доказанный отказ пути: ответ #f, но рамка шагов остаётся (см. alg-int-strategy)
(define alg-why "")                      ; причина доказанного отказа (по-русски)
(define (alg-note rule title comment before after)
  (set! alg-notes (cons (list rule title comment before after) alg-notes)))
(defmacro (alg-step rule &rest args)
  `(if alg-log? (try (alg-note ,rule ,@args) (lambda (err) #f))))
(define (alg-flush-notes!)
  (map (lambda (n) (record-step (car n) (cadr n) (caddr n) (nth n 3) (nth n 4) 'main)) (reverse alg-notes))
  (set! alg-notes '()))
; (alg-run thunk) → значение thunk; при включённом журнале — тихо, затем заметки в журнал. Вложенный вызов (журнал уже
; выключен внешним alg-run) просто выполняет thunk: заметки идут в общую очередь
(define (alg-run thunk)
  (if (step-log-enabled?)
      (begin
        (set! alg-log? #t)
        (set! alg-notes '())
        (let ((r (unwind-protect (call-quietly thunk) (set! alg-log? #f))))
          (alg-flush-notes!)
          r))
      (thunk)))
; попытка, после неудачи ('unknown) стирающая свои заметки: (alg-attempt (lambda () … 'unknown|результат))
(define (alg-attempt thunk)
  (let* ((saved alg-notes) (why alg-why) (v (thunk)))
    (if (equal? v 'unknown) (begin (set! alg-notes saved) (set! alg-why why)))
    v))
; сокращение длинной строки для пояснений
(define (alg-cut s) (if (> (string-length s) 180) (string-append (substring s 0 180) " …") s))
(define (alg-mp e) (alg-cut (math-print e)))
(define (alg-join strs sep)
  (if (null? strs) "" (foldl (lambda (acc s) (string-append acc sep s)) (car strs) (cdr strs))))

; ---------- приведение входа ----------
; sqrt → степень 1/2; (exp u)^n → exp(n·u); произведение экспонент → одна экспонента.
; Это нужно, чтобы одно и то же выражение имело одну форму (иначе шаблоны таблицы не совпадут).

(define (int-exp? e) (and (op-expr? e) (equal? (car e) 'exp) (= (length e) 2)))

(define (int-merge-exps prod)
  (let ((es (filter int-exp? (cdr prod))) (rest (filter (lambda (f) (not (int-exp? f))) (cdr prod))))
    (if (< (length es) 2)
        prod
        (cons '* (cons (list 'exp (cons '+ (map cadr es))) rest)))))

; MIT.FAST: степень с логарифмом в показателе — a^(b·log c) = exp(b·log a·log c) — и экспоненты в произведении собираются в одну
; exp(Σ v·log u); принимается, только если показатель упростился (стал короче) и логарифмов от нечисла в нём не осталось:
; x^(1/log x) = e, (x−1)^log(x+1)/(x+1)^log(x−1) = 1. Тождество u^v = exp(v·Log u) верно везде, где определена левая часть.
(define (int-log-pow? f)
  (and (op-expr? f) (equal? (car f) '^) (= (length f) 3) (not (number? (cadr f))) (not (number? (caddr f)))
       (contains-sym? (caddr f) 'log)))
(define (int-nonnum-log? e)
  (and (op-expr? e)
       (or (and (equal? (car e) 'log) (= (length e) 2) (not (number? (cadr e))))
           (any? int-nonnum-log? (cdr e)))))
(define (int-pow-log-exponent f)   ; множитель → слагаемое показателя exp или #f
  (cond ((int-log-pow? f) (list '* (caddr f) (list 'log (cadr f))))
        ((int-exp? f) (cadr f))
        (else #f)))
(define (int-pow-log-merge e)
  (let* ((fs (if (and (op-expr? e) (equal? (car e) '*)) (cdr e) (list e))))
    (if (not (any? int-log-pow? fs))
        e
        (let* ((ex (filter (lambda (f) (int-pow-log-exponent f)) fs))
               (rest (filter (lambda (f) (not (int-pow-log-exponent f))) fs))
               (sum (cons '+ (map int-pow-log-exponent ex)))
               (s (simplify sum)))
          (if (and (< (int-size s) (int-size sum)) (not (int-nonnum-log? s)))
              (cons '* (cons (list 'exp s) rest))
              e)))))

; MIT.FAST: sin/cos от обратной тригонометрической функции — алгебраическая форма (тождества верны на всей области определения):
; cos(asin w) = sin(acos w) = √(1−w²), sin(atan w) = w/√(1+w²), cos(atan w) = 1/√(1+w²), acsc u = asin(1/u), asec u = acos(1/u).
(define (int-invtrig-algebraic h a)
  (if (and (op-expr? a) (= (length a) 2))
      (let* ((g (car a)) (w (cadr a))
             (rt1m (list '^ (list '+ 1 (list '* -1 (list '^ w 2))) 1/2))
             (rt1p (list '^ (list '+ 1 (list '^ w 2)) -1/2)))
        (cond ((equal? g 'asin) (if (equal? h 'sin) w rt1m))
              ((equal? g 'acos) (if (equal? h 'cos) w rt1m))
              ((equal? g 'atan) (if (equal? h 'sin) (list '* w rt1p) rt1p))
              ((equal? g 'acsc) (int-invtrig-algebraic h (list 'asin (list '^ w -1))))
              ((equal? g 'asec) (int-invtrig-algebraic h (list 'acos (list '^ w -1))))
              (else #f)))
      #f))
; MIT.FAST: binomial(n, k) с целым k ≥ 0 и нечисловым n — многочлен n(n−1)…(n−k+1)/k! (определение для любого n)
(define (int-binomial-poly n k)
  (cons '* (cons (/ 1 (foldl * 1 (map (lambda (i) (+ i 1)) (range k))))
                 (map (lambda (j) (list '+ n (- j))) (range k)))))

(define (int-norm1 e)
  (let ((r (int-norm1a e)))
    (if (and (op-expr? r) (member? (car r) '(^ *))) (int-pow-log-merge r) r)))

(define (int-norm1a e)
  (if (op-expr? e)
      (let ((args (map int-norm1 (cdr e))) (h (car e)))
        (cond ((and (equal? h 'sqrt) (= (length args) 1)) (list '^ (car args) 1/2))
              ((and (equal? h '^) (= (length args) 2) (number? (cadr args)) (int-exp? (car args)))
               (list 'exp (list '* (cadr args) (cadr (car args)))))
              ((equal? h '*) (int-merge-exps (cons h args)))
              ; sech/csch/coth → через cosh/sinh (как simplify делает для sec/csc/cot): шаблоны и подстановки — в этих формах
              ((and (equal? h 'sech) (= (length args) 1)) (list '^ (list 'cosh (car args)) -1))
              ((and (equal? h 'csch) (= (length args) 1)) (list '^ (list 'sinh (car args)) -1))
              ((and (equal? h 'coth) (= (length args) 1)) (list '* (list 'cosh (car args)) (list '^ (list 'sinh (car args)) -1)))
              (else (cons h args))))
      e))

(define (int-norm e) (int-pre-trig (simplify (int-norm1 (simplify e)))))

; ---------- таблица интегралов ----------
; Запись: (шаблон результат условие ...). ?u — аргумент, ЛИНЕЙНЫЙ по x (u = a·x + b); результат записан
; как первообразная по u: ∫ f(u) dx = F(u)/a. Прочие ?-переменные: ?c ?n ?a — константы (без x), условия:
;   (const ?v)      — v не содержит x
;   (pos ?v)        — v > 0 для числа; нечисловой параметр считается положительным
;   (not-num ?v k)  — v не равно числу k
; Шаблоны с бинарными + и * сопоставляются в обоих порядках слагаемых (int-variants).
; Расширение из Lisp: (int-rule 'шаблон 'результат '(условие) ...).

(define int-pvars '(?u ?c ?n ?a ?b ?c... ?k))
(define (int-pvar? p) (and (symbol? p) (member? p int-pvars)))

(define (int-cartesian ls)
  (if (null? ls)
      (list '())
      (let ((rest (int-cartesian (cdr ls))))
        (append-map (lambda (a) (map (lambda (r) (cons a r)) rest)) (car ls)))))

(define (int-variants p)
  (if (op-expr? p)
      (let* ((vs (int-cartesian (map int-variants (cdr p))))
             (base (map (lambda (args) (cons (car p) args)) vs)))
        (if (and (or (equal? (car p) '+) (equal? (car p) '*)) (= (length (cdr p)) 2))
            (append base (map (lambda (args) (list (car p) (cadr args) (car args))) vs))
            base))
      (list p)))

(define int-table '())
(define int-base-rows '())      ; строки как записаны, без перестановок (для проверки покрытия AC-сопоставлением)

(define (int-rule pattern result &rest conds)
  (set! int-base-rows (append int-base-rows (list (cons pattern (cons result conds)))))
  (set! int-table
        (append int-table
                (map (lambda (p) (cons p (cons result conds))) (int-variants pattern)))))

; привязки — список (переменная значение); (%ok #t) — признак успеха (пустой список не ложь)
(define (int-lookup p b)
  (cond ((null? b) #f)
        ((equal? (car (car b)) p) (car b))
        (else (int-lookup p (cdr b)))))
(define (int-bval b v) (cadr (int-lookup v b)))

(define (int-match p e b)
  (cond ((not b) #f)
        ((int-pvar? p)
         (let ((old (int-lookup p b)))
           (cond ((not old) (cons (list p e) b))
                 ((equal? (cadr old) e) b)
                 (else #f))))
        ((and (op-expr? p) (op-expr? e) (= (length p) (length e)) (equal? (car p) (car e)))
         (int-match-list (cdr p) (cdr e) b))
        (else (if (equal? p e) b #f))))
(define (int-match-list ps es b)
  (cond ((not b) #f)
        ((null? ps) b)
        (else (int-match-list (cdr ps) (cdr es) (int-match (car ps) (car es) b)))))

(define (int-fill t b)
  (cond ((int-pvar? t) (int-bval b t))
        ((op-expr? t) (cons (car t) (map (lambda (a) (int-fill a b)) (cdr t))))
        (else t)))

(define (int-cond-ok? c b x)
  (let ((h (car c)) (v (int-bval b (cadr c))))
    (cond ((equal? h 'const) (x-free? v x))
          ((equal? h 'pos) (or (not (number? v)) (and (real-numeric? v) (> v 0))))
          ((equal? h 'not-num) (not (equal? v (caddr c))))
          ; INT.CHECK.SIGN: num / sym — параметр числовой / символьный (форма ответа зависит от знака символьного параметра)
          ((equal? h 'num) (number? v))
          ((equal? h 'sym) (not (number? v)))
          (else #f))))

; правило применено: нечисловой параметр в условии (pos ?v) считался положительным — это условие применимости ответа
(define (int-record-pos-conditions conds b)
  (map (lambda (c)
         (if (equal? (car c) 'pos)
             (let ((v (int-bval b (cadr c))))
               (if (not (or (number? v) (equal? v 'pi)))
                   (record-condition (list '> v 0) "integrate: параметр считается положительным")))))
       conds)
  #t)

(define (int-apply-rule r b x)
  (let ((a (int-slope (int-bval b '?u) x)))
    (and a
         (every? (lambda (c) (int-cond-ok? c b x)) (cdr (cdr r)))
         (begin (int-record-pos-conditions (cdr (cdr r)) b) #t)
         (simplify (list '* (list '^ a -1) (int-fill (cadr r) b))))))

; пояснение шага «Табличный интеграл»: формула строки таблицы ∫ f(u) du = F(u) (?-переменные → u, c, n, a, b), условия
; применимости и, если u = a·x + b не x, — пересчёт на dx
(define int-plain-names '((?u u) (?c c) (?n n) (?a a) (?b b) (?c... c) (?k k)))
(define (int-plain t)
  (cond ((int-pvar? t) (cadr (int-lookup t int-plain-names)))
        ((op-expr? t) (cons (car t) (map int-plain (cdr t))))
        (else t)))

(define (int-cond-text c)
  (cond ((equal? (car c) 'not-num) (string-append (to-string (int-plain (cadr c))) " ≠ " (to-string (caddr c))))
        ((equal? (car c) 'pos) (string-append (to-string (int-plain (cadr c))) " > 0"))
        (else "")))

(define (int-table-comment r b x)
  (let* ((u (int-bval b '?u)) (a (int-slope u x))
         (conds (filter (lambda (s) (not (equal? s ""))) (map int-cond-text (cdr (cdr r)))))
         (formula (string-append "∫ " (math-print (int-plain (car r))) " du = " (math-print (int-plain (cadr r)))
                                 (if (null? conds) "" (string-append " (" (join-strings conds ", ") ")")))))
    (if (equal? u x)
        formula
        (string-append formula "; здесь u = " (int-mp u) ", du = " (int-mp a) " dx"
                       (if (equal? a 1) "" (string-append ", поэтому результат делится на " (int-mp a)))))))

(define (int-table-try rules e x)
  (if (null? rules)
      #f
      (let ((b (int-match (car (car rules)) e (list (list '%ok #t)))))
        (or (and b
                 (with-step ('int-table "Табличный интеграл" (int-form e x)
                             :comment (lambda (r) (int-table-comment (car rules) b x)) :after int-p)
                   (let ((r (int-apply-rule (car rules) b x)))
                     (if r r (begin (attempt-fail "условия табличной формулы не выполнены") #f)))))
            (int-table-try (cdr rules) e x)))))

; степени, показательная и логарифм
(int-rule '(^ ?u ?n) '(* (^ (+ ?n 1) -1) (^ ?u (+ ?n 1))) '(const ?n) '(not-num ?n -1))
(int-rule '(^ ?u -1) '(log ?u))
(int-rule '(exp ?u) '(exp ?u))
(int-rule '(^ ?a ?u) '(* (^ (log ?a) -1) (^ ?a ?u)) '(const ?a))
(int-rule '(log ?u) '(+ (* ?u (log ?u)) (* -1 ?u)))
; тригонометрия (simplify сводит tan/cot/sec/csc к sin/cos — шаблоны в этих формах)
(int-rule '(sin ?u) '(* -1 (cos ?u)))
(int-rule '(cos ?u) '(sin ?u))
(int-rule '(* (^ (cos ?u) -1) (sin ?u)) '(* -1 (log (cos ?u))))                         ; tan
(int-rule '(* (cos ?u) (^ (sin ?u) -1)) '(log (sin ?u)))                                ; cot
(int-rule '(^ (cos ?u) -1) '(log (* (+ 1 (sin ?u)) (^ (cos ?u) -1))))                   ; sec
(int-rule '(^ (sin ?u) -1) '(log (* (+ 1 (* -1 (cos ?u))) (^ (sin ?u) -1))))            ; csc
(int-rule '(^ (cos ?u) -2) '(* (^ (cos ?u) -1) (sin ?u)))                               ; sec²
(int-rule '(^ (sin ?u) -2) '(* -1 (cos ?u) (^ (sin ?u) -1)))                            ; csc²
; гиперболические
(int-rule '(sinh ?u) '(cosh ?u))
(int-rule '(cosh ?u) '(sinh ?u))
(int-rule '(tanh ?u) '(log (cosh ?u)))
(int-rule '(^ (cosh ?u) -2) '(tanh ?u))
(int-rule '(^ (cosh ?u) -1) '(atan (sinh ?u)))                                          ; sech
(int-rule '(^ (sinh ?u) -1) '(log (* (+ -1 (cosh ?u)) (^ (sinh ?u) -1))))               ; csch
(int-rule '(^ (sinh ?u) -2) '(* -1 (cosh ?u) (^ (sinh ?u) -1)))                         ; csch²
; обратные тригонометрические (по частям, готовые формулы)
(int-rule '(asin ?u) '(+ (* ?u (asin ?u)) (^ (+ 1 (* -1 (^ ?u 2))) 1/2)))
(int-rule '(acos ?u) '(+ (* ?u (acos ?u)) (* -1 (^ (+ 1 (* -1 (^ ?u 2))) 1/2))))
(int-rule '(atan ?u) '(+ (* ?u (atan ?u)) (* -1/2 (log (+ 1 (^ ?u 2))))))
; 1/(c+u²) → atan; 1/sqrt(c−u²) → asin; 1/sqrt(c+u²) → log(u + sqrt(u²+c))
(int-rule '(^ (+ ?c (^ ?u 2)) -1) '(* (^ ?c -1/2) (atan (* ?u (^ ?c -1/2)))) '(const ?c) '(pos ?c))
; INT.CHECK.SIGN: ответ обязан быть верен при любом знаке параметра (c = a²: (a²)^(−1/2) упрощается в 1/a, и asin(x/a) неверен при a < 0);
; числовой c > 0 — asin(u/√c), символьный c — atan(u/√(c − u²)) (производная 1/√(c − u²) при любом знаке, где подынтегральное вещественно)
(int-rule '(^ (+ ?c (* -1 (^ ?u 2))) -1/2) '(asin (* ?u (^ ?c -1/2))) '(const ?c) '(pos ?c) '(num ?c))
(int-rule '(^ (+ ?c (* -1 (^ ?u 2))) -1/2) '(atan (* ?u (^ (+ ?c (* -1 (^ ?u 2))) -1/2))) '(const ?c) '(sym ?c))
(int-rule '(^ (+ ?c (^ ?u 2)) -1/2) '(log (+ ?u (^ (+ ?c (^ ?u 2)) 1/2))) '(const ?c))
; INT.FIX2.e: (c + (p·u)²)^(-1/2) — форма из переписывания exp(k·i·atan(p·x))
(int-rule (quote (^ (+ ?c (^ (* ?p ?u) 2)) -1/2))
          (quote (* (^ ?p -1) (log (+ (* ?p ?u) (^ (+ ?c (^ (* ?p ?u) 2)) 1/2)))))
          (quote (const ?c)) (quote (const ?p)))

; ---------- таблица на AC-сопоставлении (шаг AC.4) ----------
; Вторая попытка после int-table-try: строки int-ac-table сопоставляются через ac-match (lib\match.lisp): + и * — n-арные,
; порядок не важен, сегментная ?c... — остаток слагаемых (сумма параметров a + b + … целиком), условия — как у int-rule
; (const/pos/not-num) плюс «?u линеен по x», проверяются на каждом кандидате (?u = x, c = y² отбрасывается, если c зависит от x).
; Строка того же вида (шаблон результат условие ...); имена переменных результата те же (?c... — значение остатка).
; Попытка идёт только если прежняя таблица не нашла правило, и только по строкам с той же головой, что у подынтегрального.
(define int-ac-table '())
(define (int-ac-rule pattern result &rest conds)
  (set! int-ac-table (append int-ac-table (list (cons pattern (cons result conds))))))

(define (int-ac-where r x)
  (lambda (b)
    (if (and (int-slope (int-bval b '?u) x)
             (every? (lambda (c) (int-cond-ok? c b x)) (cdr (cdr r))))
        #t
        #f)))

; пояснение: формула строки, привязки (кроме u) и пересчёт на dx
(define (int-ac-comment r b x)
  (let ((others (filter (lambda (p) (not (equal? (car p) '?u))) b)))
    (string-append (int-table-comment r b x)
                   (if (null? others)
                       ""
                       (string-append "; "
                                      (join-strings (map (lambda (p) (string-append (to-string (int-plain (car p))) " = " (int-mp (cadr p))))
                                                         others)
                                                    ", "))))))

(define (int-table-ac-try rules e x)
  (if (null? rules)
      #f
      (let* ((r (car rules))
             (b (and (equal? (car (car r)) (car e))
                     (ac-match (car r) e :identities #t :where (int-ac-where r x)))))
        (or (and b
                 (with-step ('int-table "Табличный интеграл" (int-form e x)
                             :comment (lambda (res) (int-ac-comment r b x)) :after int-p)
                   (int-apply-rule r b x)))
            (int-table-ac-try (cdr rules) e x)))))

; 1/(c + k·u²)^(3/2) = u / (c·sqrt(c + k·u²)); c — сумма параметров (≠ 0), k — коэффициент (≠ 0, любого знака;
; единица коэффициента берётся :identities: k = 1 для (c + u²), k = −1 для (c − u²))
(int-ac-rule '(^ (+ ?c... (* ?k (^ ?u 2))) -3/2) '(* ?u (^ ?c... -1) (^ (+ ?c... (* ?k (^ ?u 2))) -1/2))
             '(const ?c...) '(not-num ?c... 0) '(const ?k) '(not-num ?k 0))
; (c + u²)^(3/2) = u(c+u²)^(3/2)/4 + 3c·u·sqrt(c+u²)/8 + 3c²/8 · log(u + sqrt(c+u²))
(int-ac-rule '(^ (+ ?c... (^ ?u 2)) 3/2)
             '(+ (* 1/4 ?u (^ (+ ?c... (^ ?u 2)) 3/2)) (* 3/8 ?c... ?u (^ (+ ?c... (^ ?u 2)) 1/2))
                 (* 3/8 (^ ?c... 2) (log (+ ?u (^ (+ ?c... (^ ?u 2)) 1/2)))))
             '(const ?c...) '(not-num ?c... 0))
; (c − u²)^(3/2) = u(c−u²)^(3/2)/4 + 3c·u·sqrt(c−u²)/8 + 3c²/8 · asin(u/sqrt(c)), c > 0
(int-ac-rule '(^ (+ ?c... (* -1 (^ ?u 2))) 3/2)
             '(+ (* 1/4 ?u (^ (+ ?c... (* -1 (^ ?u 2))) 3/2)) (* 3/8 ?c... ?u (^ (+ ?c... (* -1 (^ ?u 2))) 1/2))
                 (* 3/8 (^ ?c... 2) (asin (* ?u (^ ?c... -1/2)))))
             '(const ?c...) '(pos ?c...) '(not-num ?c... 0) '(num ?c...))
(int-ac-rule '(^ (+ ?c... (* -1 (^ ?u 2))) 3/2)
             '(+ (* 1/4 ?u (^ (+ ?c... (* -1 (^ ?u 2))) 3/2)) (* 3/8 ?c... ?u (^ (+ ?c... (* -1 (^ ?u 2))) 1/2))
                 (* 3/8 (^ ?c... 2) (atan (* ?u (^ (+ ?c... (* -1 (^ ?u 2))) -1/2)))))
             '(const ?c...) '(sym ?c...) '(not-num ?c... 0))

; ---------- стратегии ----------

; линейность: сумма — почленно; множители без x выносятся
(define (int-linear e x d)
  ; INT.FIX3.c: почленная сумма и вынесение множителя — короткий бюджет приёма
  (int-with-combinatorial-limit d (lambda () (int-linear-body e x d))))

(define (int-linear-body e x d)
  (cond ((and (op-expr? e) (equal? (car e) '+))
         (with-step ('int-linearity "Интеграл суммы: интегрируем почленно" (int-form e x)
                     :comment "∫ (f + g) dx = ∫ f dx + ∫ g dx" :after int-p)
           (let ((rs (map (lambda (t) (int-go t x d)) (cdr e))))
             (if (every? (lambda (r) r) rs)
                 (simplify (cons '+ rs))
                 (begin (attempt-fail "одно из слагаемых не интегрируется") #f)))))
        ((and (op-expr? e) (equal? (car e) '*))
         (let ((cs (filter (lambda (f) (x-free? f x)) (cdr e)))
               (vs (filter (lambda (f) (not (x-free? f x))) (cdr e))))
           (if (null? cs)
               #f
               (with-step ('int-linearity "Вынесение постоянного множителя" (int-form e x)
                           :comment (lambda (r) (string-append "∫ c·f dx = c·∫ f dx, где c = " (int-mp (simplify (cons '* cs)))))
                           :after int-p)
                 (let ((r (int-go (simplify (cons '* vs)) x d)))
                   (if r (simplify (list '* (cons '* cs) r))
                       (begin (attempt-fail "оставшийся множитель не интегрируется") #f)))))))
        (else #f)))

; x-зависимые составные подвыражения (кандидаты для подстановки), без самого e
(define (int-subexprs e x)
  (if (op-expr? e)
      (append-map (lambda (a)
                    (if (and (op-expr? a) (not (x-free? a x)))
                        (cons a (int-subexprs a x))
                        '()))
                  (cdr e))
      '()))

; подстановка g → u в e; дополнительно: exp(n·w) при g = exp(w) → u^n, b^m при g = b^k и целом m/k → u^(m/k)
; (так exp(x)/(1 + exp(2x)) и x³/(1 + x⁴)... приводятся к рациональным функциям от u)
(define (int-subst-ratio e g)
  (cond ((and (int-exp? g) (int-exp? e))
         (let ((r (simplify (list '* (cadr e) (list '^ (cadr g) -1)))))
           (and (number? r) (rational-number? r) r)))
        ((and (op-expr? g) (equal? (car g) '^) (number? (caddr g)) (op-expr? e) (equal? (car e) '^)
              (equal? (cadr e) (cadr g)) (number? (caddr e)))
         (let ((r (/ (caddr e) (caddr g)))) (and (integer? r) r)))
        (else #f)))

(define (int-subst e g u)
  (cond ((equal? e g) u)
        ((not (op-expr? e)) e)
        (else (let ((r (int-subst-ratio e g)))
                (if r
                    (list '^ u r)
                    (cons (car e) (map (lambda (a) (int-subst a g u)) (cdr e))))))))

; «производная делит»: g — кандидат, q = e / g'(x); если после замены g → u от x ничего не зависит —
; интегрируем по u и возвращаем g на место u
(define (int-try-usub e g x d)
  (let ((dg (int-diff x g)))
    (if (equal? dg 0)
        #f
        (let ((u (int-uvar d)))
          (int-first
           (lambda (q)
             (let ((q2 (int-subst q g u)))
               (and (x-free? q2 x)
                    (with-step ('int-substitution "Метод подстановки" (int-form e x)
                                :comment (lambda (r) (string-append "u = " (int-mp g) ", du = " (int-mp dg) " dx"))
                                :after int-p)
                      (let* ((cc (capture-conditions
                                   (lambda ()
                                     (begin
                                       (if (step-log-enabled?)
                                           (record-step 'int-substitution-change "Замена переменной"
                                                        (string-append "подынтегральное выражение через u: " (int-mp q2) " du")
                                                        (int-form e x) (int-form q2 u)))
                                       (int-go q2 u (+ d 1))))))
                             (r (car cc)))
                        ; INT.FIX2.d: условия, найденные в переменной подстановки u, возвращаем в x
                        ; (иначе в ответе остаётся (> %u0 0) и условие бесполезно)
                        (for-each (lambda (c)
                                    (record-condition
                                     (if (pair? (car c)) (replace-expr (car c) u g) g)
                                     (cadr c)))
                                  (cadr cc))
                        (if r
                            (let ((res (simplify (replace-expr r u g))))
                              (if (step-log-enabled?)
                                  (record-step 'int-back-substitution "Обратная замена"
                                               (string-append "u = " (int-mp g))
                                               (int-p r) (int-p res)))
                              res)
                            (begin (attempt-fail "не удалось проинтегрировать выражение через u") #f)))))))
           (list (simplify (list '* e (list '^ dg -1)))
                 (together (list '* e (list '^ dg -1)))))))))

; линейный g = c + d·x — только переименование переменной (подынтегральное то же, глубина больше): такие кандидаты
; отбрасываем сразу — иначе (a + b·(c+dx)^(3/2))^p уходит в рекурсию на ≈ 20–45 с (шаг INT.SQ)
(define (int-usub e x d)
  (and (< d 3)
       (int-first (lambda (g) (int-guard (lambda () (int-try-usub e g x d))))
                  (take (filter (lambda (g) (not (int-slope g x)))
                                (int-sort-by-size (int-dedupe (int-subexprs e x))))
                        10))))

; вызов thunk с перехватом ошибок (результат #f при ошибке, если int-catch?)
(define (int-guard thunk)
  (cond (int-in-budget (int-guard-raw thunk))
        ((not int-time-limit) (int-guard-raw thunk))
        (else (int-budgeted thunk))))

(define (int-guard-raw thunk)
  (if int-catch? (try (thunk) (lambda (err) #f)) (thunk)))

; STEPS.LIMIT.3: бюджеты каскада — в работе (builtin work-count: шаги интерпретатора + алгебра F#), а не по часам: исход
; не зависит от сборки (Debug/Release) и загрузки машины. Бюджет записан в секундах Release («номинальные секунды»), в работу
; переводится int-work-per-second (замер research/integration-suites/steps-limit-3.md); часы — только потолок от зависаний
; (int-clock-ceiling-factor × бюджет). Общий бюджет задачи (int-task-budget в api.lisp, int-time-limit) ограничивает и каждую
; ступень: ступень получает меньшее из своего бюджета и остатка задачи; остаток исчерпан — ступень не запускается.
; STEPS.LIMIT.4 (research/integration-suites/steps-limit-4.md): после перевода умножений MPoly на учёт по длине чисел
; (Cancel.mulWork) работа на секунду cpu стала ровнее и ниже (500 задач регрессионной выборки ≥ 200 мс: p10 9,7, p50 13,8,
; p90 21,7 млн/с; при весе 45 было 14/26/63: задачи с малыми коэффициентами — 100 млн/с, их стадии сдавались в 3–5 раз раньше
; срока, 113 сертификатов). Перевод — верхний край (24 млн): стадия не сдаётся раньше срока на задачах с дешёвой работой;
; недоучтённую работу (together/simplify над радикалами и экспонентами, 6.7.1: 2–3 млн/с) держит потолок по часам,
; 1,5 × бюджет (было 5 ×: ступень Риша 6 с шла 30–40 с и съедала время Rubi).
(define int-work-per-second 24000000)
(define int-clock-ceiling-factor 1.5)
(define int-task-work-end #f)   ; граница work-count общего бюджета задачи (#f — бюджета задачи нет)
(define (int-task-left-seconds)
  (and int-task-work-end (/ (- int-task-work-end (work-count)) int-work-per-second)))
; TIMEOUT.CASCADE: часы задачи — граница по стене (clock-us) = старт + int-time-limit секунд; нужна только необязательным ступеням
; после готового проверенного ответа (int-optional в api.lisp): работа (work-count) на «тяжёлых» задачах Риша идёт 5–12 млн/с вместо
; номинальных 24, и необязательное уточнение съедало 3–18 с после ответа (r245: 7 из 22 взятых hebisch ≥ 12 с — ответ на 1–14 с,
; уточнение Rubi 3–18 с); обязательные ступени по часам не ограничиваются (их границы — работа и потолок часов, как раньше)
(define int-task-wall-end #f)
(define (int-wall-left)   ; секунд до границы по стене (#f — задачи нет)
  (and int-task-wall-end (/ (- int-task-wall-end (clock-us)) 1000000.0)))
(define (int-budget-seconds secs)
  (let ((left (int-task-left-seconds)))
    (cond ((not left) secs)
          ((not secs) (max 0 left))
          (else (max 0 (min secs left))))))
; (int-call-with-budget секунды thunk) → (ok v) | (timeout), как call-with-time-limit; секунды — номинальные (Release)
; Вложенный бюджет, который не кончится раньше объемлющего (int-budget-end), своей границы не ставит: срабатывает внешний,
; как прежде с часами (внутренние 2,5 с предпроверки внутри 1 с integrate — сдаётся integrate, а не предпроверка).
(define int-budget-end #f)   ; граница work-count ближайшего объемлющего int-call-with-budget
(define (int-call-with-budget secs thunk)
  (int-call-with-budget-f secs int-clock-ceiling-factor thunk))
; то же с своим множителем потолка часов (TIMEOUT.CASCADE: стратегии каскада, см. int-strategy-clock-factor)
(define (int-call-with-budget-f secs factor thunk)
  (let ((s (int-budget-seconds secs)))
    (cond ((not s) (list 'ok (thunk)))
          ((<= s 0) (list 'timeout))
          (else
           (let ((end (+ (work-count) (* s int-work-per-second))) (old int-budget-end))
             (if (and old (>= end old))
                 (list 'ok (thunk))
                 (begin
                   (set! int-budget-end end)
                   (unwind-protect
                     (call-with-work-limit (* factor (max s 1)) (* s int-work-per-second) thunk)
                     (set! int-budget-end old)))))))))

; Бюджет на верхний вызов (int-call-with-budget): исчерпан — #f и условие (timeout ...); ответ не подменяется.
; int-time-limit — номинальные секунды или #f (без ограничения); тест подменяет через set! и восстанавливает в finally.
(define int-time-limit 20)
(define int-in-budget #f)
(define int-phase #f)   ; (форма x) на время предпроверки Риша, иначе #f (журнал попыток при исчерпании бюджета)
(define (int-budgeted thunk)
  (set! int-in-budget #t)
  (let ((r (unwind-protect
             (int-call-with-budget int-time-limit (lambda () (int-guard-raw thunk)))
             (set! int-in-budget #f))))
    (if (equal? (car r) 'ok)
        (cadr r)
        (begin
          (if int-phase
              (let ((ph int-phase))
                (set! int-phase #f)
                (with-step ('risch-precheck "Предпроверка Риша: элементарна ли первообразная" (int-form (car ph) (cadr ph)))
                  (attempt-fail (string-append "не уложилась в бюджет времени " (to-string int-time-limit) " с"))
                  #f)))
          (attempt-fail (string-append "превышен бюджет времени " (to-string int-time-limit) " с"))
          (record-condition (list 'timeout 'integrate int-time-limit)
                            (string-append "integrate: исчерпан бюджет времени " (to-string int-time-limit)
                                           " с — возвращена невычисленная форма"))
          #f))))

; ---------- каскад ----------

(define int-strategies '())
(define (int-add-strategy f) (set! int-strategies (append int-strategies (list f))))

; R1.1: верхняя форма текущего integrate и признак доказанной неэлементарности
; (стратегия записала risch-nonelementary для всей формы — ответ не подменяем
; частичным, а возвращаем невычисленную форму, как для y² = P)
(define int-top-form #f)
(define int-none-proved #f)

(define (int-try-strategies fs e x d)
  (cond ((null? fs) #f)
        (else (or (int-strategy (car fs) e x d) (int-try-strategies (cdr fs) e x d)))))

; INT.FIX3.c: у стратегии каскада свой бюджет. Атрибуция 182 таймаутов выборки 300:
; Риш 38, по частям (с «выбором u и dv») 49, алгебраика 33, вынесение множителя и суммы 39 —
; одна стратегия съедала весь бюджет integrate, и каскад до остальных не доходил.
; Общий бюджет стратегии — 6 с (медленные верные ответы не теряются: регрессия 3000 OK
; без потерь), у переборных приёмов свой, короткий — см. int-combinatorial-limit.
(define int-strategy-limit 6)
; TIMEOUT.CASCADE: стратегии на «тяжёлых» входах (rubi, blake, hebisch) считают 5–7 млн работы/с вместо номинальных 24 и сдаются по
; потолку часов 6 × 1,5 = 9 с; две подряд — 18 с, а Rubi берёт те же входы за 1–3 с (8 из 12 rubi-таймаутов выборки). Потолок
; 1,1 × (6,6 с) проверен и отвергнут: hebisch/3856 и 9553, взятые стратегией за 8,7–10 с, терялись (замер двумя сборками).
(define (int-strategy f e x d)
  (if (and int-in-budget (= d 0))
      (let ((r (unwind-protect
                 (int-call-with-budget int-strategy-limit
                                       (lambda () (int-guard (lambda () (f e x d)))))
                 #f)))
        (if (and (pair? r) (equal? (car r) 'ok))
            (cadr r)
            (begin (attempt-fail (string-append "стратегия не уложилась в "
                                                (to-string int-strategy-limit) " с")) #f)))
      (int-guard (lambda () (f e x d)))))

; Бюджет переборных приёмов (по частям, раскрытие скобок, почленная сумма, подстановки):
; на раздутых выражениях они уходят в комбинаторный перебор (88 из 182 таймаутов выборки).
; Исчерпан — приём отказывается, каскад пробует следующий. Только на верхнем уровне (d = 0):
; int-linear вызывается на каждом шаге рекурсии, и таймер на каждый вызов заметно замедляет обычные задачи.
(define int-combinatorial-limit 3)
(define (int-with-combinatorial-limit d thunk)
  (if (and int-in-budget (= d 0))
      (let ((r (unwind-protect (int-call-with-budget int-combinatorial-limit thunk) #f)))
        (if (and (pair? r) (equal? (car r) 'ok))
            (cadr r)
            (begin (attempt-fail (string-append "переборный приём не уложился в "
                                                (to-string int-combinatorial-limit) " с")) #f)))
      (thunk)))

; A5.7: подынтегральное с двумя различными квадратными радикалами отдаём
; алгебраической стратегии первой — в каскаде она последняя, и перебор
; int-parts/int-expand на раздутых выражениях уходит в минуты.
(define (int-rad-bases e)
  (cond ((not (op-expr? e)) '())
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e))
              (equal? (denom (caddr e)) 2))
         (list (expand (cadr e))))
        ((and (equal? (car e) 'sqrt) (= (length e) 2))
         (list (expand (cadr e))))
        (else (append-map int-rad-bases (cdr e)))))

(define (int-two-rad? e)
  (>= (length (int-dedupe (int-rad-bases e))) 2))

; R1.1: сумма, целиком алгебраическая относительно одного квадратного радикала
; (√P + рациональные слагаемые). Эрмит на всей сумме видит сокращения, которые
; теряются при почленном разборе int-linear (пример: (x√(x³+1))′).
(define (int-alg-only? e)
  (cond ((not (pair? e)) #t)
        ((member? (car e) '(+ - * / ^ sqrt)) (every? int-alg-only? (cdr e)))
        (else #f)))

(define (int-alg-sum? e)
  (and (op-expr? e) (equal? (car e) '+)
       (let ((bs (int-rad-bases e)))
         (and (pair? bs)
              (every? (lambda (b) (equal? b (car bs))) bs)
              (int-alg-only? e)))))

; G0.FAST: e алгебраична по x — зависящие от x части строятся только из + − * / и степеней с числовым
; показателем (sqrt тоже); любая трансцендентная голова (log, exp, sin, atan, erf, …), степень с
; символьным показателем или x в показателе — нет. Дёшево: один обход, без упрощения.
(define (int-algebraic-in? e x)
  (cond ((not (pair? e)) #t)
        ((x-free? e x) #t)
        ((member? (car e) '(+ - * /)) (every? (lambda (a) (int-algebraic-in? a x)) (cdr e)))
        ((equal? (car e) 'sqrt) (and (= (length e) 2) (int-algebraic-in? (cadr e) x)))
        ((equal? (car e) '^) (and (= (length e) 3) (number? (caddr e)) (int-algebraic-in? (cadr e) x)))
        (else #f)))

; Для алгебраических стратегий: #t — можно работать; иначе журнал попыток и #f
; (отказ — шагом стратегии id/title с причиной, чтобы причина не легла на чужой открытый шаг)
(define (int-algebraic-gate e x id title)
  (or (int-algebraic-in? e x)
      (begin
        (with-step (id title (int-form e x))
          (attempt-fail "не алгебраическая функция x — стратегия алгебраических кривых не применяется")
          #f)
        #f)))

; есть ли уже доказательство risch-nonelementary ровно для этой формы
(define (int-none-cond? e x)
  (any? (lambda (c)
          (and (pair? (car c))
               (equal? (car (car c)) 'risch-nonelementary)
               (equal? (cadr (car c)) (int-unevaluated e x '()))))
        (conditions)))

; TOGETHER.PRE (TO.DEEP, mit_bee_official/228): правило — приводить к общему знаменателю ДО разложения на простейшие.
; Сумма рациональных по x дробей (≥ 2 слагаемых с x в знаменателе), у которой форма с общим знаменателем (together)
; проще суммы (меньше узлов: слагаемые сократились), интегрируется как одна дробь: без этого apart/подстановки в
; int-rational/int-usub работают на несокращённой форме (знаменатель степени 2020: 8,5 + 9,8 с и отказ).
(define (int-together-pre e x d)
  (and (op-expr? e) (equal? (car e) '+) (> (length e) 2)
       (int-rational? e x)
       (let* ((dens (map (lambda (t) (denom (together t))) (cdr e)))
              (xd (filter (lambda (q) (not (x-free? q x))) dens)))
         (and (>= (length xd) 2)
              (let ((tg (together e)))
                (and (not (equal? tg e))
                     (< (int-size tg) (int-size e))
                     (with-step ('int-rewrite "Сумма дробей приведена к общему знаменателю" (int-form e x) :after int-p)
                       (int-go tg x d))))))))

(define (int-go e x d)
  (cond ((x-free? e x)
         (with-step ('int-table "Интеграл постоянной" (int-form e x) :comment "∫ c dx = c·x" :after int-p)
           (simplify (list '* e x))))
        ((equal? e x)
         (with-step ('int-table "Табличный интеграл" (int-form e x) :comment "∫ x dx = x²/2" :after int-p)
           (list '* 1/2 (list '^ x 2))))
        (else (or (and (op-expr? e) (int-guard (lambda () (int-go-exp-consts e x d))))
                  (int-table-try int-table e x)
                  (and (op-expr? e) (int-guard (lambda () (int-table-ac-try int-ac-table e x))))
                  (and (= d 0) (or (int-two-rad? e) (int-alg-sum? e))
                       (let ((r (int-strategy integrate::alg-int-strategy e x d)))
                         (if r r
                             (begin
                               (if (and (equal? e int-top-form) (int-none-cond? e x))
                                   (set! int-none-proved #t))
                               #f))))
                  ; INT.GAPS.4: нечётное x·R(x², √(a+bx²), √(c+dx²)): t = x², u = √(a+bt) → один квадратный радикал
                  (and (int-two-rad? e) (int-guard (lambda () (int-two-rad-odd e x d))))
                  ; чётное R(x², √P₁, √P₂) на вложенном шаге (остаток «по частям»: ∫dx/(√(x²+c)√(x²+d)) — эллиптика): Rubi, 2 с
                  (and (> d 0) int-rubi-enabled (int-two-rad? e) (int-algebraic-in? e x)
                       (int-guard (lambda () (int-rubi-nested e x))))
                  ; TOGETHER.PRE: сумма рациональных дробей, сократимая при приведении к общему знаменателю, — одной дробью
                  (and (= d 0) (int-guard (lambda () (int-together-pre e x d))))
                  ; MIT.FAST: N dx = dg для g = ∫N, знаменатель — многочлен от g (polyusub.lisp) — до разложения на простые дроби
                  (and (= d 0) (int-guard (lambda () (int-poly-usub-early e x d))))
                  ; R3 (mixed.lisp): радикал над exp/log — смешанный случай до каскада; доказанный отказ
                  ; верхней формы (int-none-proved) каскад не гоняет — ответ всё равно невычисленная форма
                  (and (= d 0) (int-guard (lambda () (int-mixed e x d))))
                  ; знаменатель A + B·√R: домножить на сопряжённое (остаток «по частям» ∫log(x + √(a+bx²)))
                  (and (> d 0) (int-guard (lambda () (int-go-conj e x d))))
                  (and (not (and (= d 0) int-none-proved (equal? e int-top-form)))
                       (int-try-strategies int-strategies e x d))))))

; ---------- переписывания перед каскадом (2026-11-16) ----------
; 1) asin(u) и acos(u) с одним аргументом: acos u = π/2 − asin u (главные значения, верно при всех u) —
;    ∫asin x·acos x раньше уходил в «по частям» с √(1+x)·√(1−x) и не укладывался в бюджет.
; 2) знаменатель A + B·√R (A, B без √R): домножить на сопряжённое A − B·√R — знаменатель A² − B²R без корня
;    (остаток «по частям» ∫log(x + √(a+bx²)) = x·log(…) − ∫x(1 + bx/√)/(x + √) не брался в исходной форме).
(define (int-trig-pair e)
  (let ((as (int-find-heads e 'asin)))
    (and (pair? as)
         (let ((u (cadr (car as))))
           (and (int-has-sub? e (list 'acos u))
                (int-replace-sub e (list 'acos u) (list '+ (list '* 1/2 'pi) (list '* -1 (list 'asin u)))))))))
(define (int-find-heads e h)
  (cond ((not (op-expr? e)) '())
        ((and (equal? (car e) h) (= (length e) 2)) (cons e (append-map (lambda (a) (int-find-heads a h)) (cdr e))))
        (else (append-map (lambda (a) (int-find-heads a h)) (cdr e)))))
(define (int-has-sub? e s) (or (equal? e s) (and (op-expr? e) (any? (lambda (a) (int-has-sub? a s)) (cdr e)))))
(define (int-replace-sub e s r)
  (cond ((equal? e s) r)
        ((op-expr? e) (cons (car e) (map (lambda (a) (int-replace-sub a s r)) (cdr e))))
        (else e)))
; радикал √R в знаменателе → (числитель, A, B, R) при D = A + B·√R; иначе #f
(define (int-conj-split e x)
  (let* ((g (together e)) (n (numer g)) (dn (denom g)) (rs (int-dedupe (int-rad-bases dn))))
    (and (= (length rs) 1) (not (x-free? dn x))
         ; только алгебраические случаи: подкоренное — многочлен по x, подынтегральное алгебраично (не трогать exp/log-формы)
         (polynomial? (car rs) x) (not (x-free? (car rs) x)) (int-algebraic-in? e x)
         ; тот же радикал есть во входе верхнего уровня (иначе это артефакт подстановки — e^{2x}/(1+eˣ) портился)
         int-top-form (int-has-sub? int-top-form (list '^ (car rs) 1/2))
         (let* ((R (car rs)) (s (list '^ R 1/2)) (sym 'int-conj-s)
                (ds (expand (int-replace-sub (int-replace-sub dn (list 'sqrt R) sym) s sym))))
           (and (not (contains-sym? ds 'sqrt))
                (polynomial? ds sym)
                (let ((cs (coefficients ds sym)))
                  (and (= (length cs) 2)
                       (not (equal? (car cs) 0))
                       (list n (car cs) (cadr cs) R))))))))
;; asin(u)·acos(u): заменить acos сразу (дёшево и верно при всех u); сопряжённое — запасной ход после отказа каскада
(define (int-pre-trig e)
  (let* ((p (int-guard (lambda () (int-trig-pair e))))
         (e1 (if p (expand p) e)))
    (int-exp-ahyp (int-pre-algebraic (int-trig-sumexp e1)))))
; MIT.FAST: sin/cos от суммы (≥ 2 нечисловых слагаемых) раскрываются по формулам сложения, если после упрощения выражение короче:
; sin(x + sin x) − sin(x − sin x) = 2·cos x·sin(sin x). Тождества точные; при выигрыше в размере — иначе выражение не меняется.
(define (int-trig-sumexp-term t) (and (op-expr? t) (member? (car t) '(sin cos)) (= (length t) 2)
                                      (op-expr? (cadr t)) (equal? (car (cadr t)) '+)
                                      (>= (length (filter (lambda (s) (not (number? s))) (cdr (cadr t)))) 2)))
(define (int-trig-sumexp-has? e)
  (and (op-expr? e) (or (int-trig-sumexp-term e) (any? int-trig-sumexp-has? (cdr e)))))
; sin/cos с учётом чётности: sin(−u) = −sin u, cos(−u) = cos u (простое упрощение этого не делает для составного u)
(define (int-sc h a)
  (if (and (op-expr? a) (equal? (car a) '*) (> (length a) 2) (number? (cadr a)) (< (cadr a) 0))
      (let ((pos (if (= (cadr a) -1)
                     (if (= (length a) 3) (caddr a) (cons '* (cddr a)))
                     (cons '* (cons (- (cadr a)) (cddr a))))))
        (if (equal? h 'sin) (list '* -1 (list 'sin pos)) (list 'cos pos)))
      (list h a)))
(define (int-trig-sumexp-1 h terms)   ; h ∈ sin|cos, terms — слагаемые аргумента
  (if (null? (cdr terms))
      (int-sc h (car terms))
      (let* ((a (car terms)) (b (if (null? (cddr terms)) (cadr terms) (cons '+ (cdr terms)))))
        (if (equal? h 'sin)
            (list '+ (list '* (int-sc 'sin a) (int-trig-sumexp-1 'cos (list b)))
                  (list '* (int-sc 'cos a) (int-trig-sumexp-1 'sin (list b))))
            (list '+ (list '* (int-sc 'cos a) (int-trig-sumexp-1 'cos (list b)))
                  (list '* -1 (int-sc 'sin a) (int-trig-sumexp-1 'sin (list b))))))))
(define (int-trig-sumexp-tree e)
  (cond ((not (op-expr? e)) e)
        ((int-trig-sumexp-term e)
         (int-trig-sumexp-tree (int-trig-sumexp-1 (car e) (cdr (cadr e)))))
        (else (cons (car e) (map int-trig-sumexp-tree (cdr e))))))
(define (int-trig-sumexp e)
  (if (not (int-trig-sumexp-has? e))
      e
      (let ((s (int-guard (lambda () (simplify (int-trig-sumexp-tree e))))))
        (if (and s (< (int-size s) (int-size e))) s e))))
; MIT.FAST: sin/cos от обратной тригонометрической и binomial(n, k) — алгебраические формы (см. int-invtrig-algebraic); стоит в
; int-pre-trig, потому что запасной Rubi получает именно (int-pre-trig f), а не int-norm
(define (int-pre-algebraic e)
  (if (op-expr? e)
      (let* ((h (car e)) (args (map int-pre-algebraic (cdr e))))
        (cond ((and (member? h '(sin cos)) (= (length args) 1) (int-invtrig-algebraic h (car args)))
               (int-invtrig-algebraic h (car args)))
              ((and (equal? h 'binomial) (= (length args) 2) (integer? (cadr args)) (<= 0 (cadr args) 40) (not (number? (car args))))
               (int-binomial-poly (car args) (cadr args)))
              (else (cons h args))))
      e))
; INT.GAPS.2: e^(n·acoth u) = ((u+1)/(u−1))^(n/2), e^(n·atanh u) = ((1+u)/(1−u))^(n/2) при чётном целом n — рациональная
; функция (верно на области определения: |u| > 1 для acoth, |u| < 1 для atanh); нечётные n каскад уже берёт — не трогаем
(define (int-exp-ahyp e)
  (cond ((not (op-expr? e)) e)
        ((and (equal? (car e) 'exp) (= (length e) 2) (int-ahyp-even (cadr e))) (int-ahyp-even (cadr e)))
        (else (cons (car e) (map int-exp-ahyp (cdr e))))))
(define (int-ahyp-even a)
  (let* ((parts (cond ((and (op-expr? a) (equal? (car a) '*) (= (length a) 3) (integer? (cadr a))) (list (cadr a) (caddr a)))
                      (else (list 1 a))))
         (n (car parts)) (h (cadr parts)))
    (and (integer? n) (even? n) (op-expr? h) (= (length h) 2) (member? (car h) '(acoth atanh))
         (let ((u (cadr h)))
           (list '^ (if (equal? (car h) 'acoth)
                        (list '* (list '+ u 1) (list '^ (list '+ u -1) -1))
                        (list '* (list '+ 1 u) (list '^ (list '+ 1 (list '* -1 u)) -1)))
                 (quotient n 2))))))
; INT.HEUR.3: e^(n·g(u)) → алгебраическое для обратных гиперболических g, ТОЛЬКО тождествами, верными на всей области определения g:
;   e^(asinh u) = u + √(1+u²)           (все u; √ — положительный корень)
;   e^(acosh u) = u + √(u−1)·√(u+1)     (u ≥ 1: область acosh)
;   e^(acsch u) = 1/u + √(1+1/u²)       (u ≠ 0; НЕ √(1+u²)/u: при u < 0 знак другой)
;   e^(asech u) = (1 + √(1−u²))/u       (0 < u ≤ 1: область asech, u > 0, поэтому √(1/u²−1) = √(1−u²)/u)
;   e^(n·atanh u) = ((1+u)/(1−u))^(n/2), e^(n·acoth u) = ((u+1)/(u−1))^(n/2)  (дробь > 0 на области: |u| < 1, |u| > 1)
; n — целое (любое; для atanh/acoth и нечётное: в отличие от int-exp-ahyp, оставленного для int-pre-trig).
(define (int-ahyp-full a)
  (let* ((parts (cond ((and (op-expr? a) (equal? (car a) '*) (= (length a) 3) (integer? (cadr a))) (list (cadr a) (caddr a)))
                      (else (list 1 a))))
         (n (car parts)) (h (cadr parts)))
    (and (integer? n) (not (= n 0)) (op-expr? h) (= (length h) 2)
         (member? (car h) '(asinh acosh acsch asech atanh acoth))
         (let ((u (cadr h)) (hd (car h)))
           (cond ((equal? hd 'asinh) (list '^ (list '+ u (list '^ (list '+ 1 (list '^ u 2)) 1/2)) n))
                 ((equal? hd 'acosh) (list '^ (list '+ u (list '* (list '^ (list '+ u -1) 1/2) (list '^ (list '+ u 1) 1/2))) n))
                 ((equal? hd 'acsch) (list '^ (list '+ (list '^ u -1) (list '^ (list '+ 1 (list '^ u -2)) 1/2)) n))
                 ((equal? hd 'asech) (list '^ (list '* (list '^ u -1) (list '+ 1 (list '^ (list '+ 1 (list '* -1 (list '^ u 2))) 1/2))) n))
                 ((equal? hd 'atanh) (list '^ (list '* (list '+ 1 u) (list '^ (list '+ 1 (list '* -1 u)) -1)) (/ n 2)))
                 (else (list '^ (list '* (list '+ u 1) (list '^ (list '+ u -1) -1)) (/ n 2))))))))
(define (int-exp-ahyp-full e)
  (cond ((not (op-expr? e)) e)
        ((and (equal? (car e) 'exp) (= (length e) 2) (int-ahyp-full (cadr e))) (int-ahyp-full (cadr e)))
        (else (cons (car e) (map int-exp-ahyp-full (cdr e))))))
(define (int-go-conj n x d)
  (let ((cj (int-guard (lambda () (int-conj-split n x)))))
    (and cj
         (let* ((nm (car cj)) (A (cadr cj)) (B (caddr cj)) (R (nth cj 3))
                (s (list '^ R 1/2))
                (den (expand (list '+ (list '^ A 2) (list '* -1 (list '^ B 2) R)))))
           (and (not (equal? den 0)) (not (contains-sym? den 'sqrt)) (not (x-free? den x))
                (with-step ('int-rewrite "Домножение на сопряжённое: знаменатель без корня" (int-form n x) :after int-p)
                  (int-go (expand (list '* nm (list '+ A (list '* -1 B s)) (list '^ den -1))) x (+ d 1))))))))
(define (int-go-rewritten n x) (int-go-conj n x 0))
