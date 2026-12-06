; lib/lean/rel.lisp — генератор связей (rels) и коэффициентов для ядра Qedra (шаг LEAN.KERNEL.3).
;
; Корень s = (sqrt u) даёт связь s² = u. Обе стороны тождества «D F = f» переписываются в символы
; a1…an, разность умножается на произведение корней (сомножитель s снимает s⁻¹), после `expand`
; получается многочлен, и коэффициенты разложения по связям ищет `ideal-certificate`
; (lib/groebner.lisp, проверяет равенство заново через expand).
;
; Ограничения текущей версии (осознанно узкие): корни только `sqrt`; множитель — по одному на корень;
; коэффициенты должны быть константами. Всё остальное — (unsupported причина).
;
; Имена параметров: во входах снимка r152 постоянная `E` переименована в `e1`, а ответы остались
; с `e`; `lean-rel-unify-params` заменяет во входе `e1` на `e` (тот же параметр) — иначе стороны
; расходятся по имени атома и проверка не может сойтись.
(module lean-rel
  (export lean-rel-radicands lean-rel-certificate lean-rel-lean lean-rel-kernel))

; Корень: (sqrt u) → u; (^ u 1/2) → u (та же запись корня в ответах CAS); иначе #f.
(define (lean-rel-root e)
  (cond ((and (pair? e) (equal? (car e) 'sqrt) (pair? (cdr e)) (null? (cddr e)))
         (cadr e))
        ((and (pair? e) (equal? (car e) '^) (= (length e) 3) (equal? (caddr e) 1/2))
         (cadr e))
        (else #f)))

; Равенство подкоренных выражений с точностью до раскрытия (формы CAS и производной расходятся).
(define (lean-rel-same? a b)
  (equal? (expand (list '- a b)) 0))

; Подкоренные выражения u всех корней в e (без повторов, порядок появления).
(define (lean-rel-radicands e)
  (cond ((not (pair? e)) '())
        ((lean-rel-root e)
         (cons (lean-rel-root e) (lean-rel-radicands-list (cdr e))))
        (else (lean-rel-radicands-list e))))

(define (lean-rel-radicands-list l)
  (if (null? l)
      '()
      (lean-rel-add-unique (lean-rel-radicands (car l)) (lean-rel-radicands-list (cdr l)))))

(define (lean-rel-add-unique as acc)
  (cond ((null? as) acc)
        ((lean-rel-in? (car as) acc) (lean-rel-add-unique (cdr as) acc))
        (else (lean-rel-add-unique (cdr as) (cons (car as) acc)))))

(define (lean-rel-in? x l)
  (cond ((null? l) #f)
        ((lean-rel-same? x (car l)) #t)
        (else (lean-rel-in? x (cdr l)))))

; Замена каждого корня (sqrt u) на символ из syms (по индексу u в atoms).
(define (lean-rel-subst e atoms syms)
  (cond ((not (pair? e)) e)
        ((lean-rel-root e)
         (lean-rel-sym-for (lean-rel-root e) atoms syms))
        (else (map (lambda (x) (lean-rel-subst x atoms syms)) e))))

(define (lean-rel-sym-for u atoms syms)
  (cond ((null? atoms) (list 'sqrt u))
        ((lean-rel-same? (car atoms) u) (car syms))
        (else (lean-rel-sym-for u (cdr atoms) (cdr syms)))))

; Равенство подкоренных выражений с точностью до раскрытия (формы CAS и производной расходятся).
(define (lean-rel-same? a b)
  (equal? (expand (list '- a b)) 0))

; Символы a1 … an (обратный порядок не важен, но индексы должны совпадать с atoms).
(define (lean-rel-syms n)
  (if (= n 0)
      '()
      (cons (string->symbol (string-append "a" (to-string n))) (lean-rel-syms (- n 1)))))

(define (lean-rel-product l)
  (cond ((null? l) 1)
        ((null? (cdr l)) (car l))
        (else (list '* (car l) (lean-rel-product (cdr l))))))

; Осталась ли в выражении отрицательная степень одного из символов syms.
(define (lean-rel-neg-power? e syms)
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) '^) (= (length e) 3) (member? (cadr e) syms)
              (number? (caddr e)) (< (caddr e) 0))
         #t)
        (else (lean-rel-neg-power-list? e syms))))

(define (lean-rel-neg-power-list? l syms)
  (cond ((null? l) #f)
        ((lean-rel-neg-power? (car l) syms) #t)
        (else (lean-rel-neg-power-list? (cdr l) syms))))

; Уравнения связей: для корня u (символ a) — разность (a^2 − u').
(define (lean-rel-equations atoms syms)
  (if (null? atoms)
      '()
      (cons (list '- (list '^ (car syms) 2) (lean-rel-subst (car atoms) atoms syms))
            (lean-rel-equations (cdr atoms) (cdr syms)))))

; (lean-rel-certificate F f var) → (atoms syms mult cofs) или (unsupported причина).
(define (lean-rel-certificate F f var)
  (let* ((d (diff var F))
         (atoms (reverse (lean-rel-radicands-list (list d f))))
         (syms (reverse (lean-rel-syms (length atoms))))
         (d2 (lean-rel-subst d atoms syms))
         (f2 (lean-rel-subst f atoms syms))
         (vars (cons var syms))
         (mult (lean-rel-product syms))
         (scaled (expand (list '* mult (list '- d2 f2)))))
    (if (lean-rel-neg-power? scaled vars)
        (list 'unsupported "остались отрицательные степени после умножения на корни")
        (if (lean-rel-bad-power? scaled)
            (list 'unsupported "дробная степень вне корня")
            (let* ((gs (lean-rel-equations atoms syms))
                   (cofs (ideal-certificate scaled gs vars)))
              (if cofs
                  (list atoms syms mult cofs)
                  (list 'unsupported "разложение по связям не найдено")))))))

; Есть ли степень с нецелым показателем (её наш Poly выразить не может).
(define (lean-rel-bad-power? e)
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e))
              (not (= (floor (caddr e)) (caddr e))))
         #t)
        (else (lean-rel-bad-power-list? e))))

(define (lean-rel-bad-power-list? l)
  (cond ((null? l) #f)
        ((lean-rel-bad-power? (car l)) #t)
        (else (lean-rel-bad-power-list? (cdr l)))))

; ---------- печать тройки как литерала Lean ----------

(define (lean-rel-atom-text u var atoms syms)
  (string-append "(.sqrt " (lean-rel-aexpr u var atoms syms) ")"))

; Атом монома. Ветка на переменную стоит первой: при пустом списке символом
; (печать радиканды без замены корней) прежний порядок возвращал #f на `x`,
; и полином печатался как `(#f, 2)`.
(define (lean-rel-atom-expr e var atoms syms)
  (cond ((equal? e var) "(.var 0)")
        ((null? syms) #f)
        ((equal? e (car syms)) (lean-rel-atom-text (car atoms) var atoms syms))
        (else (lean-rel-atom-expr e var (cdr atoms) (cdr syms)))))

(define (lean-rel-mul-chain l var atoms syms)
  (cond ((null? (cdr l)) (lean-rel-aexpr (car l) var atoms syms))
        (else (string-append "(.mul " (lean-rel-aexpr (car l) var atoms syms) " "
                             (lean-rel-mul-chain (cdr l) var atoms syms) ")"))))

; Дробь печатается со скобками и аскрипцией: без них Lean читает `.lit 1/2`
; как деление всего терма `.lit 1` на 2 и не выводит тип `.lit`. То же с отрицательным
; целым: `.lit -1` — это `Neg.neg 1`, и тип `.lit` не выводится.
(define (lean-rel-lit e)
  (if (and (integer? e) (>= e 0))
      (string-append "(.lit " (to-string e) ")")
      (string-append "(.lit (" (to-string e) " : ℚ))")))

; ---------- параметры ответа ----------

; Свободные буквы ответа (a, b, c, …) — это параметры, а не переменная интегрирования.
; Ядро переменных не различает (все .var i равноправны), поэтому параметр печатается
; .var 1, .var 2, …; производная по .var 0 параметр не трогает, а Poly видит его атомом.
; Порядок — по первому появлению в ответе и подынтегральном выражении.
(define lean-rel-param-list '())

; Служебные символы, которые параметрами не считаются (%i, inf, unknown).
(define (lean-rel-param-skip? s)
  (or (equal? s 'inf) (equal? s 'unknown) (equal? s 'pi)
      (string-contains? (symbol->string s) "%")))

(define (lean-rel-params-of e var acc)
  (cond ((null? e) acc)
        ; у пары голова — имя функции (sin, ^, sqrt, …), параметрами считаются только аргументы
        ((pair? e) (lean-rel-params-of-list (cdr e) var acc))
        ((not (symbol? e)) acc)
        ((equal? e var) acc)
        ((lean-rel-param-skip? e) acc)
        ((member? e acc) acc)
        (else (append acc (list e)))))

(define (lean-rel-params-of-list l var acc)
  (if (null? l)
      acc
      (lean-rel-params-of-list (cdr l) var (lean-rel-params-of (car l) var acc))))

(define (lean-rel-set-params F f var)
  (set! lean-rel-param-list
        (lean-rel-params-of f var (lean-rel-params-of F var '()))))

; ---------- имена параметров (дефект снимка: `e1` во входе, `e` в ответе) ----------

; Встречается ли символ `s` в выражении (головы форм тоже просматриваются — нужен только факт).
(define (lean-rel-has-sym? s e)
  (cond ((null? e) #f)
        ((pair? e) (or (lean-rel-has-sym? s (car e)) (lean-rel-has-sym? s (cdr e))))
        (else (equal? s e))))

; Замена символа `from` на `to` по всему выражению.
(define (lean-rel-rename-sym e from to)
  (cond ((pair? e) (cons (lean-rel-rename-sym (car e) from to)
                         (lean-rel-rename-sym (cdr e) from to)))
        ((equal? e from) to)
        (else e)))

; Унификация имён: снимок r152 переименовал постоянную `E` во входах в `e1`, а ответы остались
; с `e`; ядро различает параметры по имени, поэтому `D F = f` с `e1` против `e` не сходится
; никогда. Правило узкое и явное: если в ответе есть `e`, во входе — `e1`, а `e` во входе
; не встречается, то `e1` во входе — тот же параметр, и он заменяется на `e`.
(define (lean-rel-unify-params F f)
  (if (and (lean-rel-has-sym? 'e1 f) (not (lean-rel-has-sym? 'e f)) (lean-rel-has-sym? 'e F))
      (lean-rel-rename-sym f 'e1 'e)
      f))

(define (lean-rel-param-index s l n)
  (cond ((null? l) 0)
        ((equal? (car l) s) n)
        (else (lean-rel-param-index s (cdr l) (+ n 1)))))

; Числовое значение показателя степени. Ответ КАС печатает отрицательную степень как
; `(- 0 1/3)`, поэтому разность двух чисел тоже считается числом.
(define (lean-rel-num-value e)
  (cond ((number? e) e)
        ((and (pair? e) (equal? (car e) '-) (= (length e) 3)
              (number? (cadr e)) (number? (caddr e)))
         (- (cadr e) (caddr e)))
        (else #f)))

; Свёртка n-арного деления: (/ a b c) = (/ (/ a b) c). CAS печатает `1/2/ln(5x)`,
; а грамматика ядра знает только двуместное деление.
(define (lean-rel-div-fold e)
  (cond ((<= (length e) 3) e)
        (else (list '/ (lean-rel-div-fold (reverse (cdr (reverse e))))
                    (car (reverse e))))))

; То же для вычитания: CAS печатает `a - b - c` как (- a b c).
(define (lean-rel-sub-fold e)
  (cond ((<= (length e) 3) e)
        (else (list '- (lean-rel-sub-fold (reverse (cdr (reverse e))))
                    (car (reverse e))))))

; Знаменатель рационального показателя — из печати «p/q» (числитель сокращён, q > 0).
(define (lean-rel-rat-den r)
  (let* ((s (to-string r))
         (i (string-index s "/")))
    (if i (string->number (substring s (+ i 1) (string-length s))) 1)))

; Степень с неотрицательным целым показателем как текст («(.lit 1)» при 0).
(define (lean-rel-pow-text u k)
  (cond ((<= k 0) "(.lit 1)")
        ((= k 1) u)
        (else (string-append "(.powNat " u " " (to-string k) ")"))))

; Канонический вид аргумента `exp`/`log`: одна и та же рациональная функция должна печататься
; одинаково с обеих сторон, иначе ядро видит два разных атома (`exp (x+8x)` против `exp (9x)`).
; `together` сводит к общей дроби, числитель и знаменатель раскрываются; если знаменатель 1 —
; остаётся многочлен. Не рациональное выражение (тригонометрия, корни) не ломается: `together`
; считает такие подвыражения атомами.
(define (lean-rel-canon-arg e)
  (try
    (let* ((r (together e))
           (n (simplify (expand (numer r))))
           (d (simplify (expand (denom r)))))
      (if (and (number? d) (equal? d 1)) n (list '/ n d)))
    (lambda (err) e)))

; Разложение x^(p/q) = (x^(1/q))^p. Ядро тогда видит ОДИН атом (sqrt или rpow 1/q),
; а Poly складывает степени сам; тождество верно при 0 < x, и это же условие
; несут вложенные .sqrt/.rpow (Conds). Отрицательный показатель — обратная величина.
(define (lean-rel-rpow-text e r var atoms syms)
  (let* ((u (lean-rel-aexpr e var atoms syms))
         (q (lean-rel-rat-den r))
         (p (* r q))
         (neg (< p 0))
         (pa (if neg (- p) p))
         (pos (cond ((= q 1) (lean-rel-pow-text u pa))
                    ((= q 2)
                     (if (= (floor (/ pa 2)) (/ pa 2))
                         (lean-rel-pow-text u (/ pa 2))
                         (string-append "(.mul " (lean-rel-pow-text u (/ (- pa 1) 2))
                                        " (.sqrt " u "))")))
                    (else
                     (lean-rel-pow-text
                       (string-append "(.rpow " u " (" (to-string (/ 1 q)) " : ℚ))") pa)))))
    (if neg (string-append "(.div (.lit 1) " pos ")") pos)))

(define (lean-rel-aexpr e var atoms syms)
  (cond ((number? e) (lean-rel-lit e))
        ((equal? e var) "(.var 0)")
        ; π — константа ядра (шаг LEAN.ERFI): нужна и как голова ответа, и в производной erfi.
        ((equal? e 'pi) "(.pi)")
        ; Свободный параметр ответа (a, b, c, …): ядро печатает его отдельной переменной
        ; (.var 1), (.var 2), …; интегрирование идёт по (.var 0), поэтому производная
        ; по параметру равна нулю, а полиномиальная проверка видит его как атом.
        ((and (symbol? e) (member? e lean-rel-param-list))
         (string-append "(.var " (to-string (lean-rel-param-index e lean-rel-param-list 1)) ")"))
        ((lean-rel-atom-expr e var atoms syms)
         (lean-rel-atom-expr e var atoms syms))
        ((not (pair? e)) "(.unsupported)")
        ((and (equal? (car e) '+) (> (length e) 3))
         (string-append "(.add " (lean-rel-aexpr (cadr e) var atoms syms) " "
                        (lean-rel-aexpr (cons '+ (cddr e)) var atoms syms) ")"))
        ((and (equal? (car e) '+) (= (length e) 3))
         (string-append "(.add " (lean-rel-aexpr (cadr e) var atoms syms) " "
                        (lean-rel-aexpr (caddr e) var atoms syms) ")"))
        ((and (equal? (car e) '-) (= (length e) 3))
         (string-append "(.sub " (lean-rel-aexpr (cadr e) var atoms syms) " "
                        (lean-rel-aexpr (caddr e) var atoms syms) ")"))
        ((and (equal? (car e) '-) (= (length e) 2))
         (string-append "(.sub (.lit 0) " (lean-rel-aexpr (cadr e) var atoms syms) ")"))
        ; n-арное вычитание: (- a b c) → (- (- a b) c)
        ((and (equal? (car e) '-) (> (length e) 3))
         (lean-rel-aexpr (lean-rel-sub-fold e) var atoms syms))
        ((and (equal? (car e) '*) (> (length e) 2))
         (lean-rel-mul-chain (cdr e) var atoms syms))
        ((and (equal? (car e) '/) (= (length e) 3))
         (string-append "(.div " (lean-rel-aexpr (cadr e) var atoms syms) " "
                        (lean-rel-aexpr (caddr e) var atoms syms) ")"))
        ; n-арное деление: (/ a b c) → (/ (/ a b) c)
        ((and (equal? (car e) '/) (> (length e) 3))
         (lean-rel-aexpr (lean-rel-div-fold e) var atoms syms))
        ; корень, записанный степенью 1/2, печатается как .sqrt
        ((and (equal? (car e) '^) (= (length e) 3) (equal? (caddr e) 1/2))
         (string-append "(.sqrt " (lean-rel-aexpr (cadr e) var atoms syms) ")"))
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e))
              (= (floor (caddr e)) (caddr e)) (>= (caddr e) 0))
         (string-append "(.powNat " (lean-rel-aexpr (cadr e) var atoms syms) " "
                        (to-string (caddr e)) ")"))
        ; целый показатель (в том числе `(- 0 1)`): x^(−n) = 1/x^n
        ((and (equal? (car e) '^) (= (length e) 3) (lean-rel-num-value (caddr e))
              (= (floor (lean-rel-num-value (caddr e))) (lean-rel-num-value (caddr e))))
         (let ((n (lean-rel-num-value (caddr e)))
               (u (lean-rel-aexpr (cadr e) var atoms syms)))
           (if (>= n 0)
               (string-append "(.powNat " u " " (to-string n) ")")
               (string-append "(.div (.lit 1) (.powNat " u " " (to-string (- n)) "))"))))
        ; дробный показатель: x^(p/q) раскладывается на целую степень и корень —
        ; yadro тогда видит ОДИН атом (sqrt или rpow 1/q), а Poly сам складывает степени.
        ; Тождество верно при 0 < x, и это же условие несёт вложенный sqrt/rpow.
        ; Радиканда печатается раскрытой: `(x−1)³` и `x³−3x²+3x−1` — один и тот же
        ; подкоренной многочлен, иначе в цели два разных корневых атома (шаг LEAN.EXPANDRAD).
        ((and (equal? (car e) '^) (= (length e) 3) (lean-rel-num-value (caddr e)))
         (lean-rel-rpow-text (expand (cadr e)) (lean-rel-num-value (caddr e)) var atoms syms))
        ((and (equal? (car e) 'sqrt) (= (length e) 2))
         (string-append "(.sqrt " (lean-rel-aexpr (expand (cadr e)) var atoms syms) ")"))
        ; Аргумент exp/log печатается КАК ЕСТЬ: `expand` здесь проверялся и откачен —
        ; он меняет печатную форму атома и ломает совпадение с формой из `diff`
        ; (терялись записи 597 и 8074 при выигрыше 3–4). Нормализацию аргументов
        ; надо делать в канонизаторе, а не в печати.
        ((and (equal? (car e) 'exp) (= (length e) 2))
         (string-append "(.exp " (lean-rel-aexpr (lean-rel-canon-arg (cadr e)) var atoms syms) ")"))
        ((and (equal? (car e) 'log) (= (length e) 2))
         (string-append "(.log " (lean-rel-aexpr (lean-rel-canon-arg (cadr e)) var atoms syms) ")"))
        ; `ln` — то же натуральный логарифм (diff даёт x^-1 у обоих), просто другая печатная форма
        ((and (equal? (car e) 'ln) (= (length e) 2))
         (string-append "(.log " (lean-rel-aexpr (lean-rel-canon-arg (cadr e)) var atoms syms) ")"))
        ((and (equal? (car e) 'sin) (= (length e) 2))
         (string-append "(.sin " (lean-rel-aexpr (cadr e) var atoms syms) ")"))
        ((and (equal? (car e) 'cos) (= (length e) 2))
         (string-append "(.cos " (lean-rel-aexpr (cadr e) var atoms syms) ")"))
        ; tan/cot — отношение sin/cos (в AExpr их нет; домен даёт Conds деления),
        ; coth — отношение cosh/sinh, а те уже раскрыты через exp.
        ((and (equal? (car e) 'tan) (= (length e) 2))
         (let ((u (lean-rel-aexpr (cadr e) var atoms syms)))
           (string-append "(.div (.sin " u ") (.cos " u "))")))
        ((and (equal? (car e) 'cot) (= (length e) 2))
         (let ((u (lean-rel-aexpr (cadr e) var atoms syms)))
           (string-append "(.div (.cos " u ") (.sin " u "))")))
        ((and (equal? (car e) 'coth) (= (length e) 2))
         (let ((u (lean-rel-aexpr (cadr e) var atoms syms)))
           (string-append "(.div (.mul (.lit (1/2 : ℚ)) (.add (.exp " u ") (.exp (.mul (.lit (-1 : ℚ)) "
                          u ")))) (.mul (.lit (1/2 : ℚ)) (.sub (.exp " u ") (.exp (.mul (.lit (-1 : ℚ)) " u ")))))")))
        ; обратные тригонометрические: производные рациональны (atan) или содержат sqrt(1−u²)
        ((and (equal? (car e) 'atan) (= (length e) 2))
         (string-append "(.atan " (lean-rel-aexpr (cadr e) var atoms syms) ")"))
        ((and (equal? (car e) 'asin) (= (length e) 2))
         (string-append "(.asin " (lean-rel-aexpr (cadr e) var atoms syms) ")"))
        ((and (equal? (car e) 'acos) (= (length e) 2))
         (string-append "(.acos " (lean-rel-aexpr (cadr e) var atoms syms) ")"))
        ; acsc u = asin(1/u) — главные ветви совпадают при |u| ≥ 1; asin уже есть в AExpr.
        ((and (equal? (car e) 'acsc) (= (length e) 2))
         (string-append "(.asin (.div (.lit 1) " (lean-rel-aexpr (cadr e) var atoms syms) "))"))
        ; Мнимая функция ошибок: сертификат `hasDerivAt_erfi` (снимок specialintegrals,
        ; шаг LEAN.ERFI) — производная (2/√π)·exp(u²)·u′, множитель требует `.pi`.
        ((and (equal? (car e) 'erfi) (= (length e) 2))
         (string-append "(.erfi " (lean-rel-aexpr (cadr e) var atoms syms) ")"))
        ; Эллиптические интегралы Лежандра (шаг LEAN.ELLIPTIC.WIRE): ядро знает F
        ; с рациональным модулем — производная по амплитуде равна 1/Δ(φ,k); модуль-выражение
        ; потребовал бы дифференцирования по параметру (в сертификате нет).
        ((and (equal? (car e) 'elliptic-f) (= (length e) 3) (number? (caddr e)))
         (string-append "(.ellipticF " (lean-rel-aexpr (cadr e) var atoms syms) " ("
                        (to-string (caddr e)) " : ℚ))"))
        ; Обратные гиперболические через log: ядру не нужны новые конструкторы,
        ; производная сводится ratNorm'ом (проверено снимком .probe/invhyp-probe.lean).
        ; Это теряет условие |u| < 1 — оно уходит в Conds напечатанного выражения
        ; (0 < (1+u)/(1−u) равносильно |u| < 1), поэтому саундность сохраняется.
        ((and (equal? (car e) 'atanh) (= (length e) 2))
         (let ((u (lean-rel-aexpr (cadr e) var atoms syms)))
           (string-append "(.mul (.lit (1/2 : ℚ)) (.log (.div (.add (.lit 1) " u
                          ") (.sub (.lit 1) " u "))))")))
        ((and (equal? (car e) 'asinh) (= (length e) 2))
         (let ((u (lean-rel-aexpr (cadr e) var atoms syms)))
           (string-append "(.log (.add " u " (.sqrt (.add (.powNat " u " 2) (.lit 1)))))")))
        ((and (equal? (car e) 'acosh) (= (length e) 2))
         (let ((u (lean-rel-aexpr (cadr e) var atoms syms)))
           (string-append "(.log (.add " u " (.sqrt (.sub (.powNat " u " 2) (.lit 1)))))")))
        ; Гиперболические через exp: cosh u = (e^u + e^−u)/2, sinh u = (e^u − e^−u)/2,
        ; tanh u = sinh u / cosh u. Производные сводятся ratNorm'ом (снимок catalog6-kernel-checks).
        ((and (equal? (car e) 'cosh) (= (length e) 2))
         (let ((u (lean-rel-aexpr (cadr e) var atoms syms)))
           (string-append "(.mul (.lit (1/2 : ℚ)) (.add (.exp " u ") (.exp (.mul (.lit (-1 : ℚ)) " u "))))")))
        ((and (equal? (car e) 'sinh) (= (length e) 2))
         (let ((u (lean-rel-aexpr (cadr e) var atoms syms)))
           (string-append "(.mul (.lit (1/2 : ℚ)) (.sub (.exp " u ") (.exp (.mul (.lit (-1 : ℚ)) " u "))))")))
        ((and (equal? (car e) 'tanh) (= (length e) 2))
         (let ((u (lean-rel-aexpr (cadr e) var atoms syms)))
           (string-append "(.div (.sub (.exp " u ") (.exp (.mul (.lit (-1 : ℚ)) " u ")))"
                          " (.add (.exp " u ") (.exp (.mul (.lit (-1 : ℚ)) " u "))))")))
        (else "(.unsupported)")))

; Разложение выражения в сумму термов.
; `expand` даёт n-арный `+`; хвост из одного слагаемого — это `(+ x)` (длина 2),
; иначе последнее слагаемое попадало в разбор как «терм `(+ x)`» и печать ломалась.
(define (lean-rel-sum-terms e)
  (cond ((and (pair? e) (equal? (car e) '+) (> (length e) 2))
         (cons (cadr e) (lean-rel-sum-terms (cons '+ (cddr e)))))
        ((and (pair? e) (equal? (car e) '+) (= (length e) 2))
         (list (cadr e)))
        ((and (pair? e) (equal? (car e) '-) (= (length e) 3))
         (list (cadr e) (list '* -1 (caddr e))))
        ((and (pair? e) (equal? (car e) '-) (= (length e) 2))
         (list (list '* -1 (cadr e))))
        (else (list e))))

; Множитель терма → (символ . показатель) или #f.
(define (lean-rel-factor f)
  (cond ((and (pair? f) (equal? (car f) '^) (= (length f) 3) (number? (caddr f)))
         (cons (cadr f) (caddr f)))
        ; голый корневой узел — атом полинома связи (звено `s2^k = s1`), печатается как есть
        ((and (pair? f) (lean-rel-root-n f)) (cons f 1))
        ((not (pair? f)) (cons f 1))
        (else #f)))

(define (lean-rel-factors l coef mono)
  (cond ((null? l) (cons coef mono))
        ((number? (car l))
         (lean-rel-factors (cdr l) (* coef (car l)) mono))
        (else
         (let ((p (lean-rel-factor (car l))))
           (if p
               (lean-rel-factors (cdr l) coef (cons p mono))
               #f)))))

(define (lean-rel-term-text t var atoms syms)
  (let* ((pair (if (and (pair? t) (equal? (car t) '*))
                   (lean-rel-factors (cdr t) 1 '())
                   (if (number? t) (cons t '()) (lean-rel-factors (list t) 1 '())))))
    (if pair
        (string-append "(" (to-string (car pair)) ", ["
                       (lean-rel-mono-text (cdr pair) var atoms syms) "])")
        #f)))

(define (lean-rel-mono-text mono var atoms syms)
  (cond ((null? mono) "")
        ((null? (cdr mono))
         (string-append "(" (lean-rel-aexpr (car (car mono)) var atoms syms)
                        ", " (to-string (cdr (car mono))) ")"))
        (else
         (string-append "(" (lean-rel-aexpr (car (car mono)) var atoms syms)
                        ", " (to-string (cdr (car mono))) "), "
                        (lean-rel-mono-text (cdr mono) var atoms syms)))))

(define (lean-rel-poly-text e var atoms syms)
  (let ((terms (lean-rel-sum-terms (expand e))))
    (if (equal? terms (list 0))
        "[]"
        (string-append "["
                       (lean-rel-terms-text terms var atoms syms) "]"))))

(define (lean-rel-terms-text terms var atoms syms)
  (let ((t (lean-rel-term-text (car terms) var atoms syms)))
    (cond ((null? (cdr terms)) (if t t "(.unsupported)"))
          (else (string-append (if t t "(.unsupported)") ", "
                               (lean-rel-terms-text (cdr terms) var atoms syms))))))

; Литерал тройки: множитель m и список (связь, коэффициент).
(define (lean-rel-lean F f var)
  (let ((r (lean-rel-certificate F f var)))
    (if (equal? (car r) 'unsupported)
        (string-append "(unsupported " (cadr r) ")")
        (let* ((atoms (car r))
               (syms (cadr r))
               (mult (caddr r))
               (cofs (cadddr r)))
          (string-append
            "m := " (lean-rel-poly-text mult var atoms syms) "\n"
            "ws := [" (lean-rel-rel-list atoms syms cofs var) "]")))))

(define (lean-rel-rel-list atoms syms cofs var)
  (if (null? atoms)
      ""
      (string-append
        "({ lhs := .powNat " (lean-rel-atom-text (car atoms) var atoms syms) " 2, rhs := "
        (lean-rel-aexpr (car atoms) var atoms syms) " }, "
        (lean-rel-poly-text (car cofs) var atoms syms) ")"
        (if (null? (cdr atoms)) "" ", ")
        (lean-rel-rel-list (cdr atoms) (cdr syms) (cdr cofs) var))))

; ---------- полный сертификат ядра (для пилота) ----------

; Есть ли подстрока (в диалекте нет string-search — идём по позициям).
(define (lean-rel-has? s pat i)
  (cond ((> (+ i (string-length pat)) (string-length s)) #f)
        ((equal? (substring s i (+ i (string-length pat))) pat) #t)
        (else (lean-rel-has? s pat (+ i 1)))))

; ---------- связи по корням для редукции s² → P (шаг LEAN.KERNEL.17) ----------

; Все корневые подвыражения e как есть (без дедупликации и без expand): печатная форма
; атома должна совпасть с той, что стоит в выражении, иначе редукция его не найдёт.
(define (lean-rel-roots e)
  (cond ((not (pair? e)) '())
        ((lean-rel-root-n e) (cons e (lean-rel-roots-list (cdr e))))
        (else (lean-rel-roots-list e))))

(define (lean-rel-roots-list l)
  (cond ((null? l) '())
        ((not (pair? (car l))) (lean-rel-roots-list (cdr l)))
        (else (lean-rel-append (lean-rel-roots (car l)) (lean-rel-roots-list (cdr l))))))

(define (lean-rel-append a b)
  (if (null? a) b (cons (car a) (lean-rel-append (cdr a) b))))

(define (lean-rel-append-unique a b)
  (cond ((null? b) a)
        ((member? (car b) a) (lean-rel-append-unique a (cdr b)))
        (else (lean-rel-append-unique (lean-rel-append a (list (car b))) (cdr b)))))

; ---------- корни общего показателя s^n = P (шаг LEAN.RELN/RPOWATOM) ----------

; Корень и его показатель: (cons u n) для (sqrt u)/(^ u 1/2) — n = 2, и для (^ u p/q)
; с q ≥ 2 — n = q (атом печатается как (.rpow u (1/q))). Иначе #f.
(define (lean-rel-root-n e)
  (cond ((and (pair? e) (equal? (car e) 'sqrt) (pair? (cdr e)) (null? (cddr e)))
         (cons (cadr e) 2))
        ((and (pair? e) (equal? (car e) '^) (= (length e) 3))
         (let ((v (lean-rel-num-value (caddr e))))
           (if v
               (let ((den (lean-rel-rat-den (if (< v 0) (- v) v))))
                 (if (>= den 2) (cons (cadr e) den) #f))
               #f)))
        (else #f)))

; Есть ли среди корней показатель > 2 (тогда печатается связь общего вида).
(define (lean-rel-any-big? es)
  (cond ((null? es) #f)
        (else (let ((rn (lean-rel-root-n (car es))))
                (if (and rn (> (cdr rn) 2)) #t (lean-rel-any-big? (cdr es)))))))

; Тройка «(атом, n, радиканда в форме Poly)» или #f, если радиканда не полином.
(define (lean-rel-pairN-text e var)
  (let ((rn (lean-rel-root-n e)))
    (if (and rn (lean-rel-poly-ok? (car rn) var))
        (let* ((u (car rn))
               (n (cdr rn))
               (ut (lean-rel-aexpr (expand u) var '() '()))
               (st (if (= n 2)
                       (string-append "(.sqrt " ut ")")
                       (string-append "(.rpow " ut " (1/" (to-string n) " : ℚ))")))
               (pt (lean-rel-poly-text u var '() '())))
          (if (or (lean-rel-has? st "unsupported" 0) (lean-rel-has? pt "unsupported" 0))
              #f
              (string-append "(" st ", " (to-string n) ", " pt ")")))
        #f)))

(define (lean-rel-pairsN-text es var acc)
  (cond ((null? es) acc)
        (else
         (let ((t (lean-rel-pairN-text (car es) var)))
           (if (or (not t) (member? t acc))
               (lean-rel-pairsN-text (cdr es) var acc)
               (lean-rel-pairsN-text (cdr es) var (cons t acc)))))))

; ---------- звенья между корнями одной радиканды (шаг LEAN.CHAIN) ----------

; Для каждого корня: (радиканда-текст показатель атом-текст). Радиканда раскрыта — так
(define (lean-rel-root-st ut n)
  (if (= n 2)
      (string-append "(.sqrt " ut ")")
      (string-append "(.rpow " ut " (1/" (to-string n) " : ℚ))")))

(define (lean-rel-root-info es var)
  (cond ((null? es) '())
        (else
         (let* ((rn (lean-rel-root-n (car es))))
           (cond ((not rn) (lean-rel-root-info (cdr es) var))
                 ((not (lean-rel-poly-ok? (car rn) var)) (lean-rel-root-info (cdr es) var))
                 (else
                  (let* ((u (expand (car rn)))
                         (ut (lean-rel-aexpr u var '() '()))
                         (n (cdr rn))
                         (st (lean-rel-root-st ut n)))
                    (if (or (lean-rel-has? ut "unsupported" 0)
                            (lean-rel-has? st "unsupported" 0))
                        (lean-rel-root-info (cdr es) var)
                        (cons (list ut n st) (lean-rel-root-info (cdr es) var))))))))))

(define (lean-rel-chain-one a b)
  (let* ((ua (car a)) (na (cadr a)) (sa (caddr a))
         (ub (car b)) (nb (cadr b)) (sb (caddr b)))
    (if (and (equal? ua ub) (> nb na) (= (floor (/ nb na)) (/ nb na)))
        (string-append "(" sb ", " (to-string (/ nb na)) ", [(1, [(" sa ", 1)])])")
        #f)))

(define (lean-rel-chain-row a info acc)
  (cond ((null? info) acc)
        (else
         (let ((t (lean-rel-chain-one a (car info))))
           (lean-rel-chain-row a (cdr info) (if t (cons t acc) acc))))))

(define (lean-rel-chain-list info)
  (cond ((null? info) '())
        (else (lean-rel-chain-row (car info) info (lean-rel-chain-list (cdr info))))))

; Годится ли радиканда в Poly ядра: только переменная задачи, числа и +, −, *, ^
; с целым неотрицательным показателем (деление и дробные степени дали бы знаменатель ≠ 1,
; и связь s² = P была бы ложной; прочие символы — параметры, их Poly ядра не знает).
(define (lean-rel-poly-ok? e var)
  (cond ((number? e) #t)
        ((equal? e var) #t)
        ; Параметр ответа (a, b, …) в радиканде — атом (.var k) ядра; связь s² = P
        ; остаётся верной при любых значениях параметров, поэтому допустим.
        ((and (symbol? e) (member? e lean-rel-param-list)) #t)
        ; Голый корневой узел — атом полинома связи (звено s2^k = s1, шаг LEAN.CHAIN):
        ; его радиканда должна быть полиномом.
        ((and (pair? e) (lean-rel-root-n e) (lean-rel-poly-ok? (car (lean-rel-root-n e)) var)) #t)
        ((not (pair? e)) #f)
        ((and (equal? (car e) '+) (> (length e) 2)) (lean-rel-poly-ok-list? (cdr e) var))
        ((and (equal? (car e) '+) (= (length e) 2)) (lean-rel-poly-ok-list? (cdr e) var))
        ((and (equal? (car e) '-) (= (length e) 3))
         (and (lean-rel-poly-ok? (cadr e) var) (lean-rel-poly-ok? (caddr e) var)))
        ((and (equal? (car e) '-) (= (length e) 2)) (lean-rel-poly-ok? (cadr e) var))
        ((and (equal? (car e) '*) (> (length e) 2)) (lean-rel-poly-ok-list? (cdr e) var))
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e))
              (= (floor (caddr e)) (caddr e)) (>= (caddr e) 0))
         (lean-rel-poly-ok? (cadr e) var))
        (else #f)))

(define (lean-rel-poly-ok-list? l var)
  (cond ((null? l) #t)
        ((lean-rel-poly-ok? (car l) var) (lean-rel-poly-ok-list? (cdr l) var))
        (else #f)))

; Пара «атом (.sqrt …), радиканда в форме Poly» или #f, если радиканда не полином.
(define (lean-rel-pair-text e var)
  (let ((u (lean-rel-root e)))
    (if (and u (lean-rel-poly-ok? u var))
        (let ((at (lean-rel-aexpr e var '() '()))
              (pt (lean-rel-poly-text u var '() '())))
          (if (or (lean-rel-has? at "unsupported" 0) (lean-rel-has? pt "unsupported" 0))
              #f
              (string-append "(" at ", " pt ")")))
        #f)))

; Связи для всех различных печатных форм корней (у одной радиканды их бывает две: `(- x² 1)`
; и `(+ -1 x²)` — `canon` ядра их не смешивает, поэтому нужны обе).
(define (lean-rel-pairs-text es var acc)
  (cond ((null? es) acc)
        (else
         (let ((t (lean-rel-pair-text (car es) var)))
           (if (or (not t) (member? t acc))
               (lean-rel-pairs-text (cdr es) var acc)
               (lean-rel-pairs-text (cdr es) var (cons t acc)))))))

(define (lean-rel-join strs)
  (cond ((null? strs) "")
        ((null? (cdr strs)) (car strs))
        (else (string-append (car strs) ", " (lean-rel-join (cdr strs))))))

; (lean-rel-kernel F f var) → строка проверки ядра:
;   без корней — `#eval checkIntegral F f 0` (равенство нормальных форм);
;   с корнями — `#eval checkIntegralRatRel [связи] 4 0 F f` (редукция s² → P в ядре);
; либо `unsupported: причина`, если выражение вне грамматики AExpr.
(define (lean-rel-kernel F f var)
  (let* ((f (lean-rel-unify-params F f))
         (dev (lean-rel-set-params F f var))
         (ft (lean-rel-aexpr F var '() '()))
         (gt (lean-rel-aexpr f var '() '()))
         (d (diff var F))
         ; Корни берём и из самого ответа: `diff` печатает радиканду в своей форме
         ; (`1 + (−2)x`), а в `F` она может стоять как `1 − 2x`; без связи для формы
         ; из `F` редукция такие атомы не трогает (шаг LEAN.RELSRC).
         (roots (lean-rel-append (lean-rel-roots F)
                  (lean-rel-append (lean-rel-roots d) (lean-rel-roots f))))
         (pairs (reverse (lean-rel-pairs-text roots var '())))
         (pairsN0 (reverse (lean-rel-pairsN-text roots var '())))
         (chains (lean-rel-chain-list (lean-rel-root-info roots var)))
         (pairsN (lean-rel-append-unique pairsN0 chains))
         (big (and (lean-rel-any-big? roots) (not (null? pairsN)))))
    (cond ((or (lean-rel-has? ft "unsupported" 0) (lean-rel-has? gt "unsupported" 0))
           "unsupported: выражение вне грамматики AExpr")
          ; Связи общего вида важнее: при корне степени 3/4 списка пар (n = 2) может не быть вовсе.
          ; Fuel 8: звенья `(u^(1/4))² = √u` открывают новые степени, одному проходу их не снять.
          (big
           (string-append "#eval checkIntegralRatRelN [" (lean-rel-join pairsN) "] 8 0 "
                          ft " " gt))
          ((null? pairs)
           (string-append "#eval checkIntegral " ft " " gt " 0"))
          (else
           (string-append "#eval checkIntegralRatRel [" (lean-rel-join pairs) "] 4 0 "
                          ft " " gt)))))

; (lean-rel-kernel-rel F f var) → сертификат по модулю связей (когда коэффициенты — многочлены).
(define (lean-rel-kernel-rel F f var)
  (set! lean-rel-param-list '())
  (let* ((f (lean-rel-unify-params F f))
         (r (lean-rel-certificate F f var)))
    (if (equal? (car r) 'unsupported)
        (string-append "unsupported: " (cadr r))
        (let* ((atoms (car r))
               (syms (cadr r))
               (mult (caddr r))
               (cofs (cadddr r))
               (ft (lean-rel-aexpr F var atoms syms))
               (gt (lean-rel-aexpr f var atoms syms)))
          (if (or (equal? ft "(.unsupported)") (equal? gt "(.unsupported)"))
              "unsupported: выражение вне грамматики AExpr"
              (string-append
                "#eval checkIntegralRelScale "
                (lean-rel-poly-text mult var atoms syms) " ["
                (lean-rel-rel-list atoms syms cofs var) "] "
                ft " " gt " 0"))))))


