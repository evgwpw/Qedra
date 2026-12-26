; risch/tower.lisp — построение башни exp-log по выражению: подшаг 21k.2
;
; Источники — Бронштейн, Symbolic Integration I, гл. 5 (башня exp-log, алгебраическая независимость, rischNormalize/expnosimp).
; Представление башни и rs-extend/rs-deriv — field.lisp.
;
; (rs-build-tower e x) → (башня выражение-в-θ таблица) или #f («не знаю», причина — в record-condition (risch-unknown …)).
;   таблица — список (θ исходное-выражение) для обратной подстановки (rs-back-subst e таблица).
;   Вход — каноническая форма (после simplify); головы + * ^ exp log, sinh/cosh/tanh (переписываются через exp).
;
; Алгоритм:
; 1. Предобработка (rs-prep): a^b с x в показателе (или с параметром в показателе) → exp(b·log a); (exp u)^c → exp(c·u);
;    sinh/cosh/tanh → через exp; корни и дробные степени от x, тригонометрия, прочие функции от x → «не знаю».
; 2. Ядра — все exp(·)/log(·), зависящие от x; порядок: глубина вложенности, затем «образующие» перегруппировки, log раньше
;    exp, затем размер. Ядра обрабатываются по порядку, аргумент переписывается через уже построенные уровни.
; 3. log u: u = c·∏pᵢ^mᵢ (factor-list числителя и знаменателя над ℚ[x, θ, параметры]); log u = log c + Σ mᵢ·log pᵢ, где
;    log pᵢ — аргумент η, если pᵢ = θ уровня exp η; θⱼ (+ константа), если pᵢ — аргумент уровня log с точностью до константы;
;    иначе новый уровень log pᵢ. Новый уровень трансцендентен: pᵢ неприводим и не специален (особый многочлен башни exp-log —
;    только сам θ экспоненты), поэтому D pᵢ/pᵢ имеет простой полюс, которого нет у производных остальных. log c (c ∈ ℚ>0) —
;    по простым множителям c (log 12 = 2 log 2 + log 3) — константы поля.
; 4. exp η: из суммы η выносятся константы (множитель exp(c)) и целые кратные log-уровней (множитель uⱼ^n); остаток r
;    проверяется структурной теоремой Риша: D r = Σ qⱼ·Dηⱼ (exp-уровни) + Σ qᵢ·Duᵢ/uᵢ (log-уровни) — линейная система над
;    константами (сравнение коэффициентов при мономах по x и θ, исключение Гаусса). Нет решения → новый уровень exp r.
;    Есть, все q рациональны: дробный q при log-уровне → алгебраическое расширение (exp(log x/2) = √x) → «не знаю»;
;    дробный q = n/d при exp-уровне ηⱼ → перезапуск с новой образующей exp(ηⱼ/d) (integer_powers, expnosimp):
;    exp(x) + exp(x/2) → θ = exp(x/2), exp x = θ². Целые q → exp η = exp(c)·∏θⱼ^qⱼ·∏uᵢ^qᵢ (exp(x+x²) = θ₁θ₂).
;    q с параметрами (exp(a·x) при уровне exp x) — параметры генерические: новый уровень + условие (risch-generic q).
; Отложено на подшаг 7: зависимости между константными ядрами (log 2 и log(1+√2)…, гипотеза Шануэля); вырождения параметров.

(module risch)

(define rs-max-restarts 6)                                           ; перегруппировок экспонент (integer_powers) на вызов
(define rs-max-levels 8)                                             ; бюджет высоты башни
(define rs-cur-input #f)                                             ; форма после rs-prep (перевод atanh/acoth в log)
(define rs-prep-log-used #f)                                         ; в текущем построении был перевод atanh/acoth

(define (rs-fail why detail) (raise (list 'rs-unknown why detail)))

; ---------- общие помощники ----------
(define (rs-thetas tw) (map car (rs-levels tw)))
(define (rs-vars tw) (cons (rs-tower-x tw) (rs-thetas tw)))
(define (rs-const? e tw) (not (any? (lambda (v) (contains-sym? e v)) (rs-vars tw))))
(define (rs-size e) (if (pair? e) (foldl + 1 (map rs-size (cdr e))) 1))

; (rs-field-const-sym? tw s) — про символ ДОКАЗАНО, что это константа поля Риша, а не параметр: θ-символ башни,
; константа ветви %bcN (rs-branch-defs) или каноническая exp-константа %ceN/%rsE. Нужен там, где «параметром»
; считается всё, чего нет в башне (условие risch-generic): константы поля параметрами не являются
; (4487: константа ветви %bc1 из log(c·x) попадала в Dη и давала мусорное условие (risch-generic (+ 1 %bc1 %t1))).
(define (rs-field-const-sym? tw s)
  (and (symbol? s)
       (or (member? s (rs-vars tw))
           (not (equal? (assoc s rs-branch-defs) #f))
           (not (equal? (rs-cnorm-def s) #f)))))
; (rs-field-const-expr? tw e) — в e нет параметров: все символы e — константы поля (см. rs-field-const-sym?)
(define (rs-field-const-expr? tw e)
  (not (any? (lambda (s) (not (rs-field-const-sym? tw s))) (variables e))))

; ---------- канонизация exp-констант (RISCH.BH.HU) ----------
; exp(2), exp(4), exp(e) в коэффициентах поля — отдельные атомы; together не видит связей exp(2)·exp(4) = exp(6),
; и общий множитель в Эрмите не сокращается (2626: r0², выражения росли до степени 12 и Эрмит шёл > 8 с).
; Каноним: exp(q + r) = E^q·exp(r), E — символ exp(1); exp(n·w) = exp(w)^n; exp(w) — свежий символ %ceN.
; Действует только на замкнутые константы (числа, E/%ceN, e, exp/log/степени/дроби от них; без x и %i);
; на выходе rs-run символы возвращаются к exp-формам (rs-out), наружу они не попадают.
(define rs-cnorm-E '%rsE)
(define rs-cnorm-n 0)
(define rs-cnorm-active #f)
(define rs-cnorm-table '())                                           ; ((аргумент-экспоненты . символ) …)
(set! constzero::cz-sym-env (cons (cons rs-cnorm-E (list 'exp 1)) constzero::cz-sym-env))
(define (rs-cnorm-reset!)
  (set! rs-cnorm-active #f) (set! rs-cnorm-table '()))               ; счётчик и env constzero не сбрасываются (кэш const-zero?)
(define (rs-cnorm-num? e) (or (integer? e) (equal? (type-of e) 'rational) (equal? (type-of e) 'algebraic)))
(define (rs-cnorm-const? e)
  (cond ((rs-cnorm-num? e) #t)
        ((symbol? e) (or (equal? e rs-cnorm-E) (equal? e 'e) (equal? e '%e) (assoc e (map cdr rs-cnorm-table))))
        ((pair? e) (and (member? (car e) '(+ * - / ^ exp log)) (every? rs-cnorm-const? (cdr e))))
        (else #f)))
(define (rs-cnorm-def s)                                              ; символ → аргумент exp или #f (E → 1)
  (cond ((equal? s rs-cnorm-E) 1)
        (else (let loop ((t rs-cnorm-table))
                (cond ((null? t) #f) ((equal? (cdr (car t)) s) (car (car t))) (else (loop (cdr t))))))))
(define (rs-cnorm-undo e)
  (cond ((symbol? e) (let ((w (rs-cnorm-def e))) (if w (list 'exp (rs-cnorm-undo w)) e)))
        ((pair? e) (cons (car e) (map rs-cnorm-undo (cdr e))))
        (else e)))
(define (rs-out e) (if rs-cnorm-active (rs-cnorm-undo e) e))
(define (rs-cnorm-atom w)                                             ; символ для exp(w)
  (let ((hit (assoc w rs-cnorm-table)))
    (if hit (cdr hit)
        (let ((s (string->symbol (string-append "%ce" (to-string rs-cnorm-n)))))
          (set! rs-cnorm-n (+ rs-cnorm-n 1))
          (set! rs-cnorm-table (cons (cons w s) rs-cnorm-table))
          (set! constzero::cz-sym-env (cons (cons s (list 'exp w)) constzero::cz-sym-env))
          s))))
(define rs-cnorm-limit 32)                                            ; больше — степень E заменяется атомом (скорость); см. rs-cnorm-dependent?
(define rs-cnorm-untrusted #f)                                        ; сертификат отклонён из-за зависимых атомов (rs-run повторит без атомов-степеней E)
(define (rs-cnorm-big-q? q)                                           ; большая степень символа E в together/НОД медленна
  (cond ((integer? q) (> (abs q) rs-cnorm-limit))
        ((equal? (type-of q) 'rational) (or (> (abs (numer q)) rs-cnorm-limit) (> (denom q) rs-cnorm-limit)))
        (else #f)))
; RISCH.FALSE.NE: атом exp(q) с числовым q = E^q — зависим от E и от других степеней E (E^40 = (E^20)²: 7647); вывод «неэлементарно»
; в поле с независимыми E, %ceN недоказуем — сертификат не выдаётся
(define (rs-cnorm-dependent?)
  (and rs-cnorm-active (any? (lambda (p) (rs-cnorm-num? (car p))) rs-cnorm-table)))
(define (rs-cnorm-epow q)
  (cond ((equal? q 0) 1)
        ((rs-cnorm-big-q? q) (rs-cnorm-atom q))
        ((equal? q 1) rs-cnorm-E)
        (else (list '^ rs-cnorm-E q))))
; t = n·w (n — число) → (n . w)
(define (rs-cnorm-num-split t)
  (cond ((rs-cnorm-num? t) (cons t 1))
        ((and (pair? t) (equal? (car t) '*))
         (let* ((fs (cdr t))
                (ns (filter rs-cnorm-num? fs))
                (os (filter (lambda (f) (not (rs-cnorm-num? f))) fs)))
           (if (null? os)
               (cons (foldl * 1 ns) 1)
               (cons (foldl * 1 ns) (if (= (length os) 1) (car os) (cons '* os))))))
        (else (cons 1 t))))
; exp(u): u — упрощённая замкнутая константа (без рационального слагаемого — вынесено выше)
; RISCH.FALSE.NE: слагаемое n·log v (n целое) → (v . n) или #f; exp(n·log v) = vⁿ — не новый атом (иначе exp(log K) = K,
; где K = e⁴·log(5/3), становился независимым от E символом: связь %ce = E⁴·log(5/3) терялась, и Риш доказывал
; «неэлементарность» в чужом поле — hebisch/6121)
(define (rs-cnorm-log-term t)
  (cond ((and (pair? t) (equal? (car t) 'log) (= (length t) 2)) (cons (cadr t) 1))
        ((and (pair? t) (equal? (car t) '*) (= (length t) 3) (integer? (cadr t))
              (pair? (caddr t)) (equal? (car (caddr t)) 'log) (= (length (caddr t)) 2))
         (cons (cadr (caddr t)) (cadr t)))
        (else #f)))
; exp(u): сначала раскрыть u (3·(−4 + 2 log K) — произведение, а не сумма: рациональная часть и log-слагаемые не видны),
; затем log-слагаемые → степени, остальное — прежний разбор
(define (rs-cnorm-exp-split u)
  (let* ((x (expand u))
         (ts0 (if (and (pair? x) (equal? (car x) '+)) (cdr x) (list x)))
         (lts (filter rs-cnorm-log-term ts0))
         (others (filter (lambda (t) (not (rs-cnorm-log-term t))) ts0)))
    (if (null? lts)
        (rs-cnorm-exp-split0 x)
        (let* ((base (if (null? others) 1
                         (rs-cnorm-exp-split0 (simplify (if (null? (cdr others)) (car others) (cons '+ others))))))
               (facs (map (lambda (p) (list '^ (rs-cnorm (car p)) (cdr p))) (map rs-cnorm-log-term lts)))
               (all (if (equal? base 1) facs (cons base facs))))
          (if (null? (cdr all)) (car all) (cons '* all))))))
(define (rs-cnorm-exp-split0 u)
  (let* ((ts (if (and (pair? u) (equal? (car u) '+)) (cdr u) (list u)))
         (ns (filter rs-cnorm-num? ts))
         (os (filter (lambda (t) (not (rs-cnorm-num? t))) ts))
         (q (foldl + 0 ns)))
    (if (null? os)
        (rs-cnorm-epow q)
        (let* ((rest (simplify (if (= (length os) 1) (car os) (cons '+ os)))))
          (if (rs-cnorm-num? rest)
              (rs-cnorm-epow (+ q rest))
              (let* ((ns2 (rs-cnorm-num-split rest)) (n (car ns2)) (w (cdr ns2))
                     (big (rs-cnorm-big-q? n))
                     (at (rs-cnorm-atom (if big rest w)))
                     (ap (if (or big (equal? n 1)) at (list '^ at n)))
                     (ep (rs-cnorm-epow q)))
                (cond ((equal? ep 1) ap) ((equal? ap 1) ep) (else (list '* ep ap)))))))))
(define (rs-cnorm-exp u)
  (let* ((us (simplify u)) (r (const-exp-simplify us)))
    (cond ((not (and (pair? r) (equal? (car r) 'exp) (= (length r) 2))) (rs-cnorm r))
          ((equal? (simplify (cadr r)) us) (rs-cnorm-exp-split us))
          (else (rs-cnorm-exp (cadr r))))))
; exp(u) для не-константы u: exp(2 + x) → E^2·exp(x) — та же нормальная форма, что у башни (rs-peel выносит
; константу показателя); иначе int-check в rs-conclude сравнивал бы exp(2+x) с E^2·exp(x)
(define (rs-cnorm-exp-arg u)
  (let* ((ts (if (and (pair? u) (equal? (car u) '+)) (cdr u) (list u)))
         (cs (filter rs-cnorm-const? ts))
         (rest (filter (lambda (t) (not (rs-cnorm-const? t))) ts)))
    (if (null? cs)
        (list 'exp u)
        (let ((cf (rs-cnorm-exp (simplify (if (null? (cdr cs)) (car cs) (cons '+ cs))))))
          (if (null? rest)
              cf
              (list '* cf (list 'exp (simplify (if (null? (cdr rest)) (car rest) (cons '+ rest))))))))))
(define (rs-cnorm e)
  (cond ((not rs-cnorm-active) e)
        ((not (pair? e)) e)
        (else
         (let ((h (car e)) (args (map rs-cnorm (cdr e))))
           (cond ((and (equal? h 'exp) (= (length args) 1) (rs-cnorm-const? (car args)))
                  (rs-cnorm-exp (car args)))
                 ((and (equal? h 'exp) (= (length args) 1))
                  (rs-cnorm-exp-arg (car args)))
                 (else (cons h args)))))))
(define (rs-member a l) (any? (lambda (b) (equal? a b)) l))
(define (rs-unique l)
  (cond ((null? l) l) ((rs-member (car l) (cdr l)) (rs-unique (cdr l))) (else (cons (car l) (rs-unique (cdr l))))))
(define (rs-level-of tw th) (assoc th (rs-levels tw)))               ; уровень с данным θ или #f
(define (rs-ratio a b) (rs-nf (list '* a (list '^ b -1))))

; ---------- 1. предобработка ----------
(define rs-trig-heads '(sin cos tan cot sec csc asin acos atan acot asec acsc asinh acosh atanh acoth asech acsch coth sech csch))

(define (rs-exp u) (list 'exp u))

; INT.UNINT.2b: atanh u = ½·log((1+u)/(1−u)), acoth u = ½·log((u+1)/(u−1)) (DLMF 4.37).
; Один log-уровень вместо двух: подынтегральная становится рациональной функцией от θ = log(…).
(define (rs-prep-log-atanh u)
  (set! rs-prep-log-used #t)
  (list '* 1/2 (list 'log (list '/ (list '+ 1 u) (list '- 1 u)))))
(define (rs-prep-log-acoth u)
  (set! rs-prep-log-used #t)
  (list '* 1/2 (list 'log (list '/ (list '+ u 1) (list '- u 1)))))

(define (rs-prep e x)
  (if (or (not (pair? e)) (not (contains-sym? e x)))
      e
      (let ((hidden (and (equal? (car e) 'exp) (= (length (cdr e)) 1)
                         (rs-exp-hidden-log (cadr e)))))
        (if hidden
            (rs-prep hidden x)
            (let ((h (car e)) (args (map (lambda (a) (rs-prep a x)) (cdr e))))
              (cond ((or (equal? h '+) (equal? h '*)) (cons h args))
                    ((and (or (equal? h 'exp) (equal? h 'log)) (= (length args) 1)) (list h (car args)))
                    ((equal? h 'ln) (list 'log (car args)))
                    ((and (equal? h 'atan) (= (length args) 1)) (list 'atan (car args)))      ; 21k.5′: примитивный уровень atan
                    ((and (equal? h 'tan) (= (length args) 1)) (list 'tan (car args)))        ; 21k″: tan появляется только из rs-trig-rewrite
                    ((equal? h '^) (rs-prep-pow (car args) (cadr args) x e))
                    ((equal? h 'sinh) (list '* 1/2 (list '+ (rs-exp (car args)) (list '* -1 (rs-exp (list '* -1 (car args)))))))
                    ((equal? h 'cosh) (list '* 1/2 (list '+ (rs-exp (car args)) (rs-exp (list '* -1 (car args))))))
                    ((equal? h 'tanh) (let ((t2 (rs-exp (list '* 2 (car args)))))
                                        (list '* (list '+ t2 -1) (list '^ (list '+ t2 1) -1))))
                    ; INT.UNINT.2b: обратные гиперболические — точно через логарифм (DLMF 4.37):
                    ; atanh u = ½·log((1+u)/(1−u)), acoth u = ½·log((u+1)/(u−1)). Башня видит обычный
                    ; log-уровень. Отличие от исходной функции на разрезах — локально постоянная ветвь,
                    ; поэтому производная log-формы равна производной atanh/acoth тождественно, и ответ
                    ; (в log-форме) проверяется int-check по ИСХОДНОЙ подынтегральной.
                    ((and (equal? h 'atanh) (= (length args) 1))
                     (rs-prep-log-atanh (car args)))
                    ((and (equal? h 'acoth) (= (length args) 1))
                     (rs-prep-log-acoth (car args)))
                    ((equal? h 'sqrt) (rs-fail "алгебраическое расширение (корень) — не в первой версии" e))
                    ((rs-member h rs-trig-heads) (rs-fail "тригонометрические и обратные функции — не в первой версии" e))
                    (else (rs-fail "функция вне башни exp-log" e))))))))

(define (rs-prep-pow b n x e)
  (cond ((and (pair? b) (equal? (car b) 'exp)) (rs-exp (list '* n (cadr b))))     ; (exp u)^n = exp(n·u)
        ((contains-sym? n x) (rs-exp (list '* n (list 'log b))))                  ; a^b → exp(b·log a)
        ((integer? n) (list '^ b n))
        ((number? n) (rs-fail "алгебраическое расширение (дробная степень) — не в первой версии" e))
        ; (log u)^q с параметром q — не exp(q·log log u): башня приняла бы такую
        ; экспоненту независимой и «доказала» неэлементарность (rubi t_3_5);
        ; честнее не знать
        ((and (pair? b) (equal? (car b) 'log)) (rs-fail "степень логарифма с параметром — не в первой версии" e))
        (else (rs-exp (list '* n (list 'log b))))))                               ; x^a, a — параметр: exp(a·log x)

; ---------- 1a. экспонента от логарифма, спрятанного в atan/atanh ----------
; i·atan u = ½·log((1+i·u)/(1−i·u)), atanh u = ½·log((1+u)/(1−u)); поэтому
; exp(k·i·atan u) и exp(k·atanh u) при рациональном k — алгебраические функции
; от u: ((1+i·u)/(1−i·u))^(k/2) и ((1+u)/(1−u))^(k/2). Без переписки башня
; берёт такую экспоненту независимой и «доказывает» неэлементарность
; (корпус rubi, подглава t_5_3_6).
(define (rs-find pred l)
  (cond ((null? l) #f) ((pred (car l)) (car l)) (else (rs-find pred (cdr l)))))

(define (rs-hidden-log-term t)
  ; слагаемое показателя → (k u вид) или #f
  (let ((f (cond ((and (pair? t) (member? (car t) '(atan atanh))) t)
                 ((and (pair? t) (equal? (car t) '*))
                  (rs-find (lambda (a) (and (pair? a) (member? (car a) '(atan atanh)))) (cdr t)))
                 (else #f))))
    (and f
         (let* ((c (simplify (list '/ t f)))
                (k (if (equal? (car f) 'atan) (simplify (list '/ c '%i)) c)))
           (and (rational-number? k) (not (equal? k 0)) (list k (cadr f) (car f)))))))

(define (rs-exp-hidden-log r)
  ; показатель exp → выражение без такой экспоненты или #f (ничего не нашли)
  (if (not (pair? r))
      #f
      (let loop ((ts (rs-sum-terms r)) (rest '()) (fac '()) (n 0))
        (if (null? ts)
            (and (> n 0)
                 (let ((tail (if (null? rest) 1 (list 'exp (simplify (cons '+ rest))))))
                   (simplify (cons '* (cons tail fac)))))
            (let ((hit (rs-hidden-log-term (car ts))))
              (if hit
                  (let* ((k (car hit)) (u (cadr hit))
                         (iu (if (equal? (caddr hit) 'atan) (list '* '%i u) u))
                         (num (list '+ 1 iu)) (den (list '- 1 iu)))
                    (loop (cdr ts) rest
                          (cons (list '^ (list '/ num den) (list '/ k 2)) fac) (+ n 1)))
                  (loop (cdr ts) (cons (car ts) rest) fac n)))))))

; ---------- 2. ядра и их порядок ----------
(define (rs-kernel? e x) (and (pair? e) (member? (car e) '(exp log atan tan)) (contains-sym? e x)))
(define (rs-kernels e x)                                             ; все ядра (с повторами), внутренние тоже
  (if (not (pair? e))
      '()
      (let ((inner (apply append (map (lambda (a) (rs-kernels a x)) (cdr e)))))
        (if (rs-kernel? e x) (cons e inner) inner))))
(define (rs-kdepth k x)
  (+ 1 (foldl max 0 (map (lambda (k2) (rs-kdepth k2 x)) (rs-kernels (cadr k) x)))))

; ключ сортировки: (глубина, не-образующая, exp после log, размер)
(define (rs-kkey k gens x)
  (list (rs-kdepth k x) (if (rs-member k gens) 0 1)
        (cond ((member? (car k) '(log atan)) 0) ((equal? (car k) 'tan) 2) (else 1))      ; tan — выше exp той же глубины (21k″)
        (rs-size k)))
(define (rs-key< a b)
  (cond ((null? a) #f) ((< (car a) (car b)) #t) ((> (car a) (car b)) #f) (else (rs-key< (cdr a) (cdr b)))))
; RISCH.GENERIC.FIX: tan — выше всех ядер, которые его не содержат (а ядра с tan внутри — выше tan). Прежде exp(m·log x)
; (глубина 2) вставал над tan(x/2) (глубина 1), и RDE решалось на поле с верхним tan, для которого схема rde.lisp не полна;
; с tan наверху интеграл идёт через tan-уровень драйвера (rs-int-tan: специальная часть — система над K, RDE над башней ниже).
(define (rs-tan-in? k x) (any? (lambda (k2) (equal? (car k2) 'tan)) (rs-kernels k x)))
(define (rs-order-kernels ks gens x)
  (let* ((dmax (foldl max 0 (map (lambda (k) (rs-kdepth k x)) (filter (lambda (k) (not (rs-tan-in? k x))) ks))))
         (key (lambda (k)
                (let ((kk (rs-kkey k gens x)))
                  (cond ((equal? (car k) 'tan) (cons (max (car kk) dmax) (cdr kk)))
                        ((rs-tan-in? k x) (cons (+ (car kk) dmax) (cdr kk)))
                        (else kk))))))
    (map cadr (sort (map (lambda (k) (list (key k) k)) ks) (lambda (a b) (rs-key< (car a) (car b)))))))

; ---------- состояние построения: (башня отображение-ядер таблица) ----------
; отображение — ((ядро значение-в-θ) …), таблица — ((θ исходное-выражение) …)
(define (rs-st tw km tb) (list tw km tb))
(define (rs-st-map st k v) (rs-st (car st) (cons (list k v) (cadr st)) (caddr st)))

; переписать выражение через уже обработанные ядра
(define (rs-rw e km)
  (let ((hit (assoc e km)))
    (cond (hit (cadr hit)) ((pair? e) (cons (car e) (map (lambda (a) (rs-rw a km)) (cdr e)))) (else e))))

; ---------- 6. обратная подстановка ----------
(define (rs-back-subst e tb)
  (simplify (foldl (lambda (acc entry) (replace-expr acc (car entry) (cadr entry))) e tb)))
; подстановка определений констант ветви %bcN (ядро/значение в башне)
(define (rs-branch-subst e)
  (foldl (lambda (acc d) (replace-expr acc (car d) (cadr d))) e rs-branch-defs))

; новый уровень: свежий θ, уровень в башне, запись в таблице (исходное выражение — через обратную подстановку аргумента)
(define (rs-new-level st kind arg)
  (let* ((tw (car st)) (n (+ 1 (length (rs-levels tw)))))
    (if (> n rs-max-levels) (rs-fail "башня выше бюджета" arg))
    (let ((th (string->symbol (string-append "%t" (to-string n)))))
      (list (rs-st (rs-extend tw th kind arg) (cadr st) (cons (list th (list kind (rs-back-subst arg (caddr st)))) (caddr st)))
            th))))

; ---------- 3. логарифмы ----------
; разложение целого n ≥ 1 на простые: ((p e) …) или #f, если множитель больше предела перебора
(define (rs-int-factors n p acc)
  (cond ((= n 1) (reverse acc))
        ((> p 10000) #f)
        ((> (* p p) n) (rs-int-factors 1 p (rs-add-prime n acc)))
        ((= (remainder n p) 0) (rs-int-factors (quotient n p) p (rs-add-prime p acc)))
        (else (rs-int-factors n (+ p 1) acc))))
(define (rs-add-prime p acc)
  (if (and (pair? acc) (= (car (car acc)) p)) (cons (list p (+ 1 (cadr (car acc)))) (cdr acc)) (cons (list p 1) acc)))

; log c для константы c: рациональное c > 0 — Σ eᵢ·log pᵢ; отрицательное — log(−1) + log|c|; иное — (log c)
(define (rs-log-const c)
  (cond ((equal? c 1) 0)
        ((and (rational-number? c) (< c 0)) (list '+ (list 'log -1) (rs-log-const (- 0 c))))
        ((rational-number? c)
         (let ((fn (rs-int-factors (numer c) 2 '())) (fd (rs-int-factors (denom c) 2 '())))
           (if (and fn fd)
               (cons '+ (append (map (lambda (pe) (list '* (cadr pe) (list 'log (car pe)))) fn)
                                (map (lambda (pe) (list '* (- 0 (cadr pe)) (list 'log (car pe)))) fd)))
               (list 'log c))))
        (else (list 'log c))))

; log p для неприводимого множителя p → (состояние значение)
(define (rs-log-factor st p)
  (let* ((tw (car st)) (lv (and (symbol? p) (rs-level-of tw p))))
    (cond ((rs-const? p tw) (list st (rs-log-const p)))
          ((and lv (equal? (rs-level-kind lv) 'exp)) (list st (rs-level-arg lv)))   ; log(exp η) = η
          (else
           (let ((old (filter (lambda (l) (and (equal? (rs-level-kind l) 'log) (rs-const? (rs-ratio p (rs-level-arg l)) tw)))
                              (rs-levels tw))))
             (if (pair? old)
                 (list st (list '+ (car (car old)) (rs-log-const (rs-ratio p (rs-level-arg (car old))))))
                 (rs-new-level st 'log p)))))))

(define (rs-log-factors st fs acc)                                   ; fs — ((p m) …) → (состояние сумма)
  (if (null? fs)
      (list st (simplify (cons '+ acc)))
      (let ((r (rs-log-factor st (car (car fs)))))
        (rs-log-factors (car r) (cdr fs) (cons (list '* (cadr (car fs)) (cadr r)) acc)))))

; INT.FIX2.d: знак аргумента-многочлена остаётся в аргументе: log(c·p₁) при c < 0 вместо
; log(−1) + log p₁. Прежний вид давал в ответе k(x)·log(−1) с коэффициентом от x, а такой член
; свёртка log(−1) убрать не может (hebisch 79/131/366/434/479/495/534/725); log(2−x) снова log(2−x).
(define (rs-log-kernel st k a)
  (let* ((fn (factor-list (numer a))) (fd (factor-list (denom a)))
         (c (rs-ratio (car fn) (car fd)))
         (fs (append (cdr fn) (map (lambda (pm) (list (car pm) (- 0 (cadr pm)))) (cdr fd))))
         ; правило только для линейного аргумента-многочлена от x: log(cos x), log(1 + cos x) и прочие
         ; не-многочленные/составные аргументы идут прежним путём (иначе ∫log(cos x) перестаёт быть «не берётся»)
         (neg (and (pair? fs) (rational-number? c) (< c 0)
                   (try (and (polynomial? a (rs-tower-x (car st)))
                             (>= (degree a (rs-tower-x (car st))) 1))
                        (lambda (err) #f))))
         ; INT.GUARD.1: c < 0 и не-многочленный аргумент (дробь, ядро башни внутри): разбиение log(a) = log(−1) + Σ mᵢ·log pᵢ
         ; верно лишь по модулю 2πi (знаки pᵢ не доказаны), а при непостоянном множителе перед log (x²·log(−1)) ответ
         ; верен только на части вещественной оси (hebisch/9688: log(P/(2·ln 2 − x)) → log P − log(x − 2·ln 2) + log(−1)).
         ; Логарифм остаётся ЦЕЛЫМ — одним уровнем башни с производной a′/a (тождество ветвей не нужно).
         ; только для дроби с x в знаменателе (log(cos x) и прочие без такого знаменателя идут прежним путём)
         (whole (and (pair? fs) (not neg) (rational-number? c) (< c 0)
                     (try (>= (degree (denom a) (rs-tower-x (car st))) 1) (lambda (err) #f))))
         (fs2 (cond (neg (cons (list (simplify (list '* c (car (car fs)))) (cadr (car fs))) (cdr fs)))
                    (whole (list (list a 1)))
                    (else fs)))
         ; log(exp u) = u на вещественной оси — разложение точное, константа ветви не нужна
         (exp-factor (and (= (length fs2) 1) (equal? (cadr (car fs2)) 1) (symbol? (car (car fs2)))
                          (let ((lv (rs-level-of (car st) (car (car fs2)))))
                            (and lv (equal? (rs-level-kind lv) 'exp)))))
         (r (rs-log-factors st fs2 (list (rs-log-const (if (or neg whole) 1 c))))))
    (if (not (rs-log-split-exact? (car r) fs2 (if (or neg whole) 1 c)))
        (begin
          (set! rs-inexact-logs (cons k rs-inexact-logs))
          ; RISCH.BRANCH.CONST: для логарифма вне exp в f входит сама разность ветвей
          ; log u − (θ-часть разложения) (локально постоянная, вместе с log c); обозначаем её %bcN
          ; и подставляем выражение в ответе. Постоянные слагаемые разложения поглощаются %bcN,
          ; чтобы не добавлять лишних символов в поле констант.
          ; В аргументе exp разность ветвей учитывает rs-exp-kernel-exact (множитель ветви степени).
          ; RISCH.FALSE.NE: rs-branch-zero — повтор для проверки сертификата: log u = Σ mᵢ·log pᵢ точно (ветвь x > 0, %bc = 0)
          (if (and (member? k rs-direct-logs) (not exp-factor) (not rs-branch-zero))
              (let* ((bc (string->symbol (string-append "%bc" (to-string (+ 1 (length rs-branch-defs))))))
                     (val (cadr r))
                     (tw (car (car r)))
                     (vars (rs-vars tw))
                     (vdep (simplify (cons '+ (filter (lambda (t) (any? (lambda (v) (contains-sym? t v)) vars))
                                                      (rs-sum-terms val)))))
                     (def (simplify (list '- k (rs-back-subst vdep (caddr (car r)))))))
                ; RISCH.BRANCH: rs-branch-vals — главное значение %bc = x-свободная часть разложения (log c, log 2, 0), см. rs-branch-generic?
                (set! rs-branch-vals
                      (cons (list bc (simplify (cons '+ (filter (lambda (t) (not (any? (lambda (v) (contains-sym? t v)) vars)))
                                                                (rs-sum-terms val)))))
                            rs-branch-vals))
                (set! rs-branch-defs (cons (list bc def) rs-branch-defs))
                (rs-st-map (car r) k (simplify (list '+ vdep bc))))
              (rs-st-map (car r) k (cadr r))))
        (rs-st-map (car r) k (cadr r)))))

; RISCH.ONLY.FIX: разбиение log(c·∏pᵢ^mᵢ) = log c + Σ mᵢ·log pᵢ верно лишь с точностью до локально постоянного слагаемого
; (2πi·k: log(x²) = 2·log x + 2πi при x < 0; log(c·x) при c < 0). Для самого логарифма это константа интегрирования, но
; exp(n·log u) при нецелом n превращает её в множитель e^{2πi·n·k}: (b·x²)^p ≠ b^p·x^{2p} при x < 0. Точным разбиение
; считается, только если множитель один, кратности 1, константа c — положительное рациональное (или вошла в множитель),
; множитель — не θ экспоненты и не совпадает со старым логарифмом с точностью до непостоянной/отрицательной константы.
(define rs-inexact-logs '())                                         ; ядра log, разбитые не тождественно (в текущем построении)
(define rs-branch-defs '())                                          ; константы ветви ((%bcN . выражение-в-x) …) для обратной подстановки
(define rs-branch-vals '())                                          ; ((%bcN K) …): главное значение константы ветви log-ядра (rs-branch-generic?)
(define rs-direct-logs '())                                      ; log-ядра вне аргументов exp (их разность ветвей входит в f)
(define rs-branch-zero #f)                                           ; rs-branch-confirm (driver.lisp): константы ветви log-ядер = 0
(define (rs-log-split-exact? st fs c)
  (and (= (length fs) 1) (equal? (cadr (car fs)) 1) (rational-number? c) (> c 0)
       (let* ((tw (car st)) (p (car (car fs))) (lv (and (symbol? p) (rs-level-of tw p))))
         (and (not (and lv (equal? (rs-level-kind lv) 'exp)))
              (every? (lambda (l)
                        (or (not (equal? (rs-level-kind l) 'log)) (equal? (rs-level-arg l) p)
                            (let ((q (rs-ratio p (rs-level-arg l))))
                              (or (not (rs-const? q tw)) (and (rational-number? q) (> q 0))))))
                      (rs-levels tw))))))

; ---------- 4. экспоненты: структурная теорема ----------
; коэффициенты многочлена e по всем переменным vars (плоский список)
(define (rs-coeffs-all e vars)
  (if (null? vars) (list e) (apply append (map (lambda (c) (rs-coeffs-all c (cdr vars))) (coefficients e (car vars))))))

; уравнение «c = 0», c линейно по неизвестным qs → строка (a₁ … aₙ b): Σ aₖqₖ = b
(define (rs-eq-row c qs)
  (append (map (lambda (q) (rs-nf (diff q c))) qs)
          (list (rs-nf (list '* -1 (foldl (lambda (acc q) (replace-expr acc q 0)) c qs))))))

; исключение Гаусса над полем констант: частное решение (свободные неизвестные = 0) или #f
(define (rs-row-sub r s c) (map2 (lambda (a b) (rs-nf (list '+ a (list '* -1 c b)))) r s))   ; r − c·s
(define (rs-pick-row rows j seen)                                    ; (строка-с-ненулём-в-j . остальные) или #f
  (cond ((null? rows) #f)
        ((not (rs-zero? (nth (car rows) j))) (cons (car rows) (append (reverse seen) (cdr rows))))
        (else (rs-pick-row (cdr rows) j (cons (car rows) seen)))))
; (rs-gauss-elim rows '() 0 n) → (остаток опорные): приведённый ступенчатый вид; опорные — ((j строка) …), строка нормирована
; (1 в столбце j, 0 в столбцах других опорных); остаток — строки с нулями во всех n столбцах (совместность — последний элемент 0).
; Общая часть rs-gauss и rs-constant-system (prde.lisp, 21k.7a).
(define (rs-gauss-elim rows pivots j n)
  (if (= j n)
      (list rows pivots)
      (let ((pr (rs-pick-row rows j '())))
        (if (not pr)
            (rs-gauss-elim rows pivots (+ j 1) n)
            (let* ((prow (map (lambda (a) (rs-mulc a (rs-inv (nth (car pr) j)))) (car pr)))
                   (elim (lambda (r) (rs-row-sub r prow (nth r j)))))
              (rs-gauss-elim (map elim (cdr pr))
                             (cons (list j prow) (map (lambda (p) (list (car p) (elim (cadr p)))) pivots))
                             (+ j 1) n))))))
(define (rs-gauss rows n)
  (let* ((el (rs-gauss-elim rows '() 0 n)) (pivots (cadr el)))
    (and (every? (lambda (r) (rs-zero? (last r))) (car el))
         (map (lambda (k) (let ((p (assoc k pivots))) (if p (last (cadr p)) 0))) (range n)))))

; INT.FIX2.b (продолжение): при неединственном решении (линейная зависимость η-уровней) rs-gauss обнуляет свободные
; неизвестные и может дать нерациональные q, хотя рациональное решение есть (θ3 = θ1·θ2: q=(1,1), а q=(Dr,0) — нет).
; Свободные неизвестные перебираются из малого набора; рациональное решение проверяется — если не нашлось, прежнее q.
(define (rs-gauss-null rows n)
  (let* ((el (rs-gauss-elim rows '() 0 n)) (pivots (cadr el)))
    (if (not (every? (lambda (r) (rs-zero? (last r))) (car el)))
        #f
        (let* ((pcols (map car pivots))
               (q0 (map (lambda (k) (let ((p (assoc k pivots))) (if p (last (cadr p)) 0))) (range n)))
               (free (filter (lambda (k) (not (member? k pcols))) (range n)))
               (basis (map (lambda (k)
                             (map (lambda (j)
                                    (cond ((= j k) 1)
                                          ((assoc j pivots) (rs-nf (list '* -1 (nth (cadr (assoc j pivots)) k))))
                                          (else 0)))
                                  (range n)))
                           free)))
          (list q0 basis)))))
(define (rs-gauss-rational rows n q)
  (if (every? rational-number? q)
      q
      (let ((gn (rs-gauss-null rows n)))
        (if (not gn)
            q
            (let loop ((q q) (bs (cadr gn)))
              (cond ((null? bs) (if (every? rational-number? q) q #f))
                    (else
                     (let* ((v (car bs))
                            (score (lambda (qq) (length (filter (lambda (a) (not (rational-number? a))) qq))))
                            (best (let bl ((cs (list 0 1 -1 2 -2 3 -3 1/2 -1/2)) (bq q) (bs0 (score q)))
                                    (if (null? cs) bq
                                        (let* ((qq (map2 (lambda (a b) (rs-nf (list '+ a (list '* (car cs) b)))) q v))
                                               (sc (score qq)))
                                          (if (< sc bs0) (bl (cdr cs) qq sc) (bl (cdr cs) bq bs0)))))))
                       (loop best (cdr bs))))))))))

; D r = Σ qⱼ·wⱼ с константами qⱼ (wⱼ = Dηⱼ для exp, Duⱼ/uⱼ для log): список q по уровням или #f
; уровни atan в структурной теореме для exp не участвуют (exp(q·atan u) через них не выражается: 21k.5′)
(define (rs-rel-levels tw) (filter (lambda (lv) (not (member? (rs-level-kind lv) '(atan tan)))) (rs-levels tw)))
(define (rs-exp-relation tw r)
  (let* ((lvs (rs-rel-levels tw)) (n (length lvs)))
    (and (> n 0)
         (let* ((qs (map (lambda (i) (string->symbol (string-append "%rsq" (to-string i)))) (range n)))
                (ws (map (lambda (lv) (if (equal? (rs-level-kind lv) 'exp) (rs-deriv tw (rs-level-arg lv)) (rs-level-dtheta lv)))
                         lvs))
                (e (rs-nf (cons '+ (cons (rs-deriv tw r) (map2 (lambda (q w) (list '* -1 q w)) qs ws)))))
                (eqs (filter (lambda (c) (not (rs-zero? c))) (rs-coeffs-all (numer e) (rs-vars tw))))
                (rows (map (lambda (c) (rs-eq-row c qs)) eqs))
                (q (rs-gauss rows n)))
           (and q (let ((qr (rs-gauss-rational rows n q))) (if qr qr q)))))))

; слагаемые суммы η: константы и целые кратные log-уровней выносятся → (константа множитель остаток)
(define (rs-peel-int-log tw t)                                        ; t = n·θ(log), n ∈ ℤ → (θ n) или #f
  (let ((hit (filter (lambda (lv) (and (equal? (rs-level-kind lv) 'log) (integer? (rs-ratio t (car lv))))) (rs-levels tw))))
    (and (pair? hit) (list (car hit) (rs-ratio t (car (car hit)))))))
(define (rs-peel tw terms c fac rest)
  (if (null? terms)
      (list (rs-nf (cons '+ c)) fac (rs-nf (cons '+ rest)))
      (let* ((t (car terms)) (pl (and (not (rs-const? t tw)) (rs-peel-int-log tw t))))
        (cond ((rs-const? t tw) (rs-peel tw (cdr terms) (cons t c) fac rest))
              (pl (rs-peel tw (cdr terms) c (cons (list '^ (rs-level-arg (car pl)) (cadr pl)) fac) rest))
              (else (rs-peel tw (cdr terms) c fac (cons t rest)))))))
(define (rs-sum-terms e) (if (and (pair? e) (equal? (car e) '+)) (cdr e) (list e)))

; R4.2: exp c в нормальной форме (exp(log 2 + 1) → 2·e: слагаемые k·log p дают p^k)
(define (rs-exp-value c fac) (cons '* (if (rs-zero? c) fac (cons (rs-cnorm (const-exp-simplify c)) fac))))

; R4.2: q структурной теоремы — замкнутая константа: скрытое рациональное (log 6/(log 2 + log 3) = 1) доказывается и заменяется числом;
; 'no (трансцендентное, иррациональное алгебраическое) — независимость доказана; unknown — кандидат без доказательства: ответ не выдаётся.
; Не замкнутое (параметр) — как раньше: генерическое.
(define (rs-q-normalize q)
  (if (or (rational-number? q) (not (const-closed? q)))
      q
      (let ((v (const-rational-value q)))
        (cond ((rational-number? v) v)
              ((equal? v 'unknown) (set! rs-zero-unknown #t) q)
              (else q)))))

(define (rs-exp-kernel st k a)
  (let* ((tw (car st)) (pe (rs-peel tw (rs-sum-terms (expand a)) '() '() '()))
         (c (car pe)) (fac (cadr pe)) (r (caddr pe)))
    (if (rs-zero? r)
        (rs-st-map st k (simplify (rs-exp-value c fac)))
        (let* ((qs0 (rs-exp-relation tw r)) (qs (and qs0 (map rs-q-normalize qs0)))
               (pr (and (not (and qs (every? rational-number? qs))) (rs-exp-ratio-level tw r))))
          (cond
            ((and qs (every? rational-number? qs)) (rs-exp-dependent st k c fac r qs qs0))
            ; r = q·ηⱼ + c при рациональном q — та же экспонента: exp r = exp(c)·θⱼ^q (дробное q — перезапуск в зависимой ветви)
            (pr (rs-exp-dependent st k c fac r
                                  (map (lambda (lv) (if (equal? lv (cdr pr)) (car pr) 0)) (rs-rel-levels tw))
                                  (map (lambda (lv) (if (equal? lv (cdr pr)) (car pr) 0)) (rs-rel-levels tw))))
            (else
             (let ((nl (rs-new-level st 'exp r)))
               (if qs (map (lambda (q) (if (and (not (rational-number? q)) (not (const-closed? q))
                                                (not (rs-field-const-expr? tw q)))
                                           (record-condition (list 'risch-generic (rs-out q))
                                                             "risch: параметры считаются генерическими — экспонента взята независимой")))
                           qs))
               (rs-st-map (car nl) k (simplify (rs-exp-value c (cons (cadr nl) fac)))))))))))

; INT.FIX2.b: r = q·ηⱼ + c при рациональном q и константе c — та же экспонента, что у уровня θⱼ.
; rs-exp-relation при неединственном решении обнуляет свободные неизвестные и даёт нерациональные q
; (например, q₁ = −e⁵ вместо q₂ = 1); тогда создавался ДУБЛЬ уровня (η₂ = η₃), башня переставала быть
; башней, и Риш ложно доказывал неэлементарность (hebisch/8291, hebisch/6763).
(define (rs-exp-ratio-level tw r)
  (let ((hit (filter (lambda (lv)
                       (and (equal? (rs-level-kind lv) 'exp)
                            (let ((q (rs-ratio r (rs-level-arg lv))))
                              (and (rational-number? q)
                                   (rs-const? (rs-nf (list '- r (list '* q (rs-level-arg lv)))) tw)))))
                     (rs-levels tw))))
    (and (pair? hit) (cons (rs-ratio r (rs-level-arg (car hit))) (car hit)))))

; exp r зависим: r = Σ qⱼ·vⱼ + c₂ (vⱼ = ηⱼ для exp, θⱼ для log)
(define (rs-exp-dependent st k c fac r qs qs0)
  (let* ((tw (car st)) (lvs (rs-rel-levels tw))
         (c2 (rs-nf (cons '+ (cons r (map2 (lambda (q lv) (list '* -1 q (if (equal? (rs-level-kind lv) 'exp) (rs-level-arg lv) (car lv))))
                                          qs0 lvs)))))                    ; qs0 — решение до нормализации скрытых рациональных (q = qs доказано)
         (frac-log (filter (lambda (p) (and (equal? (rs-level-kind (cadr p)) 'log) (not (integer? (car p))))) (map2 list qs lvs)))
         (frac-exp (filter (lambda (p) (and (equal? (rs-level-kind (cadr p)) 'exp) (not (integer? (car p))))) (map2 list qs lvs))))
    (cond ((not (rs-const? c2 tw)) (rs-fail "структурная теорема: остаток не константа" k))
          ((pair? frac-log) (rs-fail "алгебраическое расширение (экспонента дробной степени логарифма) — не в первой версии" k))
          ((pair? frac-exp)                                           ; integer_powers: новые образующие exp(ηⱼ/d)
           (raise (list 'rs-restart
                        (map (lambda (p) (rs-exp (list '* (/ 1 (denom (car p))) (rs-back-subst (rs-level-arg (cadr p)) (caddr st)))))
                             frac-exp))))
          (else
           (rs-st-map st k (simplify (rs-exp-value (list '+ c c2)
                                                   (append fac (map2 (lambda (q lv) (list '^ (if (equal? (rs-level-kind lv) 'exp) (car lv) (rs-level-arg lv)) q))
                                                                     qs lvs)))))))))

; ---------- 4′. atan (21k.5′): θ = atan u, Dθ = Du/(1+u²) ∈ K — примитивный уровень ----------
; Независимость: atan u зависим от уровней atan θⱼ, если Du/(1+u²) = Σ qⱼ·Dθⱼ с константами qⱼ (линейная система, как для exp/log).
; Тогда atan u = c + Σ qⱼθⱼ, c — константа: считается численно в двух точках (должна совпасть и быть кратной π, иначе «не знаю»);
; значение действует на интервале, содержащем обе точки (atan(1/x) = π/2 − atan x при x > 0) — условие risch-atan-branch.
; Зависимости atan u − k = const с k из K (кроме сумм по уровням atan) не ищутся — отложено на подшаг 7.
(define rs-atan-pts '(11/5 3/10))
(define (rs-atan-levels tw) (filter (lambda (lv) (equal? (rs-level-kind lv) 'atan)) (rs-levels tw)))

(define (rs-atan-relation tw als w)
  (let* ((n (length als))
         (qs (map (lambda (i) (string->symbol (string-append "%raq" (to-string i)))) (range n)))
         (e (rs-nf (cons '+ (cons w (map2 (lambda (q lv) (list '* -1 q (rs-level-dtheta lv))) qs als)))))
         (eqs (filter (lambda (c) (not (rs-zero? c))) (rs-coeffs-all (numer e) (rs-vars tw)))))
    (rs-gauss (map (lambda (c) (rs-eq-row c qs)) eqs) n)))

; c (число) = n/k·π при k ≤ 12 → n/k, иначе #f
(define (rs-pi-multiple-k r k)
  (let* ((m (* r k)) (n (floor (+ m 0.5))))
    (cond ((> k 12) #f)
          ((< (abs (- m n)) 0.000000001) (/ n k))
          (else (rs-pi-multiple-k r (+ k 1))))))
(define (rs-pi-multiple c) (rs-pi-multiple-k (/ c (eval-num 'pi)) 1))

(define (rs-atan-const-at e x p) (try (eval-num (replace-expr e x p)) (lambda (err) #f)))

(define (rs-atan-dependent st k a als qs)
  (let* ((tw (car st)) (tb (caddr st)) (x (rs-tower-x tw))
         (E (cons '+ (cons (list 'atan (rs-back-subst a tb))
                           (map2 (lambda (q lv) (list '* -1 q (rs-back-subst (car lv) tb))) qs als))))
         (cs (map (lambda (p) (rs-atan-const-at E x p)) rs-atan-pts))
         (m (and (every? (lambda (c) (and c (real-numeric? c))) cs)
                 (< (abs (- (car cs) (cadr cs))) 0.000000001)
                 (rs-pi-multiple (car cs)))))
    (if (not m) (rs-fail "atan: выражается через другой уровень atan, но константа не определена" k))
    ; R4.2: кандидат m (численный) доказывается: E(p) − m·π = 0 точно в обеих точках (арктангенсы рациональных — гауссовы числа, constzero);
    ; доказанно ≠ 0 — отказ, не доказано — ответ не выдаётся (rs-zero-unknown)
    (let ((vs (map (lambda (p) (const-zero? (list '+ (replace-expr E x p) (list '* -1 m 'pi)))) rs-atan-pts)))
      (cond ((any? (lambda (v) (equal? v #f)) vs)
             (rs-fail "atan: численная константа не подтверждена точно" k))
            ((any? (lambda (v) (not (equal? v #t))) vs) (set! rs-zero-unknown #t))))
    (record-condition (list 'risch-atan-branch (rs-out k))
                      "risch: atan выражен через другой уровень atan с константой, найденной в точках x = 11/5 и 3/10 (ветвь на интервале, где аргументы непрерывны)")
    (rs-st-map st k (simplify (cons '+ (cons (list '* m 'pi) (map2 (lambda (q lv) (list '* q (car lv))) qs als)))))))

(define (rs-atan-kernel st k a)
  (let* ((tw (car st)) (als (rs-atan-levels tw))
         (w (rs-mulc (rs-deriv tw a) (rs-inv (list '+ 1 (list '^ a 2)))))
         (qs (and (pair? als) (rs-atan-relation tw als w))))
    (if (and qs (every? rational-number? qs))
        (rs-atan-dependent st k a als qs)
        (let ((nl (rs-new-level st 'atan a))) (rs-st-map (car nl) k (cadr nl))))))

; ---------- 5. сборка ----------
(define (rs-process-kernel st k)
  (let* ((tw (car st)) (a (rs-nf (rs-rw (cadr k) (cadr st)))))
    (cond ((rs-const? a tw) (rs-st-map st k (list (car k) a)))
          ((equal? (car k) 'tan) (rs-tan-kernel st k a))
          ((and (equal? (car k) 'atan) (any? (lambda (lv) (equal? (rs-level-kind lv) 'tan)) (rs-levels tw)))
           (rs-fail "atan над tan: возможна зависимость atan(tan u) = u — не знаю" k))
          ((equal? (car k) 'atan) (rs-atan-kernel st k a))
          ((equal? (car k) 'log) (rs-log-kernel st k a))
          (else (rs-exp-kernel-exact st k a)))))

; RISCH.ONLY.FIX + RISCH.BRANCH.CONST: exp-ядро, в показателе которого есть неточно разбитый логарифм (u^n, n нецелое,
; u = b·x², (x+1)/x, …), — гиперэкспоненциальный моном θ с Dθ/θ = Dη: Риш считает по η, но в таблицу обратной
; подстановки идёт САМА функция u^n, делённая на вынесенный множитель (b^p): θ = (b·x²)^p/b^p, а не x^{2p}.
; Если ядро выразилось через уже построенные уровни (зависимая ветвь), частное «ядро / значение-в-башне» —
; локально постоянный множитель ветви (D = 0 на интервалах постоянной ветви): обозначаем его константой %bcN
; (с определением-отношением) и умножаем на неё значение ядра, чтобы поле считало ровно исходное ядро;
; при обратной подстановке %bcN заменяется выражением. Если частное упрощается в 1, константа не нужна.
(define (rs-exp-branch-sensitive? k x)
  (any? (lambda (k2) (rs-member k2 rs-inexact-logs)) (rs-kernels (cadr k) x)))

(define (rs-exp-kernel-exact st k a)
  (let ((st2 (rs-exp-kernel st k a)) (x (rs-tower-x (car st))))
    (if (not (rs-exp-branch-sensitive? k x))
        st2
        (let* ((tb2 (caddr st2))
               (v (cadr (assoc k (cadr st2))))
               (vx (simplify (rs-tidy (rs-branch-subst (rs-back-subst v tb2)))))
               (kx (simplify (rs-tidy k))))
          (if (> (length (rs-levels (car st2))) (length (rs-levels (car st))))
              (let ((en (car tb2)))                                    ; новый уровень — первая запись таблицы
                (rs-st (car st2) (cadr st2)
                       (cons (list (car en) (simplify (list '* (rs-tidy (cadr en)) kx (list '^ vx -1)))) (cdr tb2))))
              (let ((ratio (simplify (list '* kx (list '^ vx -1)))))
                ; RISCH.BRANCH: в повторе rs-branch-confirm (%bc = 0, x > 0, параметры положительны) частное ветви равно 1 точно:
                ; множитель-константа %bc здесь был бы независимым символом и давал ложное «R ≠ 0» (exp(log²(c·x)): ratio — exp-выражение,
                ; которое упрощатель не сводит к 1)
                (if (or (equal? ratio 1) rs-branch-zero)
                    st2
                    ; RISCH.BRANCH.CONST: частное — локально постоянный множитель ветви (D ratio = 0 на интервалах
                    ; постоянной ветви); выносим его константой %bcN и подставляем выражение при обратной подстановке.
                    (let ((bc (string->symbol (string-append "%bc" (to-string (+ 1 (length rs-branch-defs)))))))
                      (set! rs-branch-defs (cons (list bc ratio) rs-branch-defs))
                      (rs-st (car st2)
                             (cons (list k (simplify (list '* bc v))) (cadr st2))
                             (caddr st2))))))))))

; INT.UNINT.2c (C1): tan-уровень разрешён не только верхним: над exp/log/atan он трансцендентен
; (критерий — «exp(2ib) трансцендентен над K(i)» при b ∈ K без atan-уровней; второй tan/atan рядом с tan
; отсекает rs-tan-kernel). Уровни ВЫШЕ tan допустимы, если их аргумент не содержит θtan: log — всегда
; (лог от рациональной θ — законное логарифмическое расширение, D log u = Du/u ∈ K(θ)), exp/atan — только
; с независимым аргументом (иначе exp(tan x) ложно объявлялся бы независимым).
(define (rs-drop-while pred l)                                       ; (первый-подходящий . хвост) или #f
  (cond ((null? l) #f) ((pred (car l)) (cons (car l) (cdr l))) (else (rs-drop-while pred (cdr l)))))
(define (rs-tan-placement-ok? lvs)
  (let ((tl (rs-drop-while (lambda (lv) (equal? (rs-level-kind lv) 'tan)) lvs)))
    (or (not tl)
        (every? (lambda (lv) (or (equal? (rs-level-kind lv) 'log)
                                 (not (contains-sym? (rs-level-arg lv) (car (car tl))))))
                (cdr tl)))))

; log-ядра вне аргументов exp: только для них разность ветвей входит в f напрямую
(define (rs-direct-logs-of e x)
  (cond ((not (pair? e)) '())
        ((equal? (car e) 'exp) '())
        (else (append (if (and (equal? (car e) 'log) (contains-sym? e x)) (list e) '())
                      (apply append (map (lambda (a) (rs-direct-logs-of a x)) (cdr e)))))))

(define (rs-build-once e x gens)
  (set! rs-prep-log-used #f)
  (set! rs-inexact-logs '())
  (set! rs-branch-defs '())
  (set! rs-branch-vals '())
  (let* ((p (rs-prep (rs-trig-rewrite e x) x))
         (gk (map (lambda (g) (rs-prep g x)) gens))
         (ks (rs-unique (apply append (map (lambda (z) (rs-kernels z x)) (cons p gk)))))
         (_ (set! rs-direct-logs (rs-unique (append (rs-direct-logs-of p x)
                                                     (apply append (map (lambda (z) (rs-direct-logs-of z x)) gk))))))
         (st (foldl rs-process-kernel (rs-st (rs-tower x) '() '()) (rs-order-kernels ks gk x)))
         (f (simplify (rs-rw p (cadr st))))
         (keep (rs-used-thetas (reverse (rs-levels (car st))) (list f)))
         (lvs (filter (lambda (lv) (rs-member (car lv) keep)) (rs-levels (car st)))))
    ; 21k″: tan — только верхний уровень башни, кроме log-уровней над ним: log u с u ∈ K(tan) — законное
    ; логарифмическое расширение (D log u = Du/u ∈ K), и log-случай драйвера его берёт. exp/atan над tan — нет.
    (if (not (rs-tan-placement-ok? lvs))
        (rs-fail "tan не на верхнем уровне башни (exp/log от тригонометрии) — не знаю" e))
    ; INT.UNINT.2b: форма, на которой считался Риш (после rs-prep: atanh/acoth → log), обратно
    ; подставленная в x. По ней драйвер проверяет ответ и остаток: сравнивать F с исходной формой при
    ; частичном ответе нельзя — у перевода различие на разрезах локально постоянно, и int-check(F, e − R)
    ; отверг бы верный ответ (сравниваются значения выражений, а не производные).
    (let ((tb (filter (lambda (en) (rs-member (car en) keep)) (reverse (caddr st)))))
      (set! rs-cur-input (and rs-prep-log-used (simplify (rs-back-subst f tb))))
      (list (cons x lvs) f tb))))

; уровни, нужные выражению: θ входит в выражение или в аргумент нужного уровня выше (обход сверху вниз).
; Ненужные остаются от ядер, исчезнувших при переписи (log x в exp(x + log x) = x·eˣ).
(define (rs-used-thetas lvs-top-down es)
  (cond ((null? lvs-top-down) '())
        ((any? (lambda (e) (contains-sym? e (car (car lvs-top-down)))) es)
         (cons (car (car lvs-top-down)) (rs-used-thetas (cdr lvs-top-down) (cons (rs-level-arg (car lvs-top-down)) es))))
        (else (rs-used-thetas (cdr lvs-top-down) es))))

(define (rs-build-try e x gens n)
  (try (rs-build-once e x gens)
       (lambda (err)
         (let ((d (error-data err)))
           (cond ((and (pair? d) (equal? (car d) 'rs-restart) (< n rs-max-restarts))
                  (rs-build-try e x (append gens (cadr d)) (+ n 1)))
                 ((and (pair? d) (equal? (car d) 'rs-restart))
                  (rs-unknown "слишком много перегруппировок экспонент" e))
                 ((and (pair? d) (equal? (car d) 'rs-unknown)) (rs-unknown (cadr d) (caddr d)))
                 (else (error (error-message err))))))))

(define (rs-unknown why detail)
  (record-condition (list 'risch-unknown (rs-out detail)) (string-append "risch: " why))
  #f)

; (rs-build-tower e x) → (башня выражение-в-θ таблица) | #f
(define (rs-build-tower e x) (rs-build-try e x '() 0))
