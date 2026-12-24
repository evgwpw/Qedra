; integrate/check.lisp — проверка первообразной дифференцированием и вспомогательные численные функции (часть бывшего
; lib\integrate.lisp, шаг 21h'). Загружается после integrate/parts.lisp.
; int-check — документированный API; int-num используют limit и api.lisp
(module integrate
  (export int-check int-check-how int-num int-check-rubi int-check-rubi-how))

; ---------- проверка дифференцированием ----------

; точки и параметры — рациональные числа (Шаг 21h): суммы по корням (root-sum) в производной eval-num считает ТОЧНО в ℚ[t]/(Q),
; небольшие знаменатели (3/10, а не двоичная дробь 0.3) удерживают размер чисел в этой арифметике
(define int-test-points '(3/10 47/100 71/100 137/100 11/5))
; CHECK.BRANCH: значений 12 — у ответов 9.3 (a, b, c, d, e₁, f, g, h, i) параметров девять, и остаток
; с не подставленными символами не вычислялся ('skip). Первые восемь значений — прежние (поведение
; выражений с ≤ 8 параметрами не меняется).
(define int-test-params '(17/10 23/10 19/10 31/10 13/10 29/10 11/10 27/10 37/10 41/10 43/10 47/10))

; символы-параметры выражения (не головы функций, не x, не константы pi и %i)
; RUBI.SPEED.PROFILE: один обход с таблицей «уже было» вместо int-dedupe на каждом узле (≈ 12 мс на ответе в 10 000 узлов
; дифференцированного остатка); порядок — первого вхождения слева направо, как у прежнего вложенного int-dedupe.
(define *int-sym-acc* '())
(define (int-sym-walk e x bound seen)
  (cond ((symbol? e)
         (if (and (not (equal? e x)) (not (equal? e 'pi)) (not (equal? e '%i))
                  (not (hash-ref seen e #f)) (not (and (pair? bound) (member? e bound))))
             (begin (hash-set! seen e #t) (set! *int-sym-acc* (cons e *int-sym-acc*)))))
        ; (root-sum t Q E): связанная переменная t — не параметр
        ((and (op-expr? e) (equal? (car e) 'root-sum) (= (length e) 4))
         (let ((b2 (cons (cadr e) bound)))
           (int-sym-walk (nth e 2) x b2 seen)
           (int-sym-walk (nth e 3) x b2 seen)))
        ((op-expr? e) (for-each (lambda (a) (int-sym-walk a x bound seen)) (cdr e)))
        (else #f)))
; RUBI.SPEED.2: список символов — чистая функция (e, x), а проверка зовёт её на одной и той же большой разности F′ − f в каждой
; ветви (сканы по точкам, перепроверки, оракул): значение запоминается (≤ 64 записей, при переполнении очищается).
(define *int-sym-memo* (make-hash))
(define *int-sym-memo-n* 0)
(define (int-symbols-raw e x)
  (set! *int-sym-acc* '())
  (int-sym-walk e x '() (make-hash))
  (reverse *int-sym-acc*))
(define (int-symbols e x)
  (if (not (pair? e))
      (int-symbols-raw e x)
      (let* ((k (cons x e)) (v (hash-ref *int-sym-memo* k 'none)))
        (if (equal? v 'none)
            (let ((r (int-symbols-raw e x)))
              (if (>= *int-sym-memo-n* 64)
                  (begin (set! *int-sym-memo* (make-hash)) (set! *int-sym-memo-n* 0)))
              (hash-set! *int-sym-memo* k r)
              (set! *int-sym-memo-n* (+ *int-sym-memo-n* 1))
              r)
            v))))

; гиперболические функции — через exp/log (eval-num их не вычисляет)
; RUBI.SPEED.PROFILE: головы, которые int-hyp переписывает (#t), и polylog ('pl — его обрабатывает int-pl-subst);
; таблица, а не member?: поиск в списке из 11 символов в 10 раз дороже. Остальные узлы int-hyp только пересобирает.
(define int-hyp-heads (let ((h (make-hash)))
                        (for-each (lambda (s) (hash-set! h s #t))
                                  '(sinh cosh tanh sech csch coth Ei exp_integral_ei asinh atanh acot))
                        (hash-set! h 'polylog 'pl)
                        h))
(define (int-hyp e)
  (if (op-expr? e)
      (let ((args (map int-hyp (cdr e))) (h (car e)))
        (if (equal? (hash-ref int-hyp-heads h #f) #t) (int-hyp-head h args) (cons h args)))
      e))
; голова h с уже обработанными аргументами args
(define (int-hyp-head h args)
        (let ((u (if (null? args) #f (car args))))
          (cond ((equal? h 'sinh) (list '* 1/2 (list '+ (list 'exp u) (list '* -1 (list 'exp (list '* -1 u))))))
                ((equal? h 'cosh) (list '* 1/2 (list '+ (list 'exp u) (list 'exp (list '* -1 u)))))
                ((equal? h 'tanh) (let ((p (list 'exp u)) (m (list 'exp (list '* -1 u))))
                                    (list '* (list '+ p (list '* -1 m)) (list '^ (list '+ p m) -1))))
                ((equal? h 'sech) (list '* 2 (list '^ (list '+ (list 'exp u) (list 'exp (list '* -1 u))) -1)))
                ((equal? h 'csch) (list '* 2 (list '^ (list '+ (list 'exp u) (list '* -1 (list 'exp (list '* -1 u)))) -1)))
                ((equal? h 'coth) (let ((p (list 'exp u)) (m (list 'exp (list '* -1 u))))
                                    (list '* (list '+ p m) (list '^ (list '+ p (list '* -1 m)) -1))))
                ; Ei при мнимом/комплексном аргументе eval-num не вычисляет, а Γ(0, z) — вычисляет. Ei(u) = −Γ(0, −u) + const
                ; (const — iπ или 0 по полуплоскости), производные совпадают: проверка идёт по F′ против f. После того как
                ; правило Rubi 2.1 #3 ожило (UTIL.2), ответы с Ei(i·d·x/2) стали 'skip/'bad вместо принятых Γ(0, …) (t_4_1_10, t_4_7_7)
                ((and (member? h '(Ei exp_integral_ei)) (= (length args) 1) (contains-sym? u '%i))
                 (list '* -1 (list 'gamma 0 (list '* -1 u))))
                ; CONVEYOR.FAST.MIX2: ArcCot[z] = ArcTan[1/z] (определение источника, нечётная функция: ArcCot[-1/2] < 0), а eval-num
                ; считает acot = π/2 − atan (ветвь (0, π)). Ответ правила 5.3.2 #2 для acot(a x)/x — Li₂(∓i/(a x)) без acot —
                ; верен ровно в ветви источника: при x < 0 разность ветвей (π/x) проверкой «отрицательные точки» отвергала
                ; верный ответ (11 из 15 задач 5.4.1). Производные обеих ветвей одинаковы, ответы с acot в обеих записях проходят.
                ; Ветви различаются только при ОТРИЦАТЕЛЬНОМ вещественном аргументе; у комплексного (sqrt(1−c x)/sqrt(1+c x) при
                ; |c x| > 1 — на мнимой оси) atan(1/u) лежит на разрезе, и знак шума мнимой части меняет значение на π.
                ((and (equal? h 'acot) (= (length args) 1))
                 (let ((v (try (eval-num u) (lambda (err) #f))))
                   (if (and v (real-numeric? v) (< v 0)) (list 'atan (list '^ u -1)) (cons h args))))
                ((equal? h 'asinh) (list 'log (list '+ u (list '^ (list '+ (list '^ u 2) 1) 1/2))))
                ; EVALNUM.NEGZERO: ½[ln(1+u) − ln(1−u)], а не ½ln((1+u)/(1−u)): при |u| > 1 (разрез) знак мнимой части
                ; тот же, что у eval-num atanh и у e^atanh u = √(1+u)/√(1−u) (правила интегрирования); у log дроби он другой
                ((equal? h 'atanh) (list '* 1/2 (list '+ (list 'log (list '+ 1 u)) (list '* -1 (list 'log (list '+ 1 (list '* -1 u)))))))
                (else (cons h args)))))

; значения polylog при числовых аргументах: eval-num знает лишь Li₂ (комплексный), а ответы главы 3 —
; Li₂/Li₃ от отношений; без этого остаток не вычисляется ('skip), и верный ответ отвергается
(define (int-pl-subst e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'polylog) (= (length e) 3))
         (let ((v (try (polylog-num (int-pl-subst (cadr e)) (int-pl-subst (caddr e)))
                       (lambda (err) #f))))
           (or v e)))
        (else (cons (car e) (map int-pl-subst (cdr e))))))
; |значение| выражения в точке (x = p, параметры — фиксированные числа) или #f
; RUBI.SPEED.PROFILE: подстановка x = p и параметров вместе с int-hyp ОДНИМ обходом дерева (прежде — по обходу на каждый
; символ, затем int-hyp и int-pl-subst: у ответа в 1 000+ узлов и 8–12 параметров это ≈ 12 интерпретируемых обходов на точку).
; Значения — числа, поэтому последовательная и одновременная подстановки дают одно дерево; int-hyp снизу вверх над уже
; подставленными аргументами — то же, что int-hyp от подставленного дерева. int-pl-subst тождествен без головы polylog
; (и списка с не-символьной головой) — флаг *int-pl-seen* выставляет сам обход.
(define *int-pl-seen* #f)
(define (int-subst-vals e x p vals)
  (cond ((symbol? e) (if (equal? e x) p (let ((pr (assoc e vals))) (if pr (cadr pr) e))))
        ((op-expr? e)
         (let* ((h (car e))
                (args (map (lambda (a) (int-subst-vals a x p vals)) (cdr e)))
                (k (hash-ref int-hyp-heads h #f)))
           (cond ((not k) (cons h args))
                 ((equal? k #t) (int-hyp-head h args))
                 (else (begin (set! *int-pl-seen* #t) (cons h args))))))
        (else (begin (if (pair? e) (set! *int-pl-seen* #t)) e))))
; RUBI.SPEED.2: производная ответа F′ — «дерево» в десятки тысяч узлов, но различных поддеревьев у неё сотни (профиль 4.2.4.2/4.5:
; 34 440 узлов, 142 различных), а проверка подставляет в одну и ту же разность F′ − f 5–30 раз (точки × наборы параметров × ветви
; проверки). Первая подстановка в выражение идёт обычным обходом и только запоминает его; вторая строит по выражению граф различных
; поддеревьев (дети раньше родителей, ≈ 1,2 обхода), и все следующие подстановки считают значения по узлам графа (≈ 0,02 обхода):
; поддерево с одинаковым содержимым подставляется один раз, и дерево-результат делит узлы. Результат тот же, что у int-subst-vals
; (равное по equal? дерево, те же листья и те же головы int-hyp): листья-символы и целые/рациональные числа сливаются по значению,
; вещественные и комплексные — нет (0.0 и -0.0 хэшируются как равные, а eval-num их различает).
; Таблица ограничена (при переполнении очищается).
(define *int-dag-memo* (make-hash))
(define *int-dag-memo-n* 0)
(define *int-dag-leaf* #f)
(define *int-dag-op* #f)
(define *int-dag-n* 0)
(define *int-dag-acc* '())
(define *int-dag-pl* #f)
(define (int-dag-add! entry)
  (set! *int-dag-acc* (cons entry *int-dag-acc*))
  (set! *int-dag-n* (+ *int-dag-n* 1))
  (- *int-dag-n* 1))
(define (int-dag-leaf-id e)
  (let ((t (type-of e)))
    (if (or (equal? t 'symbol) (equal? t 'integer) (equal? t 'rational))
        (or (hash-ref *int-dag-leaf* e #f)
            (let ((n (int-dag-add! (cons 'leaf e)))) (hash-set! *int-dag-leaf* e n) n))
        (int-dag-add! (cons 'leaf e)))))
(define (int-dag-id e)
  (cond ((op-expr? e)
         (let* ((ids (int-dag-ids (cdr e) '()))
                (key (cons (car e) ids))
                (id (hash-ref *int-dag-op* key #f)))
           (or id
               (let ((n (int-dag-add! key)))
                 (if (equal? (hash-ref int-hyp-heads (car e) #f) 'pl) (set! *int-dag-pl* #t))
                 (hash-set! *int-dag-op* key n)
                 n))))
        (else (begin (if (pair? e) (set! *int-dag-pl* #t)) (int-dag-leaf-id e)))))
(define (int-dag-ids l acc)
  (if (null? l) (reverse acc) (int-dag-ids (cdr l) (cons (int-dag-id (car l)) acc))))
; граф: #(узлы корень флаг-polylog); узел — (leaf . значение) или (голова id …)
(define (int-dag-build e)
  (set! *int-dag-leaf* (make-hash))
  (set! *int-dag-op* (make-hash))
  (set! *int-dag-n* 0)
  (set! *int-dag-acc* '())
  (set! *int-dag-pl* #f)
  (let* ((root (int-dag-id e))
         (g (vector (list->vector (reverse *int-dag-acc*)) root *int-dag-pl*)))
    (set! *int-dag-leaf* #f)
    (set! *int-dag-op* #f)
    (set! *int-dag-acc* '())
    g))
(define (int-dag-args ids r)
  (if (null? ids) '() (cons (vref r (car ids)) (int-dag-args (cdr ids) r))))
(define (int-dag-run g x p vals)
  (let* ((nodes (vref g 0)) (n (vlength nodes)) (r (make-vector n #f)))
    (if (vref g 2) (set! *int-pl-seen* #t))
    (let loop ((i 0))
      (if (< i n)
          (let ((nd (vref nodes i)))
            (vset! r i
                   (if (equal? (car nd) 'leaf)
                       (let ((v (cdr nd)))
                         (if (symbol? v) (if (equal? v x) p (let ((pr (assoc v vals))) (if pr (cadr pr) v))) v))
                       (let ((args (int-dag-args (cdr nd) r)) (k (hash-ref int-hyp-heads (car nd) #f)))
                         (if (equal? k #t) (int-hyp-head (car nd) args) (cons (car nd) args)))))
            (loop (+ i 1)))))
    (vref r (vref g 1))))
(define (int-subst-top e x p vals)
  (if (not (pair? e))
      (int-subst-vals e x p vals)
      (let ((m (hash-ref *int-dag-memo* e #f)))
        (cond ((vector? m) (int-dag-run m x p vals))
              (m (let ((g (int-dag-build e)))
                   (hash-set! *int-dag-memo* e g)
                   (int-dag-run g x p vals)))
              (else
               (begin
                 (if (>= *int-dag-memo-n* 32)
                     (begin (set! *int-dag-memo* (make-hash)) (set! *int-dag-memo-n* 0)))
                 (hash-set! *int-dag-memo* e #t)
                 (set! *int-dag-memo-n* (+ *int-dag-memo-n* 1))
                 (int-subst-vals e x p vals)))))))
; подстановка + int-hyp: то, что стояло в int-cx-at / int-real-points-p / int-positive-base-points-ps
; (int-hyp (foldl replace-expr … (replace-expr e x p) vals))
(define (int-subst-hyp e x p vals)
  (if (and (number? p) (every? (lambda (pr) (number? (cadr pr))) vals))
      (int-subst-top e x p vals)
      (int-hyp (foldl (lambda (acc pr) (replace-expr acc (car pr) (cadr pr))) (replace-expr e x p) vals))))
(define (int-val-at d x p vals)
  (if (and (number? p) (every? (lambda (pr) (number? (cadr pr))) vals))
      (let ((s (begin (set! *int-pl-seen* #f) (int-subst-top d x p vals))))
        (try (eval-num (if *int-pl-seen* (int-pl-subst s) s))
             (lambda (err) #f)))
      (try (eval-num (int-pl-subst (int-hyp (foldl (lambda (acc pr) (replace-expr acc (car pr) (cadr pr)))
                                                   (replace-expr d x p) vals))))
           (lambda (err) #f))))
(define (int-abs-at d x p vals)
  (let ((v (int-val-at d x p vals)))
    (and v (try (num-abs v) (lambda (err) #f)))))

; числовое значение как пара (re . im) | #f: вещественное, (* c %i), (+ re (* im %i)) — формы eval-num
(define (int-cx-parts v)
  (cond ((real-numeric? v) (cons v 0))
        ((and (op-expr? v) (equal? (car v) '*) (= (length v) 3)
              (real-numeric? (nth v 1)) (equal? (nth v 2) '%i))
         (cons 0 (nth v 1)))
        ((and (op-expr? v) (equal? (car v) '+) (= (length v) 3) (real-numeric? (nth v 1))
              (op-expr? (nth v 2)) (equal? (car (nth v 2)) '*) (= (length (nth v 2)) 3)
              (real-numeric? (nth (nth v 2) 1)) (equal? (nth (nth v 2) 2) '%i))
         (cons (nth v 1) (nth (nth v 2) 1)))
        (else #f)))


; tol — допуск невязки относительно 1 + |e|; pts — точки.
; Состояние: 'ok (невязка мала во всех вычислимых точках, их не меньше двух), 'bad (где-то велика),
; 'skip (вычислимых точек меньше двух — проверить нечем)
; Допуск относительный, поэтому при огромном |e| во всех точках (множитель e⁶⁴ и т. п.) невязка порядка 1 не видна:
; hebisch/9242 — ответ без слагаемого x при f = 1 + (8x+24)·e^(…−8x)/(x+4) проходил (|e| ≈ 1e28). Тогда
; дополнительно — дальние точки int-far-points, где такой множитель мал: расхождение в любой из них — 'bad.
(define int-far-points '(10 30 -10 -30))
(define int-far-big 1000000)        ; |e| больше этого во ВСЕХ вычислимых точках — смотреть дальние
; CHECK.ZERO: допуск tol·(1 + |e|) абсолютный при малом |e|, и «F′ − f мало» там ничего не доказывает: F = 0 проходила как
; первообразная f ~ 1e-8 (hebisch/4586: e^(e³) ≈ 5·10⁸ в знаменателе, подстановка u давала R = 0). Если |e| < int-weak-f во ВСЕХ
; вычислимых точках, численное совпадение — слабое свидетельство: статус 'weak, и вызывающий решает точной проверкой (zero-test).
; int-numeric-status-at (остальные вызывающие) по-прежнему отдаёт 'ok.
(define int-weak-f 0.0001)
(define (int-weak-evidence? bs) (and (pair? bs) (every? (lambda (b) (< b int-weak-f)) bs)))
; CHECK.BRANCH: точки пробных параметров — числа, и у ответов с log(отношение) (Li₂-ответы главы 3:
; «3.3 #6» и родня) знак отношения e·f − d·g, а с ним ветвь логарифма, зависит от приписанных значений:
; на одной таблице невязка выходит 2πi·k/(d+e·x) (чисто мнимая), на другой — 0. Вторая таблица значений
; проверяет те же точки в области, где значения вещественны, и принимает только полное совпадение ('ok).
(define int-test-params-2 '(31/10 11/10 19/10 13/10 23/10 29/10 17/10 7/10 41/10 43/10 37/10 47/10))
; точка «выбор ветви»: невязка чисто мнимая (|Re| ≈ 0, |Im| > 0) или нулевая
(define (int-branch-flag pr)
  (let ((a (int-cx-parts (car pr))) (b (int-cx-parts (cdr pr))))
    (and a b
         (let* ((re (car a)) (im (cdr a))
                (bm (sqrt (+ (* (car b) (car b)) (* (cdr b) (cdr b))))))
           (cond ((and (< (abs re) 0.000000001) (> (abs im) 0)) 'imag)
                 ((and (< (abs im) 0.000000001) (< (abs re) (* 0.000001 (+ 1 bm)))) 'small)
                 (else #f))))))
; невязка чисто мнимая (log(a) − log(b) при a, b < 0 отличается на 2πi) в части точек и нулевая в остальных
; — выбор ветви, а не расхождение производных (подынтегральное там само комплексное, сверять нечего)
(define (int-branch-signature? vs)
  (and (>= (length vs) 2)
       (let ((fl (map int-branch-flag vs)))
         (and (not (member? #f fl)) (member? 'imag fl)))))
; один проход по точкам: список (статус значения-в-точках); real-only — точки с комплексным значением
; любой из сторон не судят (сверка только там, где обе стороны вещественны)
(define (int-numeric-scan dfe e x tol pts tbl real-only)
  (let* ((ps (int-symbols (list '+ dfe e) x))
         (vals (map2 list ps tbl))
         (bs '()) (rs '()) (vs '()))
    (for-each
     (lambda (p)
       (let* ((av (int-val-at dfe x p vals)) (bv (int-val-at e x p vals))
              (a (and av (try (num-abs av) (lambda (err) #f))))
              (b (and bv (try (num-abs bv) (lambda (err) #f)))))
         ; CHECK.NAN: переполнение double (|значение| ≥ 1e300, ∞, NaN) — точка не судит и здесь; если судящих точек
         ; остаётся меньше двух — 'skip (решает следующая ступень), а заведомо неверный ответ в судящих точках — 'bad
         (if (and a b (< a 1e300) (< b 1e300)
                  (or (not real-only) (and (real-numeric? av) (real-numeric? bv))))
             (begin (set! bs (cons b bs))
                    (set! vs (cons (cons av bv) vs))
                    (set! rs (cons (< a (* tol (+ 1 b))) rs))))))
     pts)
    (list (cond ((< (length rs) 2) 'skip)
                ((not (every? (lambda (r) r) rs)) 'bad)
                ((and (pair? bs) (every? (lambda (b) (> b int-far-big)) bs)
                      (any? (lambda (p)
                              ; переполнение double (∞, NaN) — точка не судит: f^(c(a+bx)²) при x = −10 даёт e⁹⁷⁵
                              (let ((a (int-abs-at dfe x p vals)) (b (int-abs-at e x p vals)))
                                (and a b (< a 1e300) (< b 1e300) (not (< a (* tol (+ 1 b)))))))
                            int-far-points))
                 'bad)
                ((int-weak-evidence? bs) 'weak)
                (else 'ok))
          vs)))
(define (int-numeric-status-at dfe e x tol pts)
  (let ((s (int-numeric-status-w dfe e x tol pts)))
    (if (equal? s 'weak) 'ok s)))
(define (int-numeric-status-w dfe e x tol pts)
  (let* ((r (int-numeric-scan dfe e x tol pts int-test-params #f))
         (s (car r)))
    (cond ((and (equal? s 'bad) (int-branch-signature? (cadr r)))
           (if (equal? (car (int-numeric-scan dfe e x tol pts int-test-params-2 #t)) 'ok) 'ok s))
          ((and (member? s '(ok weak)) (int-scale-blind? (cadr r)) (int-small-scale-bad? dfe e x tol pts)) 'bad)
          (else s))))
; CHECK.FAKES: допуск tol·(1 + |f|) относительный, и когда |f| во ВСЕХ точках велик (> int-abs-big: sinh⁴ при пробных
; c + d·x ≈ 3…9, |f| ~ 1e5…1e32) или мал (< int-weak-f: csch², |f| ~ 1e-7…1e-15), «совпало» не видит ни абсолютной ошибки
; (подделка F + x/1000 при |f| > 1e4 проходила: 6.1.7/293, 6.1.3/36, 6.6.3/129), ни относительной в 10⁻³ (×(1 + 10⁻³) при
; 'weak принималась без точной проверки: 6.1.1/145, 6.1.7/176). Тогда та же сверка повторяется при параметрах, в 10 раз
; меньших (знаки и порядок параметров те же; аргументы c + d·x малы, |f| умеренный): 'bad там — отказ. 'skip/'ok/'weak
; второго прохода исход не меняют (ничего не принимается сверх прежнего). Невязка чисто мнимая — выбор ветви, не отказ.
(define int-abs-big 1000)
(define int-test-params-small (map (lambda (v) (/ v 10)) int-test-params))
(define (int-scale-blind? vs)
  (let ((bs (filter (lambda (b) b) (map (lambda (pr) (try (num-abs (cdr pr)) (lambda (err) #f))) vs))))
    (and (pair? bs)
         (or (every? (lambda (b) (> b int-abs-big)) bs)
             (every? (lambda (b) (< b int-weak-f)) bs)))))
(define (int-small-scale-bad? dfe e x tol pts)
  (let ((r (int-numeric-scan dfe e x tol pts int-test-params-small #f)))
    (and (equal? (car r) 'bad) (not (int-branch-signature? (cadr r))))))

; Шаг INT.BR: вещественное ли значение (допускается мнимый шум дробных степеней)
(define (int-real-val? v)
  (cond ((real-numeric? v) #t)
        ((and (op-expr? v) (equal? (car v) '+) (= (length v) 3) (real-numeric? (nth v 1))
              (op-expr? (nth v 2)) (equal? (car (nth v 2)) '*) (= (length (nth v 2)) 3)
              (equal? (nth (nth v 2) 2) '%i) (real-numeric? (nth (nth v 2) 1)))
         (< (abs (nth (nth v 2) 1)) 0.000000001))
        (else #f)))

; точки x < 0, где e определено и вещественно (при параметрах — пробные числа); #t, если таких не меньше двух
; WRONG.1: дальние точки — область √(x²−a²) начинается за |a| (|x| > 1.5 у √(4x²−9)); список из точек
; около нуля считал «при x < 0 подынтегральное не вещественно» и пропускал ветвь
(define int-neg-test-points '(-3/10 -47/100 -71/100 -137/100 -11/5 -267/100 -3 -37/10 -51/10 -73/10))
(define (int-real-on-neg? e x) (int-real-on-neg-all? (list e) x int-neg-test-points))

; ближайшие к нулю точки: проверка int-check только в них (дальше за корнем радикала главные значения √u·√v и √(u·v)
; расходятся знаком, хотя ответ на своём интервале верен)
(define int-neg-near-points '(-3/10 -47/100))

; то же для списка выражений: в точке вещественны ВСЕ (иначе ветви главных значений не обязаны сходиться);
; pts — точки; возвращает точки, где все выражения вычислились вещественно
(define (int-real-points-p es x pts params)
  (let* ((ps (int-dedupe (append-map (lambda (e) (int-symbols e x)) es)))
         (vals (map2 list ps params)))
    (filter (lambda (p)
              (every? (lambda (e)
                        (try (int-real-val? (eval-num (int-subst-hyp e x p vals)))
                             (lambda (err) #f)))
                      es))
            pts)))
(define (int-real-points es x pts) (int-real-points-p es x pts int-test-params))

; нужно хотя бы две вещественные точки (для двух точек — обе)
(define (int-real-on-neg-all? es x pts)
  (>= (length (int-real-points es x pts)) 2))

(define (int-numeric-zero-at? dfe e x tol pts) (equal? (int-numeric-status-at dfe e x tol pts) 'ok))

(define (int-numeric-zero? dfe e x) (int-numeric-zero-at? dfe e x 0.0000001 int-test-points))

; WRONG.2: F′ − f, раскрытая символьно. Если после expand остаётся ПРОСТОЕ (рациональное по x и параметрам)
; ненулевое выражение — ответ точной первообразной не является (например, потеряно слагаемое 14/x³ рядом
; с e^(e⁵)/x² ≈ 10⁶⁴); численная проверка этого не видит из-за относительного допуска.
(define (int-simple-residual? e)
  (cond ((or (number? e) (symbol? e)) #t)
        ((op-expr? e)
         (and (member? (car e) '(+ - * / ^))
              (if (equal? (car e) '^) (and (= (length e) 3) (integer? (nth e 2))) #t)
              (every? int-simple-residual? (cdr e))))
        (else #f)))
(define (int-residual-expanded F f x)
  (try (simplify (expand (list '- (int-diff x F) f))) (lambda (err) #f)))
; WRONG.2: слагаемые f; дробь с суммой в числителе раскладывается почленно (теряемое слагаемое 14/x³
; в hebisch/4973 записано именно так: (…+14)/x³).
(define (int-additive-terms f)
  (cond ((and (op-expr? f) (equal? (car f) '+) (> (length f) 2)) (cdr f))
        ((and (op-expr? f) (equal? (car f) '/) (= (length f) 3)
              (op-expr? (nth f 1)) (equal? (car (nth f 1)) '+) (> (length (nth f 1)) 2))
         (map (lambda (t) (list '/ t (nth f 2))) (cdr (nth f 1))))
        ; произведение с суммой-множителем: 14/x³ = x⁻³·(…+14) — раскладываем почленно (остальные множители в каждом)
        ((and (op-expr? f) (equal? (car f) '*)
              (any? (lambda (q) (and (op-expr? q) (equal? (car q) '+) (> (length q) 2))) (cdr f)))
         (let* ((fs (cdr f))
                (s (car (filter (lambda (q) (and (op-expr? q) (equal? (car q) '+) (> (length q) 2))) fs)))
                (others (filter (lambda (q) (not (equal? q s))) fs)))
           (map (lambda (t) (cons '* (append others (list t)))) (cdr s))))
        (else (list f))))
(define (int-f-term-abss f x p vals)
  (let loop ((ts (int-additive-terms f)) (mn #f) (mx #f))
    (if (null? ts)
        (and mn (cons mn mx))
        (let ((v (int-cx-at (car ts) x p vals)))
          (if (or (not v) (= (abs (car v)) 0))
              (loop (cdr ts) mn mx)
              (let ((a (abs (car v))))
                (loop (cdr ts) (if (or (not mn) (< a mn)) a mn) (if (or (not mx) (> a mx)) a mx))))))))
; есть ли в f слагаемые, различающиеся по модулю сильнее, чем видит относительный допуск double-проверки
(define (int-scale-disparity? f x)
  (let* ((ps (int-symbols f x)) (vals (map2 list ps int-test-params)))
    (any? (lambda (p)
            (let ((tm (try (int-f-term-abss f x p vals) (lambda (err) #f))))
              (and tm (cdr tm) (> (cdr tm) (* 1000000000000 (+ 1 (car tm)))))))
          int-test-points)))
; WRONG.2: потеря слагаемого ищется у любого ответа (подынтегральное может быть записано дробью); остаток
; подтверждаем together-нормализацией, чтобы несокращённый рациональный остаток верного ответа не считался ошибкой
; (x^6/(a+bx)^4 и подобные). Дорогие expand/together — только при гигантском разбросе слагаемых f.
(define (int-simple-residual-bad? F f x)
  (and (int-scale-disparity? f x)
       (let ((de (int-residual-expanded F f x)))
         (and (pair? de) (int-simple-residual? de)
              (let ((tg (try (simplify (together (list '- (int-diff x F) f))) (lambda (err) #f))))
                (and (pair? tg) (int-simple-residual? tg)))))))
; ---------- INT.NUMCHK: проверка САМОГО ответа численной производной ----------
; Проверки выше дифференцируют F формально (int-diff) и сверяют численно производную; тождества упрощения,
; верные «алгебраически» (√(u²) = u, √(−a)·√(−b) = √(a·b)), пропускают F, неверную как функция при главных
; значениях (INT.OWN.B13CHK: 13 ложных ответов старого пилота, research/intown/numchk-wrong.tsv).
; Здесь F проверяется как функция: центральная разность с шагом h и h/2 в вещественных точках x > 0 и x < 0.

; параметры: набор int-test-params (положительные). Второй набор с отрицательными значениями замерен и
; отброшен: у ответов с радикалами он переключает ветви самих формул (√(c/(a+bx)³) при c < 0 и т. п.), и
; проверка отвергала верные ответы (2 из 4 представителей класса на срезе 1.1); вещественность при x < 0
; уже покрывают точки −3/10 (int-real-on-neg-all?) и INT.BR.
(define int-numchk-params (list int-test-params))
; WRONG.1: при параметрах одного знака подынтегральное может быть нигде не вещественно (1/√(−b x²−π) при b > 0),
; проверка получала 'skip. Второй набор — те же значения со знаком минус; он пробуется, только если на первом
; наборе нет ни одной 'ok/-bad точки (верные ответы, принятые по положительному набору, не затрагиваются).
(define int-numchk-params-neg (list (map (lambda (v) (- 0 v)) int-test-params)))
(define int-numchk-tol 0.0001)      ; допуск |F′ − f| относительно 1 + |f|
(define int-numchk-h 1/1000)        ; шаг: h = |x|/1000
(define int-numchk-jump 0.01)       ; расхождение h и h/2 больше → скачок/особенность: точка пропускается
(define int-numchk-gross 100)       ; невязка больше 100·tol в одной точке — «грубо» (достаточно одной)
; *check-numeric-F* — включать ли проверку: #t, #f или 'risky (только ответы с ветвящимися головами — по
; умолчанию: замер шага INT.NUMCHK на срезах 1.1/1.2/4/6/7)
(define *check-numeric-F* 'risky)

; значение выражения в точке как комплекс (re . im) или #f (не вычислилось).
; Вещественное F — (v . 0); у ответов вида %i·atanh(…)/%i·log(…) значение комплексно, но мнимая часть
; постоянна по x (или это ветвь), поэтому сравнивается вещественная часть (см. int-F-point-verdict).
(define (int-cx-parts v)
  (cond ((real-numeric? v) (cons v 0.0))
        ((and (op-expr? v) (equal? (car v) '*) (= (length v) 3) (equal? (nth v 2) '%i)) (cons 0.0 (nth v 1)))
        ((and (op-expr? v) (equal? (car v) '+) (= (length v) 3) (real-numeric? (nth v 1)))
         (let ((q (int-cx-parts (nth v 2))))
           (and q (cons (+ (nth v 1) (car q)) (cdr q)))))
        (else #f)))
; ELL.3: Π с комплексными аргументами eval-num не считает — возвращает саму форму (крючок define-numeric
; для elliptic-* не зовётся: голова перехвачена встроенной ветвью F#). Подставляем Π числом, посчитанным
; на Lisp (elliptic-pi-num — Карлсон R_F/R_J), и считаем остальное eval-num; аргументы Π
; вычисляются тем же int-cx-at.
;
; ELL.3.5: один и тот же Π считается по многу раз — обычные точки (5) входят и в эллиптический набор,
; повторяются узлы внутри ответа. Держим кэш по числовой тройке (n, φ, k), округлённой до 1e-12; живёт
; одну проверку (сброс в int-check-rubi-formal и int-check-how), поэтому «свежих» значений не портит.
(define *int-ell-cache* (make-hash))
(define (int-ell-cache-reset) (set! *int-ell-cache* (make-hash)))
(define (int-ell-ckey z)
  (string-append (to-string (round (* 1000000000000.0 (car z)))) ","
                 (to-string (round (* 1000000000000.0 (cdr z))))))
(define (int-ell-pi-cached n ph k)
  (let* ((key (string-append (int-ell-ckey n) "|" (int-ell-ckey ph) "|" (int-ell-ckey k)))
         (hit (hash-ref *int-ell-cache* key 'miss)))
    (if (equal? hit 'miss)
        (let ((v (try (elliptic-pi-num n ph k) (lambda (err) #f))))
          (hash-set! *int-ell-cache* key v)
          v)
        hit)))
(define (int-ell-num-subst e x p vals)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'elliptic-pi) (= (length e) 4))
         (let ((n (int-cx-at (cadr e) x p vals))
               (ph (int-cx-at (caddr e) x p vals))
               (k (int-cx-at (nth e 3) x p vals)))
           (if (and n ph k)
               (let ((v (int-ell-pi-cached n ph k)))
                 (if v (elliptic-num-expr v) e))
               e)))
        ; ELL.3.1: atan2 с комплексным аргументом встроенная ветвь не считает; в ответах главы 6 он
        ; постоянная по x внутри амплитуды E — подставляем главную ветвь (см. elliptic-atan2-num).
        ((and (equal? (car e) 'atan2) (= (length e) 3))
         (let ((y (int-cx-at (cadr e) x p vals))
               (z (int-cx-at (caddr e) x p vals)))
           (if (and y z)
               (let ((v (try (elliptic-atan2-num y z) (lambda (err) #f))))
                 (if v (elliptic-num-expr v) e))
               e)))
        (else (cons (car e) (map (lambda (u) (int-ell-num-subst u x p vals)) (cdr e))))))
(define (int-ell-num-needs? e)
  (cond ((not (pair? e)) #f)
        ((or (equal? (car e) 'elliptic-pi) (equal? (car e) 'atan2)) #t)
        (else (any? int-ell-num-needs? (cdr e)))))
(define (int-cx-at e x p vals)
  ; ELL.3: Π считаем на Lisp ДО eval-num: у встроенной ветви при комплексном аргументе возвращается форма,
  ; а на части вещественных квадратура Симпсона не завершается (прогон 881 висел), поэтому заменяем Π
  ; числом заранее; если аргументы Π не числа — точка не вычисляется (#f), а не «догадка». Так же atan2.
  (let* ((e2 (if (int-ell-num-needs? e) (int-ell-num-subst e x p vals) e))
         (v (cond ((equal? e2 '%i) (cons 0.0 1.0))   ; ELL.3: модуль Π у Rubi бывает ровно %i
                  ((int-ell-num-needs? e2) #f)
                  (else (try (int-cx-parts (eval-num (int-subst-hyp e2 x p vals)))
                             (lambda (err) #f))))))
    v))


; вердикт по точке: 'skip (не вычислилось, скачок F или ветви), 'ok, 'bad (невязка), 'gross (невязка велика).
; Дёшево: сначала одна центральная разность с шагом h; если она уже сошлась с f — 'ok (2 eval-num).
; Иначе (подозрение) — шаг h/2, Ричардсон dr = (4·d(h/2) − d(h))/3 и проверка скачка |d(h) − d(h/2)|:
; большой скачок — особенность/ветвь, пропуск. Сравнивается ВЕЩЕСТВЕННАЯ часть: у ответов вида %i·atanh(…)
; и %i·log(…) мнимая часть постоянна (или это ветвь), а сама первообразная — вещественная часть.
; WRONG.2: при гигантском разбросе слагаемых f численную производную F не судим (округление double даёт
; ошибку порядка старшего слагаемого); потерю ловит символьный остаток — int-simple-residual-bad?.

; CHECK.DUAL: производная F в точке — дуальными числами (dual-eval-parts, lib/dual.lisp), без шага h и без «скачка» центральной
; разности: совпадение F′(p) с f(p) до int-dual-tol·(1 + |f|) — 'ok сразу (нет ложных 'bad/'skip у верных ответов, где разность
; шумела: на 322 эталонах корпуса 9 верных ответов получали 'bad конечной разностью, дуальные — 4). Несовпадение дуальной
; производной ОТВЕРГАТЬ не может: в double она страдает от сокращения больших слагаемых (log(A + B√P) при A ≈ −B√P:
; относительная ошибка 1.6e-3 у верного ответа ∫(28−5x)/(x√(4x³−15x²+8x+16)), кручение 7) — при несовпадении (и при отказе
; dual-eval: голова без производной, полюс) вердикт даёт прежняя центральная разность с проверкой скачка, которая шум видит.
; Применяется, когда значение F и её производная вещественны (мнимая часть ≤ 1e-9): у комплексных значений eval-num на разрезе
; даёт ветвь по знаку нуля мнимой части (отрицательное основание из sin(…) и то же число константой дают сопряжённые (−a)^p).
; *int-dual* #f — выключатель для сравнения «до/после».
(define *int-dual* #t)
(define int-dual-tol 0.00001)
(define (int-dual-real? c) (<= (abs (cdr c)) (* 0.000000001 (+ 1 (abs (car c))))))
; CHECK.ZERO: 'okw — совпадение при |f| < int-weak-f: допуск 1e-4·(1 + |f|) абсолютный и ничего не доказывает (F = 0 для f ~ 1e-8);
; такая точка не считается подтверждением (как 'skip), ответ с одними 'okw не получает 'ok
(define (int-ok-or-weak fv) (if (< (abs (car fv)) int-weak-f) 'okw 'ok))
(define (int-F-point-dual-ok? F f x p vals)
  (let ((fv (int-cx-at f x p vals))
        (dd (try (dual-eval-parts F x p vals) (lambda (err) #f))))
    (and fv dd (int-dual-real? (car dd)) (int-dual-real? (cdr dd))
         (<= (abs (- (car (cdr dd)) (car fv))) (* int-dual-tol (+ 1 (abs (car fv)))))
         (int-ok-or-weak fv))))
; порядок по стоимости: сначала дешёвая конечная разность (2 eval-num), дуальная производная — только там, где она не дала 'ok
(define (int-F-point-verdict F f x p vals)
  (let ((v (int-F-point-verdict-fd F f x p vals)))
    (if (and *int-dual* (not (equal? v 'ok)) (not (equal? v 'okw)))
        (or (int-F-point-dual-ok? F f x p vals) v)
        v)))
(define (int-F-point-verdict-fd F f x p vals)
  (let* ((h (if (> (abs p) 1/1000) (* (abs p) int-numchk-h) int-numchk-h))
         (fv (int-cx-at f x p vals))
         (fp (and fv (not (equal? h 0)) (int-cx-at F x (+ p h) vals)))
         (fm (and fp (int-cx-at F x (- p h) vals))))
    (if (or (not fv) (not fp) (not fm))
        'skip
        (let* ((scale (+ 1 (abs (car fv))))
               (d1 (/ (- (car fp) (car fm)) (* 2 h)))
               (err1 (abs (- d1 (car fv)))))
          (if (<= err1 (* int-numchk-tol scale))
              (int-ok-or-weak fv)
              (let* ((h2 (/ h 2))
                     (fp2 (int-cx-at F x (+ p h2) vals)) (fm2 (int-cx-at F x (- p h2) vals)))
                (if (or (not fp2) (not fm2))
                    'bad
                    (let* ((d2 (/ (- (car fp2) (car fm2)) h))
                           (dr (/ (- (* 4 d2) d1) 3))
                           (err (abs (- dr (car fv))))
                           (jump (abs (- d1 d2))))
                      (cond ((> jump (* int-numchk-jump scale)) 'skip)   ; скачок F или ветвь: судить нельзя
                            ((<= err (* int-numchk-tol scale)) (int-ok-or-weak fv))
                            ((> err (* int-numchk-gross int-numchk-tol scale)) 'gross)
                            (else 'bad))))))))))

; точки проверки: три штуки (стоимость одной проверки ≈ 18 eval-num): при x < 0 — если подынтегральное там
; вещественно (как int-real-on-neg-all?), иначе третья точка — ещё одна положительная
; WRONG.1: фиксированные точки (0,3; 0,71; 1,37) могут целиком лежать вне области (√(4x²−9) при |x| < 1,5,
; √(x²−a²), корень 4-й степени): проверка получала 'skip и пропускала ответ, неверный на другой ветви.
; Если в обычных точках подынтегральное не вещественно — берём по две вещественные точки с каждой стороны.
(define int-numchk-grid
  '(3/10 47/100 71/100 137/100 8/5 17/10 11/5 3 37/10 51/10 73/10
    -3/10 -47/100 -71/100 -137/100 -8/5 -17/10 -11/5 -3 -37/10 -51/10 -73/10))
(define (int-numchk-default-points-p f x params)
  (if (int-real-on-neg-all? (list f) x int-neg-near-points)
      (list 3/10 71/100 -3/10)
      (list 3/10 71/100 137/100)))
(define (int-numchk-stable? f x p params)
  (let ((h (if (> (abs p) 1/1000) (* (abs p) int-numchk-h) int-numchk-h)))
    (= 2 (length (int-real-points-p (list f) x (list (- p h) (+ p h)) params)))))
(define (int-numchk-points-for-p F f x params)
  ; RUBI.TRIG: у f с дробной степенью одного тригонометрического семейства (cos^(5/2)·√(b cos)) в точках, где основание
  ; отрицательно, F и f совпадают лишь с точностью до знака мнимого нуля (ветвь) — берём точки, где все основания > 0
  (let ((pb (if (and (int-trig-frac-power? f) (int-one-trig-family? f))
                (int-positive-base-points-ps (int-symbols (list '+ F f) x) f x params)
                '())))
    (if (pair? pb) pb (int-numchk-points-for-p* F f x params))))
(define (int-numchk-points-for-p* F f x params)
  (let ((def (int-numchk-default-points-p f x params)))
    ; точки выбираются по вещественности ПОДЫНТЕГРАЛЬНОГО: ответ F может быть комплексным
    ; (√b при отрицательном параметре), но производная на вещественной области обязана совпасть с f
    (let ((real-def (int-real-points-p (list f) x def params)))
      (if (= (length real-def) (length def))
          def
          (let* ((ps (filter (lambda (p) (int-numchk-stable? f x p params))
                             (int-real-points-p (list f) x int-numchk-grid params)))
                 (pos (filter (lambda (p) (> p 0)) ps))
                 (neg (filter (lambda (p) (< p 0)) ps))
                 (pick (append (take pos 2) (take neg 2))))
            (cond ((>= (length pick) 2) pick)
                  ((>= (length ps) 2) (take ps 3))
                  (else def)))))))
; три точки без ответа F (свёртка корней): обычный набор
(define (int-numchk-points f x) (int-numchk-default-points-p f x int-test-params))


; ответ с эллиптическими функциями: eval-num считает их ГЛАВНЫМ значением (F(φ|m) только при |φ| ≤ π/2),
; а формулы Rubi используют продолжение по периодам — при больших x это смена периода, а не ошибка ответа
; (замер: (a+b·x²)²√(c+d·x²)/x^(9/2), x = 1,37 — невязка 33 против 13,7 при верной формуле). Такие ответы
; численной проверкой F не судятся ('skip) — см. int-check-F-status.
(define (int-ell-answer? e)
  (cond ((op-expr? e)
         (or (member? (car e) '(elliptic-f elliptic-e elliptic-pi elliptic-k))
             (any? int-ell-answer? (cdr e))))
        (else #f)))

; ELL.2: численная проверка ответа с эллиптическими функциями.
; eval-num считает F/E/Π главным значением (|φ| ≤ π/2), а формулы Rubi используют продолжение по периодам
; и комплексный модуль; поэтому в произвольной точке F′ и f расходятся знаком мнимой части (ветвь √) или
; на период — это не ошибка ответа (4.7.5 #70: в x = 3/10 F′ = −f, а в 137/100 и 8/5 совпадает до 1e-14).
; Судим только по точкам, где И f, И F′ вещественны: там ветви совпадают, верный ответ даёт
; |F′−f| ≤ 1e-7·(1+|f|). Принимаем при ≥ 3 совпадениях (как strong в оракуле стенда); расхождения
; в остальных точках не засчитываются — у 67 эталонов корпуса dF = −f лишь в части точек (ветвь
; главного значения). Ничего не подтвердили — 'skip (нечем проверить), а не 'bad.
(define (int-ell-real-part? c) (< (abs (cdr c)) (* 0.000000001 (+ 1 (abs (car c))))))
; точки: пять пробных и девять узлов сетки двух знаков (|x| ≤ 2,67). Полный int-numchk-grid (22 узла)
; давал 27 точек и на Π-ответах стоил квадратуры в каждой; для вердикта хватает ≥ 3 совпадений, а
; разброс по величине и знаку сохранён (девять точек: 41/100 … 2,67 и те же с минусом).
(define int-ell-points (append int-test-points '(41/100 137/100 8/5 267/100
                                                 -41/100 -137/100 -8/5 -267/100)))
; ELL.3.1: точка засчитывается, если |F′−f| мал по модулю (пара (re . im) → sqrt(re²+im²)). Требование
; вещественности снято: у части эталонов главы 6 (%i, atan2, sinh/cosh) вещественных точек вообще нет, а
; невязка при этом ровно ноль; невязка «ветви» (|F′−f| ~ |f|) по-прежнему не засчитывается и не судится.
(define (int-ell-mag c) (sqrt (+ (* (car c) (car c)) (* (cdr c) (cdr c)))))
; dfe передаётся готовым: int-check-how и int-check-rubi-formal уже его посчитали, второй int-diff
; удваивал стоимость проверки (профиль 881: diff 17 %, проверка 83 %, из неё половина — этот повтор).
; CHECK.FAKES: (1) совпадение засчитывается только при |f| ≤ int-abs-big: при |f| ~ 1e4…1e8 допуск 1e-7·|f| не видит
; абсолютной ошибки, и подделка F + x/1000 набирала три совпадения в точках с огромным |f| (4.2.3.1/158, /159).
; (2) «F′ = −f» (ветвь) в точке — анти-совпадение; ответ принимается, только если совпадений больше, чем анти-совпадений:
; у −F они меняются местами, и из пары F, −F (верна не больше чем одна) раньше принимались обе (4.2.2.2/1–/3, 1.1.2.4/867:
; у ответов 18–21 совпадение против 5–8 анти-совпадений). Проход останавливается, как только исход решён.
;
; CHECK.BRANCH (эллиптика, «хорошие точки»): главные ветви f и F′ в произвольной точке не обязаны совпадать (√a·√b ≠ √(ab)), и
; правило «совпадений больше анти-совпадений» не отличает верный ответ (1.1.1.7/8: 4 совпадения из 26) от подделки со сменой знака
; слагаемого (4.2.2.2/0, /3: 5–7 из 26). Поэтому сначала ищем точки (x и набор параметров), где ВСЕ ветви вещественны и далеко от
; разрезов: основания дробных степеней, √ и аргументы log > 0, аргументы asin/acos/atanh в (−1, 1), амплитуда φ у F/E/Π вещественна,
; |φ| < π/2, m = k² вещественно и 1 − m·sin²φ > 0 (у Π ещё 1 − n·sin²φ > 0), — в F′ и в f одновременно (условия собираются по
; разности F′ − f). Там каждая ветвь — положительная вещественная, тождества √a·√b = √(ab), log a + log b = log(ab) верны, и верный
; ответ совпадает с f во всех таких точках, а неверный — почти нигде. Головы вне списка (polylog, ₂F₁, …) — хороших точек нет.
; Вердикт: расхождение в хорошей точке — 'bad; ≥ int-cb-min совпадений и ни одного расхождения — 'ok; иначе #f, и решает
; большинство по широкой выборке параметров (int-ell-status-wide ниже; правило «≥ 3 и больше анти-совпадений» по двум наборам
; из ELL.2/CHECK.FAKES выше им заменено).
(define int-cb-margin 0.000001)
(define int-cb-min 5)
(define int-cb-want 8)
(define int-cb-give-up 12)
(define int-cb-safe-heads '(+ * - / sin cos tan cot sec csc sinh cosh tanh coth sech csch exp abs))
(define (int-cb-collect e)
  (cond ((not (pair? e)) '())
        ((and (equal? (car e) '^) (= (length e) 3))
         (append (if (integer? (nth e 2)) '() (list (list 'pos (nth e 1))))
                 (int-cb-collect (nth e 1)) (int-cb-collect (nth e 2))))
        ((and (member? (car e) '(sqrt log)) (= (length e) 2))
         (cons (list 'pos (cadr e)) (int-cb-collect (cadr e))))
        ((and (member? (car e) '(asin acos atanh)) (= (length e) 2))
         (cons (list 'unit (cadr e)) (int-cb-collect (cadr e))))
        ((and (member? (car e) '(asec acsc acoth)) (= (length e) 2))
         (cons (list 'out (cadr e)) (int-cb-collect (cadr e))))
        ((and (equal? (car e) 'acosh) (= (length e) 2))
         (cons (list 'pos (list '+ -1 (cadr e))) (int-cb-collect (cadr e))))
        ((and (member? (car e) '(atan acot asinh acsch)) (= (length e) 2))
         (cons (list 'real (cadr e)) (int-cb-collect (cadr e))))
        ((and (equal? (car e) 'atan2) (= (length e) 3))
         (cons (list 'atan2 (cadr e) (caddr e)) (append (int-cb-collect (cadr e)) (int-cb-collect (caddr e)))))
        ((and (member? (car e) '(elliptic-f elliptic-e)) (= (length e) 3))
         (cons (list 'ell (cadr e) (caddr e)) (append (int-cb-collect (cadr e)) (int-cb-collect (caddr e)))))
        ((and (equal? (car e) 'elliptic-pi) (= (length e) 4))
         (cons (list 'ellpi (cadr e) (caddr e) (nth e 3))
               (append (int-cb-collect (cadr e)) (int-cb-collect (caddr e)) (int-cb-collect (nth e 3)))))
        ((and (member? (car e) '(elliptic-k elliptic-e)) (= (length e) 2))
         (cons (list 'ellk (cadr e)) (int-cb-collect (cadr e))))
        ((member? (car e) int-cb-safe-heads) (apply append (map int-cb-collect (cdr e))))
        (else (list (list 'never)))))
(define (int-cb-real v) (and v (<= (abs (cdr v)) (* 0.000000001 (+ 1 (abs (car v))))) (car v)))
(define (int-cb-rv e x p vals) (int-cb-real (int-cx-at e x p vals)))
; m = k² вещественное (k бывает %i или √(отрицательного)): возвращает m или #f
(define (int-cb-m k x p vals)
  (let ((v (int-cx-at k x p vals)))
    (and v (int-cb-real (cons (- (* (car v) (car v)) (* (cdr v) (cdr v))) (* 2 (car v) (cdr v)))))))
(define (int-cb-ell-ok? ph k n x p vals)
  (let ((r (int-cb-rv ph x p vals)) (m (int-cb-m k x p vals)))
    (and r m (< (abs r) (- 1.5707963267948966 int-cb-margin))
         (let ((s2 (* (sin r) (sin r))))
           (and (> (- 1 (* m s2)) int-cb-margin)
                (or (not n) (let ((nv (int-cb-rv n x p vals))) (and nv (> (- 1 (* nv s2)) int-cb-margin)))))))))
(define (int-cb-cond-ok? c x p vals)
  (let ((kind (car c)))
    (cond ((equal? kind 'pos) (let ((r (int-cb-rv (cadr c) x p vals))) (and r (> r int-cb-margin))))
          ((equal? kind 'unit) (let ((r (int-cb-rv (cadr c) x p vals))) (and r (< (abs r) (- 1 int-cb-margin)))))
          ((equal? kind 'out) (let ((r (int-cb-rv (cadr c) x p vals))) (and r (> (abs r) (+ 1 int-cb-margin)))))
          ((equal? kind 'real) (if (int-cb-rv (cadr c) x p vals) #t #f))
          ((equal? kind 'atan2) (let ((y (int-cb-rv (cadr c) x p vals)) (z (int-cb-rv (caddr c) x p vals)))
                                  (and y z (or (> z int-cb-margin) (> (abs y) int-cb-margin)))))
          ((equal? kind 'ell) (int-cb-ell-ok? (cadr c) (caddr c) #f x p vals))
          ((equal? kind 'ellpi) (int-cb-ell-ok? (caddr c) (nth c 3) (cadr c) x p vals))
          ((equal? kind 'ellk) (let ((m (int-cb-m (cadr c) x p vals))) (and m (< m (- 1 int-cb-margin)))))
          (else #f))))
; наборы параметров: прежние (два знака, вторая таблица, int-alt-params) и 24 псевдослучайных (0,30…5,70 обоих знаков,
; детерминированный ЛКГ). Набор отсеивается дёшево — условиями без x (√(b − a), модуль), до перебора точек.
(define (int-cb-lcg-sets n k seed)
  (let loop ((i 0) (s seed) (cur '()) (acc '()))
    (cond ((= (length acc) n) (reverse acc))
          ((= (length cur) k) (loop i s '() (cons (reverse cur) acc)))
          (else (let* ((s2 (modulo (+ (* s 1103515245) 12345) 2147483648))
                       (v (/ (+ 30 (modulo (quotient s2 65536) 541)) 100))
                       (v2 (if (= (modulo (quotient s2 8) 2) 0) v (- 0 v))))
                  (loop (+ i 1) s2 (cons v2 cur) acc))))))
; int-alt-params определён ниже по файлу — список собирается при первом вызове
(define int-cb-nrand 100)
(define *int-cb-psets* #f)
(define (int-cb-psets)
  (or *int-cb-psets*
      (begin (set! *int-cb-psets*
                   (append (list int-test-params (car int-numchk-params-neg) int-test-params-2
                                 (map (lambda (v) (- 0 v)) int-test-params-2))
                           int-alt-params
                           (map (lambda (s) (map abs s)) (int-cb-lcg-sets int-cb-nrand 12 7))
                           (int-cb-lcg-sets int-cb-nrand 12 20261216)))
             *int-cb-psets*)))
(define int-cb-points
  (int-dedupe (append int-ell-points int-numchk-grid
                      '(13/100 9/10 29/10 43/10 61/10 -13/10 -9/10 -29/10 -43/10 -61/10))))
(define (int-cb-status dfe f x)
  (let* ((e (list '+ dfe f))
         (conds (int-dedupe (int-cb-collect e))))
    (if (any? (lambda (c) (equal? (car c) 'never)) conds)
        #f
        (let* ((cfree (filter (lambda (c) (not (contains-sym? c x))) conds))
               (cx (filter (lambda (c) (contains-sym? c x)) conds))
               (ps (int-symbols e x))
               (ok 0) (bad #f) (passed 0))
          ; наборов, прошедших условия без x, но без единой хорошей точки, больше int-cb-give-up — хороших точек у ответа,
          ; скорее всего, нет вовсе (4.2.2.2/3); дальше не ищем
          (let loop-sets ((sets (int-cb-psets)))
            (when (and (pair? sets) (not bad) (< ok int-cb-want) (not (and (= ok 0) (>= passed int-cb-give-up))))
              (let ((vals (map2 list ps (car sets))))
                (when (every? (lambda (c) (int-cb-cond-ok? c x 1 vals)) cfree)
                  (set! passed (+ passed 1))
                  (let loop-pts ((pts int-cb-points))
                    (when (and (pair? pts) (not bad) (< ok int-cb-want))
                      (let ((p (car pts)))
                        (when (every? (lambda (c) (int-cb-cond-ok? c x p vals)) cx)
                          (let ((a (int-cx-at dfe x p vals)) (b (int-cx-at f x p vals)))
                            ; |f| < int-weak-f: допуск 1e-7·(1 + |f|) абсолютный, ×(1 + 10⁻³) проходит (1.2.1.3/1074) — точку не судим
                            (when (and a b (>= (int-ell-mag b) int-weak-f) (<= (int-ell-mag b) int-abs-big))
                              (cond ((<= (int-ell-mag a) (* 0.0000001 (+ 1 (int-ell-mag b)))) (set! ok (+ ok 1)))
                                    ((> (int-ell-mag a) (* 0.0001 (+ 1 (int-ell-mag b)))) (set! bad #t))
                                    (else #f))))))
                      (loop-pts (cdr pts))))))
              (loop-sets (cdr sets))))
          (cond (bad 'bad)
                ((>= ok int-cb-min) 'ok)
                (else #f))))))
(define (int-ell-status-1 dfe F f x)
  (let ((cb (try (int-cb-status dfe f x) (lambda (err) #f))))
    (if cb cb (int-ell-status-wide dfe f x))))
; CHECK.BRANCH: хороших точек нет (у 4.2.2.2/3 их нет ни при каких параметрах: √(sin θ), √(d cos θ) и √(−sin 2θ) одного
; знака не бывают — ответ сам смешивает ветви) — большинство по ШИРОКОЙ выборке параметров. Прежнее правило брало два
; фиксированных набора (26 точек), и доля совпадений зависела от того, в какую клетку знаков они попали: 1.1.1.7/8 — 4 из 26,
; а подделка 4.2.2.2/3 со сменой знака слагаемого — 5. На 40 псевдослучайных наборах × 45 точек: верные 1.1.1.7/8, 4.2.2.2/0,
; 4.2.2.2/3 — 78 %, 95 %, 94 % совпадений, их подделки flip — 0 %, 5 %, 6 % (остальное — вещественные расхождения).
; Счёт (только точки с int-weak-f ≤ |f| ≤ int-abs-big): совпадение — |F′−f| ≤ 1e-7·(1+|f|) (у комплексных значений — только машинный нуль 1e-10, ELL.3.1);
; расхождение — F′ = −f либо вещественная f и |F′−f| > 1e-4·(1+|f|). Не больше int-wide-per-set точек на набор, до
; int-wide-target учтённых точек; 'ok — совпадений ≥ 3 и не меньше чем вдвое больше расхождений, иначе 'skip.
(define int-wide-per-set 3)
(define int-wide-target 30)
(define int-wide-max-sets 40)
(define *int-wide-psets* #f)
(define (int-wide-psets)
  (or *int-wide-psets*
      (begin (set! *int-wide-psets*
                   (let loop ((a (map (lambda (s) (map abs s)) (int-cb-lcg-sets (quotient int-wide-max-sets 2) 12 11)))
                              (b (int-cb-lcg-sets (quotient int-wide-max-sets 2) 12 29)) (acc '()))
                     (if (null? a) (reverse acc) (loop (cdr a) (cdr b) (cons (car b) (cons (car a) acc))))))
             *int-wide-psets*)))
(define (int-rotate l k) (let ((k2 (modulo k (length l)))) (append (drop l k2) (take l k2))))
; исход решён досрочно: «да» — перевес совпадений ≥ int-wide-early (ok − 2·mis), «нет» — даже все оставшиеся до int-wide-target
; точки совпадениями не дадут 2 : 1
(define int-wide-early 10)
(define (int-wide-open? ok mis)
  (and (< (+ ok mis) int-wide-target)
       (< (- ok (* 2 mis)) int-wide-early)
       (>= (+ ok (- int-wide-target ok mis)) (* 2 mis))))
(define (int-ell-status-wide dfe f x)
  (let* ((ps (int-symbols (list '+ dfe f) x))
         (ok 0) (mis 0) (i 0))
    (for-each
     (lambda (pset)
       (set! i (+ i 1))
       (when (int-wide-open? ok mis)
         (let ((vals (map2 list ps pset)) (n 0))
           (for-each
            (lambda (p)
              (when (and (< n int-wide-per-set) (int-wide-open? ok mis))
                (let ((a (int-cx-at dfe x p vals)) (b (int-cx-at f x p vals)))
                  (when (and a b (>= (int-ell-mag b) int-weak-f) (<= (int-ell-mag b) int-abs-big))
                    (let* ((mb (int-ell-mag b))
                           (neg (<= (int-ell-mag (cons (+ (car a) (* 2 (car b))) (+ (cdr a) (* 2 (cdr b)))))
                                    (* 0.0000001 (+ 1 mb))))
                           (re-ok (and (int-ell-real-part? a) (int-ell-real-part? b)
                                       (<= (abs (car a)) (* 0.0000001 (+ 1 (abs (car b)))))))
                           (mag-ok (<= (int-ell-mag a) (* 0.0000000001 (+ 1 mb))))
                           (re-bad (and (int-ell-real-part? b) (> (int-ell-mag a) (* 0.0001 (+ 1 mb))))))
                      (cond ((or re-ok mag-ok) (set! ok (+ ok 1)) (set! n (+ n 1)))
                            ((or neg re-bad) (set! mis (+ mis 1)) (set! n (+ n 1)))
                            (else #f)))))))
            (int-rotate int-cb-points (* 7 i))))))
     (int-wide-psets))
    (if (and (>= ok 3) (>= ok (* 2 mis))) 'ok 'skip)))
; ELL.2c: ответ Rubi записан с параметром m = k², а eval-num понимает модуль k; поиск движка теперь
; переводит кандидата m → k до этой проверки (rubi-int-check-search-1), как и финальная приёмка, — обе
; записи одного ответа судятся одинаково (иначе поиск принимал ответ в m, а приёмка отвергала его же в k:
; потери контроля r161, 285 задач). Проверять обе записи здесь нельзя: подделка модуля в одной записи
; оказывается верным ответом в другой.
; ELL.34: на большом ответе численная проверка в 14 точках стоит секунды и умножается на число кандидатов поиска
; (mixed/A5: 200 с против 30 с у master на том же входе; при выключенной проверке — снова 30 с). Выше порога
; по размеру разности проверку не проводим: исход тот же 'skip, который она и даёт, не набрав трёх совпадений,
; а вердикт принимает общий численный путь ниже. Обычные эллиптические ответы корпуса — 100–350 узлов.
; INT.ELL.424: порог был 400 на ОБЕ величины, но разность F′ − f в 5–7 раз больше ответа (неупрощённая производная корней и Π): верный
; ответ 4.5.1.1 #18 в 76 узлов даёт разность в 445 и отвергался (лист ∫(a+b csc)^(-1/2), а с ним ≈ 230 невзятых 4.2.4.2/4.5.4.2 с
; ответом Рича через Π); проверка такой разности стоит 3–70 мс. Теперь: ответ ≤ 600 узлов и разность ≤ 4 × 600 (mixed/A5, ответ 546 и
; разность 3 723, по-прежнему пропускается). Порог ответа 600, а не 400: ответ верхнего уровня 391–477 узлов (4.1.1.2, 4.2.4.2/1041)
; иначе отвергался и подзадача, принятая по частям, теряла задачу; slice-4 на пороге F ≤ 400: +14/−9, на нынешнем: +25/−3.
; RUBI.CH4.SLOW: 600 -> 1000 (разность ≤ 4000). Верные ответы шагов 4.5.4.2 #27/#29 (∫(a+b csc)^-2·(…), три слагаемых F/E/Π
; с буквенными A, B, a, b) — 620–780 узлов: проверка давала skip, шаг отвергался как «check», и задача 4.5.3.1/424
; шла по запасным правилам до лимита шагов (7,8 с против 2,1 с при пороге 1200). Это не ослабление: выше порога раньше
; ответ отвергался без численной проверки, теперь он принимается только при ≥ 3 совпадениях.
(define int-ell-size-limit 1000)
(define (int-ell-status dfe F f x)
  (if (or (> (int-size F) int-ell-size-limit)
          (> (int-size dfe) (* 4 int-ell-size-limit)))
      'skip
      (int-ell-status-1 dfe F f x)))

; ветвящиеся головы: дробные степени, log, atan, эллиптические, %i, root-sum, abs
(define (int-branch-risky? e)
  (cond ((op-expr? e)
         (let ((h (car e)))
           (or (and (equal? h '^) (= (length e) 3) (not (integer? (nth e 2))))
               (member? h '(sqrt log atan acot elliptic-f elliptic-e elliptic-pi root-sum abs %i))
               (any? int-branch-risky? (cdr e)))))
        (else #f)))

(define (int-check-F-on? F)
  (cond ((equal? *check-numeric-F* #t) #t)
        ((equal? *check-numeric-F* 'risky) (int-branch-risky? F))
        (else #f)))

; дробная степень НЕПОСРЕДСТВЕННО тригонометрической головы: только у таких выражений область
; вещественности может не покрывать фиксированные точки int-test-points (cos(x)^(-1/2) при x = 11/5).
; Степень произведения/суммы (sqrt(cos^-1 x·sin x), sqrt(tan x)) сюда не входит: там ответы Rubi
; (2F1, эллиптическая E) проверяются своими путями, и расширение приёма ломало INT.TQ.
(define (int-trig-base? b)
  (and (pair? b)
       (or (and (null? (cddr b)) (member? (car b) '(sin cos sec csc)))
           (and (equal? (car b) '^) (= (length b) 3) (number? (nth b 2))
                (pair? (nth b 1)) (null? (cddr (nth b 1)))
                (member? (car (nth b 1)) '(sin cos sec csc))))))
; одно семейство тригонометрии в подынтегральном: sin/csc либо cos/sec. Область вещественности
; такого выражения задаётся знаком одной функции, и фиксированные точки могут лежать вне неё;
; смесь семейств (INT.TQ: sin^(-1/2)·cos^(-1/2)) и tan/cot проверяются прежними путями —
; расширение приёма их ломало. Старая форма сводит cos к sin(u+pi/2), поэтому оба семейства допустимы.
(define (int-trig-family e)
  (cond ((not (op-expr? e)) #f)
        ((member? (car e) '(sin csc)) 'sin)
        ((member? (car e) '(cos sec)) 'cos)
        ((member? (car e) '(tan cot)) 'tan)
        (else
         (let loop ((l (cdr e)) (f #f))
           (if (null? l)
               f
               (let ((g (int-trig-family (car l))))
                 (cond ((not g) (loop (cdr l) f))
                       ((not f) (loop (cdr l) g))
                       ((equal? g f) (loop (cdr l) f))
                       (else 'mixed))))))))
(define (int-one-trig-family? e)
  (member? (int-trig-family e) '(sin cos)))
; RUBI.TRIG: основание b·cos(u): тригонометрическая голова с множителями-параметрами (одни атомы, не x)
(define (int-trig-base-scaled? b)
  (or (int-trig-base? b)
      (and (pair? b) (equal? (car b) '*)
           (= 1 (length (filter pair? (cdr b))))
           (every? (lambda (f) (or (pair? f) (and (not (equal? f 'x)) (or (number? f) (symbol? f))))) (cdr b))
           (int-trig-base? (car (filter pair? (cdr b)))))))
(define (int-trig-frac-power? e)
  (cond ((op-expr? e)
         (or (and (equal? (car e) '^) (= (length e) 3) (not (integer? (nth e 2)))
                  (int-trig-base-scaled? (nth e 1)))
             ; RUBI.TRIG: ядро печатает 1/√(cos u) как (sqrt (^ (cos u) -1)): голова sqrt, а не (^ … -1/2)
             (and (equal? (car e) 'sqrt) (= (length e) 2) (int-trig-base-scaled? (nth e 1)))
             (any? int-trig-frac-power? (cdr e))))
        (else #f)))

; RUBI.TRIG: основания дробных степеней (и sqrt) выражения
(define (int-frac-bases e)
  (cond ((not (op-expr? e)) '())
        ((and (equal? (car e) '^) (= (length e) 3) (not (integer? (nth e 2))))
         (cons (nth e 1) (int-frac-bases (nth e 1))))
        ((and (equal? (car e) 'sqrt) (= (length e) 2))
         (cons (nth e 1) (int-frac-bases (nth e 1))))
        (else (append-map int-frac-bases (cdr e)))))
; точки сетки, где ВСЕ основания дробных степеней f положительны (при пробных значениях параметров): там главные
; значения √ не зависят от знака мнимого нуля и произведения вида cos^(5/2)·√cos равны cos³ без смены ветви;
; до трёх точек, не меньше двух — иначе '()
(define (int-positive-base-points dfe f x params)
  (int-positive-base-points-ps (int-symbols (list '+ dfe f) x) f x params))
; ps — порядок параметров, как в вызывающей проверке (int-numeric-status-at: символы dfe + f;
; int-check-F-status-try-loop: символы F + f)
(define (int-positive-base-points-ps ps f x params)
  (let* ((bases (int-dedupe (int-frac-bases f)))
         (vals (map2 list ps params))
         (ok (filter (lambda (p)
                       (every? (lambda (b)
                                 (try (let ((v (eval-num (int-subst-hyp b x p vals))))
                                        (and (real-numeric? v) (> v 0.000001)))
                                      (lambda (err) #f)))
                               bases))
                     int-numchk-grid))
         (pos (filter (lambda (p) (> p 0)) ok))
         (neg (filter (lambda (p) (< p 0)) ok))
         (pick (append (take pos 2) (take neg 1))))
    (if (>= (length pick) 2) pick '())))
(define (int-trig-retry-points dfe F f x)
  (let ((p (int-positive-base-points dfe f x int-test-params)))
    (if (null? p) (int-numchk-points-for-p F f x int-test-params) p)))

; RUBI.TRIG.5: перепроверка на точках, где основания положительны, принимала ответы, верные только при cos > 0
; (4_2_2_1/216, 4_2_3_1/170: прежний ответ sin(c+π/2+dx)^(-5/2)/√(a+a sin) расходился с f в точках оракула стенда,
; например 170 при A=-0,7, B=-1,5, c=-2,3, d=-1,1, a=-1,9, x=-3,7: F′ = −105,9 при f = −144,4).
; Оракул берёт параметры любых знаков и точки по всей оси. Поэтому ответ с дробной степенью, принятый только по
; «удобным» точкам, дополнительно сверяется по модулю производной (см. ниже) на четырёх знаковых наборах параметров
; и восьми точках двух знаков; любое «bad» → ответ отвергается (движок ищет дальше). Ответы со спецфункциями
; (эллиптические) не судятся — как в int-check-F-status.
; RUBI.TRIG.6: сравнение по модулю (TRIG.5) отвергало 226 ответов, которые оракул подтверждал (там, где f комплексно,
; оракул расхождение не засчитывает). Логика оракула стенда (bench-src/oracle.mjs: judge, decide) перенесена сюда:
; 13 вещественных точек, наборы параметров (+, −, иррациональный; при неуспехе — сетка 0,1 и набор чередующихся знаков),
; точная производная int-diff, значения комплексные; расхождение при комплексном f или комплексном F (другая ветвь)
; не засчитывается; «жёсткое» (f, dF, F вещественны) отвергает набор. Отличие от оракула: точная проверка
; рационалями не делается, расхождение ≤ 1e-5 считается шумом.
(define int-or-points '(-3.7 -2.3 -1.23 -0.77 -0.41 -0.13 0.07 0.41 0.77 1.23 1.91 2.67 3.7))
(define int-or-extra-points
  (map (lambda (i) (/ (floor (+ 0.5 (* 10000 (+ -4 (* 0.1 i) 0.0137)))) 10000)) (range 81)))
(define int-or-irr '(1.4142135623730951 0.7853981633974483 0.9060939428196813 0.8660254037844386 1.2599210498948732
                     0.6931471805599453 1.1447298858494002 0.5772156649015329 1.6180339887498949 0.3010299956639812))
(define (int-or-base k)
  (/ (floor (+ 0.5 (* 100 (+ 0.7 (* 0.4 (modulo (* k 7) 5)) (* 0.13 (quotient k 5)))))) 100))
(define (int-or-sets n)
  (let ((ks (range n)))
    (list (map int-or-base ks)
          (map (lambda (k) (- 0 (int-or-base k))) ks)
          (map (lambda (k) (+ (nth int-or-irr (modulo k 10)) (* 0.0173 (quotient k 10)))) ks))))
(define (int-or-alt-set n)
  (map (lambda (k) (* (if (odd? k) -1 1) (int-or-base k))) (range n)))
(define *int-trig-wide-check* #t)   ; #f — выключить (для сравнения «до/после» в пробах)
(define (int-cx-mod c) (sqrt (+ (* (car c) (car c)) (* (cdr c) (cdr c)))))
; строка точки → 'skip | (match strong low) | ti | tb | noise | hard
(define (int-or-row fv dv Fv)
  (if (or (not fv) (not dv))
      'skip
      (let* ((av (int-cx-mod fv)) (ad (int-cx-mod dv)))
        (if (or (> av 1e100) (> ad 1e100))
            'skip
            (let* ((sc (if (> av 1) av 1))
                   (absErr (int-cx-mod (cons (- (car dv) (car fv)) (- (cdr dv) (cdr fv)))))
                   (err (/ absErr sc)))
              (cond ((<= err 1e-8)
                     (list 'match
                           (or (>= av 1e-2) (and (>= av 1e-200) (<= absErr (* 1e-8 av))))
                           (<= av 10000)))
                    ((> (abs (cdr fv)) (* 1e-12 sc)) 'ti)
                    ((and Fv (> (abs (cdr Fv)) (* 1e-12 (if (> (int-cx-mod Fv) 1) (int-cx-mod Fv) 1)))) 'tb)
                    ((<= err 1e-5) 'noise)
                    (else 'hard)))))))
; набор → (hard realMatch match strong low noise tol tb)
(define (int-or-tally rows)
  (let loop ((l rows) (hard 0) (match 0) (strong 0) (low 0) (noise 0) (tol 0) (tb 0))
    (cond ((null? l) (list hard match match strong low noise tol tb))
          ((equal? (car l) 'skip) (loop (cdr l) hard match strong low noise tol tb))
          ((pair? (car l))
           (let ((r (car l)))
             (loop (cdr l) hard (+ match 1) (if (nth r 1) (+ strong 1) strong)
                   (if (and (nth r 1) (nth r 2)) (+ low 1) low) noise tol tb)))
          ((equal? (car l) 'ti) (loop (cdr l) hard match strong low noise (+ tol 1) tb))
          ((equal? (car l) 'tb) (loop (cdr l) hard match strong low noise (+ tol 1) (+ tb 1)))
          ((equal? (car l) 'noise) (loop (cdr l) hard match strong low (+ noise 1) tol tb))
          (else (loop (cdr l) (+ hard 1) match strong low noise tol tb)))))
(define (int-or-sum ts i) (foldl (lambda (a t) (+ a (nth t i))) 0 ts))
; decide оракула: #t — ответ принимается
(define (int-or-decide tallies)
  (let ((bad-set (any? (lambda (t) (and (> (nth t 0) 0) (> (nth t 1) 0))) tallies))
        (clean (filter (lambda (t) (= (nth t 0) 0)) tallies))
        (failed (filter (lambda (t) (and (> (nth t 0) 0) (= (nth t 1) 0))) tallies)))
    (if (or bad-set (null? clean))
        #f
        (let ((match (int-or-sum clean 2)) (strong (int-or-sum clean 3)) (low (int-or-sum clean 4))
              (noise (int-or-sum clean 5)) (tol (int-or-sum clean 6)) (tb (int-or-sum clean 7)))
          (cond ((< low 3) #f)
                ((and (> noise 0) (or (< strong 7) (> (* noise 4) strong))) #f)
                ((and (= tol 0) (null? failed) (>= match 7) (>= strong 3)) #t)
                ((and (= tol 0) (< match 7)) #f)
                ((and (>= strong 7) (<= tb strong)) #t)
                ((>= strong 20) #t)
                (else #f))))))
(define (int-or-rows F D f x ps pset pts)
  (let ((vals (map2 list ps pset)))
    (map (lambda (p) (int-or-row (int-cx-at f x p vals) (int-cx-at D x p vals) (int-cx-at F x p vals))) pts)))
; #t — оракул принял бы ответ F для f
(define (int-oracle-accepts? F f x)
  (let* ((ps (int-symbols f x))
         (D (int-diff x F))
         (sets (int-or-sets (length ps)))
         (rows0 (map (lambda (s) (int-or-rows F D f x ps s int-or-points)) sets)))
    (or (int-or-decide (map int-or-tally rows0))
        (let* ((alt (int-or-alt-set (length ps)))
               (rows1 (append (map2 (lambda (s r) (append r (int-or-rows F D f x ps s int-or-extra-points))) sets rows0)
                              (list (int-or-rows F D f x ps alt (append int-or-points int-or-extra-points))))))
          (int-or-decide (map int-or-tally rows1))))))
(define (int-trig-wide-bad? F f x)
  (and *int-trig-wide-check*
       (not (int-ell-answer? F))
       (not (int-check-special? F))
       (not (try (int-oracle-accepts? F f x) (lambda (err) #t)))))

; (int-check-F-status F f x) → 'ok (F′ = f численно), 'bad (F неверна как функция), 'skip (нечем проверить).
; 'bad: грубая невязка хотя бы в одной точке либо обычная невязка не меньше чем в двух (точка × набор параметров).
; Ответы с эллиптическими функциями не проверяются ('skip): eval-num считает elliptic-f главным значением
; (|φ| ≤ π/2), а формулы Rubi используют продолжение по периодам — вдали от нуля это смена периода, не ошибка
; ответа (замер: 2 из 2 верных ответов с elliptic-f на срезе 1.1 дали «gross» при x = 3/10 и 47/100).
; Ветвящиеся головы ищутся и в f: ответ без корней для f с корнями (√(x−1)·√(1/(x−1)) = −1 при x < 1, а анзац
; по нормализованному f давал x + 1) — тоже риск ветви.
(define (int-check-F-status F f x)
  (let ((st (int-check-F-status* F f x)))
    ; RUBI.TRIG.5: принятый по «удобным» точкам ответ с дробной степенью cos/sin — ещё и по всей оси и всем знакам
    (if (and (not (equal? st 'bad)) (int-trig-frac-power? f) (int-one-trig-family? f)
             (not (int-ell-answer? F))
             (try (int-trig-wide-bad? F f x) (lambda (err) #f)))
        'bad
        st)))
(define (int-check-F-status* F f x)
  (if (or (not (int-check-F-on? (list '+ F f))) (int-ell-answer? F))
      'skip
      (let ((r1 (try (int-check-F-status-try F f x int-numchk-params) (lambda (err) 'skip))))
        (cond ((or (equal? r1 'ok) (equal? r1 'bad)) r1)
              ; 'weak — на положительной группе были частичные совпадения. Отрицательный набор
              ; может дать полноценный 'ok (нужен heur/subst/ansatz); 'bad там — ложный gross
              ; верных ответов со спецфункциями, поэтому он не отвергает.
              ((equal? r1 'weak)
               (let ((r2 (try (int-check-F-status-try F f x int-numchk-params-neg) (lambda (err) 'skip))))
                 (if (equal? r2 'ok) 'ok 'skip)))
              (else
               (let ((r2 (try (int-check-F-status-try F f x int-numchk-params-neg) (lambda (err) 'skip))))
                 (cond ((equal? r2 'bad) 'bad)
                       ((equal? r2 'ok) 'ok)
                       (else 'skip))))))))

; один набор параметров; 'skip — пробуем следующий, 'weak — был частичный ok, но полного ok нет.
; LOSS.R145.2: при одном 'ok идём дальше по группе (следующий набор может дать ≥ 2 совпадений);
; 'weak возвращается только после исчерпания всей группы.
(define (int-check-F-status-try F f x psets)
  (int-check-F-status-try-loop F f x psets #f #f))
; excuse — #f или (lambda (F f x p vals) → #t): 'bad/'gross в этой точке не засчитывается (точка пропускается)
(define (int-check-F-status-try-loop F f x psets partial excuse)
  (if (null? psets)
      (if partial 'weak 'skip)
      (let* ((pset (car psets))
             (ps (int-symbols (list '+ F f) x))
             (pts (int-numchk-points-for-p F f x pset))
             ; сравнивать имеет смысл только там, где подынтегральное вещественно: у комплексного f
             ; (1/√(−b x²−π) при b > 0) вещественная часть нулевая и любая F проходит
             (pts (int-real-points-p (list f) x pts pset))
             (vals (map2 list ps pset))
             (rs (map (lambda (p)
                        (let ((v (int-F-point-verdict F f x p vals)))
                          (if (and excuse (or (equal? v 'bad) (equal? v 'gross)) (excuse F f x p vals))
                              'skip
                              v)))
                      pts))
             (cnt (lambda (s) (length (filter (lambda (r) (equal? r s)) rs)))))
        (cond ((< (length pts) 2) (int-check-F-status-try-loop F f x (cdr psets) partial excuse))
              ((> (cnt 'gross) 0) 'bad)
              ((>= (cnt 'bad) 2) 'bad)
              ((>= (cnt 'ok) 2) 'ok)
              ((>= (cnt 'ok) 1) (int-check-F-status-try-loop F f x (cdr psets) #t excuse))
              (else (int-check-F-status-try-loop F f x (cdr psets) partial excuse))))))

; CHECK.WRONG1.NARROW: невязка на вещественной оси может быть артефактом «шва»: при отрицательных параметрах
; аргумент asinh/√ ответа лежит ровно на разрезе (ось x — сам разрез), и eval-num берёт разные стороны у разных
; множителей ответа, хотя формальная производная ответа равна f (так оракул стенда и считает). Точка прощается,
; только если (1) формальная F′ там совпадает с f (критерий оракула) и (2) численная производная F, взятая по
; точке, сдвинутой с оси на ±i·ε, совпадает с f в сдвинутой точке С ОБЕИХ сторон — F там честная первообразная
; в обоих продолжениях. Ответ, неверный как функция (вынос x из корня: F′ = −f при x < 0), (2) не проходит.
(define int-cut-eps 1/10000)
(define (int-cx-dist a b) (int-cx-mod (cons (- (car a) (car b)) (- (cdr a) (cdr b)))))
(define (int-F-shifted-ok? F f x p vals sgn)
  (let* ((h (if (> (abs p) 1/1000) (* (abs p) int-numchk-h) int-numchk-h))
         (ie (list '* (* sgn int-cut-eps) '%i))
         (z (list '+ p ie))
         (fv (int-cx-at f x z vals))
         (fp (and fv (int-cx-at F x (list '+ (+ p h) ie) vals)))
         (fm (and fp (int-cx-at F x (list '+ (- p h) ie) vals))))
    (and fv fp fm
         (let ((d1 (cons (/ (- (car fp) (car fm)) (* 2 h)) (/ (- (cdr fp) (cdr fm)) (* 2 h)))))
           (<= (int-cx-dist d1 fv) (* int-numchk-tol (+ 1 (int-cx-mod fv))))))))
(define (int-cut-excused? F f x p vals)
  (try (let ((fv (int-cx-at f x p vals))
             (dv (int-cx-at (int-diff x F) x p vals)))
         (and fv dv
              (<= (int-cx-dist fv dv) (* 0.0000001 (+ 1 (int-cx-mod fv))))
              (int-F-shifted-ok? F f x p vals 1) (int-F-shifted-ok? F f x p vals -1)))
       (lambda (err) #f)))

; Финальная приёмка (INT.NUMCHK): ответ уходит пользователю — проверить сам F, а не только формальную производную.
; Зовётся из int-final (каскад) и rubi-integrate* (Rubi), а НЕ из поиска: на каждый кандидат поиска проверка
; F стоила бы десятки eval-num и съедала бюджет (замер: срез 1.1, −43 задачи из 1380, время +15 %).
; WRONG.1: параметры оракула бывают любого знака — ответ, верный при b > 0, но неверный при b < 0
; (ветвь √, atan), финальная приёмка проверяет ОБА знака набора параметров.
(define (int-check-F-status-any-signs F f x)
  (if (int-ell-answer? F)
      'skip
      (let ((r1 (try (int-check-F-status-try-loop F f x int-numchk-params #f int-cut-excused?) (lambda (err) 'skip)))
            (r2 (try (int-check-F-status-try-loop F f x int-numchk-params-neg #f int-cut-excused?) (lambda (err) 'skip))))
        (cond ((or (equal? r1 'bad) (equal? r2 'bad)) 'bad)
              ((or (equal? r1 'ok) (equal? r2 'ok)) 'ok)
              (else 'skip)))))
; WRONG.1: x⁻ᵏ внутри корня/дробной степени/atan — признак ответа, полученного выносом x из корня
; (верен лишь на одной ветви x > 0 или x < 0); только для таких ответов финальная приёмка смотрит оба знака
; параметров — у обычных ответов (x⁻ᵏ снаружи радикала) отрицательный набор даёт ложные «ветви».
(define (int-has-x-inv? e)
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) '^) (= (length e) 3) (equal? (cadr e) 'x)
              (number? (caddr e)) (< (caddr e) 0)) #t)
        (else (any? int-has-x-inv? (cdr e)))))
(define (int-xrecip-branch? e)
  (cond ((not (pair? e)) #f)
        ((and (member? (car e) '(sqrt atan asin acos))
              (pair? (cdr e)) (int-has-x-inv? (cadr e))) #t)
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e)) (not (integer? (caddr e)))
              (int-has-x-inv? (cadr e))) #t)
        (else (any? int-xrecip-branch? (cdr e)))))

(define (int-check-special? e)
  (cond ((not (pair? e)) #f)
        ((member? (car e) '(gamma hypergeometric-2f1 hypergeometric_pfq hypergeometric appell-f1
                            elliptic-f elliptic-e elliptic-pi elliptic-k polylog)) #t)
        (else (any? int-check-special? (cdr e)))))

(define (int-check-F-final-ok? F f x)
  (and (not (try (int-simple-residual-bad? F f x) (lambda (err) #f)))
       (let ((st (if (and (int-xrecip-branch? F) (null? (int-rootsums F)) (not (int-check-special? F)))
                     (try (int-check-F-status-any-signs F f x) (lambda (err) 'skip))
                     (try (int-check-F-status F f x) (lambda (err) 'skip)))))
         (or (not (equal? st 'bad)) (int-F-noise-excused? F (simplify f) x)))))


; (int-check-how F e x) → чем доказано d/dx F = e: 'simplify | 'together (точно), 'numeric (в пробных точках),
; иначе 'bad (численно не сходится) или 'skip (численно проверить нечем). Шаг 22.6: сертификат derivative
; ELL.34: точное доказательство together на большом ответе (у mixed/A5 разность F′ − f — 3 723 узла)
; считалось минутами, и бюджет его НЕ прерывает (call-with-time-limit проверяет дедлайн между шагами
; интерпретатора, а together уходит в долгий вызов упростителя целиком). Поэтому здесь порог по размеру:
; выше него together не пробуем — численная сверка ниже даёт тот же вердикт 'numeric. Замер: разность
; 3 723 узла — together минуты и без результата; ответ из 546 узлов проверяется численно за 78 мс.
(define int-together-size-limit 400)

(define (int-together-zero? dfe)
  (and (<= (int-size dfe) int-together-size-limit)
       (equal? (try (together dfe) (lambda (err) #f)) 0)))

; Шаг INT.CHECK.SIGN: ответ без знака при корне из квадрата (√(c x²)/… → c^(1/2)·log x/a; (9x²+12x+4)^(−3/2) → −1/(6(3x+2)²))
; верен лишь по одну сторону от корня множителя: F′ = ±f. Прежняя сверка при x < 0 смотрела только две ближайшие к нулю точки
; и только если вещественна сама F (у log x при x < 0 она комплексна — ветвь пропускалась; корень 3x + 2 = 0 лежит
; левее обеих точек). Здесь — все точки x < 0, где вещественны и f, и ПРОИЗВОДНАЯ F′ (вещественная производная при комплексной F —
; главное значение логарифма, не расхождение ветвей): F′ ≠ f там — отказ. Тот же критерий у независимого оракула стенда (зеркальная точка dF = −f).
; Отрицательные значения параметров (√(a x³)/… вещественно лишь при a < 0, x < 0; у положительных a все точки x < 0 комплексны):
; второй проход — те же параметры со знаком минус, во ВСЕХ точках, где вещественны f, F′ и сама F (строго, без главных значений).
; Точки x < 0 только до |x| ≤ 2,67: дальше у ответов с exp/cosh от квадрата (подстановка s = √t, ступень S: F = c²·s, e = c² + sinh(2s²) − …)
; сокращение больших слагаемых (e^106) даёт шум double, и проверка отвергала верный ответ (invsub-frac, смешанные asinh/atanh).
(define int-sign-neg-points '(-3/10 -47/100 -71/100 -137/100 -11/5 -267/100))
(define (int-sign-bad? dfe diffed e F x)
  (or (let ((pts (try (int-real-points (list e diffed) x int-sign-neg-points) (lambda (err) '()))))
        (and (>= (length pts) 2)
             (let ((st (int-numeric-status-w dfe e x 0.0000001 pts)))
               ; 'weak — |f| мал во всех точках (x^−7 при x = −3…−7): допуск 1e-7·(1 + |f|) ничего не различает, сверка относительная
               (or (equal? st 'bad)
                   (and (equal? st 'weak) (not (int-numeric-rel-ok? dfe e x pts)))))))
      ; второй набор положительных параметров (INT.CHECK.SIGN, 418: 1/√(x(a x^(n−1) − b x)) → ответ с числами 190^(1/2)/19, построенный
      ; при пробных значениях n = 19/10 и принятый на тех же значениях): ответ, неверный при других значениях параметров, отказ
      (let ((pts (try (int-real-points-p (list e diffed) x (append int-test-points int-sign-neg-points) int-test-params-2)
                      (lambda (err) '()))))
        (and (>= (length pts) 2)
             (equal? (car (int-numeric-scan dfe e x 0.0000001 pts int-test-params-2 #t)) 'bad)))
      ; отказ — только если расхождение целиком на стороне x < 0: при x > 0 с теми же параметрами сверка не расходится (или точек нет —
      ; √(a x³) при a < 0 вещественно лишь при x < 0). Зеркальность по знаку параметра на обеих сторонах (asin(x/a) при a < 0 —
      ; F′ = −f везде) — область допустимых параметров ответа, не потеря знака при x.
      ; РЕШЕНИЕ 2026-12-22: ответ верен при всех вещественных значениях параметров, где f вещественна (как у оракула стенда): при
      ; отрицательных параметрах любое расхождение F′ и f (в том числе зеркальное F′ = −f: asin(x/a) при a < 0) — отказ; точки, где f не
      ; вещественна, не судятся. Сравнение по значению F′ (комплексная F′ при вещественной f — расхождение).
      (let* ((tbl (car int-numchk-params-neg))
             (all (try (int-real-points-p (list e) x (append int-test-points int-sign-neg-points) tbl) (lambda (err) '()))))
        (and (>= (length all) 2)
             (equal? (car (int-numeric-scan dfe e x 0.0000001 all tbl #f)) 'bad)))))

(define (int-check-how F e0 x)
  (int-ell-cache-reset)
  (let* ((diffed (int-diff x F)) (e (simplify e0)))
    (let ((dfe (list '- diffed e)))
      (cond ((equal? (simplify dfe) 0) 'simplify)
            ((int-together-zero? dfe) 'together)
            ((int-simple-residual-bad? F e0 x) 'bad)
            (else (let* ((st0 (int-numeric-status-w dfe e x 0.0000001 int-test-points))
                         ; RUBI.TRIG: как в int-check-rubi-formal — у подынтегральных с дробной степенью одного
                         ; семейства sin/cos фиксированные точки могут лежать вне области вещественности
                         ; (cos(a+b x) < 0 при пробных a, b: у F и f комплексные значения расходятся знаком мнимой
                         ; части); повторяем на точках из области, принимаем только 'ok.
                         (retried (and (equal? st0 'bad) (int-trig-frac-power? e) (int-one-trig-family? e)
                                       (equal? (int-numeric-status-at dfe e x 0.0000001
                                                                      (int-trig-retry-points dfe F e x))
                                               'ok)
                                       (not (int-trig-wide-bad? F e x))))
                         ; ELL.2b: эллиптический ответ, не подтверждённый ни обычными точками, ни перепроверкой
                         ; в области, проверяем по точкам, где F′ и f вещественны. Стоит ПОСЛЕ retried: иначе
                         ; 'bad от обычных точек превращался в 'skip и перепроверка в области не запускалась
                         ; (потери контроля r161: t_4_1_0, t_4_2_0 с cos^(-1/2)).
                         (ellst (if (and (not retried) (int-ell-answer? F) (not (equal? st0 'ok)))
                                   (int-ell-status dfe F e x)
                                   #f))
                         (ellok (equal? ellst 'ok))
                         ; CHECK.BRANCH: расхождение в точке с согласованными ветвями — отказ, даже если обычные точки дали 'skip
                         (st (if retried 'ok (if ellok 'ok (if (equal? ellst 'bad) 'bad st0)))))
                    ; Шаг INT.BR: точки только x > 0 пропускали ответы, неверные при x < 0 (√(1−x²) = |x|·√(x⁻²−1));
                    ; где подынтегральное вещественно и при x < 0 — проверяем и там (после перепроверки в области
                    ; отрицательная точка уже есть). ELL.2b: подтверждённый эллиптический ответ этой ветвью не
                    ; судится — она сравнивает главные значения и отвергала верный ответ (t_4_1_0/234).
                    (cond ((equal? st 'ok)
                           (if (and (not retried) (not (int-ell-answer? F))
                                    (or (and (int-real-on-neg-all? (list e F) x int-neg-near-points)
                                             (equal? (int-numeric-status-at dfe e x 0.0000001 int-neg-near-points) 'bad))
                                        (int-sign-bad? dfe diffed e F x)))
                               'bad
                               'numeric))
                          ; CHECK.ZERO: |f| мал во всех точках — численное совпадение ничего не доказывает (F = 0 для f ~ 1e-8);
                          ; решает общий тест нуля: 'zero — доказано, 'nonzero — отказ, не решено — проверить нечем
                          ; INT.CHECK.SIGN: при x > 0 |f| мал во всех точках ('weak) — ветвь 'ok с проверкой x < 0 не исполнялась
                          ((equal? st 'weak)
                           (let ((r (int-weak-resolve dfe e x #t)))
                             (if (and (equal? r 'numeric) (not (int-ell-answer? F)) (int-sign-bad? dfe diffed e F x)) 'bad r)))
                          ; CHECK.DUAL: численно проверить нечем (меньше двух вычислимых точек) — общий тест нуля (zero-test:
                          ; точная подстановка целых точек, остаток — const-zero?): 'zero во всех точках — доказано
                          ((and (equal? st 'skip) (equal? (zero-test dfe #f (list 'time 0.15) 'zero-only) 'zero)) 'together)
                          ; CHECK.FALSE.REJECT: классы N, D, S (см. выше int-noise-confirmed?)
                          (else (or (int-false-reject-resolved st dfe e F x) st)))))))))
; 'together | 'numeric — отказ/пропуск прежней сверки снят более строгой проверкой; #f — нет
(define (int-false-reject-resolved st dfe e F x)
  (cond ((equal? st 'bad)
         (cond ((try (int-noise-confirmed? dfe e F x) (lambda (err) #f)) 'together)
               ((try (int-degen-complex-ok? dfe e F x) (lambda (err) #f)) 'numeric)
               (else #f)))
        ((equal? st 'skip)
         (if (and (int-hyp-answer? F) (try (int-alt-sets-ok? dfe e x) (lambda (err) #f))) 'numeric #f))
        (else #f)))
; относительная сверка: |F′ − f| ≤ int-rel-tol·|f| в ≥ 2 вычислимых точках (F = 0: невязка = |f|, относительно 1 — не проходит).
; Дёшево (eval-num), поэтому первой: верные ответы с малой f (e^(−4e₁ + …) в кусках правил Rubi) принимаются без точного теста
(define int-rel-tol 0.000001)
(define (int-numeric-rel-ok? dfe e x pts)
  (let* ((ps (int-symbols (list '+ dfe e) x))
         (vals (map2 list ps int-test-params))
         (rs (filter (lambda (r) (not (equal? r 'skip)))
                     (map (lambda (p)
                            (let ((a (int-abs-at dfe x p vals)) (b (int-abs-at e x p vals)))
                              (if (and a b (> b 0)) (<= a (* int-rel-tol b)) 'skip)))
                          pts))))
    (and (>= (length rs) 2) (every? (lambda (r) r) rs))))
; CHECK.ZERO.2: «F′ ≈ 0 при f ≠ 0» — невязка не меньше половины |f| во ВСЕХ вычислимых точках (F = 0: невязка = |f|)
(define (int-numeric-gross-everywhere? dfe e x pts)
  (let* ((ps (int-symbols (list '+ dfe e) x))
         (vals (map2 list ps int-test-params))
         (rs (filter (lambda (r) (not (equal? r 'skip)))
                     (map (lambda (p)
                            (let ((a (int-abs-at dfe x p vals)) (b (int-abs-at e x p vals)))
                              (if (and a b (> b 0)) (>= a (* 0.5 b)) 'skip)))
                          pts))))
    (and (>= (length rs) 2) (every? (lambda (r) r) rs))))
; 'weak → 'numeric, если относительно совпало; 'bad, если F′ ≈ 0 при f ≠ 0 везде (hebisch/4586); иначе шум округления у верного ответа
; (гиперболика при больших |x|: |f| ~ 1e-13…1e-32, невязка ~ 1e-16 абсолютно) — принимаем как раньше ('numeric), точный тест не нужен
; exact? — ещё и zero-test (0,15 с): каскад integrate; поиск Rubi зовёт проверку на каждом кандидате — там без него (CHECK.ZERO.2: +1 с на задачу)
(define (int-weak-resolve dfe e x exact?)
  (cond ((int-numeric-rel-ok? dfe e x int-test-points) 'numeric)
        ((int-numeric-gross-everywhere? dfe e x int-test-points) 'bad)
        ((not exact?) 'numeric)
        (else (let ((z (zero-test dfe #f (list 'time 0.15))))
                (cond ((equal? z 'zero) 'together) ((equal? z 'nonzero) 'bad) (else 'numeric))))))

; ---------- CHECK.FALSE.REJECT: верные ответы, которые численная сверка не могла подтвердить ----------
; Три класса (research/rubi/checker-false-rejects.md). Каждая ветвь только ДОБАВЛЯЕТ доказательство там, где double-сверка
; ничего не решает, и принимает лишь по более строгому критерию; отказ прежней проверки остаётся отказом во всех прочих случаях.

; Класс N (шум double): у рационального ответа с коэффициентами (a² − b²)⁻⁹ и т. п. сокращение слагаемых даёт невязку
; 2e-7…5e-7 относительно 1 + |f| при допуске 1e-7 (4.1.1.2/463: подзадачи 1.1.2.7 #27, 1.1.2.9 #19; 3.5/90: 3.5 #8).
; Если ВСЕ вычислимые точки (не меньше двух) расходятся не больше чем на int-noise-gate (отсев, не доказательство),
; решает точная проверка zero-test (рациональная арифметика в целых точках): только 'zero принимает, затем — та же
; проверка отрицательных точек, что у 'ok (INT.BR).
; Порог int-noise-gate — только отсев (точная проверка дорога: 50–150 мс), доказательство — точное: у тригонометрического ответа
; 4.7.5 #34 (та же 463) абсолютный шум 1e-4…1e-3 при |f| = 0,075 (3e-4 относительно), а подделка ×(1 + 10⁻³) там же — 7,5e-5:
; double эти случаи не различает, точная арифметика различает.
(define int-noise-gate 0.001)
(define int-noise-neg 0.0001)
(define int-noise-zt-time 0.5)
(define (int-noise-only? dfe e x pts rel)
  (let* ((ps (int-symbols (list '+ dfe e) x))
         (vals (map2 list ps int-test-params))
         (rs (filter (lambda (r) (not (equal? r 'skip)))
                     (map (lambda (p)
                            (let ((a (int-abs-at dfe x p vals)) (b (int-abs-at e x p vals)))
                              (if (and a b (< a 1e300) (< b 1e300)) (<= a (* rel (+ 1 b))) 'skip)))
                          pts))))
    (and (>= (length rs) 2) (every? (lambda (r) r) rs))))
; точный нуль в рациональных точках окружности: x входит в dfe только через sin/cos/tan/cot/sec/csc ОДНОГО аргумента u;
; sin u = 2t/(1+t²), cos u = (1−t²)/(1+t²) при рациональных t (u = 2·atan t пробегает всю окружность, поэтому и все x),
; параметры — int-test-params. 'zero — ровно 0 в трёх точках t; иначе #f (не решено или не нуль)
(define int-trigrat-heads '(sin cos tan cot sec csc))
(define int-trigrat-ts '(2/7 -5/3 9/11))
(define (int-trigrat-args e x acc)
  (cond ((not (pair? e)) acc)
        ((and (member? (car e) int-trigrat-heads) (= (length e) 2) (contains-sym? (cadr e) x))
         (if (member? (cadr e) acc) acc (cons (cadr e) acc)))
        (else (foldl (lambda (a s) (int-trigrat-args s x a)) acc (cdr e)))))
(define (int-trigrat-rep e u s c)
  (cond ((not (pair? e)) e)
        ((and (member? (car e) int-trigrat-heads) (= (length e) 2) (equal? (cadr e) u))
         (let ((h (car e)))
           (cond ((equal? h 'sin) s) ((equal? h 'cos) c) ((equal? h 'tan) (/ s c))
                 ((equal? h 'cot) (/ c s)) ((equal? h 'sec) (/ 1 c)) (else (/ 1 s)))))
        (else (cons (car e) (map (lambda (a) (int-trigrat-rep a u s c)) (cdr e))))))
; то же для гиперболических голов одного аргумента: sinh u = 2t/(1−t²), cosh u = (1+t²)/(1−t²), t = tanh(u/2) ∈ (−1, 1)
; (6.1.7/196: ответ в sinh/cosh, |f| > 1e6 во всех пробных точках — дальние точки int-far-points отвергали верный ответ)
(define int-hyprat-heads '(sinh cosh tanh coth sech csch))
(define int-hyprat-ts '(2/7 -3/5 4/9))
(define (int-hyprat-rep e u s c)
  (cond ((not (pair? e)) e)
        ((and (member? (car e) int-hyprat-heads) (= (length e) 2) (equal? (cadr e) u))
         (let ((h (car e)))
           (cond ((equal? h 'sinh) s) ((equal? h 'cosh) c) ((equal? h 'tanh) (/ s c))
                 ((equal? h 'coth) (/ c s)) ((equal? h 'sech) (/ 1 c)) (else (/ 1 s)))))
        ; CHECK.FAKES: exp(k·u) = (cosh u + sinh u)^k при целом k (7.3.7/354: ответ e^u·atanh(tanh u), в остатке
        ; sech²u/(1 − tanh²u)·e^u − e^u — x и через exp того же аргумента; без замены x оставался, и точный нуль не считался)
        ((and (equal? (car e) 'exp) (= (length e) 2) (int-exp-mult (cadr e) u))
         (list '^ (+ c s) (int-exp-mult (cadr e) u)))
        (else (cons (car e) (map (lambda (a) (int-hyprat-rep a u s c)) (cdr e))))))
; целое k, если w = k·u тождественно (w — аргумент exp), иначе #f
(define (int-exp-mult w u)
  (let ((q (try (simplify (together (list '/ w u))) (lambda (err) #f))))
    (and (integer? q) (not (= q 0))
         (equal? (try (simplify (expand (list '- w (list '* q u)))) (lambda (err) #f)) 0)
         q)))
(define (int-rat-curve-zero? dfe x u rep sc ts)
  (let* ((ps (int-symbols dfe x))
         (binds (map2 list ps int-test-params))
         (r (call-with-time-limit int-noise-zt-time
              (lambda ()
                (every? (lambda (t)
                          (let* ((p (sc t))
                                 (e2 (subst binds (rep dfe u (car p) (cdr p)))))
                            (and (not (contains-sym? e2 x))
                                 (let ((z (simplify e2))) (equal? (if (pair? z) (simplify (expand z)) z) 0)))))
                        ts)))))
    (and (pair? r) (equal? (car r) 'ok) (equal? (cadr r) #t))))
(define (int-trigrat-zero? dfe x)
  (let ((us (int-trigrat-args dfe x '()))
        (hs (int-hyprat-args dfe x '())))
    (cond ((and (= (length us) 1) (null? hs))
           (int-rat-curve-zero? dfe x (car us) int-trigrat-rep
                                (lambda (t) (cons (/ (* 2 t) (+ 1 (* t t))) (/ (- 1 (* t t)) (+ 1 (* t t)))))
                                int-trigrat-ts))
          ((and (= (length hs) 1) (null? us))
           (int-rat-curve-zero? dfe x (car hs) int-hyprat-rep
                                (lambda (t) (cons (/ (* 2 t) (- 1 (* t t))) (/ (+ 1 (* t t)) (- 1 (* t t)))))
                                int-hyprat-ts))
          (else #f))))
(define (int-hyprat-args e x acc)
  (cond ((not (pair? e)) acc)
        ((and (member? (car e) int-hyprat-heads) (= (length e) 2) (contains-sym? (cadr e) x))
         (if (member? (cadr e) acc) acc (cons (cadr e) acc)))
        (else (foldl (lambda (a s) (int-hyprat-args s x a)) acc (cdr e)))))
(define (int-noise-confirmed? dfe e F x)
  (and (int-noise-only? dfe e x int-test-points int-noise-gate)
       (or (try (int-trigrat-zero? dfe x) (lambda (err) #f))
           (and (equal? (zero-test dfe #f (list 'time int-noise-zt-time) 'zero-only) 'zero)
                ; INT.BR с допуском шума: целые точки zero-test положительны, а ответ, неверный при x < 0 (ветвь),
                ; расходится там на O(|f|), а не на 1e-7
                (not (and (not (int-ell-answer? F)) (int-real-on-neg-all? (list e F) x int-neg-near-points)
                          (not (int-noise-only? dfe e x int-neg-near-points int-noise-neg))))))))

; Тот же шум мешает и численной проверке САМОГО ответа (int-check-F-status: центральная разность и дуальные числа, допуск
; 1e-4): у 463 она давала 'bad при точно доказанной формальной производной. Проверка F нужна там, где формальная производная
; может врать как функция — дробные степени (√(u²) = u, √a·√b = √(ab)), abs, суммы по корням, спецфункции. У ответа без них
; (рациональные функции, log, atan, тригонометрия целых степеней) формальная производная и есть производная функции везде,
; где F определена, и точный нуль F′ − f (int-noise-confirmed?) отказ численной проверки F снимает.
(define (int-frac-free? F)
  (cond ((not (pair? F)) #t)
        ((and (equal? (car F) '^) (= (length F) 3) (not (integer? (nth F 2)))) #f)
        ((member? (car F) '(sqrt abs root-sum sign appell-f1 hypergeometric-2f1 hypergeometric_pfq gamma polylog
                            elliptic-f elliptic-e elliptic-pi elliptic-k)) #f)
        (else (every? int-frac-free? (cdr F)))))
(define (int-F-noise-excused? F e x)
  (and (int-frac-free? F)
       (try (int-noise-confirmed? (list '- (int-diff x F) e) e F x) (lambda (err) #f))))

; Класс D (вырожденный ответ): ответ источника для ∫1/(x·log(eˣ)) — (log(log eˣ) − log x)/(x − log eˣ); на вещественной оси
; x − log(eˣ) = 0 (в double — 1e-17), F = 0/0, и сверка видит мусор (3.5/151, /178). Ответ верен там, где он определён:
; при Im x вне (−π, π] знаменатель — константа 2πik. Если у ответа есть знаменатель-сумма с x, который в пробных точках
; сокращается до шума (|s| ≤ 1e-12·Σ|слагаемых|), сверка F′ = f повторяется в комплексных точках p + i·y, где этот
; знаменатель уже не мал; принимается только совпадение до 1e-9·(1 + |f|) во всех трёх точках при |f| ≥ int-weak-f.
(define int-degen-pts '(3/10 71/100 137/100))
(define int-degen-ys '(4 12 40))
(define (int-degen-bases F x)
  (cond ((not (op-expr? F)) '())
        ((and (equal? (car F) '^) (= (length F) 3) (number? (nth F 2)) (< (nth F 2) 0)
              (op-expr? (nth F 1)) (equal? (car (nth F 1)) '+) (contains-sym? (nth F 1) x))
         (cons (nth F 1) (int-degen-bases (nth F 1) x)))
        (else (int-dedupe (append-map (lambda (a) (int-degen-bases a x)) (cdr F))))))
; сумма s в точке p: 'small — |s| ≤ rel·Σ|слагаемых| (и Σ > 0), 'big — нет, #f — не вычислилось
; дёшево: |s| > 1000·rel — сразу 'big (слагаемые не считаются; у вырожденной суммы |s| ~ 1e-17·Σ): поиск Rubi зовёт это на
; каждом отвергнутом кандидате, у рационального ответа — десятки знаменателей
(define (int-degen-sum-state s x p vals rel)
  (let ((v (int-cx-at s x p vals)))
    (cond ((not v) #f)
          ((> (int-cx-mod v) (* 1000 rel)) 'big)
          (else
           (let ((ts (map (lambda (t) (int-cx-at t x p vals)) (cdr s))))
             (if (member? #f ts)
                 #f
                 (let ((sum (foldl (lambda (a c) (+ a (int-cx-mod c))) 0 ts)))
                   (if (and (> sum 0) (<= (int-cx-mod v) (* rel sum))) 'small 'big))))))))
(define (int-degenerate-on-axis? F x vals)
  (let ((bs (take (int-degen-bases F x) 30)))
    (filter (lambda (s) (every? (lambda (p) (equal? (int-degen-sum-state s x p vals 0.000000000001) 'small))
                                int-degen-pts))
            bs)))
(define (int-degen-complex-ok? dfe e F x)
  (let* ((ps (int-symbols (list '+ dfe e) x))
         (vals (map2 list ps int-test-params))
         (dg (int-degenerate-on-axis? F x vals)))
    (and (pair? dg)
         (let loop ((ys int-degen-ys))
           (cond ((null? ys) #f)
                 (else
                  (let* ((zs (map (lambda (p) (list '+ p (list '* (car ys) '%i))) int-degen-pts))
                         (clear (every? (lambda (z) (every? (lambda (s) (equal? (int-degen-sum-state s x z vals 0.000001) 'big)) dg)) zs)))
                    (if (not clear)
                        (loop (cdr ys))
                        (every? (lambda (z)
                                  (let ((a (int-cx-at dfe x z vals)) (b (int-cx-at e x z vals)))
                                    (and a b (>= (int-cx-mod b) int-weak-f)
                                         (<= (int-cx-mod a) (* 0.000000001 (+ 1 (int-cx-mod b)))))))
                                zs)))))))))

; Класс S (спецфункции вне круга сходимости): F₁ Аппеля / ₂F₁ с символьным показателем (4.1.1.2/619–625, 648, 649;
; 4.1.2.2/1487, /1493) при пробных параметрах имеют аргументы вне области, где eval-num их считает, — ни одной вычислимой
; точки, 'skip, и int-check отвергает даже ответ источника (622). Повтор той же сверки (допуск 1e-7) на пяти других наборах
; параметров (сотые 0,37…2,85 разных знаков, попарно далёкие) и восьми точках двух знаков: принимается, если не меньше двух
; наборов дали 'ok и ни один — 'bad (ответ, верный лишь при условиях на параметры, остаётся непроверенным, а не принятым).
(define int-alt-params
  '((37/100 -99/100 161/100 -223/100 68/100 -130/100 192/100 -254/100 285/100 -47/100 116/100 -178/100)
    (-161/100 37/100 -254/100 99/100 -68/100 223/100 -130/100 47/100 -192/100 285/100 -116/100 178/100)
    (223/100 161/100 -37/100 -99/100 130/100 68/100 -254/100 -192/100 116/100 47/100 -285/100 -178/100)
    (-99/100 -223/100 -161/100 -37/100 -192/100 -130/100 -68/100 -254/100 -47/100 -116/100 -178/100 -285/100)
    (99/100 223/100 161/100 37/100 192/100 130/100 68/100 254/100 47/100 116/100 178/100 285/100)))
(define int-alt-points '(3/10 47/100 71/100 137/100 11/5 -3/10 -71/100 -137/100))
(define (int-hyp-answer? F)
  (cond ((not (pair? F)) #f)
        ((member? (car F) '(appell-f1 hypergeometric-2f1)) #t)
        (else (any? int-hyp-answer? (cdr F)))))
(define (int-alt-sets-ok? dfe e x)
  (let loop ((sets int-alt-params) (oks 0))
    (cond ((null? sets) (>= oks 2))
          (else
           (let ((s (car (int-numeric-scan dfe e x 0.0000001 int-alt-points (car sets) #f))))
             (cond ((equal? s 'bad) #f)
                   ((equal? s 'ok) (loop (cdr sets) (+ oks 1)))
                   (else (loop (cdr sets) oks))))))))

; (int-check F e x) → #t, если d/dx F = e: точно (simplify, together) либо численно
(define (int-check F e0 x)
  (let ((how (int-check-how F e0 x)))
    (or (equal? how 'simplify) (equal? how 'together) (equal? how 'numeric)
        (int-check-const-params F e0 x))))

; INT.CHECK.CONST (2026-12-01): верный ответ с огромной константой без x (hebisch/558: e^(2·e¹⁰) ≈ e^44052) отвергался — в точках
; проверки значения переполняются, а упроститель не сводит exp(−2(x+e²)+2e¹⁰) и exp(−2x−2e²+2e¹⁰). Запасной путь: если подынтегральное
; в точке не вычисляется, самые внутренние константы-атомы без x (exp(10), log(3), …: голова-функция с числовыми аргументами) заменяются
; параметрами (одна и та же константа — один параметр) и тождество проверяется снова. Принять неверное так нельзя: тождество, верное при
; любом значении параметра, верно и при конкретном; ошибиться можно только в сторону отказа (связи констант вроде e²·e⁻² теряются).
(define int-const-heads '(+ * ^ / -))
(define (int-const-atoms e x)
  (cond ((not (op-expr? e)) '())
        ((and (not (member? (car e) int-const-heads)) (not (contains-sym? e x))
              (pair? (cdr e)) (not (any? (lambda (a) (not (number? a))) (cdr e))))
         (list e))
        (else (int-dedupe (append-map (lambda (a) (int-const-atoms a x)) (cdr e))))))
(define (int-overflow-at? e x)
  (let ((v (try (eval-num (subst (list (list x 3/7)) e)) (lambda (err) #f))))
    (not (and (number? v) (< (abs v) 1e300)))))
(define (int-check-const-params F e0 x)
  (let ((atoms (int-dedupe (append (int-const-atoms F x) (int-const-atoms e0 x)))))
    (and (pair? atoms) (int-overflow-at? e0 x)
         (let loop ((as atoms) (i 1) (F1 F) (e1 e0))
           (if (null? as)
               (let ((how (int-check-how F1 e1 x)))
                 (or (equal? how 'simplify) (equal? how 'together) (equal? how 'numeric)))
               (let ((k (string->symbol (string-append "int-ck-" (number->string i)))))
                 (loop (cdr as) (+ i 1) (replace-expr F1 (car as) k) (replace-expr e1 (car as) k))))))))

; ---------- проверка ответа движка Rubi (шаг RUBI.SPEED.3) ----------

; RUBI.SPEED.3: Rubi перебирает десятки кандидатов на выражение, и почти все они отвергаются. Профиль показал,
; что 40–52 % времени уходит в int-check, а в нём ⅔ — together от d/dx F − e (≈0,35 с на больших ответах), хотя
; численная сверка даёт тот же исход за ≈0,08 с. Порядок здесь — по стоимости: simplify (точно, дёшево) →
; численная сверка → together только когда численно проверить нечем (skip). Набор принятых ответов тот же:
; 'numeric и 'together оба означают «принято» (int-check тоже их не различает).
; Каскад integrate не затронут: int-check/int-check-how остаются как были (на статус numeric опирается RUBI.6.6).
; *check-rubi-together-after-bad* — развилка замера: при численном 'bad пробовать together или сразу отвергать.
; Замерено на трёх наборах (RUBI.SPEED.3): с together после bad — 395 ok (ok-sample), 20 (speed-edge),
; 48 (speed-slow); без together — 395, 24, 50 при дословно тех же ответах (расхождений 0). По умолчанию #f:
; численное 'bad' на 5 точках у ошибочных первообразных together не подтверждает, а верные ответы со
; спецфункциями принимает отдельная проверка 2F1/AppellF1 в движке, а не эта функция.
(define *check-rubi-together-after-bad* #f)

; (int-check-rubi-how F e x) → 'simplify | 'numeric | 'together (принято), 'bad (неверно), 'skip (проверить нечем).
; INT.NUMCHK: после формальной проверки (int-check-rubi-formal) — численная проверка самого F (int-check-F-status):
; ответ, у которого d/dx F = f лишь формально (ветви √(u²), √(−a)√(−b)), отклоняется и здесь. Поиск Rubi зовёт
; формальную часть напрямую (rubi-int-check-search), чтобы не платить за проверку на каждом кандидате.
(define (int-check-rubi-how F e0 x)
  (let ((how (int-check-rubi-formal F e0 x)))
    (if (and (not (equal? how 'bad)) (equal? (int-check-F-status F (simplify e0) x) 'bad)
             (not (int-F-noise-excused? F (simplify e0) x)))
        'bad
        how)))

; RUBI.SPEED.PROFILE: производная ответа — самая дорогая часть проверки (≈ 50 % её времени, F# diff на ответе в сотни узлов),
; а поиск Rubi проверяет один и тот же ответ F несколько раз (против разных записей подынтегрального: 29 % вызовов на
; медленных задачах 4.2.4.2/4.5). Производная чистая функция (x, F), поэтому её значение запоминается; таблица ограничена
; (при переполнении очищается), результат проверки не меняется.
(define *int-diff-memo* (make-hash))
(define *int-diff-memo-n* 0)
(define (int-diff-memo x F)
  (let* ((k (cons x F)) (v (hash-ref *int-diff-memo* k 'none)))
    (if (equal? v 'none)
        (let ((d (int-diff x F)))
          (if (>= *int-diff-memo-n* 128)
              (begin (set! *int-diff-memo* (make-hash)) (set! *int-diff-memo-n* 0)))
          (hash-set! *int-diff-memo* k d)
          (set! *int-diff-memo-n* (+ *int-diff-memo-n* 1))
          d)
        v)))
(define (int-check-rubi-formal F e0 x)
  (int-ell-cache-reset)
  (let ((diffed (int-diff-memo x F)) (e (simplify e0)))
    (let ((dfe (list '- diffed e)))
      (cond ((equal? (simplify dfe) 0) 'simplify)
            (else (let* ((st (int-numeric-status-w dfe e x 0.0000001 int-test-points))
                         ; RUBI.GW.ORDER: у подынтегральных с дробными степенями фиксированные точки
                         ; int-test-points (до x = 11/5) могут лежать вне области вещественности
                         ; (cos(x)^(-1/2): cos < 0 при x = 11/5, корень комплексный) — верный ответ
                         ; получал 'bad. Перепроверяем на точках из области (int-numchk-points), но
                         ; принимаем только 'ok: 'skip исходной проверки должен дойти до together
                         ; (ответы 2F1 у INT.TQ иначе отвергались).
                         (retried (and (equal? st 'bad) (int-trig-frac-power? e) (int-one-trig-family? e)
                                       (equal? (int-numeric-status-at dfe e x 0.0000001 (int-trig-retry-points dfe F e x))
                                               'ok)
                                       (not (int-trig-wide-bad? F e x))))
                         ; ELL.2b: эллиптический ответ, не подтверждённый ни обычными точками, ни перепроверкой
                         ; в области, проверяем по точкам, где F′ и f вещественны. Стоит ПОСЛЕ retried по той же
                         ; причине, что в int-check-how (потери контроля r161).
                         (ellst (if (and (not retried) (int-ell-answer? F) (not (equal? st 'ok)))
                                   (int-ell-status dfe F e x)
                                   #f))
                         (ellok (equal? ellst 'ok))
                         (st (if retried 'ok (if ellok 'ok (if (equal? ellst 'bad) 'bad st)))))
                    (cond ((equal? st 'ok)
                           ; Шаг INT.BR (та же логика, что в int-check-how): точки только x > 0 пропускали ответы,
                           ; неверные при x < 0; где подынтегральное вещественно и при x < 0 — проверяем и там.
                           ; RUBI.TRIG: после перепроверки на точках из области (retried) отрицательная точка в ней уже
                           ; есть, а фиксированные -3/10, -47/100 могут лежать вне области (знак ветви cos^(5/2)·√cos)
                           (if (and (not retried) (not (int-ell-answer? F)) (int-real-on-neg-all? (list e F) x int-neg-near-points)
                                    (equal? (int-numeric-status-at dfe e x 0.0000001 int-neg-near-points) 'bad))
                               'bad
                               'numeric))
                          ; RUBI.OPTGROUP.LOSSES: ответ с мнимым аргументом (гиперболика сводится к sin(π/2 + i u), IUF.m:6210-6218)
                          ; при подынтегральном с отрицательным основанием дробной степени лежит на разрезе: знак шума
                          ; мнимой части (1e-17) меняет ветвь, и фиксированные точки видят 'bad у верного ответа (6.2.5/47).
                          ; Решает та же логика, что у судьи стенда (int-oracle-accepts?: комплексные f/F — не расхождение).
                          ((and (equal? st 'bad) (not *check-rubi-together-after-bad*))
                           (if (and (contains-sym? F '%i)
                                    (any? (lambda (b) (and (contains-sym? b x) (any? (lambda (h) (contains-sym? b h)) '(sin cos sinh cosh))))
                                          (int-frac-bases e))
                                    (not (int-ell-answer? F))
                                    ; та же приёмка, что у финальной проверки ответа (rubi-final-check-ok?): иначе кандидат,
                                    ; принятый здесь, отвергается в конце и поиск не идёт дальше
                                    (try (int-check-F-final-ok? F e x) (lambda (err) #f))
                                    (try (int-oracle-accepts? F e x) (lambda (err) #f)))
                               'numeric
                               (or (int-false-reject-resolved st dfe e F x) 'bad)))
                          ; CHECK.ZERO: |f| мал во всех точках — численное совпадение слабо, решает zero-test
                          ((equal? st 'weak) (int-weak-resolve dfe e x #f))
                          ; CHECK.DUAL: together = 0 — первый шаг zero-test; не получилось — точная подстановка целых точек
                          ; CHECK.ZERO.2: бюджет 0,15 с — поиск Rubi зовёт это на каждом кандидате (2 с на кандидата давали +1,5 с на задачу)
                          (else (if (equal? (zero-test dfe #f (list 'time 0.15) 'zero-only) 'zero) 'together
                                    (or (int-false-reject-resolved st dfe e F x) (if (equal? st 'skip) 'skip 'bad)))))))))))

; (int-check-rubi F e x) → #t, если d/dx F = e: точно либо численно
(define (int-check-rubi F e0 x)
  (let ((how (int-check-rubi-how F e0 x)))
    (or (equal? how 'simplify) (equal? how 'together) (equal? how 'numeric))))

; (Шаг 21c: значения функций в точке — sin(π/2), exp(0), atan(1), 0^p, ... — считает сам simplify;
;  прежний обход int-fold / int-fold-call удалён)

; логарифм неположительного числа (особенность или ветвь) — определённый интеграл не вычисляем
(define (int-bad-log? e)
  (cond ((and (op-expr? e) (equal? (car e) 'log) (= (length e) 2) (real-numeric? (cadr e)) (<= (cadr e) 0)) #t)
        ((op-expr? e) (any? int-bad-log? (cdr e)))
        (else #f)))

; числовое значение предела (число, либо вычисляемое выражение вроде (exp 1)) или #f (символ)
(define (int-num v)
  (if (real-numeric? v)
      v
      (let ((n (try (eval-num v) (lambda (err) #f))))
        (if (and n (real-numeric? n)) n #f))))

; ---------- ANSATZ.DOMAIN: ответ — первообразная на ВСЕЙ вещественной области подынтегрального ----------
; Ответ запасной ступени проверяется int-check в нескольких точках; ответ, верный лишь на части области (1/3·log(3x − 2 + √Q)
; для 1/√Q, Q = (3x − 2)²: при x < 2/3 аргумент log равен 0), численные проверки пропускали — точки по другую сторону
; корня давали 'skip. Здесь: корни радикандов, оснований дробных/отрицательных степеней, аргументов log, знаменателей
; (многочлены — nroots при пробных параметрах) f и F; точки — по обе стороны каждого корня (середины между соседними и
; по краям) и редкая сетка (корни непрозрачных аргументов не находятся — их ловит сетка). В каждой точке, где f вещественна
; и конечна: значение F должно быть конечным (не ±inf/nan) и производная F — совпадать с f (вердикт int-F-point-verdict,
; вещественная часть: log отрицательного числа — комплексное значение с той же вещественной производной, не отказ).
; (int-domain-status F f x) → 'ok | 'undef (F не определена там, где f вещественна) | 'bad (F′ ≠ f) | 'skip (нечем судить).
(define int-dom-grid '(-37/10 -11/5 -3/10 3/10 11/5 37/10))
(define int-dom-max-points 14)
(define (int-dom-crit e x acc)
  (cond ((not (pair? e)) acc)
        ((not (contains-sym? e x)) acc)
        (else
         (let* ((h (car e))
                (acc2 (cond ((and (equal? h '^) (= (length e) 3) (contains-sym? (cadr e) x)
                                  (not (and (integer? (caddr e)) (> (caddr e) 0))))
                             (cons (cadr e) acc))
                            ((and (member? h '(log sqrt abs)) (= (length e) 2)) (cons (cadr e) acc))
                            ((and (member? h '(asin acos atanh)) (= (length e) 2))
                             (cons (list '+ (cadr e) 1) (cons (list '+ (cadr e) -1) acc)))
                            ((and (equal? h 'acosh) (= (length e) 2)) (cons (list '+ (cadr e) -1) acc))
                            ((and (equal? h '/) (= (length e) 3)) (cons (caddr e) acc))
                            (else acc))))
           (foldl (lambda (a u) (int-dom-crit u x a)) acc2 (cdr e))))))

(define (int-dom-real-roots u x vals)
  (let ((v (try (expand (subst vals u)) (lambda (er) #f))))
    ; радикант — сама переменная (√x, log x): atom, а не список — корень 0 тоже граница области
    (if (and v (or (pair? v) (equal? v x)) (every? (lambda (s) (equal? s x)) (variables v)) (polynomial? v x)
             (> (degree v x) 0) (<= (degree v x) 8))
        (filter (lambda (r) (and (number? r) (real-numeric? r))) (try (nroots v x) (lambda (er) '())))
        '())))

(define (int-dom-round r) (/ (floor (+ (* r 1000) 1/2)) 1000))

(define (int-dom-points F f x vals)
  (let* ((us (int-dom-take (int-dedupe (int-dom-crit F x (int-dom-crit f x '()))) 24))
         (rs (sort (map (lambda (r) (int-dom-round (eval-num r)))
                        (append-map (lambda (u) (int-dom-real-roots u x vals)) us))
                   (lambda (a b) (< a b))))
         (rs (int-dedupe rs))
         (mids (if (null? rs) '()
                   (append (list (- (car rs) 1))
                           (let loop ((l rs) (acc '()))
                             (if (or (null? l) (null? (cdr l))) (reverse acc)
                                 (loop (cdr l) (cons (/ (+ (car l) (cadr l)) 2) acc))))
                           (list (+ (car (reverse rs)) 1)))))
         (all (int-dedupe (append mids int-dom-grid)))
         ; точка ближе 1/100·max(1,|r|) к корню (корни округлены до 1/1000, шаг конечной разности — 1/1000 от |p|) — шаг
         ; перешагивает особенность, F′ ≈ f сравнивать нельзя (log(a + b·x) с коэффициентами 1e16 у x = −1,1175, корень −1,11765)
         (all (sort (filter (lambda (p) (not (any? (lambda (r) (< (abs (- p r)) (/ (max 1 (abs r)) 100))) rs))) all)
                    (lambda (a b) (< a b)))))
    (if (> (length all) int-dom-max-points)
        (let ((n (length all)))
          (map (lambda (j) (nth all (floor (/ (* j n) int-dom-max-points)))) (range int-dom-max-points)))
        all)))

(define (int-dom-take l n) (if (> (length l) n) (take l n) l))

; nan в этом диалекте сравнивается как наименьшее число ((< nan 1e300) → #t, (= nan nan) → #t), поэтому конечность — двусторонне
(define (int-dom-fin? v) (let ((a (abs v))) (and (< a 1e300) (> a -1))))
(define (int-dom-finite? c)
  (and c (int-dom-fin? (car c)) (int-dom-fin? (cdr c))))

; значение выражения в точке как (re . im) | #f (не разобрано) | 'err (ошибка вычисления)
(define (int-dom-val e x p vals)
  (let ((raw (try (eval-num (int-subst-hyp e x p vals)) (lambda (er) 'err))))
    (if (equal? raw 'err) 'err (int-cx-parts raw))))

(define (int-dom-status-set F f x params)
  (let* ((ps (int-symbols (list '+ F f) x))
         (vals (map2 list ps params))
         (pts (int-dom-points F f x vals))
         ; особые точки ПОДЫНТЕГРАЛЬНОЙ (корень знаменателя/радиканда/аргумента log у f): сама f там не определена, точка не судится.
         ; Корень критического выражения ТОЛЬКО у F (log(u + √u²) = 0 при u < 0, а f там вещественна) — это и есть дефект, точка нужна
         (us (int-dom-take (int-dedupe (int-dom-crit f x '())) 24))
         (obs (int-dom-take (int-dedupe (int-dom-oddroot-bases F (int-dom-oddroot-bases f '()))) 12))
         (ovf? (int-dom-overflow-prone? F x))
         (sats (int-dom-take (int-dedupe (int-dom-sat-args F x (int-dom-sat-args f x '()))) 8))
         (good (filter (lambda (p)
                         (let ((fv (int-dom-val f x p vals)))
                           ; точка внутри области, не изолированная (x²/(x²−1) при x = 0 равно 0, рядом комплексно)
                           (and (pair? fv) (int-dom-finite? fv) (int-dual-real? fv)
                                (int-numchk-stable? f x p params)
                                (int-dom-regular? us x p vals)
                                (int-dom-oddroot-ok? obs x p vals)
                                (int-dom-unsaturated? sats x p vals))))
                       pts)))
    (if (< (length good) 2)
        'skip
        ; fin? — хоть в одной точке F конечна: если F нечисловая ВЕЗДЕ (exp(exp(14)) вне double), это переполнение, а не
        ; «не определена на части области» — нечем судить
        (let loop ((l good) (res 'ok) (undef? #f) (fin? #f))
          (if (null? l)
              (if undef? (if fin? 'undef 'skip) res)
              (let* ((p (car l)) (Fv (int-dom-val F x p vals)))
                ; переполнение double (exp от exp …) — не «неопределённость»: там и f огромна; судим, когда f умеренна
                (cond ((and (pair? Fv) (int-dom-exact-undef? F x p vals)
                            (not (int-dom-removable-continuous? F f x p vals)))   ; log(1 − √(1+x)) в x = 0: особенность сокращается с atanh
                       (loop (cdr l) res #t #t))
                      ((and (pair? Fv) (not (int-dom-finite? Fv))
                            (< (abs (car (int-dom-val f x p vals))) 1e30)
                            (not ovf?))
                       (if (int-dom-removable? F f x p vals)
                           (loop (cdr l) res undef? fin?)
                           (loop (cdr l) res #t fin?)))
                      ((and (pair? Fv)
                            (member? (int-F-point-verdict F f x p vals) '(bad gross))
                            (not (int-dom-dual-ok? F f x p vals))
                            (not (equal? (int-dom-exact-verdict F f x p vals) 'equal)))
                       (loop (cdr l) 'bad undef? #t))
                      (else (loop (cdr l) res undef? (or fin? (pair? Fv)))))))))))

; точка не лежит на корне ни одного критического выражения (радиканд, аргумент log, знаменатель): корни непрозрачных
; аргументов (log x = 0 при x = 1 у log(log x)) int-dom-real-roots не находит, а сама точка сетки в них попадает
(define (int-dom-regular? us x p vals)
  (every? (lambda (u)
            (let ((uv (int-dom-val u x p vals)))
              (or (not (pair? uv)) (> (+ (abs (car uv)) (abs (cdr uv))) 0.000000001))))
          us))

; Корень нечётной степени (u^(1/3), u^(2/3)) от ОТРИЦАТЕЛЬНОГО основания: eval-num берёт главную ветвь (комплексную, множитель
; e^(iπ/3)), ответ же написан для вещественного корня — F′ и f расходятся ровно в cos(π/3) = ±1/2 раз (blake: (a³ + b²/x)^(1/3)
; при x < 0, 24 ответа r253), хотя оба верны. Такие точки не судятся: условие соглашения о ветви, а не области определения.
(define (int-dom-oddroot-bases e acc)
  (cond ((not (pair? e)) acc)
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e)) (not (integer? (caddr e)))
              (> (denom (caddr e)) 1) (= (modulo (denom (caddr e)) 2) 1))
         (int-dom-oddroot-bases (cadr e) (cons (cadr e) acc)))
        (else (foldl (lambda (a u) (int-dom-oddroot-bases u a)) acc (cdr e)))))
(define (int-dom-oddroot-ok? obs x p vals)
  (every? (lambda (b)
            (let ((bv (int-dom-val b x p vals)))
              (not (and (pair? bv) (< (car bv) 0) (int-dual-real? bv)))))
          obs))

; F с exp(…) или степенью с показателем, зависящим от x (F^(a + b(c + dx)³), (x e^(−x))^(−80x²), exp(−x⁵ − x³ log²)), даёт в double
; inf·0 и inf − inf там, где настоящее значение конечно (f умеренна или мала): «F не определена» тут — переполнение, не область.
(define (int-dom-overflow-prone? e x)
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) 'exp) (contains-sym? e x)) #t)
        ((and (equal? (car e) '^) (= (length e) 3) (contains-sym? (caddr e) x)) #t)
        (else (any? (lambda (u) (int-dom-overflow-prone? u x)) (cdr e)))))

; Насыщение tanh/coth: при |аргумент| > 12 значение отличается от ±1 меньше чем на 1e-10, а ответы Rubi пишут 1 − tanh и
; (i·tanh)^(2/3) — вся точность double уходит в сокращение (tanh(8x)^(1/3), x = 2,2: F′ = 0,71 − 0,34i вместо 1, при x ≤ 1 совпадение
; до 1e-10). Такие точки не судятся.
(define (int-dom-sat-args e x acc)
  (cond ((not (pair? e)) acc)
        ((and (member? (car e) '(tanh coth)) (= (length e) 2) (contains-sym? (cadr e) x)) (cons (cadr e) acc))
        (else (foldl (lambda (a u) (int-dom-sat-args u x a)) acc (cdr e)))))
(define (int-dom-unsaturated? sats x p vals)
  (every? (lambda (u)
            (let ((uv (int-dom-val u x p vals)))
              (or (not (pair? uv)) (<= (abs (car uv)) 12))))
          sats))

; точное подтверждение при подозрении на 'bad: F′(p) и f(p) в РАЦИОНАЛЬНОЙ точке с рациональными параметрами — подстановка
; в int-diff и simplify до eval-num (коэффициенты 1e16 у log(a + b·x)/(…) в double теряют все цифры, точное значение — нет).
; → 'equal | 'differ | 'unknown (не рационально, ошибка, лимит 3 с)
(define (int-dom-exact-verdict F f x p vals)
  (if (not (and (int-dom-exact-num? p) (every? (lambda (v) (int-dom-exact-num? (cadr v))) vals)))
      'unknown
      (let ((r (call-with-time-limit 3
                 (lambda ()
                   (try (let* ((b (cons (list x p) vals))
                               (dv (eval-num (simplify (subst b (int-diff x F)))))
                               (fv (eval-num (simplify (subst b f))))
                               (dp (int-cx-parts dv)) (fp (int-cx-parts fv)))
                          (if (and dp fp (int-dom-finite? dp) (int-dom-finite? fp))
                              (if (and (<= (abs (cdr dp)) (* 0.000001 (+ 1 (abs (car dp)))))
                                       (<= (abs (- (car dp) (car fp))) (* 0.000001 (+ 1 (abs (car fp))))))
                                  'equal 'differ)
                              'unknown))
                        (lambda (er) 'unknown))))))
        (if (equal? (car r) 'ok) (cadr r) 'unknown))))

; F комплексна, а F′ вещественна (log отрицательного: мнимая часть постоянна; ответ с %i·atanh): int-F-point-verdict дуальное
; число не берёт (оно требует вещественного значения F), а конечная разность при огромной или сильно колеблющейся f (cos(e^7,4))
; даёт ложное 'bad. Дуальная производная точна: сверяем её вещественную часть с f. Допуск 1e-3 (не 1e-5): ответы с √3,
; вложенными радикалами и коэффициентами 1e6 сами считаются double с потерей 1e-5…1e-4 (f у hebisch/7283 при x = −3,7 —
; на 3e-4 мимо точного значения; точная подстановка F′ = f до 1e-12), а неверная ветвь/знак даёт расхождение порядка |f|.
(define int-dom-dual-tol 0.001)
(define (int-dom-dual-ok? F f x p vals)
  (let ((fv (int-cx-at f x p vals))
        (dd (try (dual-eval-parts F x p vals) (lambda (err) #f))))
    (and fv dd (pair? (cdr dd)) (int-dual-real? (cdr dd))
         (<= (abs (- (car (cdr dd)) (car fv))) (* int-dom-dual-tol (+ 1 (abs (car fv))))))))

; устранимая особенность В САМОЙ точке выборки (0/0 у x = 1, x = 0 в сумме дробей): по ОБЕ стороны рядом F конечна и F′ = f —
; это не область неопределённости (там соседние точки не определены, либо шум округления даёт F′ ≠ f; одной стороны мало:
; у log(u + √u²) при u < 0 одиночная соседняя точка с шумом может «подтвердиться»)
(define (int-dom-removable? F f x p vals)
  (or (int-dom-removable-verdict? F f x p vals) (int-dom-removable-continuous? F f x p vals)))

; F непрерывна через точку: по обе стороны на расстоянии 1e-6 значения конечны, f вещественна и конечна, а скачок Re F не больше
; 10·(2δ)·(|f₊| + |f₋| + 1) (F′ = f ограничена) — log(L) + log(3/L + e^x) при L = log x = 0, x = 1: inf − inf в самой точке.
; У log(u + √u²) при u < 0 соседние значения — шум double или −inf, скачок велик.
(define (int-dom-removable-continuous? F f x p vals)
  (let* ((d (/ (max 1 (abs p)) 1000000))
         (fl (int-dom-val f x (- p d) vals)) (fr (int-dom-val f x (+ p d) vals))
         (Fl (int-dom-val F x (- p d) vals)) (Fr (int-dom-val F x (+ p d) vals)))
    (and (pair? fl) (pair? fr) (pair? Fl) (pair? Fr)
         (int-dom-finite? fl) (int-dom-finite? fr) (int-dom-finite? Fl) (int-dom-finite? Fr)
         (int-dual-real? fl) (int-dual-real? fr)
         (<= (abs (- (car Fr) (car Fl))) (* 10 2 d (+ 1 (abs (car fl)) (abs (car fr))))))))

(define (int-dom-removable-verdict? F f x p vals)
  (every? (lambda (d)
          (let* ((q (+ p d)) (fv (int-dom-val f x q vals)) (Fq (int-dom-val F x q vals)))
            ; конечность F в соседней точке — явно: вердикт 'ok при F = ±inf выходит из сравнения с nan (nan < допуск)
            (and (pair? fv) (int-dom-finite? fv) (int-dual-real? fv)
                 (pair? Fq) (int-dom-finite? Fq)
                 (member? (int-F-point-verdict F f x q vals) '(ok okw)))))
        (list (/ (max 1 (abs p)) -1000) (/ (max 1 (abs p)) 1000))))

; log(u + √(u²)) при u < 0: аргумент в double — шум ±1 ulp (log от 1e-15 выглядит конечным значением), точка (рационального
; p) судится ТОЧНО: подстановка и simplify дают (log 0). Только для ответов с радикалом внутри log (иначе simplify на каждой
; точке — лишняя цена); любая ошибка точной подстановки — «не знаю», не отказ.
(define (int-dom-log-radical? e)
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) 'log) (= (length e) 2) (int-dom-has-radical? (cadr e))) #t)
        (else (any? int-dom-log-radical? (cdr e)))))
(define (int-dom-has-radical? e)
  (cond ((not (pair? e)) #f)
        ((equal? (car e) 'sqrt) #t)
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e)) (not (integer? (caddr e)))) #t)
        (else (any? int-dom-has-radical? (cdr e)))))
(define (int-dom-has-log0? e)
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) 'log) (= (length e) 2) (equal? (cadr e) 0)) #t)
        (else (any? int-dom-has-log0? (cdr e)))))
(define (int-dom-exact-num? v) (and (number? v) (member? (type-of v) '(integer rational))))
(define (int-dom-exact-undef? F x p vals)
  (and (int-dom-log-radical? F) (int-dom-exact-num? p)
       (every? (lambda (v) (int-dom-exact-num? (cadr v))) vals)
       (try (int-dom-has-log0? (simplify (subst (cons (list x p) vals) F))) (lambda (er) #f))))

; степень с целым показателем |n| > 300 (x^2022): в точках сетки выходит из диапазона double (3,7^2022 = ∞, 0,3^2022 = 0) — судить нечем
(define (int-dom-huge-pow? e)
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) '^) (= (length e) 3) (integer? (caddr e)) (> (abs (caddr e)) 300)) #t)
        (else (any? int-dom-huge-pow? (cdr e)))))

(define (int-domain-status F f x)
  (if (or (int-ell-answer? F) (int-dom-huge-pow? F) (int-dom-huge-pow? f))
      'skip
      (let ((r1 (try (int-dom-status-set F f x int-test-params) (lambda (er) 'skip))))
        (if (equal? r1 'skip)
            (try (int-dom-status-set F f x (car int-numchk-params-neg)) (lambda (er) 'skip))
            r1))))

; #t — ответ определён и верен на всей области вещественности f (или судить нечем)
(define (int-domain-ok? F f x)
  (not (member? (int-domain-status F f x) '(undef bad))))

; вещественный корень знаменателя в [a, b] (для символьных пределов — любой вещественный корень)
(define (int-singular? e x a b)
  (let ((den (try (denom e) (lambda (err) 1))) (na (int-num a)) (nb (int-num b)))
    (and (not (x-free? den x))
         (numeric-poly? den x)
         (any? (lambda (r) (or (not (and na nb))
                               (and (<= na r) (<= r nb))))
               (real-roots den x)))))
