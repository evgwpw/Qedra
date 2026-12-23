; risch/polylog-mono.lisp — Li_s(u) примитивным мономом башни Риша (подзадача П3 шага RISCH.LW.PL)
;
; ЗАЧЕМ. Интегралы с полилогарифмом во входе (класс t_8_8 набора Rubi: xᵏ·Li_s(a·xᵐ), Li_s(a·xᵐ)/xʲ) обычным Ришем
; не берутся: polylog — не ядро exp-log-башни (rs-build-tower его не знает). Здесь Li_s подключается МОНОМОМ:
;   θ₁ = −log(1−u) — настоящий логарифмический уровень (Dθ₁ = u′/(1−u) ∈ K),
;   θ_s = Li_s(u)  (s ≥ 2) — примитивный уровень: Dθ_s = θ_{s−1}·u′/u ∈ K(θ₁…θ_{s−1}).
; Каждый θ_s примитивен над нижним полем башни, поэтому работает ШТАТНЫЙ примитивный случай Риша — rs-int
; (driver.lisp): многочленная часть, редукция Эрмита, логарифмическая часть (ЛРТ). Своей реализации Риша здесь нет.
;
; ПОЧЕМУ БАШНЯ СТРОИТСЯ ВРУЧНУЮ. rs-extend (tower.lisp) собирает Dθ только для видов log/exp/atan/tan, а уровень башни —
; это просто список (θ вид аргумент Dθ); rs-case считает уровень примитивным по виду 'log. Поэтому уровни θ_s строятся
; здесь напрямую: вид 'log, Dθ задан явно. Аргумент уровня — сам polylog-атом: он не совпадёт ни с каким log выражения,
; которое считает rs-int (в переписанном f polylog-голов не остаётся), и ложных срабатываний rs-log-in-k не даёт.
;
; ЧТО ВОЗВРАЩАЕТ. (rs-polylog-decision f x) → одно из (answer F) | (cert note) | #f:
;   * (answer F) — первообразная F, ПРОВЕРЕННАЯ int-check (дифференцирование + численная сверка; производные polylog
;     знает diff, значения — polylog-num в int-check). Ответ может содержать Li_{S+1}(u): остаток примитивного случая
;     R = Σ c_k·θ_k·u′/u (c_k — константы поля) — это производные уровней выше башни, Dθ_{k+1}, поэтому к ответу
;     добавляется Σ c_k·Li_{k+1}(u) (класс «элементарные + полилогарифмы», разрешён карточкой);
;   * (cert note) — законный сертификат «неэлементарно в классе элементарных + Li» (довод из записки П1, §4): только по
;     СТРУКТУРЕ входа 34 гипергеометрических задач и только когда ответ не найден (см. «сертификат» ниже);
;   * #f — «не знаю» (нет ни ответа, ни сертификата).
; (rs-polylog-integrate f x) сохранён как прежний контракт: F для answer, иначе #f — записи условий и глобальные таблицы
; функции НЕ трогают (решение чистое): условие risch-nonelementary записывает драйвер по сертификату.
;
; ДОПОЛНИТЕЛЬНО К БАШНЕ (расширение П3): два точных пути, когда башня отказывает, но ответ в классе:
;   * прямое поглощение f = c·(u′/u)·Li_n(u) → c·Li_{n+1}(u) (n — целое ИЛИ символ): берёт Li_n(a·x^q)/x с w = q/x;
;   * радикальная подстановка x = t² при коэффициенте с x^(j/2) (sqrt(d·x), (d·x)^(3/2), …): степени становятся
;     целыми, задача решается башней по t, ответ — заменой t → x^{1/2}. Оба ответа проверяет int-check; сертификаты
;     от этих путей не меняются (гейты: символьный q в аргументе — чужая ветвь, сертификата не трогаем).
;
; ГРАНИЦЫ (что даёт #f):
;   * порядок s не целое ≥ 1 (символьный n/k, дробный) — по карточке: #f;
;   * у атомов Li разные аргументы u; u без x (константа); w = u′/u = 0;
;   * произведение Li_a(u)·Li_b(u), Li внутри exp/log/аргумента другого Li;
;   * коэффициенты, интеграл которых примитивный случай не берёт в нижнем поле (например с log x: поле синтетической
;     башни — ℚ(x)(θ₁…θ_s) без log-уровней, поэтому θ₂·log x/x остаётся невзятым; такие формы берёт другая ветвь каскада).
;   * ЛИНЕЙНЫЙ аргумент u = a + b·x (b ≠ 0): подстановка t = u не спасает — коэффициент (t−a)^{−j} не моном,
;     а в башне по x на нижнем уровне появляется log(a + b·x), которого в ℚ(x) нет; такие входы (t_8_8/123…143) дают #f.
; Никаких глобальных переключателей поведения функция не заводит.

; ---------- сертификат класса «элементарные + Li» ----------
;
; ДОВОД (записка П1, research/risch/lw-polylog.md §4). У 34 задач polylog-класса эталон содержит hyper(…), то есть
; первообразной в таблице «элементарные + Li» нет: при СИМВОЛИЧЕСКОМ показателе (m в (d·x)^m или q в Li_s(a·x^q)) общий
; случай выражается только через гипергеометрическую функцию. Формальная причина: показатель q попадает в параметры
; гипергеометрического ряда (числители/знаменатели (q+k)/q), а m — в степени (d·x)^(m+1); таблица примитивных мономов
; Лиувилля такие ответы дать не может. Для ЧИСЛОВЫХ показателей ответ лежит в классе (это ветвь polm-run), поэтому
; сертификат — только про символьный показатель, и потому он не может сработать на подделках и на задачах с ответом.
;
; ЧТО ПРОВЕРЯЕТСЯ (строго по структуре входа, без «не сумел»):
;   * ровно один атом (polylog s arg), s — целое ≥ 2; f — прямое произведение этого атома на коэффициент;
;   * arg — моном a·x^q (a без x), q — число или символ;
;   * коэффициент — моном x-степеней: x^r, (d·x)^r, sqrt(d·x) = (d·x)^(1/2), (d·x)^(-1/2)…; r — число или символ;
;   * хотя бы один из показателей r, q — НЕ число (символьный параметр m или q);
;   * исключён интегрируемый случай r = −1 (число): Li_s(a·x^q)/x берётся в Li_{s+1} и сертификата не получает;
;     при обоих числовых показателях сертификата тоже нет.
; Чего сертификат НЕ получает: суммы, коэффициенты-не-мономы (1/(1−x), g+h·log(…)), arg-не-мономы (c·(a+b·x),
; e1·((a+b·x)/(c+d·x))^n), символьный порядок s (n, k), производные G′ с символьными показателями (там сумма слагаемых),
; подделки П4 (числовые показатели), задачи с числовыми показателями (у них ответ).

(module risch
  (export rs-polylog-integrate))

; (polm-ex? e) — показатель класса задач: число или символ (m, q)
(define (polm-ex? e) (or (number? e) (symbol? e)))

; (polm-flatten e) — множители произведения верхнего уровня (вглубь '^ и 'sqrt не заходим)
(define (polm-flatten e)
  (if (and (pair? e) (equal? (car e) '*))
      (apply append (map polm-flatten (cdr e)))
      (list e)))

; (polm-xbase? b x) — основание x·(x-независимое) ровно в первой степени x (x, d·x, …)
(define (polm-xbase? b x)
  (cond ((equal? b x) #t)
        ((x-free? b x) #f)
        ((and (pair? b) (equal? (car b) '*))
         (let ((wx (filter (lambda (a) (contains-sym? a x)) (cdr b))))
           (and (= (length wx) 1) (equal? (car wx) x)
                (every? (lambda (a) (not (equal? a 0))) (cdr b)))))   ; ненулевые x-независимые множители
        (else #f)))

; (polm-mono-exps e x) — показатели степеней x в мономе | #f, если e не моном по x
(define (polm-mono-exps e x)
  (cond ((equal? e x) (list 1))
        ((x-free? e x) '())                                           ; x-независимый множитель
        ((not (pair? e)) #f)
        ((equal? (car e) '*)
         (let ((ps (map (lambda (a) (polm-mono-exps a x)) (cdr e))))
           (if (any? (lambda (p) (equal? p #f)) ps) #f (apply append ps))))
        ((and (equal? (car e) 'sqrt) (= (length e) 2))                ; sqrt(d·x) = (d·x)^(1/2)
         (if (polm-xbase? (cadr e) x) (list 1/2) #f))
        ((and (equal? (car e) '^) (= (length e) 3) (polm-ex? (caddr e)))
         (let ((b (cadr e)) (k (caddr e)))
           (cond ((polm-xbase? b x) (list k))
                 ; (sqrt(d·x))^k = (d·x)^(k/2): показатель делится пополам
                 ((and (pair? b) (equal? (car b) 'sqrt) (= (length b) 2) (polm-xbase? (cadr b) x))
                  (list (* k 1/2)))
                 (else #f))))
        (else #f)))

; (polm-join ss sep) — склеить строки
(define (polm-join ss sep)
  (if (null? ss) "" (foldl (lambda (acc s) (string-append acc sep s)) (car ss) (cdr ss))))

; (polm-sym-names exps) — имена символьных показателей для текста сертификата («m, q»)
(define (polm-sym-names exps)
  (polm-join (map to-string (filter (lambda (e) (not (number? e))) exps)) ", "))

; (polm-certificate f x) → строка-довод | #f
(define (polm-certificate f x)
  (let* ((g (try (simplify f) (lambda (err) f)))
         (as (and (pair? g) (polm-atoms g))))
    (and as
         (= (length as) 1)                                            ; ровно один атом polylog
         (not (and (pair? g) (equal? (car g) '+)))                    ; сумма — не наш случай
         (let* ((atom (car as)) (s (cadr atom)) (arg (caddr atom)) (fs (polm-flatten g)))
           (and (integer? s) (>= s 2)
                (member? atom fs)                                     ; атом — прямой множитель, а не под степенью/в exp
                (let ((q (polm-mono-exps arg x))
                      (co (filter (lambda (a) (not (equal? a atom))) fs)))
                  (and q (= (length q) 1) (polm-ex? (car q))          ; arg = a·x^q, q — число или символ
                       (let ((r (if (null? co) '() (polm-mono-exps (cons '* co) x))))
                         (and r
                              (not (and (every? number? r) (equal? (apply + r) -1)))   ; r = −1 берётся в Li_{s+1}
                              (or (any? (lambda (e) (not (number? e))) r)
                                  (not (number? (car q))))                    ; нужен символьный показатель
                              (string-append
                               "неэлементарно в классе элементарных + Li: вне таблицы, символический показатель "
                               (polm-sym-names (append r q))
                               "; общий случай не выражается через элементарные + Li"
                               " (ответ — гипергеометрическая функция; см. research/risch/lw-polylog.md §4)"))))))))))


; ---------- разбор входа ----------

; (polm-atoms e) — все атомы (polylog s u) дерева e
(define (polm-atoms e)
  (cond ((not (pair? e)) '())
        ((and (equal? (car e) 'polylog) (= (length e) 3)) (list e))
        (else (apply append (map polm-atoms (cdr e))))))

; (polm-parse f x) → (S u) | #f: все атомы Li_s(u) с одним u, целым s ≥ 1; S — старший порядок
(define (polm-parse f x)
  (let ((as (polm-atoms f)))
    (and (pair? as)
         (let ((u (caddr (car as))) (ss (map cadr as)))
           (and (every? (lambda (a) (equal? (simplify (caddr a)) (simplify u))) as)
                (every? (lambda (s) (and (integer? s) (>= s 1))) ss)
                (contains-sym? u x)                              ; u без x — Li_s(u) константа, не наш случай
                (list (apply max ss) u))))))

; ---------- башня примитивных мономов ----------

; w = u′/u — логарифмическая производная аргумента (Dθ_s = θ_{s−1}·w при s ≥ 2)
(define (polm-w x u) (rs-nf (list '* (diff x u) (rs-inv u))))

; (polm-tower x S u w) → (башня (θ₁ … θ_S)): уровни θ₁ (логарифмический, Dθ₁ = u′/(1−u)) и θ₂…θ_S (Dθ_s = θ_{s−1}·w)
(define (polm-tower x S u w)
  (let loop ((k 1) (acc (list x)) (ths '()) (prev #f))
    (if (> k S)
        (list acc (reverse ths))
        (let* ((th (gensym))
               (dth (if (= k 1)
                        (rs-nf (list '* (diff x u) (rs-inv (list '+ 1 (list '* -1 u)))))
                        (rs-nf (list '* prev w)))))
          (loop (+ k 1) (append acc (list (list th 'log (list 'polylog k u) dth))) (cons th ths) th)))))

; (polm-rewrite e ths) — (polylog k u) → θ_k; #f, если встретился polylog не той формы
(define (polm-rewrite e ths)
  (cond ((not (pair? e)) e)
        ((equal? (car e) 'polylog)
         (if (and (= (length e) 3) (integer? (cadr e)) (>= (cadr e) 1) (<= (cadr e) (length ths)))
             (nth ths (- (cadr e) 1))
             #f))
        (else (let ((rs (map (lambda (a) (polm-rewrite a ths)) (cdr e))))
                (if (member? #f rs) #f (cons (car e) rs))))))

; (polm-restore e ths u) — θ_k → (polylog k u)
(define (polm-restore e ths u)
  (let loop ((k 1) (r e))
    (if (> k (length ths)) r (loop (+ k 1) (replace-expr r (nth ths (- k 1)) (list 'polylog k u))))))

; ---------- остаток: поглощение уровнями θ_{k+1} ----------

; константа поля немного выше башни: без x, без θ, без polylog
(define (polm-const? c ths x)
  (and (x-free? c x)
       (not (any? (lambda (th) (contains-sym? c th)) ths))
       (not (contains-sym? c 'polylog))))

; слагаемое остатка t: t = c·θ_k·w (c — константа) → (k+1 . c) [вклад c·Li_{k+1}];
; t = c·w (без θ) → (0 . c) [вклад c·log u]; иначе #f
(define (polm-absorb-one t w ths x)
  (let ((cand (try (simplify (list '* t (list '^ w -1))) (lambda (err) #f))))
    (and cand
         (let loop ((k 1))
           (cond ((> k (length ths)) (and (polm-const? cand ths x) (cons 0 cand)))
                 (else (let ((c (try (simplify (list '* cand (list '^ (nth ths (- k 1)) -1))) (lambda (err) #f))))
                         (if (and c (polm-const? c ths x)) (cons (+ k 1) c) (loop (+ k 1))))))))))

; (polm-absorb R w ths x) → ((k . c) …) | #f
(define (polm-absorb R w ths x)
  (let loop ((ts (if (and (pair? R) (equal? (car R) '+)) (cdr R) (list R))) (acc '()))
    (cond ((null? ts) (reverse acc))
          (else (let ((m (polm-absorb-one (car ts) w ths x)))
                  (and m (loop (cdr ts) (cons m acc))))))))

; (polm-extra ab u) — добавка к ответу от поглощённого остатка
(define (polm-extra ab u)
  (cons '+ (map (lambda (p)
                  (if (= (car p) 0)
                      (list '* (cdr p) (list 'log u))
                      (list '* (cdr p) (list 'polylog (car p) u))))
                ab)))

; ---------- вход ----------

; (polm-run f x S u w) → ответ | #f
(define (polm-run f x S u w)
  (let* ((tt (polm-tower x S u w)) (tw (car tt)) (ths (cadr tt))
         (fr (try (polm-rewrite f ths) (lambda (err) #f)))
         (res (and fr (try (rs-int tw fr) (lambda (err) #f)))))
    (and res
         (let* ((F (car res)) (R (cadr res))
                (ab (if (rs-zero? R) '() (polm-absorb R w ths x))))
           (and ab
                (let ((ans (simplify (polm-restore (simplify (list '+ F (polm-extra ab u))) ths u))))
                  (and ans (try (int-check ans f x) (lambda (err) #f)) ans)))))))

; (polm-answer f x) → F (проверена int-check) | #f — прежнее вычисление П3 (ответ в классе «элементарные + Li»).
; f — выражение по x с атомами (polylog s u), s целое ≥ 1; ответ — элементарные + Li (возможно Li_{S+1}(u)).
(define (polm-answer f x)
  (let ((p (polm-parse f x)))
    (and p
         (let ((w (try (polm-w x (cadr p)) (lambda (err) #f))))
           (and w (not (rs-zero? w)) (polm-run f x (car p) (cadr p) w))))))

; ---------- прямое поглощение: f = c·(u′/u)·Li_n(u) → c·Li_{n+1}(u) (без башни) ----------
; Тождество d Li_{n+1}(u) = Li_n(u)·u′/u верно при ЛЮБОМ порядке n (целом или символьном), поэтому правило берёт
; Li_n(a·x^q)/x (q символьный, n = 2, 3 или символ) — там башня П3 отказывает: w = u′/u = q/x, а примитивный случай
; уровня θ₂ требует ∫(1/x) = log x, которого в башне нет. Здесь башня не нужна: если коэффициент C при единственном
; атоме таков, что C·(u′/u)^{−1} — константа поля (без x и без polylog), ответ сразу c·Li_{n+1}(u). Проверка точная.
(define (polm-direct-absorb f x)
  (let* ((g (try (simplify f) (lambda (err) f)))
         (as (and (pair? g) (polm-atoms g))))
    (and as
         (= (length as) 1)
         (let* ((atom (car as)) (n (cadr atom)) (u (caddr atom))
                (w (and (contains-sym? u x) (try (polm-w x u) (lambda (err) #f))))
                (fs (polm-flatten g)))
           (and w (not (rs-zero? w)) (member? atom fs)                      ; атом — прямой множитель, не под степенью
                (let* ((co (filter (lambda (a) (not (equal? a atom))) fs))
                       (ip (try (simplify (together (list '* (if (null? co) 1 (cons '* co)) (list '^ w -1))))
                                (lambda (err) #f))))
                  (and ip (x-free? ip x) (not (contains-sym? ip 'polylog))
                       (let ((ans (try (simplify (list '* ip (list 'polylog (+ n 1) u))) (lambda (err) #f))))
                         (and ans (try (int-check ans f x) (lambda (err) #f)) ans)))))))))

; ---------- радикальная подстановка x = t² ----------
; Коэффициент вида x^(j/2) (sqrt(d·x), (d·x)^(3/2), x^{-9/2}, …) ломает башню: базовое поле Q(x) не берёт ∫x^{j/2}.
; Подстановка x = t² (dx = 2t·dt) делает все степени ЦЕЛЫМИ: x^{j/2}·2t → 2·x^{j/2+1/2} → моном по t, а u = a·x^q → a·t^{2q}.
; Задача снова попадает в таблицу П3 (t-версия), ответ возвращается заменой t → x^{1/2} и проверяется int-check.
; Гейт (чтобы не задевать сертификаты 34-класса): аргумент u = a·x^q с ЧИСЛОВЫМ q — при символьном q/m интеграл
; вне таблицы (гипергеометрический), это чужая ветвь.

; (polm-radical? e x) — есть ли в e степень x^(j/2) (sqrt или ^ с нецелым показателем)
(define (polm-radical? e x)
  (cond ((not (pair? e)) #f)
        ((and (equal? (car e) 'sqrt) (= (length e) 2) (contains-sym? (cadr e) x)) #t)
        ((and (equal? (car e) '^) (= (length e) 3) (number? (caddr e))
              (not (integer? (caddr e))) (contains-sym? (cadr e) x)) #t)
        (else (any? (lambda (a) (polm-radical? a x)) (cdr e)))))

; (polm-pow-flatten e) — раскрыть нецелые степени по произведению: (d·t²)^(3/2) → d^(3/2)·t³; (t²)^(3/2) → t³
(define (polm-pow-flatten e)
  (cond ((not (pair? e)) e)
        ((and (equal? (car e) 'sqrt) (= (length e) 2)) (polm-pow-flatten (list '^ (cadr e) 1/2)))
        ((and (equal? (car e) '^) (= (length e) 3))
         (let ((b (polm-pow-flatten (cadr e))) (k (caddr e)))
           (cond ((and (number? k) (not (integer? k)))
                  (cond ((and (pair? b) (equal? (car b) '*))
                         (cons '* (map (lambda (fc) (polm-pow-flatten (list '^ fc k))) (cdr b))))
                        ((and (pair? b) (equal? (car b) '^) (number? (caddr b)))
                         (polm-pow-flatten (list '^ (cadr b) (* (caddr b) k))))
                        (else (list '^ b k))))
                 (else (list '^ b k)))))
        (else (cons (car e) (map polm-pow-flatten (cdr e))))))

; (polm-radical-answer f x) → F (проверена int-check) | #f — ответ через x = t²
; INT.CHECK.SIGN: в ответе дробные степени коэффициента d и x собираются обратно в (d·x)^r·x^{s−r}: d^r·x^s
; при d, x одного знака — другая ветвь, чем у (d·x)^r (ответ при d < 0, x < 0 давал зеркальный знак).
(define (polm-xcoef b x)                                            ; коэффициент d базы d·x
  (cond ((equal? b x) 1)
        ((and (pair? b) (equal? (car b) '*))
         (simplify (cons '* (filter (lambda (a) (not (equal? a x))) (cdr b)))))
        (else 1)))

(define (polm-find-xcoef e x)                                       ; d ≠ 1 из первой базы d·x во входе
  (cond ((polm-xbase? e x) (let ((c (polm-xcoef e x))) (and (not (equal? c 1)) c)))
        ((pair? e) (let loop ((as (cdr e)))
                     (if (null? as) #f (or (polm-find-xcoef (car as) x) (loop (cdr as))))))
        (else #f)))

; множители произведения: (^ d r) с дробным r и дробные (^ x s) → (d·x)^r и x^{s−r} (s−r целое; без (^ x s) — r = s)
(define (polm-dx-merge e d x)
  (if (not (pair? e))
      e
      (let ((e2 (cons (car e) (map (lambda (a) (polm-dx-merge a d x)) (cdr e)))))
        (if (not (and (equal? (car e2) '*) (pair? (cdr e2)) (pair? (cddr e2))))
            e2
            (let* ((fs (cdr e2))
                   (dr (filter (lambda (a) (and (pair? a) (equal? (car a) '^) (= (length a) 3)
                                                (number? (caddr a)) (not (integer? (caddr a)))
                                                (equal? (simplify (cadr a)) (simplify d)))) fs))
                   (xs (filter (lambda (a) (and (pair? a) (equal? (car a) '^) (= (length a) 3)
                                                (equal? (cadr a) x) (number? (caddr a)) (not (integer? (caddr a))))) fs)))
              (if (= (length dr) 1)
                  (let* ((r (caddr (car dr))) (ss (apply + (map caddr xs))) (out (- ss r))
                         (rest (filter (lambda (a) (and (not (equal? a (car dr))) (not (any? (lambda (b) (equal? a b)) xs)))) fs)))
                    (simplify (cons '* (append rest
                                               (list (list '^ (list '* d x) r) (list '^ x out))))))
                  e2))))))

(define (polm-radical-answer f x)
  (let ((p (polm-parse f x)))
    (and p
         (let ((q (polm-mono-exps (cadr p) x)))                          ; u = a·x^q, q — ЧИСЛО
           (and q (= (length q) 1) (number? (car q)) (polm-radical? f x)
                (let* ((t (gensym))
                       (g (try (simplify (polm-pow-flatten (list '* 2 t (subst (list (list x (list '^ t 2))) f))))
                               (lambda (err) #f)))
                       (G (and g (try (polm-answer g t) (lambda (err) #f)))))
                  (and G
                       (let* ((ans0 (try (simplify (subst (list (list t (list '^ x 1/2))) G)) (lambda (err) #f)))
                              (dc (polm-find-xcoef f x))
                              (ans (if (and ans0 dc) (polm-dx-merge ans0 dc x) ans0)))
                         (and ans (try (int-check ans f x) (lambda (err) #f)) ans)))))))))

; ---------- класс LW.PL: суммы, многочлен×Li, произведение log(1−u)·Li₂, u′/u — константа ----------
; Все функции ниже возвращают ответ, ПРОВЕРЕННЫЙ int-check, или #f (сертификат они не выдают).

; (plc-sum? g) — сумма верхнего уровня
(define (plc-sum? g) (and (pair? g) (equal? (car g) '+)))

; (plc-add rs) — сумма списка выражений (пустой → 0)
(define (plc-add rs) (cond ((null? rs) 0) ((null? (cdr rs)) (car rs)) (else (cons '+ rs))))

; (plc-xfree? c x) — константа поля: без x, без polylog и без θ-подобных переменных
(define (plc-const? c x) (and (x-free? c x) (not (contains-sym? c 'polylog))))

; (plc-poly-deg p x) — степень многочлена по x с x-независимыми коэффициентами | #f
(define (plc-poly-deg p x)
  (cond ((x-free? p x) 0)
        ((equal? p x) 1)
        ((not (pair? p)) #f)
        ((equal? (car p) '+)
         (let ((ds (map (lambda (a) (plc-poly-deg a x)) (cdr p))))
           (if (any? (lambda (d) (equal? d #f)) ds) #f (apply max ds))))
        ((equal? (car p) '*)
         (let ((ds (map (lambda (a) (plc-poly-deg a x)) (cdr p))))
           (if (any? (lambda (d) (equal? d #f)) ds) #f (apply + ds))))
        ((and (equal? (car p) '^) (= (length p) 3) (equal? (cadr p) x)
              (integer? (caddr p)) (>= (caddr p) 0)) (caddr p))
        ((and (equal? (car p) '^) (= (length p) 3) (x-free? (cadr p) x)
              (integer? (caddr p)) (>= (caddr p) 0)) 0)
        (else #f)))

; (plc-poly-exp f x) — f = P(x)·Li_n(u), u′/u — константа λ (без x): Σ_j (−1)^j j!·P^{(j)}·Li_{n+1+j}(u)/λ^{j+1}.
; Покрывает xᵐ·Li_n(d·(F^{c(a+bx)})^p) (t_8_8/155–157): λ = b·c·p·log F.
(define (plc-poly-exp f x)
  (let* ((g (try (simplify f) (lambda (er) f)))
         (as (and (pair? g) (polm-atoms g))))
    (and as (= (length as) 1)
         (let* ((atom (car as)) (n (cadr atom)) (u (caddr atom))
                (w (try (polm-w x u) (lambda (er) #f)))
                (fs (and (pair? g) (polm-flatten g))))
           (and w (plc-const? w x) (not (rs-zero? w)) (member? atom fs)
                (let* ((co (filter (lambda (a) (not (equal? a atom))) fs))
                       (P (expand (if (null? co) 1 (cons '* co))))
                       (deg (try (plc-poly-deg P x) (lambda (er) #f))))
                  (and deg
                       (let loop ((j 0) (Pj P) (acc '()))
                         (if (> j deg)
                             (let ((ans (try (simplify (plc-add (reverse acc))) (lambda (er) #f))))
                               (and ans (try (int-check ans f x) (lambda (er) #f)) ans))
                             (let* ((coef (if (even? j) 1 -1))
                                    (term (list '* coef Pj (list 'polylog (+ n j 1) u)
                                                (list '^ w (- (+ j 1))))))
                               (loop (+ j 1) (diff 'x Pj) (cons term acc))))))))))))

; (plc-prod-absorb f x) — f = c·(u′/u)·log(1−u)·Li₂(u) → −c/2·Li₂(u)²; отсюда (g+h·log(1−c·x))·Li₂(c·x)/x
(define (plc-prod-absorb f x)
  (let* ((g (try (simplify f) (lambda (er) f)))
         (as (and (pair? g) (polm-atoms g))))
    (and as (= (length as) 1)
         (let* ((atom (car as)) (s (cadr atom)) (u (caddr atom))
                (w (and (contains-sym? u x) (try (polm-w x u) (lambda (er) #f))))
                (fs (and (pair? g) (polm-flatten g))))
           (and w (not (rs-zero? w)) (equal? s 2) (member? atom fs)
                (let* ((co (filter (lambda (a) (not (equal? a atom))) fs))
                       (ratio (try (simplify (together (list '* (if (null? co) 1 (cons '* co)) (list '^ w -1))))
                                   (lambda (er) #f)))
                       (lg (list 'log (list '+ 1 (list '* -1 u))))
                       (c (and ratio (try (simplify (together (list '* ratio (list '^ lg -1))))
                                          (lambda (er) #f)))))
                  (and c (plc-const? c x)
                       (let ((ans (try (simplify (list '* -1/2 c (list '^ (list 'polylog 2 u) 2)))
                                       (lambda (er) #f))))
                         (and ans (try (int-check ans f x) (lambda (er) #f)) ans)))))))))

; ---------- класс LW.PL: рациональное × log над кубом (t_3_1_4/301–303, t_3_4/284) и atan над линейным ----------
; Примитивы: P3(k,a,b) = ∫ log^k(x−b)/(x−a) dx; P4(k,a,b) = ∫ log^k(x−b)/(x−a)² dx.
; P3: s = x−b, c0 = a−b, t = s/c0; ∫ log^k(c0·t)/(t−1) dt = −Σ_j C(k,j) log^{k−j}(c0) F_j(t),
; F_j(t) = Σ_{m=1}^{j+1} (−1)^{m−1} j!/(j+1−m)! log^{j+1−m}(t) Li_m(t) (d/dt F_j = −log^j t/(1−t)).
; P4: по частям: −log^k(x−b)/(x−a) + k/(a−b)·P3(k−1,a,b) − log^k(x−b)/(a−b) (k ≥ 1), P4(0) = −1/(x−a).

(define (plc-fact n) (if (<= n 1) 1 (* n (plc-fact (- n 1)))))
(define (plc-bin k j) (quotient (plc-fact k) (* (plc-fact j) (plc-fact (- k j)))))
(define (plc-logpow e k) (cond ((= k 0) 1) ((= k 1) e) (else (list '^ e k))))
(define (plc-li1 m t)
  (if (= m 1) (list '* -1 (list 'log (list '- 1 t))) (list 'polylog m t)))
(define (plc-Fj j t lt)
  ; lt — выражение для log(t): log(x−b) − log(a−b) (ветвь log t не пересекает разрез при t < 0)
  (let loop ((m 1) (acc '()))
    (if (> m (+ j 1))
        (cons '+ (reverse acc))
        (let* ((coef (* (if (odd? m) 1 -1) (/ (plc-fact j) (plc-fact (- (+ j 1) m)))))
               (term (list '* coef (plc-logpow lt (- (+ j 1) m)) (plc-li1 m t))))
          (loop (+ m 1) (cons term acc))))))
(define (plc-p3 k a b)
  (let ((xb (list '- 'x b)))
    (if (equal? (simplify (list '- a b)) 0)
        (list '* (/ 1 (+ k 1)) (plc-logpow xb (+ k 1)))
        (let* ((c0 (try (simplify (list '- a b)) (lambda (er) (list '- a b))))
               (t (list '/ xb c0))
               (lt (list '- (list 'log xb) (list 'log c0))) (acc '()))
          (let loop ((j 0))
            (if (<= j k)
                (begin
                  (set! acc (cons (list '* (- (plc-bin k j)) (plc-logpow (list 'log c0) (- k j))
                                         (plc-Fj j t lt)) acc))
                  (loop (+ j 1)))))
          (cons '+ (reverse acc))))))
(define (plc-p4 k a b)
  (if (= k 0)
      (list '* -1 (list '^ (list '- 'x a) -1))
      (let ((xb (list '- 'x b)) (lx (list 'log (list '- 'x b)))
            (ab (try (simplify (list '- a b)) (lambda (er) (list '- a b)))))
        (cons '+
              (list (list '* -1 (plc-logpow lx k) (list '^ (list '- 'x a) -1))
                    (list '* k (list '^ ab -1) (plc-p3 (- k 1) a b))
                    (list '* -1 (list '^ ab -1) (plc-logpow lx k)))))))

; корни x³ = p: α, αω, αω² (α = p^{1/3}, ω = (−1+i√3)/2)
(define (plc-roots3 p)
  (let* ((al (list '^ p 1/3))
         (w (list '* 1/2 (list '+ -1 (list '* '%i (list '^ 3 1/2))))))
    (list al (list '* al w) (list '* al w w))))

; корни x³ = −q с вещественной ветвью α = −q^{1/3} (q > 0 у параметров): не ложится на разрез log/Li₂
(define (plc-roots3-minus q)
  (let* ((al (list '* -1 (list '^ q 1/3)))
         (w (list '* 1/2 (list '+ -1 (list '* '%i (list '^ 3 1/2))))))
    (list al (list '* al w) (list '* al w w))))

; коэффициенты разложения 1/(x³+p)² = Σ [A/(x−r) + B/(x−r)²] по корням r: A = −2/(9r⁵), B = 1/(9r⁴)
(define (plc-ab r)
  (list (list '* -2/9 (list '^ r -5)) (list '* 1/9 (list '^ r -4))))

; (plc-cubic-decomp Q x) — Q = d + e·x³ → (d . e) | #f
(define (plc-cubic-decomp Q x)
  (let* ((ts (if (and (pair? Q) (equal? (car Q) '+)) (cdr Q) (list Q)))
         (d '()) (e '()) (ok #t))
    (for-each (lambda (t)
                (cond ((x-free? t x) (set! d (cons t d)))
                      ((and (pair? t) (equal? (car t) '*) (contains-sym? t x))
                       (let ((xf (filter (lambda (a) (contains-sym? a x)) (cdr t)))
                             (cf (filter (lambda (a) (not (contains-sym? a x))) (cdr t))))
                         (if (and (= (length xf) 1) (equal? (car xf) (list '^ x 3)))
                             (set! e (cons (if (null? cf) 1 (cons '* cf)) e))
                             (set! ok #f))))
                      (else (set! ok #f))))
              ts)
    (and ok (cons (simplify (plc-add d)) (simplify (plc-add e))))))

; (plc-logmon-decomp L x) — L = log(c·x^n) → (c n) | #f (n = 1 для log(c·x))
(define (plc-logmon-decomp L x)
  (and (pair? L) (equal? (car L) 'log) (= (length L) 2)
       (let* ((arg (cadr L))
              (fs (if (and (pair? arg) (equal? (car arg) '*)) (cdr arg) (list arg)))
              (xs (filter (lambda (a) (contains-sym? a x)) fs))
              (cs (filter (lambda (a) (not (contains-sym? a x))) fs)))
         (cond ((and (= (length xs) 1) (equal? (car xs) x))
                (list (simplify (if (null? cs) 1 (cons '* cs))) 1))
               ((and (= (length xs) 1) (pair? (car xs)) (equal? (caar xs) '^) (= (length (car xs)) 3)
                     (equal? (cadr (car xs)) x) (x-free? (caddr (car xs)) x))
                (list (simplify (if (null? cs) 1 (cons '* cs))) (caddr (car xs))))
               (else #f)))))

; (plc-replace e old new) — заменить подвыражение old на new (subst работает только с символами)
(define (plc-replace e old new)
  (cond ((equal? e old) new)
        ((pair? e) (cons (car e) (map (lambda (a) (plc-replace a old new)) (cdr e))))
        (else e)))

; (plc-logpoly-terms P L Lsub ell x) → ((j . coef) …) | #f — P(L) после подстановки L → Lsub разложен по ℓ = log x
(define (plc-logpoly-terms P L Lsub ell x)
  (let* ((e (expand (plc-replace P L Lsub)))
         (ts (if (and (pair? e) (equal? (car e) '+)) (cdr e) (list e)))
         (res '()) (ok #t))
    (for-each (lambda (t)
                (let* ((fs (if (and (pair? t) (equal? (car t) '*)) (cdr t) (list t)))
                       (j 0) (cs '()))
                  (for-each (lambda (fc)
                              (cond ((equal? fc ell) (set! j (+ j 1)))
                                    ((and (pair? fc) (equal? (car fc) '^) (= (length fc) 3) (equal? (cadr fc) ell)
                                          (integer? (caddr fc)) (>= (caddr fc) 0)) (set! j (+ j (caddr fc))))
                                    ((x-free? fc x) (set! cs (cons fc cs)))
                                    (else (set! ok #f))))
                            fs)
                  (set! res (cons (cons j (if (null? cs) 1 (cons '* (reverse cs)))) res))))
              ts)
    (and ok (reverse res))))

; (plc-over-cubic2 Pterms d e x) — Σ_j c_j·∫ log^j x/(d+e·x³)² dx
(define (plc-over-cubic2 terms d e x)
  (let* ((p (list '* -1 d (list '^ e -1)))                         ; x³ = −d/e
         (rs (plc-roots3 p))
         (e2inv (list '^ e -2))
         (acc '()))
    (for-each (lambda (pr)
                (let ((j (car pr)) (c (cdr pr)))
                  (for-each (lambda (r)
                              (let* ((ab (plc-ab r))
                                     (I (cons '+ (list (list '* (car ab) (plc-p3 j r 0))
                                                       (list '* (cadr ab) (plc-p4 j r 0))))))
                                (set! acc (cons (list '* c e2inv I) acc))))
                            rs)))
              terms)
    (cons '+ (reverse acc))))

; t_3_1_4/301–303: (a + b·log(c·x^n))^k/(d + e·x³)²
(define (plc-cubic-logA f x)
  (let* ((fs (polm-flatten f))
         (dens (filter (lambda (a) (and (pair? a) (equal? (car a) '^) (= (length a) 3)
                                        (equal? (caddr a) -2) (contains-sym? (cadr a) x))) fs)))
    (and (= (length dens) 1)
         (let* ((de (plc-cubic-decomp (cadr (car dens)) x))
                (rest (filter (lambda (a) (not (equal? a (car dens)))) fs)))
           (and de (not (rs-zero? (cdr de)))
                (let* ((P (if (null? rest) 1 (cons '* rest)))
                       (logs (filter (lambda (a) (and (pair? a) (equal? (car a) 'log))) (plm-atoms-of P 'log)))
                       (L (and (= (length logs) 1) (car logs)))
                       (ln (and L (plc-logmon-decomp L x))))
                  (cond ((and (null? logs) (x-free? P x))
                         (let ((ans (plc-over-cubic2 (list (cons 0 P)) (car de) (cdr de) x)))
                           (and (try (int-check ans f x) (lambda (er) #f)) ans)))
                        (ln
                         (let* ((ell (list 'log x))
                                (Lsub (list '+ (list 'log (car ln)) (list '* (cadr ln) ell)))
                                (terms (plc-logpoly-terms P L Lsub ell x)))
                           (and terms
                                (let ((ans (plc-over-cubic2 terms (car de) (cdr de) x)))
                                  (and (try (int-check ans f x) (lambda (er) #f)) ans)))))
                        (else #f))))))))

; все подвыражения с головой h (включая вложенные)
(define (plm-atoms-of e h)
  (cond ((not (pair? e)) '())
        ((and (equal? (car e) h)) (cons e (apply append (map (lambda (a) (plm-atoms-of a h)) (cdr e)))))
        (else (apply append (map (lambda (a) (plm-atoms-of a h)) (cdr e))))))

; t_3_4/284: log(c·(d + e·x²)^p)/(f + g·x³)²
(define (plc-cubic-logB f x)
  (let* ((fs (polm-flatten f))
         (dens (filter (lambda (a) (and (pair? a) (equal? (car a) '^) (= (length a) 3)
                                        (equal? (caddr a) -2) (contains-sym? (cadr a) x))) fs)))
    (and (= (length dens) 1)
         (let* ((de (plc-cubic-decomp (cadr (car dens)) x))
                (rest (filter (lambda (a) (not (equal? a (car dens)))) fs)))
           (and de (not (rs-zero? (cdr de)))
                (let* ((P (cond ((null? rest) 1) ((null? (cdr rest)) (car rest)) (else (cons '* rest))))
                       (lgarg (and (pair? P) (equal? (car P) 'log) (= (length P) 2) (cadr P)))
                       (arg (and lgarg (if (and (pair? lgarg) (equal? (car lgarg) '*)) (cdr lgarg) (list lgarg)))))
                  (and lgarg
                       ; arg = c·(d+e·x²)^p → (c d e p)
                       (let* ((xs (filter (lambda (a) (contains-sym? a x)) arg))
                              (cs (filter (lambda (a) (not (contains-sym? a x))) arg))
                              (pw (and (= (length xs) 1) (pair? (car xs)) (equal? (caar xs) '^)
                                       (= (length (car xs)) 3) (x-free? (caddr (car xs)) x)
                                       (car xs)))
                              (q2 (and pw (plc-quad-decomp (cadr pw) x))))
                         (and pw q2
                              (let* ((c (simplify (if (null? cs) 1 (cons '* cs))))
                                     (p (caddr pw)) (d (car q2)) (e (cdr q2))
                                     (rts (plc-roots3 (list '* -1 (car de) (list '^ (cdr de) -1))))
                                     (g2inv (list '^ (cdr de) -2))
                                     (s1 (list '^ (list '* -1 d (list '^ e -1)) 1/2))
                                     (s2 (list '* -1 s1))
                                     (lc (list 'log c)) (le (list 'log e))
                                     (acc '()))
                                (for-each (lambda (r)
                                            (let* ((ab (plc-ab r))
                                                   (p0 (plc-p3 0 r 0))
                                                   (p4z (plc-p4 0 r 0))
                                                   ; ∫ log(c·Q2^p)/(x−r): (log c + p·log e)·P0 + p·(P3(1,r,s1)+P3(1,r,s2))
                                                   (I1 (cons '+ (list (list '* lc p0)
                                                                      (list '* p le p0)
                                                                      (list '* p (plc-p3 1 r s1))
                                                                      (list '* p (plc-p3 1 r s2)))))
                                                   ; ∫ log(c·Q2^p)/(x−r)²: (log c + p·log e)·P4(0) + p·(P4(1,r,s1)+P4(1,r,s2))
                                                   (I2 (cons '+ (list (list '* lc p4z)
                                                                      (list '* p le p4z)
                                                                      (list '* p (plc-p4 1 r s1))
                                                                      (list '* p (plc-p4 1 r s2))))))
                                              (set! acc (cons (list '* g2inv (car ab) I1) acc))
                                              (set! acc (cons (list '* g2inv (cadr ab) I2) acc))))
                                          rts)
                                (let ((ans (cons '+ (reverse acc))))
                                  (and (try (int-check ans f x) (lambda (er) #f)) ans))))))))))))

; Q = d + e·x² → (d . e) | #f
(define (plc-quad-decomp Q x)
  (let* ((ts (if (and (pair? Q) (equal? (car Q) '+)) (cdr Q) (list Q)))
         (d '()) (e '()) (ok #t))
    (for-each (lambda (t)
                (cond ((x-free? t x) (set! d (cons t d)))
                      ((and (pair? t) (equal? (car t) '*) (contains-sym? t x))
                       (let ((xf (filter (lambda (a) (contains-sym? a x)) (cdr t)))
                             (cf (filter (lambda (a) (not (contains-sym? a x))) (cdr t))))
                         (if (and (= (length xf) 1) (equal? (car xf) (list '^ x 2)))
                             (set! e (cons (if (null? cf) 1 (cons '* cf)) e))
                             (set! ok #f))))
                      (else (set! ok #f))))
              ts)
    (and ok (cons (simplify (plc-add d)) (simplify (plc-add e))))))

; t_5_3_3/29: (a + b·atan(c·x³))/(d + e·x)
(define (plc-atan-cubic f x)
  (let* ((fs (polm-flatten f))
         (dens (filter (lambda (a) (and (pair? a) (equal? (car a) '^) (= (length a) 3)
                                        (equal? (caddr a) -1) (contains-sym? (cadr a) x))) fs))
         (numparts (filter (lambda (a) (not (equal? a (car dens)))) fs))
         (coef (cond ((null? numparts) 1) ((null? (cdr numparts)) (car numparts)) (else (cons '* numparts))))
         (ats (plm-atoms-of coef 'atan)))
    (and (= (length dens) 1) (= (length ats) 1)
         (let* ((den (cadr (car dens)))
                (lin (plc-linear-decomp den x))
                (atarg (cadr (car ats)))
                (cxs (and (pair? atarg) (equal? (car atarg) '*)
                          (= (length atarg) 3) (equal? (caddr atarg) (list '^ x 3))
                          (x-free? (cadr atarg) x) (cdr atarg))))
           (and lin cxs
                (let* ((d (car lin)) (e (cdr lin)) (c (car cxs))
                       (a0 (list '* -1 d (list '^ e -1)))
                       (coef (simplify coef))
                       (ab (plc-linear-split coef (car ats) x))   ; (a . b) из a + b·atan(…)
                       (lc (list 'log (list '* '%i c)))
                       (lc2 (list 'log (list '* '-1 '%i c)))
                       (r1 (plc-roots3 (list '* '%i (list '^ c -1))))
                       (r2 (plc-roots3 (list '* '-1 '%i (list '^ c -1))))
                       (sum '()))
                  (and ab
                       (let* ((a (car ab)) (b (cdr ab))
                              (part-a (if (equal? (simplify a) 0) 0
                                          (list '* (/ a e) (list 'log den))))
                              (diff (cons '+ (append
                                              (list (list '* lc (list 'log den)))
                                              (map (lambda (r) (plc-p3 1 a0 r)) r1)
                                              (list (list '* -1 lc2 (list 'log den)))
                                              (map (lambda (r) (list '* -1 (plc-p3 1 a0 r))) r2))))
                              (part-b (list '* b (/ 1 (* 2 '%i e)) diff))
                              (ans (cons '+ (list part-a part-b))))
                         (and (try (int-check ans f x) (lambda (er) #f)) ans)))))))))

; (plc-linear-decomp Q x) — Q = d + e·x → (d . e) | #f
(define (plc-linear-decomp Q x)
  (let* ((ts (if (and (pair? Q) (equal? (car Q) '+)) (cdr Q) (list Q)))
         (d '()) (e '()) (ok #t))
    (for-each (lambda (t)
                (cond ((x-free? t x) (set! d (cons t d)))
                      ((equal? t x) (set! e (cons 1 e)))
                      ((and (pair? t) (equal? (car t) '*) (contains-sym? t x))
                       (let ((xf (filter (lambda (a) (contains-sym? a x)) (cdr t)))
                             (cf (filter (lambda (a) (not (contains-sym? a x))) (cdr t))))
                         (if (and (= (length xf) 1) (equal? (car xf) x))
                             (set! e (cons (if (null? cf) 1 (cons '* cf)) e))
                             (set! ok #f))))
                      (else (set! ok #f))))
              ts)
    (and ok (cons (simplify (plc-add d)) (simplify (plc-add e))))))

; (plc-linear-split coef atom x) — coef = a + b·atom (a, b x-free) → (a . b) | #f; атом может стоять и прямо
(define (plc-linear-split coef atom x)
  (cond ((equal? coef atom) (cons 0 1))
        ((and (pair? coef) (equal? (car coef) '*) (member? atom (cdr coef))
              (every? (lambda (f) (or (equal? f atom) (x-free? f x))) (cdr coef)))
         (cons 0 (simplify (cons '* (filter (lambda (a) (not (equal? a atom))) (cdr coef))))))
        ((and (pair? coef) (equal? (car coef) '+))
         (let ((a '()) (b '()) (ok #t))
           (for-each (lambda (t)
                       (cond ((x-free? t x) (set! a (cons t a)))
                             ((equal? t atom) (set! b (cons 1 b)))
                             ((and (pair? t) (equal? (car t) '*) (member? atom (cdr t))
                                   (every? (lambda (f) (or (equal? f atom) (x-free? f x))) (cdr t)))
                              (set! b (cons (cons '* (filter (lambda (a) (not (equal? a atom))) (cdr t))) b)))
                             (else (set! ok #f))))
                     (cdr coef))
           (and ok (cons (simplify (plc-add a)) (simplify (plc-add b))))))
        (else #f)))

; (plc-over-linear f x) — f = P/(d + e·x), P без x → (P/e)·log(d + e·x)
(define (plc-over-linear f x)
  (let* ((fs (polm-flatten f))
         (dens (filter (lambda (a) (and (pair? a) (equal? (car a) '^) (= (length a) 3)
                                        (equal? (caddr a) -1) (contains-sym? (cadr a) x))) fs)))
    (and (= (length dens) 1)
         (let* ((den (cadr (car dens)))
                (lin (plc-linear-decomp den x))
                (rest (filter (lambda (a) (not (equal? a (car dens)))) fs))
                (P (cond ((null? rest) 1) ((null? (cdr rest)) (car rest)) (else (cons '* rest)))))
           (and lin (x-free? P x) (not (rs-zero? (cdr lin)))
                (let ((ans (list '* (/ P (cdr lin)) (list 'log den))))
                  (and (try (int-check ans f x) (lambda (er) #f)) ans)))))))

; первое подвыражение с головой из heads (длины 2)
(define (plc-find-head e heads)
  (cond ((not (pair? e)) #f)
        ((and (member? (car e) heads) (= (length e) 2)) e)
        (else (let loop ((as (cdr e)))
                (if (null? as) #f (or (plc-find-head (car as) heads) (loop (cdr as))))))))

; t_5_5_1/59, t_5_6_1/47, t_7_5_1/77, t_7_6_1/47: (a + b·F(c·x))/(d + e·x), F ∈ {asec, acsc, asech, acsch}
; Подстановка z = e^{i·asec} (cosh/exp для гиперболических): dθ = k·dz/z, x = 2m·z/(c(z²+ε));
; log(d+e·x) = log(Az²+Bz+C) − log c − log(z²+ε) → ∫ log(лин.)·dz/z через P3(1,0,·).
(define (plc-invfun-linear f x)
  (let* ((fs (polm-flatten f))
         (dens (filter (lambda (a) (and (pair? a) (equal? (car a) '^) (= (length a) 3)
                                        (equal? (caddr a) -1) (contains-sym? (cadr a) x))) fs))
         (heads '(asec acsc asech acsch)))
    (and (= (length dens) 1)
         (let* ((den (cadr (car dens)))
                (lin (plc-linear-decomp den x))
                (numparts (filter (lambda (a) (not (equal? a (car dens)))) fs))
                (coef (cond ((null? numparts) 1) ((null? (cdr numparts)) (car numparts)) (else (cons '* numparts))))
                (atom (plc-find-head coef heads))
                (arg (and atom (cadr atom)))
                (c (and (pair? arg) (equal? (car arg) '*) (= (length arg) 3)
                        (equal? (caddr arg) x) (x-free? (cadr arg) x) (cadr arg)))
                (ab (and atom (plc-linear-split (simplify coef) atom x))))
           (and lin c atom ab (not (rs-zero? (cdr lin)))
                (let* ((d (car lin)) (e (cdr lin)) (F (car atom))
                       (hyp (member? F '(asech acsch)))
                       (acsc? (equal? F 'acsc))
                       (m (if acsc? '%i 1))
                       (m2 (if acsc? -1 1))
                       (eps (if (member? F '(acsc acsch)) -1 1))
                       (k (if (member? F '(asec acsc)) (list '^ '%i -1) 1))
                       (cx (list '* c x))
                       (icx (list '^ cx -1))
                       (isq (list '^ (list '* c c (list '^ x 2)) -1))
                       (zexpr (cond ((equal? F 'asec) (list '+ icx (list '* '%i (list 'sqrt (list '- 1 isq)))))
                                    ((equal? F 'acsc) (list '+ (list 'sqrt (list '- 1 isq)) (list '* '%i icx)))
                                    ((equal? F 'asech) (list '+ icx (list 'sqrt (list '- isq 1))))
                                    (else (list '+ (list 'sqrt (list '+ 1 isq)) icx))))
                       (A (list '* d c))
                       (s (list 'sqrt (list '- (list '* m2 e e) (list '* d c d c eps))))
                       (r1 (list '/ (list '+ (list '* '-1 m e) s) (list '* d c)))
                       (r2 (list '/ (list '- (list '* '-1 m e) s) (list '* d c)))
                       (pz (if (= eps 1) (list '%i (list '* -1 '%i)) (list 1 -1)))
                       (J (cons '+ (append
                                    (list (list '* (list '- (list 'log A) (list 'log c)) (list 'log 'x)))
                                    (list (plc-p3 1 0 r1) (plc-p3 1 0 r2))
                                    (map (lambda (p) (list '* -1 (plc-p3 1 0 p))) pz))))
                       (Jz (plc-replace J 'x zexpr))
                       (a (car ab)) (b (cdr ab))
                       (IF (cons '+ (list (list '* (/ 1 e) atom (list 'log den))
                                          (list '* (list '* -1 k (list '^ e -1)) Jz))))
                       (ans (cons '+ (list (list '* (/ a e) (list 'log den))
                                           (list '* b IF)))))
                  (and (try (int-check ans f x) (lambda (er) #f)) ans)))))))

; (plc-cubic-answer f x) — попытки обработчиков куба/atan/линейного знаменателя/обратных функций
(define (plc-cubic-answer f x)
  (or (try (plc-over-linear f x) (lambda (er) #f))
      (try (plc-cubic-logA f x) (lambda (er) #f))
      (try (plc-cubic-logB f x) (lambda (er) #f))
      (try (plc-atan-cubic f x) (lambda (er) #f))
      (try (plc-invfun-linear f x) (lambda (er) #f))))

; (plc-term-try f x) — одна попытка для одного слагаемого (не суммы)
(define (plc-term-try f x)
  (cond ((plc-const? f x) (list '* f x))
        (else (or (try (polm-answer f x) (lambda (er) #f))
                  (try (polm-direct-absorb f x) (lambda (er) #f))
                  (try (polm-radical-answer f x) (lambda (er) #f))
                  (try (plc-poly-exp f x) (lambda (er) #f))
                  (try (plc-prod-absorb f x) (lambda (er) #f))
                  (try (plc-cubic-answer f x) (lambda (er) #f))))))

; (plc-answer f x) — суммы берутся послагаемо, каждое слагаемое — одной из точных ветвей; ответ int-check
(define (plc-answer f x)
  (let* ((g (try (simplify f) (lambda (er) f)))
         (ge (try (expand g) (lambda (er) g)))
         (ts (if (plc-sum? ge) (cdr ge) (list g)))
         (rs (map (lambda (t) (plc-term-try t x)) ts)))
    (and (every? (lambda (r) r) rs)
         (let ((ans (try (simplify (plc-add rs)) (lambda (er) #f))))
           (and ans (try (int-check ans f x) (lambda (er) #f)) ans)))))

; (rs-polylog-decision f x) → (answer F) | (cert note) | #f — решение по одному входу (чистое: таблиц не трогает).
; Порядок попыток: башня П3 → прямое поглощение (Li_n(a·x^q)/x) → радикальная подстановка x = t² → класс LW.PL
; (суммы, многочлен×Li, log(1−u)·Li₂, u′/u — константа) → сертификат.
(define (rs-polylog-decision f x)
  (let ((F (try (polm-answer f x) (lambda (err) #f))))
    (if F
        (list 'answer F)
        (let ((F2 (try (polm-direct-absorb f x) (lambda (err) #f))))
          (if F2
              (list 'answer F2)
              (let ((F3 (try (polm-radical-answer f x) (lambda (err) #f))))
                (if F3
                    (list 'answer F3)
                    (let ((F4 (try (plc-answer f x) (lambda (err) #f))))
                      (if F4
                          (list 'answer F4)
                          (let ((note (try (polm-certificate f x) (lambda (err) #f))))
                            (and note (list 'cert note))))))))))))

; (rs-polylog-integrate f x) → F | #f — прежний контракт записи П3: ответ только для answer (вычисление — через решение).
(define (rs-polylog-integrate f x)
  (let ((d (try (rs-polylog-decision f x) (lambda (err) #f))))
    (and (pair? d) (equal? (car d) 'answer) (cadr d))))
