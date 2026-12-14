; rubi/nf.lisp — RUBI.NF: одна нормальная форма выражения для обеих сторон сопоставления Rubi.
;
; Rubi написан под автовычисление языка правил: образец правила и интегранд там уже «посчитаны»
; (Flat/Orderless у Plus и Times, свёрнуты числа, склеены одинаковые основания степеней, целая степень
; произведения разложена, `Times[-1, …]` для минуса), но НЕ упрощены: tan/cot/sec/csc остаются своими
; головами, тригонометрических тождеств автовычисление не делает.
;
; Здесь ровно это и только это — без общего `simplify`: он переписывает tan → sin/cos, раскрывает и
; сворачивает степени по-своему, из-за чего правила перестают узнавать выражения (карточка RUBI.NF,
; research/rubi/nf-map.md). Форма одна на всём пути Rubi: вход задачи, каждая подзадача, правая часть
; после подстановки и образцы правил при загрузке.
;
; Что НЕ входит (сознательно): тригонометрические и логарифмические тождества, раскрытие скобок,
; сборка подобных с символьными коэффициентами (в исходнике Rubi они тоже не собираются: a x + b x остаётся),
; численное вычисление дробных степеней сверх точных (2^(1/2) остаётся степенью).
(module rubi
  (export rubi-nf))

; Единая форма: форма автовычисления языка правил Rubi на всём пути Rubi (вход, подзадачи, правые части,
; образцы правил при загрузке). RUBI.FLAGS.A: переключатель *rubi-nf* удалён — форма всегда единая
; (значение #t соответствует исходнику; старая форма с simplify на входе и ручным инертным портом снята).
; Шаг NF.4 исправил главный дефект, из-за которого форма не работала
; (имена исходника Rubi Pi/I в образцах и условиях — правила главы 4 были мёртвыми,
; tools/rubi/generate.mjs, PAT_CONST).
; RUBI.SYM.1 (сверка с symbolica-integrate): под #t считаются cos^n, sec^n, tan, cot, csc, 1/(a+b cos),
; sqrt(a+b sec^2), cos*exp(sin) и т. д. — на полном наборе приёмочных тестов 15 падений из ~1560:
; четыре потери ответа по бюджету (4.5.1.2 sec^2/(a sec+a), 8.8 x²·Li₃(a x²), 1.1.3.6 (x+1+√3)/√(−x³−1),
; шаг integrate-rubi для 1/(x^(4/3)(a+bx))), потеря в 1.4.1 (x·√(a+bx)/√(−a−bx)) и в INT.FIX2.e,
; а также тесты, записанные под старую форму утилит (rubi-ch4/4, /10, /11, /13, rubi-hyp/2, rubi-c,
; rubi/S7, rubi-ch8/5, цепочка шагов 9.3 #24) — список и разбор в REPORT-RUBI-SYM.md.
; RUBI.NF.ON (2026-11-23): единая форма включена по умолчанию. Стенд (бюджет 20 с) на master 6a3e23b:
; старая форма — 63 549, единая — 64 499 (+950; приобретено 1 758, потеряно 808, новых WRONG 0; результаты
; 2026-11-23-21831a8 и 2026-11-23-53c0df5), холодный старт 2,3 с (GEN.3), regen-check 443/443.

; RUBI.FLAGS.A: переключатель *rubi-trig-nf* (RUBI.TRIG: sec/csc/tan/cot -> sin/cos внутри rubi-nf) удалён:
; как в исходнике, Sec/Csc/Tan/Cot остаются своими головами; вход ядра cos^-1 и т. п. возвращается к головам
; в движке (rubi-recip-heads).



; RUBI.RHS.SOURCE-FORM (P0): в форму входит автовычисление §1 research/rubi/autoeval.md — множители
; F[u]^e с ЦЕЛЫМ e (Sin..Csc, Sinh..Csch) одного аргумента сводятся к Sin^m·Cos^n и выдаются по таблице
; знаков (Sin·Sec → Tan, Cos·Csc → Cot, Sin²·Cos^-1 → Tan·Sin, Csc^-1 → Sin …); руки голов не раскрываются.
; §3 того же документа (чётность по знаку аргумента, сдвиг на k·Pi/2) в форму НЕ включён: в порте активная и
; инертная головы — один символ (inert.lisp:5-7), и сдвиг переписывает инертные формы правил (4.3.10 #5
; ждёт Tan[Pi/2 + %i x], после сдвига получает Cot[%i x] и задача перестаёт браться). Различение активных
; и инертных голов — отдельный шаг (research/rubi/crutch-audit.md § 2.3(5)).
; 2^(1/2) · 2^(1/2) = 2 и т. п. — см. ниже.

; ---------- мелочи ----------
(define (nf-neg x)
  (if (number? x) (- 0 x) (nf-times (list -1 x))))

; коэффициент и «остаток» слагаемого: (* 2 x^2) -> (2 . x^2); x -> (1 . x); 5 -> (5 . 1)
(define (nf-term-split t)
  (cond ((number? t) (cons t 1))
        ((and (pair? t) (equal? (car t) '*))
         (let ((c (foldl * 1 (filter number? (cdr t))))
               (r (filter (lambda (f) (not (number? f))) (cdr t))))
           (cond ((null? r) (cons c 1))
                 ((null? (cdr r)) (cons c (car r)))
                 (else (cons c (cons '* r))))))
        (else (cons 1 t))))

; c·r с раскрытием произведения: Times в исходнике Rubi — Flat, поэтому множитель не остаётся вложенным
; произведением: -1 · (a x^2) = (* -1 a x^2), а не (* -1 (* a x^2)). Вложенное произведение не
; совпадает с образцами правил Rubi вида (* ?c (^ ?x 2)) — из-за него под единой формой не брался,
; например, ∫1/(1-a x^2) (REPORT-RUBI-SYM4.md).
(define (nf-scale r c)
  (cond ((equal? c 1) r)
        ((equal? r 1) c)
        ((and (pair? r) (equal? (car r) '*)) (cons '* (cons c (cdr r))))
        (else (list '* c r))))

; ---------- сборка сумм и произведений ----------
(define (nf-flatten-in op ts acc)
  (cond ((null? ts) (reverse acc))
        ((and (pair? (car ts)) (equal? (car (car ts)) op))
         (nf-flatten-in op (append (cdr (car ts)) (cdr ts)) acc))
        (else (nf-flatten-in op (cdr ts) (cons (car ts) acc)))))

(define (nf-group-add r c acc)
  (cond ((null? acc) (list (cons c r)))
        ((equal? (cdr (car acc)) r) (cons (cons (+ (car (car acc)) c) r) (cdr acc)))
        (else (cons (car acc) (nf-group-add r c (cdr acc))))))

; подобные слагаемые: x + x -> 2 x, 2 x^2 + 3 x^2 -> 5 x^2, x + (-1) x -> 0 (группы с нулём выпадают).
; Порядок слагаемых — по первому появлению (сортировки нет: сопоставитель ac-match коммутативный,
; а сравнения ответов идут через simplify).
(define (nf-groups ts acc)
  (cond ((null? ts) acc)
        (else (nf-groups (cdr ts) (nf-group-add (cdr (car ts)) (car (car ts)) acc)))))

(define (nf-plus ts)
  (let* ((ts (nf-flatten-in '+ ts '()))
         (num (foldl + 0 (filter number? ts)))
         (gs0 (map (lambda (t) (let ((sp (nf-term-split t))) (cons (car sp) (cdr sp))))
                   (filter (lambda (t) (not (number? t))) ts)))
         (gs (filter (lambda (g) (not (equal? (car g) 0))) (nf-groups gs0 '())))
         (out (map (lambda (g) (nf-scale (cdr g) (car g))) gs)))
    (cond ((and (equal? num 0) (null? out)) 0)
          ((equal? num 0) (if (null? (cdr out)) (car out) (cons '+ out)))
          ((null? out) num)
          (else (cons '+ (cons num out))))))

; основание и показатель множителя: x -> (x . 1); (^ u -2) -> (u . -2)
(define (nf-mb-split f)
  (cond ((and (pair? f) (equal? (car f) '^) (= (length f) 3)) (cons (cadr f) (caddr f)))
        (else (cons f 1))))

; RUBI.NF.CONF: Plus — Orderless, поэтому основания, различающиеся лишь порядком слагаемых/множителей, одинаковы
; ((a+b)^-1 (b+a) = 1); сравнение с сортировкой — только если обычное equal? не сработало и голова/длина совпали.
(define (nf-acsort e)
  (cond ((not (pair? e)) e)
        ((equal? (car e) 'quote) e)
        ((member? (car e) '(+ *))
         (cons (car e) (sort (map nf-acsort (cdr e)) (lambda (a b) (string<? (to-string a) (to-string b))))))
        (else (cons (car e) (map nf-acsort (cdr e))))))

(define (nf-same-base? a b)
  (or (equal? a b)
      (and (pair? a) (pair? b) (member? (car a) '(+ *)) (equal? (car a) (car b)) (= (length a) (length b))
           (equal? (nf-acsort a) (nf-acsort b)))))

; показатели: числа складываются, остальное — через nf-plus (та же форма суммы)
(define (nf-add-exp a b)
  (if (and (number? a) (number? b)) (+ a b) (nf-plus (list a b))))

(define (nf-mb-add b e acc)
  (cond ((null? acc) (list (list b e)))
        ((nf-same-base? (car (car acc)) b) (cons (list (car (car acc)) (nf-add-exp (cadr (car acc)) e)) (cdr acc)))
        (else (cons (car acc) (nf-mb-add b e (cdr acc))))))

; u^a u^b -> u^(a+b): в исходнике Rubi Times склеивает одинаковые основания; нулевой показатель множитель убирает
; (раньше оставался литерал 1: x^-1 · x давало (* 1 …)); числовое основание считается (2^(1/2) 2^(1/2) = 2)
(define (nf-merge-bases fs)
  (filter (lambda (f) (not (equal? f 1)))
          (map (lambda (g)
                 (let ((b (car g)) (e (cadr g)))
                   (cond ((equal? e 0) 1)
                         ((equal? e 1) b)
                         ((and (number? b) (integer? e)) (nf-pow b e))
                         ((and (equal? b '%i) (integer? e)) (nf-i-pow e))
                         ; 2^(1/2) · 2^(3/2) = 2^2; 2^(1/2) · 2^(2/3) = 2^(7/6) -> 2 · 2^(1/6) (целая часть — в коэффициент)
                         ((and (nf-exact? b) (integer? b) (> b 1) (nf-exact? e) (or (> e 1) (< e -1)))
                          (let ((ir (nf-int-radical b e)))
                            (if (cdr ir) (list '* (car ir) (cdr ir)) (car ir))))
                         (else (list '^ b e)))))
               (foldl (lambda (acc f) (let ((sp (nf-mb-split f))) (nf-mb-add (car sp) (cdr sp) acc))) '() fs))))

; ---------- числа-радикалы (автовычисление языка правил Rubi) ----------
; 2 Sqrt[2] = 2^(3/2) -> 2 Sqrt[2]; 2 · 2^(-1/2) -> Sqrt[2]; 8^(1/3) -> 2; 4^(1/3) -> 2^(2/3); (1/2)^(1/2) -> 2^(-1/2)
(define (nf-exact? x) (member? (type-of x) '(integer rational)))

(define (nf-rat-ipow b k) (if (< k 0) (/ 1 (^ b (- 0 k))) (^ b k)))

; точный целый корень q-й степени из целого n > 0 или #f (двоичный поиск)
(define (nf-iroot n q)
  (let loop ((lo 1) (hi n))
    (if (> lo hi)
        #f
        (let* ((mid (quotient (+ lo hi) 2)) (p (^ mid q)))
          (cond ((= p n) mid) ((< p n) (loop (+ mid 1) hi)) (else (loop lo (- mid 1))))))))

; n^e для целого n > 1 и нецелого рационального e: (коэффициент . радикал или #f); множители m^q вынимаются
; из n (12^(1/2) = 2 · 3^(1/2)), целая часть показателя уходит в коэффициент (2^(3/2) = 2 · 2^(1/2))
(define (nf-strip-powers n q)                ; (fac . cur): n = fac^q · cur (для n < 10^8; иначе fac = 1)
  (if (>= n 100000000)
      (cons 1 n)
      (let loop ((m 2) (cur n) (fac 1))
        (cond ((> (^ m q) cur) (cons fac cur))
              ((= (modulo cur (^ m q)) 0) (loop m (quotient cur (^ m q)) (* fac m)))
              (else (loop (+ m 1) cur fac))))))

(define (nf-int-radical n e)
  (if (equal? n 1)
      (cons 1 #f)
      (let* ((q (denom e)) (p (numer e))
             (sp (nf-strip-powers n q))
             (root (nf-iroot (cdr sp) q)))
        (cond (root (cons (nf-rat-ipow (* (car sp) root) p) #f))
              (else
               (let ((t (quotient p q)))
                 (cons (* (nf-rat-ipow (car sp) p) (nf-rat-ipow (cdr sp) t)) (list '^ (cdr sp) (- e t)))))))))

(define (nf-rat-radical b e)
  (let ((nb (nf-int-radical (numer b) e)) (db (nf-int-radical (denom b) (- 0 e))))
    (nf-times (append (list (car nb) (car db)) (if (cdr nb) (list (cdr nb)) '()) (if (cdr db) (list (cdr db)) '())))))

(define (nf-count-div n b) (let loop ((n n) (k 0)) (if (and (> n 0) (= (modulo n b) 0)) (loop (quotient n b) (+ k 1)) k)))
(define (nf-mult-of b c)
  (let ((nn (nf-count-div (abs (numer c)) b)) (dd (nf-count-div (denom c) b)))
    (cond ((> nn 0) nn) ((> dd 0) (- 0 dd)) (else 0))))

; коэффициент c поглощает кратные B: 2 · 2^(-1/2) -> 2^(1/2); 4 · 2^(-1/2) -> 2 · 2^(1/2); (1/2) · 2^(1/2) -> 2^(-1/2)
(define (nf-absorb-one c f)
  (if (and (pair? f) (equal? (car f) '^) (= (length f) 3) (integer? (cadr f)) (> (cadr f) 1)
           (nf-exact? (caddr f)) (not (integer? (caddr f))) (nf-exact? c) (not (equal? c 0)))
      (let* ((b (cadr f)) (j (nf-mult-of b c)))
        (if (equal? j 0)
            (cons c f)
            (let* ((tot (+ (caddr f) j)) (t (quotient (numer tot) (denom tot))))
              (cons (* c (nf-rat-ipow b (- t j))) (list '^ b (- tot t))))))
      (cons c f)))

(define (nf-radical-absorb c rs)
  (let loop ((rs rs) (c c) (acc '()))
    (if (null? rs)
        (cons c (reverse acc))
        (let ((r (nf-absorb-one c (car rs))))
          (loop (cdr rs) (car r) (cons (cdr r) acc))))))

(define (nf-times-fin coef merged)
  (let* ((c (foldl * coef (filter number? merged)))
         (ab (nf-radical-absorb c (filter (lambda (f) (not (number? f))) merged)))
         (c2 (car ab)) (rs (cdr ab)))
    (cond ((equal? c2 0) 0)
          ((null? rs) c2)
          ((equal? c2 1) (if (null? (cdr rs)) (car rs) (cons '* rs)))
          (else (cons '* (cons c2 rs))))))

; −1·(a+b) → −a−b (autoeval.md §3: ровно произведение −1 на сумму); иначе #f
(define (nf-neg-of-sum c rs)
  (if (and (equal? c -1) (= (length rs) 1) (pair? (car rs)) (equal? (car (car rs)) '+))
      (nf-plus (map (lambda (t) (nf-times (list -1 t))) (cdr (car rs))))
      #f))

(define (nf-times fs)
  (let* ((fs (nf-flatten-in '* fs '()))
         (coef (foldl * 1 (filter number? fs)))
         (rest (filter (lambda (f) (not (number? f))) fs)))
    (if (equal? coef 0)
        0
        (let* ((merged (if (null? rest) '() (nf-merge-bases rest)))
               (folded (nf-pair-fold (nf-pair-fold merged nf-tri-grades nf-tri-names)
                                     nf-hyp-grades nf-hyp-names))
               (flat (nf-flatten-in '* folded '()))
               (ns (nf-neg-of-sum coef flat)))
          (cond (ns ns)
                ((equal? flat folded)
                 (let ((t (nf-times-fin coef folded)))
                   (if (equal? t 0) 0 t)))
                (else (nf-times (cons coef flat))))))))

; ---------- степени ----------
(define (nf-rep b n) (if (< n 1) '() (cons b (nf-rep b (- n 1)))))

(define (nf-num-pow b e)
  ; точные степени числа: 2^3 = 8, 2^-1 = 1/2; положительное рациональное число в нецелой рациональной степени —
  ; радикал в форме исходника Rubi (nf-rat-radical: 4^(1/2) = 2, 8^(1/2) = 2 Sqrt[2], 2^(3/2) = 2 Sqrt[2], (1/2)^(1/2) = 2^(-1/2))
  (cond ((equal? e 0) 1)
        ((equal? e 1) b)
        ((and (integer? e) (> e 0)) (foldl * 1 (nf-rep b e)))
        ((and (integer? e) (< e 0) (not (equal? b 0))) (nf-num-pow (/ 1 b) (- 0 e)))
        ((and (nf-exact? e) (nf-exact? b) (> b 0)) (nf-rat-radical b e))
        ; (-c)^(p/2) = I^p c^(p/2): Sqrt[-4] = 2 I, (-1)^(-3/2) = I (автовычисление языка правил Rubi)
        ((and (nf-exact? e) (nf-exact? b) (< b 0) (equal? (denom e) 2))
         (nf-times (list (nf-i-pow (numer e)) (nf-num-pow (- 0 b) e))))
        (else (list '^ b e))))

; I^k: 1, I, -1, -I
(define (nf-i-pow k)
  (let ((r (modulo (+ (modulo k 4) 4) 4)))
    (cond ((= r 0) 1) ((= r 1) '%i) ((= r 2) -1) (else (list '* -1 '%i)))))

; E^(c Log[z]) = z^c при точном c (автовычисление языка правил Rubi: E^(-Log[x-1]) = 1/(x-1), E^(a + Log[z]) = E^a z):
; слагаемые показателя вида c·log z выносятся множителями, остаток остаётся в E^остаток
(define (nf-log-term t)
  (cond ((and (pair? t) (equal? (car t) 'log) (= (length t) 2)) (cons 1 (cadr t)))
        ((and (pair? t) (equal? (car t) '*) (= (length t) 3) (nf-exact? (cadr t))
              (pair? (caddr t)) (equal? (car (caddr t)) 'log) (= (length (caddr t)) 2))
         (cons (cadr t) (cadr (caddr t))))
        (else #f)))

(define (nf-e-pow e)
  (let* ((ts (if (and (pair? e) (equal? (car e) '+)) (cdr e) (list e)))
         (ls (filter (lambda (t) (nf-log-term t)) ts)))
    (if (null? ls)
        #f
        (let ((rest (filter (lambda (t) (not (nf-log-term t))) ts)))
          (nf-times (append (if (null? rest) '() (list (list '^ 'E (nf-plus rest))))
                            (map (lambda (t) (let ((p (nf-log-term t))) (nf-pow (cdr p) (car p)))) ls)))))))

(define (nf-pow b e)
  (cond ((equal? e 0) 1)
        ((equal? e 1) b)
        ((and (equal? b 'E) (nf-e-pow e)) (nf-e-pow e))
        ((and (number? b) (number? e)) (nf-num-pow b e))
        ((and (equal? b '%i) (integer? e)) (nf-i-pow e))
        ; (c·u)^r = c^r · u^r при c > 0 рациональном и нецелом рациональном r (автовычисление языка правил Rubi:
        ; Sqrt[4 x] -> 2 Sqrt[x], Sqrt[2 x] -> Sqrt[2] Sqrt[x], (2 x)^(1/3) -> 2^(1/3) x^(1/3)); символьный показатель не трогаем
        ((and (number? e) (nf-exact? e) (not (integer? e)) (pair? b) (equal? (car b) '*) (>= (length b) 3)
              (number? (cadr b)) (nf-exact? (cadr b)) (> (cadr b) 0) (not (equal? (cadr b) 1)))
         (nf-times (list (nf-num-pow (cadr b) e)
                         (nf-pow (if (null? (cdddr b)) (caddr b) (cons '* (cddr b))) e))))
        ; целая степень одной тригонометрической/гиперболической головы — по таблице §1 (Sec^-1 → Cos,
        ; Csc^-1 → Sin, Tan^-1 → Cot, Cosh^2·Sech^-1 → …); иначе степень остаётся как есть (Tan^n не раскрывается)
        ((and (integer? e) (pair? b) (= (length b) 2)
              (or (nf-grade (car b) nf-tri-grades) (nf-grade (car b) nf-hyp-grades)))
         (let ((fs (nf-pair-fold (nf-pair-fold (list (list '^ b e)) nf-tri-grades nf-tri-names)
                                 nf-hyp-grades nf-hyp-names)))
           (if (null? fs) 1 (nf-times fs))))
        ; (u^a)^n = u^(a n) при целом n (верно на любой ветви и при символьном a); результат — снова степень (u^(a n))
        ((and (pair? b) (equal? (car b) '^) (= (length b) 3) (integer? e))
         (nf-pow (cadr b) (nf-times (list (caddr b) e))))
        ; (u v)^n = u^n v^n при целом n (в т.ч. n = -1: 1/(u v) = u^-1 v^-1)
        ((and (pair? b) (equal? (car b) '*) (integer? e))
         (nf-times (map (lambda (f) (nf-pow f e)) (cdr b))))
        (else (list '^ b e))))

; ---------- автовычисления §1 и §3 (research/rubi/autoeval.md) ----------
; §1: для каждого аргумента u множители F[u]^e с ЦЕЛЫМ e (F из Sin..Csc; отдельно Sinh..Csch) сводятся
; к Sin^m·Cos^n и выдаются по таблице знаков. Дробные и символьные показатели не участвуют и голов не меняют (Т).
; (голова dM dN): вклад множителя F[u]^e в m,n (m += dM·e, n += dN·e)
(define nf-tri-grades '((sin 1 0) (cos 0 1) (tan 1 -1) (cot -1 1) (sec 0 -1) (csc -1 0)))
(define nf-hyp-grades '((sinh 1 0) (cosh 0 1) (tanh 1 -1) (coth -1 1) (sech 0 -1) (csch -1 0)))
(define nf-tri-names '(sin cos tan cot sec csc))
(define nf-hyp-names '(sinh cosh tanh coth sech csch))

(define (nf-grade h grades)
  (let ((r (assoc h grades)))
    (if r (cons (cadr r) (caddr r)) #f)))

(define (nf-emit-pow base e)
  (cond ((equal? e 0) '())
        ((equal? e 1) (list base))
        (else (list (list '^ base e)))))

; выдача по таблице знаков autoeval.md §1; names = (sin cos tan cot sec csc), arg — общий аргумент
(define (nf-grades-emit names m n arg)
  (let* ((h1 (car names)) (h2 (cadr names)) (h3 (caddr names))
         (h4 (cadddr names)) (h5 (car (cddddr names))) (h6 (cadr (cddddr names)))
         (p1 (list h1 arg)) (p2 (list h2 arg)) (p3 (list h3 arg))
         (p4 (list h4 arg)) (p5 (list h5 arg)) (p6 (list h6 arg)))
    (cond ((and (> m 0) (< n 0))
           (let ((k (min m (- 0 n))))
             (append (nf-emit-pow p3 k) (nf-emit-pow p1 (- m k)) (nf-emit-pow p5 (- (- 0 n) k)))))
          ((and (< m 0) (> n 0))
           (let ((k (min (- 0 m) n)))
             (append (nf-emit-pow p4 k) (nf-emit-pow p6 (- (- 0 m) k)) (nf-emit-pow p2 (- n k)))))
          ((and (>= m 0) (>= n 0)) (append (nf-emit-pow p1 m) (nf-emit-pow p2 n)))
          (else (append (nf-emit-pow p6 (- 0 m)) (nf-emit-pow p5 (- 0 n)))))))

; множитель -> (аргумент голова показатель) для голов семейства с целым показателем, иначе #f
(define (nf-pair-key f grades)
  (let* ((pow? (and (pair? f) (equal? (car f) '^) (= (length f) 3)))
         (b (if pow? (cadr f) f))
         (e (if pow? (caddr f) 1)))
    (if (and (pair? b) (= (length b) 2) (nf-grade (car b) grades) (integer? e))
        (list (cadr b) (car b) e)
        #f)))

(define (nf-pair-args fs grades acc)
  (if (null? fs)
      acc
      (let ((k (nf-pair-key (car fs) grades)))
        (nf-pair-args (cdr fs) grades (if (and k (not (member? (car k) acc))) (append acc (list (car k))) acc)))))

(define (nf-pair-sum fs grades arg)
  (foldl (lambda (acc f)
           (let ((k (nf-pair-key f grades)))
             (if (and k (equal? (car k) arg))
                 (let ((g (nf-grade (cadr k) grades)) (e (caddr k)))
                   (cons (+ (car acc) (* (car g) e)) (+ (cdr acc) (* (cdr g) e))))
                 acc)))
         (cons 0 0) fs))

(define (nf-pair-drop fs grades arg)
  (filter (lambda (f) (let ((k (nf-pair-key f grades))) (not (and k (equal? (car k) arg))))) fs))

; вставка выдачи на место первого множителя группы (порядок остальных сохраняется)
(define (nf-pair-insert fs grades arg em)
  (cond ((null? fs) '())
        (else
         (let ((k (nf-pair-key (car fs) grades)))
           (if (and k (equal? (car k) arg))
               (append em (nf-pair-drop (cdr fs) grades arg))
               (cons (car fs) (nf-pair-insert (cdr fs) grades arg em)))))))

; один проход по аргументам: группа заменяется выдачей (она — неподвижная точка таблицы)
(define (nf-pair-fold fs grades names)
  (let ((args (nf-pair-args fs grades '())))
    (let loop ((as args) (out fs))
      (if (null? as)
          out
          (let* ((arg (car as))
                 (mn (nf-pair-sum out grades arg))
                 (em (nf-grades-emit names (car mn) (cdr mn) arg)))
            (loop (cdr as) (nf-pair-insert out grades arg em)))))))

; ---------- вход ----------
; аргумент «отрицательного вида»: число < 0, коэффициент первого слагаемого суммы < 0, произведение с c < 0
(define (nf-ex e)
  (cond ((number? e) e)
        ((symbol? e) (if (equal? e 'I) '%i e))
        ((not (pair? e)) e)
        (else
         (let ((h (car e)))
           (cond ((equal? h 'sqrt) (nf-pow (nf-ex (cadr e)) 1/2))
                 ((equal? h 'exp) (nf-pow 'E (nf-ex (cadr e))))
                 ; RUBI.FLAGS.A: sec/csc/tan/cot остаются своими головами (как в исходнике Rubi)
                 ((equal? h 'quote) e)
                 ; Log[E] = 1 (автовычисление языка правил Rubi)
                 ((and (equal? h 'log) (= (length e) 2) (equal? (nf-ex (cadr e)) 'E)) 1)
                 ((equal? h '-)
                  (if (null? (cddr e))
                      (nf-times (list -1 (nf-ex (cadr e))))
                      (nf-plus (cons (nf-ex (cadr e)) (map (lambda (a) (nf-neg (nf-ex a))) (cddr e))))))
                 ((equal? h '/)
                  (if (null? (cddr e))
                      (nf-pow (nf-ex (cadr e)) -1)
                      (nf-times (cons (nf-ex (cadr e)) (map (lambda (a) (nf-pow (nf-ex a) -1)) (cddr e))))))
                 ((equal? h '+) (nf-plus (map nf-ex (cdr e))))
                 ((equal? h '*) (nf-times (map nf-ex (cdr e))))
                 ((and (equal? h '^) (= (length e) 3)) (nf-pow (nf-ex (cadr e)) (nf-ex (caddr e))))
                 ; §3 autoeval.md (чётность, сдвиг на k·Pi/2) в форму НЕ включён: в порте активная и инертная
                 ; головы — один символ (inert.lisp:5-7), и сдвиг переписывает инертные формы правил
                 ; (4.3.10 #5 ждёт Tan[Pi/2 + %i x]); различение голов — отдельный шаг (crutch-audit § 2.3(5)).
                 (else (cons h (map nf-ex (cdr e)))))))))

; Нормальная форма выражения: автовычисление языка правил Rubi без тождеств и без общего simplify.
; Форма одна на обе стороны сопоставления: ею нормализуются вход, подзадачи, правые части и образцы правил.
(define (rubi-nf e) (nf-ex e))

