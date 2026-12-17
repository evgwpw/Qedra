; integrate/trigq3.lisp — RISCH.ALG.TRIG.2.6-res: точные вычеты остатка H dθ в точках θ = ±i
; для кривой y³ = P(θ) (q = 3, класс trig/Tfrac). Отделённый мини-шаг: только вычеты,
; без логарифмической части и кручения.
;
; H — рациональная функция от θ и y (элемент поля ℚ(θ)[y]/(y³ − P)); P — многочлен от θ.
; Пусть g(θ) — неприводимый квадратичный многочлен (для θ = ±i это θ² + 1), α — его корень.
; В специализациях a = r³ величина P(α) оказывается кубом c³ в ℚ(α): b ∈ ℚ(α), b³ ≡ P (mod g)
; (корень ищет существующая hypn3-g-cube-root). Ветви поля: y_k = ζ₃^k·b, k = 0, 1, 2.
;
; Вычет в простом полюсе θ = α (ветвь k):
;   H = N(θ,y)/D(θ,y),  D(α, y_k) = 0,  D′(α, y_k) = D_θ(α,y_k) + D_y(α,y_k)·y′(α) ≠ 0,
;   y′(α) = P′(α)/(3 y_k²),   Res = N(α, y_k) / D′(α, y_k).
; Для D(θ) = (θ²+1)·Drest(θ) это ровно N(i,y_k)/(2i·Drest(i,y_k)).
; Кажущиеся полюса — множители D, делящие P (например, θ²−1 и θ²+5): в точке θ = i они
; ненулевые, поэтому в формулу не вмешиваются (результант с P не нужен).
;
; Арифметика Q(α, ζ₃) берётся готовая из divisor.lisp (h3p-*: элемент — пара (U V) = U + Vζ,
; U, V — ib-p многочлены по модулю g). Вычисление идёт по модулю g (α — класс θ), поэтому
; один расчёт даёт вычет как элемент Q(θ)/(g)(ζ₃); подстановка θ = i и θ = −i даёт оба корня.
; Внутренние имена: tq3-; экспорт: tq3-residues-quad tq3-residues-i tq3-residues-neg-i
; tq3-residues-at tq3-residues-check tq3-el4->expr.

(module integrate
  (export tq3-residues-quad tq3-residues-i tq3-residues-neg-i
          tq3-residues-at tq3-residues-check tq3-el4->expr))

; ---------- переменная θ и разбор H = N/D ----------

; переменная θ: явный последний аргумент или угадывается по P (tg-v, если она есть в P)
(define (tq3-detect-x P xs)
  (if (pair? xs)                                        ; передан явный x?
      (car xs)                                          ; да — берём его
      (let ((vs (try (variables P) (lambda (e) '()))))  ; переменные P (для числа — пусто)
        (cond ((member? tg-v vs) tg-v)                  ; обычный θ класса trig/Tfrac
              ((let ((cs (filter (lambda (s) (not (equal? s 'y))) vs))) ; иначе единственная не y
                 (and (pair? cs) (null? (cdr cs))))
               (car (filter (lambda (s) (not (equal? s 'y))) vs))) ; она и есть θ
              (else tg-v)))))                           ; по умолчанию — tg-v

; H → (N . D): числитель и знаменатель после together; #f, если не удалось
(define (tq3-split-num-den H)
  (let ((u (try (together H) (lambda (e) #f))))            ; приводим к одной дроби N/D
    (if (not u)                                            ; не дробное выражение
        #f                                                 ; — отказ
        (let ((N (try (expand (numer u)) (lambda (e) (numer u))))   ; числитель (раскрываем, если можно)
              (D (try (expand (denom u)) (lambda (e) (denom u)))))  ; знаменатель (раскрываем, если можно)
          (cons N D)))))                                   ; пара (N . D)

; ---------- вычет одной ветви в корне квадратичного g ----------

; N, D — числитель/знаменатель H; dDx, dDy — их частные производные; dp = P′(α);
; b ∈ ℚ(α), b³ = P(α); k — номер ветви; возвращает элемент Q(α,ζ₃) (пара ib-p) или 'unknown
(define (tq3-residue-branch N D dDx dDy dp b k x gg)
  (let* ((alpha (list 0 1))                              ; α — класс θ в Q[θ]/(g)
         (yk (hypn3-yk b k))                             ; y_k = ζ₃^k·b ∈ Q(α,ζ₃)
         (Nk (h3p-eval N alpha yk x gg))                 ; N(α, y_k)
         (Dk (h3p-eval D alpha yk x gg))                 ; D(α, y_k): ноль — есть полюс
         (Dxk (h3p-eval dDx alpha yk x gg))              ; D_θ(α, y_k)
         (Dyk (h3p-eval dDy alpha yk x gg)))             ; D_y(α, y_k)
    (if (or (not Nk) (not Dk) (not Dxk) (not Dyk))       ; выражение не легло в Q(α,ζ₃)
        'unknown                                         ; — честный отказ
        (if (not (h3p-zero? Dk))                         ; D на этой ветви не ноль
            (h3p-num 0)                                  ; — полюса нет, вычет 0
            (if (h3p-zero? Nk)                           ; N и D оба нули: нужен разбор порядка
                'unknown                                 ; — отказ (кажущиеся полюса сюда не попадают)
                (let* ((yy (h3p-mul yk yk gg))           ; y_k² в Q(α,ζ₃)
                       (den (h3p-scale yy 3))            ; 3·y_k²
                       (ypp (h3p-div (list dp '()) den gg))) ; y′(α) = P′(α)/(3·y_k²)
                  (if (not ypp)                          ; деление не удалось
                      'unknown                           ; — отказ
                      (let ((der (h3p-add Dxk (h3p-mul Dyk ypp gg)))) ; D′ вдоль кривой y³=P
                        (if (h3p-zero? der)              ; кратный полюс или нулевой знаменатель
                            'unknown                     ; — отказ
                            (h3p-div Nk der gg)))))))))) ; Res = N / D′

; ---------- вычеты в общем корне неприводимого квадратичного g ----------

; API: (tq3-residues-quad H P g [x]) → список из 3 элементов Q(α,ζ₃) (пары ib-p) для k=0,1,2
; или 'unknown, если g не квадратичен, кубического корня в Q(α) нет или знаменатель плох
(define (tq3-residues-quad H P g &rest xs)
  (let* ((x (tq3-detect-x P xs))                         ; переменная θ
         (gg (and x (try (ib-poly-parse g x) (lambda (e) #f)))) ; g как многочлен в Q[x]
         (pp (and x (try (ib-poly-parse P x) (lambda (e) #f))))) ; P как многочлен в Q[x]
    (if (or (not x) (not gg) (not pp)                    ; нет переменной или разбор не удался
            (not (= 2 (ib-p-deg gg))))                   ; g не степени 2
        'unknown                                         ; — отказ
        (let ((b (try (hypn3-g-cube-root g P x) (lambda (e) #f)))) ; b ∈ Q(α), b³ ≡ P (mod g)
          (cond
            ((or (not b) (equal? b 'tower) (ib-p-zero? b)) 'unknown) ; корня нет или b=0
            (else
             (let* ((uf (tq3-split-num-den H))           ; H = N/D
                    (N (and uf (car uf)))                ; числитель
                    (D (and uf (cdr uf))))               ; знаменатель
               (if (not uf)                              ; H не разобралось в дробь
                   'unknown                              ; — отказ
                   (let ((dDx (try (diff x D) (lambda (e) #f)))  ; ∂D/∂θ
                         (dDy (try (diff 'y D) (lambda (e) #f)))) ; ∂D/∂y (0, если D без y)
                     (if (or (not dDx) (not dDy))        ; дифференцирование не удалось
                         'unknown                        ; — отказ
                         (let ((dp (dv-a-pseries pp gg 1))) ; P′(α) по модулю g
                           (let loop ((ks '(0 1 2)) (acc '())) ; ветви k=0,1,2
                             (if (null? ks)              ; все ветви посчитаны
                                 (reverse acc)           ; — список из трёх элементов Q(α,ζ₃)
                                 (let ((r (tq3-residue-branch N D dDx dDy dp b (car ks) x gg)))
                                   (if (equal? r 'unknown) ; ветвь не посчиталась
                                       'unknown              ; — общий отказ
                                       (loop (cdr ks) (cons r acc)))))))))))))))))

; ---------- перевод Q(θ)/(θ²+1)(ζ₃) → Q(i,ζ₃) и проверки ----------

; элемент Q(θ)/(θ²+1)(ζ₃) (пара ib-p) → 4-кортеж (a b c d) = (a+bi) + (c+di)ζ₃ при θ = s·i
(define (tq3-pair->el4 r s)
  (let* ((U (car r))                                     ; коэффициент при 1 (ib-p: u0+u1·θ)
         (V (cadr r))                                    ; коэффициент при ζ₃ (ib-p: v0+v1·θ)
         (u0 (if (< 0 (length U)) (nth U 0) 0))         ; свободный член U
         (u1 (if (< 1 (length U)) (nth U 1) 0))         ; коэффициент при θ в U
         (v0 (if (< 0 (length V)) (nth V 0) 0))         ; свободный член V
         (v1 (if (< 1 (length V)) (nth V 1) 0)))        ; коэффициент при θ в V
    (list u0 (* s u1) v0 (* s v1))))                    ; θ = i даёт u0+u1·i, θ = −i даёт u0−u1·i

; внутреннее: вычеты при θ = s·i (s = +1 или −1) для g = θ² + 1
(define (tq3-res-i* H P x s)
  (let ((tr (tq3-residues-quad H P (list '+ (list '^ x 2) 1) x))) ; считаем по модулю θ²+1
    (if (equal? tr 'unknown)                            ; общая ступень не дала ответ
        'unknown                                        ; — отказ
        (map (lambda (r) (tq3-pair->el4 r s)) tr))))    ; переводим 3 ветви в Q(i,ζ₃)

; API: (tq3-residues-i H P [x]) → список из 3 вычетов (4-кортежи Q(i,ζ₃)) при θ = +i
(define (tq3-residues-i H P &rest xs)
  (let ((x (tq3-detect-x P xs)))                        ; переменная θ
    (if x (tq3-res-i* H P x 1) 'unknown)))              ; считаем (или отказ)

; API: (tq3-residues-neg-i H P [x]) → список из 3 вычетов (4-кортежи Q(i,ζ₃)) при θ = −i
(define (tq3-residues-neg-i H P &rest xs)
  (let ((x (tq3-detect-x P xs)))                        ; переменная θ
    (if x (tq3-res-i* H P x -1) 'unknown)))             ; считаем при θ = −i

; сложение/минус/ноль 4-кортежей Q(i,ζ₃)
(define (tq3-el4-add a b) (map2 + a b))                 ; покомпонентная сумма
(define (tq3-el4-neg a) (map (lambda (c) (- c)) a))     ; покомпонентный минус
(define (tq3-el4-zero? e)                               ; нулевой ли элемент
  (every? (lambda (c) (equal? c 0)) e))                 ; все четыре коэффициента равны 0
(define (tq3-el4-sum l)                                 ; сумма списка элементов
  (foldl tq3-el4-add '(0 0 0 0) l))                     ; накопление с нуля

; чётен ли H(θ,y) по θ (при фиксированном y): H(θ,y) = H(−θ,y)
(define (tq3-even-in-x? H x)
  (let* ((Hm (try (subst (list (list x (list '* -1 x))) H) (lambda (e) #f))) ; H(−θ,y)
         (df (and Hm (try (together (list '- H Hm)) (lambda (e) #f)))))     ; H−H(−θ)
    (and df                                              ; разность приведена
         (equal? (try (simplify (numer df)) (lambda (e) df)) 0)))) ; её числитель 0

; API: (tq3-residues-check H P [x]) → алист проверок или 'unknown:
;   sum-i-zero — сумма трёх вычетов при +i равна 0;
;   sum-neg-i-zero — то же при −i;
;   neg-i-eq-minus-i — вычет при −i равен минусу при +i по каждой ветви;
;   even-x — H чётен по θ (для нечётного H последнее равенство не обязано выполняться).
(define (tq3-residues-check H P &rest xs)
  (let* ((x (tq3-detect-x P xs))                        ; переменная θ
         (ri (if x (tq3-res-i* H P x 1) 'unknown))      ; вычеты при +i
         (rn (if x (tq3-res-i* H P x -1) 'unknown)))    ; вычеты при −i
    (if (or (equal? ri 'unknown) (equal? rn 'unknown))  ; хоть одна сторона — отказ
        'unknown                                        ; — отказ
        (let ((sumi (tq3-el4-zero? (tq3-el4-sum ri)))   ; сумма при +i ноль?
              (sumn (tq3-el4-zero? (tq3-el4-sum rn)))   ; сумма при −i ноль?
              (rel (every? tq3-el4-zero?                ; ri[k] + rn[k] = 0 по всем k?
                           (map2 (lambda (a b) (tq3-el4-add a b)) ri rn))))
          (list (cons 'sum-i-zero sumi)                 ; результат проверки суммы +i
                (cons 'sum-neg-i-zero sumn)             ; результат проверки суммы −i
                (cons 'neg-i-eq-minus-i rel)            ; результат проверки связи ±i
                (cons 'even-x (tq3-even-in-x? H x))))))) ; чётен ли H

; ---------- понятное выражение для 4-кортежа ----------

; пара (a b) → a + b·%i
(define (tq3-qpair->expr a b)
  (cond ((= b 0) a)                                     ; чисто вещественное
        ((= a 0) (cond ((= b 1) '%i)                    ; просто %i
                       ((= b -1) (list '- '%i))         ; −%i
                       (else (list '* b '%i))))         ; b·%i
        (else (list '+ a (list '* b '%i)))))            ; a + b·%i

; API: (tq3-el4->expr (a b c d)) → (a+b·%i) + (c+d·%i)·%zeta3
(define (tq3-el4->expr e)
  (let* ((a (car e)) (b (cadr e)) (c (caddr e)) (d (nth e 3)) ; четыре коэффициента
         (re (tq3-qpair->expr a b))                     ; часть без ζ₃
         (ze (tq3-qpair->expr c d)))                    ; коэффициент при ζ₃
    (cond ((and (= c 0) (= d 0)) re)                    ; ζ₃-часть нулевая
          ((and (= a 0) (= b 0))                        ; нет свободной части
           (cond ((equal? ze 1) '%zeta3)                ; ζ₃
                 ((equal? ze -1) (list '- '%zeta3))     ; −ζ₃
                 (else (list '* ze '%zeta3))))          ; ze·ζ₃
          ((equal? ze 1) (list '+ re '%zeta3))          ; re + ζ₃
          ((equal? ze -1) (list '- re '%zeta3))         ; re − ζ₃
          (else (list '+ re (list '* ze '%zeta3))))))   ; re + ze·ζ₃

; ---------- произвольная точка a = re + im·i из Q(i) ----------

; значение линейного по θ остатка модуля g = (θ−a)(θ−ā) в точке θ = a = re + im·i;
; элемент Q(θ)/(g)(ζ₃) (пара ib-p U=u0+u1θ, V=v0+v1θ) → 4-кортеж Q(i,ζ₃)
(define (tq3-pair->el4-at r re im)
  (let* ((U (car r))                                     ; коэффициент при 1
         (V (cadr r))                                    ; коэффициент при ζ₃
         (u0 (if (< 0 (length U)) (nth U 0) 0))         ; свободный член U
         (u1 (if (< 1 (length U)) (nth U 1) 0))         ; коэффициент при θ в U
         (v0 (if (< 0 (length V)) (nth V 0) 0))         ; свободный член V
         (v1 (if (< 1 (length V)) (nth V 1) 0))         ; коэффициент при θ в V
         (ua (list (+ u0 (* u1 re)) (* u1 im)))         ; U(re+im·i) = u0+u1·re + u1·im·i
         (va (list (+ v0 (* v1 re)) (* v1 im))))        ; V(re+im·i) = v0+v1·re + v1·im·i
    (list (car ua) (cadr ua) (car va) (cadr va))))      ; 4-кортеж (a b c d)

; API: (tq3-residues-at H P re im [x]) → вычеты в точке a = re + im·i (im ≠ 0) как 4-кортежи
; Q(i,ζ₃); g = θ² − 2·re·θ + (re²+im²) — минимальный многочлен a над ℚ; 'unknown при im = 0
(define (tq3-residues-at H P re im &rest xs)
  (let ((x (tq3-detect-x P xs)))                        ; переменная θ
    (if (or (not x) (= im 0))                           ; вещественная точка или нет x
        'unknown                                        ; — отказ (g вырождается)
        (let* ((g (list '+ (list '^ x 2)                ; g = θ² + (free-part)
                        (list '* (- (* 2 re)) x)        ; −2·re·θ
                        (+ (* re re) (* im im))))       ; re² + im²
               (tr (tq3-residues-quad H P g x)))        ; вычеты в общем корне g
          (if (equal? tr 'unknown)                      ; общая ступень не дала ответ
              'unknown                                  ; — отказ
              (map (lambda (r) (tq3-pair->el4-at r re im)) tr)))))) ; подставляем θ = a
