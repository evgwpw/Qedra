; tensor-canon.lisp — тесты шага DG.3.3a: канонизация тензорных мономов без немых индексов (lib/tensorabs.lisp:
; tensor-canon, tensor-canon-sum; Батлер — Португал по цепочке стабилизаторов group-bsgs-ordered).
; Свои тензоры — tc-… (объявления общие на процесс). Перекрёстная проверка — компоненты на S³ и Шварцшильде и
; числовые тензоры с заданными симметриями.

(define tc-s3 '((1 0 0) (0 (^ (sin chi) 2) 0) (0 0 (* (^ (sin chi) 2) (^ (sin th) 2)))))
(define tc-s3x '(chi th ph))
(define tc-f '(+ 1 (* -2 (/ m r))))
(define tc-sch (list (list (list '* -1 tc-f) 0 0 0) (list 0 (list '^ tc-f -1) 0 0)
                     (list 0 0 '(^ r 2) 0) (list 0 0 0 '(* (^ r 2) (^ (sin th) 2)))))
(define tc-schx '(t r th ph))

(tensor-declare 'tc-S 2 '(symmetric 1 2))
(tensor-declare 'tc-A 2 '(antisymmetric 1 2))
(tensor-declare 'tc-T 1)
(tensor-declare 'tc-U 1)
(tensor-declare 'tc-P 3 '(symmetric 1 2 3))
(tensor-declare 'tc-Q 4 '(antisymmetric 2 3 4))
(tensor-declare 'tc-N 3)
(tensor-declare 'tc-Z 2 '(symmetric 1 2) '(antisymmetric 1 2))
(tensor-declare 'tc-W 4 '(symmetric 1 2) '(symmetric 3 4) '(pair-symmetric (1 2) (3 4)))
(tensor-declare-eps 'tc-eps3 3)

(define (tc-d x) (list 'down x))
(define (tc-t head &rest names) (cons head (map tc-d names)))
(define (tc-R a b c d) (tc-t 'R a b c d))

; ---------- вспомогательное: случайность (детерминированная), проверка нуля ----------

(define tc-seed 12345)
(define (tc-rand n)
  (set! tc-seed (modulo (+ (* tc-seed 1103515245) 12345) 2147483648))
  (modulo (quotient tc-seed 65536) n))

; 1…n
(define (tc-one-up n) (map (lambda (i) (+ i 1)) (range n)))

(define (tc-shuffle l)
  (let ((v (list->vector l)))
    (for-each (lambda (i)
                (let* ((j (tc-rand (+ i 1))) (x (vref v i)))
                  (vset! v i (vref v j))
                  (vset! v j x)))
              (reverse (tc-one-up (- (length l) 1))))
    (vector->list v)))

(define (tc-zero? e) (equal? (curvature-normalize e) 0))
(define (tc-err? thunk) (try (begin (thunk) #f) (lambda (e) #t)))
(define (tc-msg thunk) (try (begin (thunk) "") (lambda (e) (error-message e))))

(define tc-letters '(a b c d e f g h i j k l))

; моном: головы и ранги → (* термы) с индексами по именам по порядку; вариантность — по списку vars (или все нижние)
(define (tc-mono heads ranks names vars)
  (let loop ((hs heads) (rs ranks) (ns names) (vs vars) (acc '()))
    (if (null? hs)
        (if (null? (cdr acc)) (car acc) (cons '* (reverse acc)))
        (let* ((r (car rs)))
          (loop (cdr hs) (cdr rs) (drop ns r) (drop vs r)
                (cons (cons (car hs) (map2 list (take vs r) (take ns r))) acc))))))

; ---------- 1. эталоны ----------

(deftest "tensor-canon: Риман — R_{bacd} → −R_{abcd}, R_{cdab} → R_{abcd}, R_{badc} → R_{abcd}"
  (assert-equal (tensor-canon (tc-R 'b 'a 'c 'd)) (list '* -1 (tc-R 'a 'b 'c 'd)))
  (assert-equal (tensor-canon (tc-R 'a 'b 'd 'c)) (list '* -1 (tc-R 'a 'b 'c 'd)))
  (assert-equal (tensor-canon (tc-R 'c 'd 'a 'b)) (tc-R 'a 'b 'c 'd))
  (assert-equal (tensor-canon (tc-R 'b 'a 'd 'c)) (tc-R 'a 'b 'c 'd))
  (assert-equal (tensor-canon (tc-R 'd 'c 'b 'a)) (tc-R 'a 'b 'c 'd))
  (assert-equal (tensor-canon (tc-R 'd 'c 'a 'b)) (list '* -1 (tc-R 'a 'b 'c 'd)))
  ; R_{acbd} — не симметрия: остаётся наименьшей из своего класса (индексы не переставляются произвольно)
  (assert-equal (tensor-canon (tc-R 'a 'c 'b 'd)) (tc-R 'a 'c 'b 'd))
  (assert-equal (tensor-canon (tc-R 'c 'a 'd 'b)) (tc-R 'a 'c 'b 'd))
  ; произвольные имена: порядок — по имени индекса
  (assert-equal (tensor-canon (tc-R 'z 'y 'x 'w)) (tc-R 'w 'x 'y 'z)))

(deftest "tensor-canon: разности и антисимметрия — R_{abcd} − R_{cdab} → 0, A_{ba} + A_{ab} → 0"
  (assert-equal (tensor-canon-sum (list '- (tc-R 'a 'b 'c 'd) (tc-R 'c 'd 'a 'b))) 0)
  (assert-equal (tensor-canon-sum (list '+ (tc-R 'a 'b 'c 'd) (tc-R 'b 'a 'c 'd))) 0)
  (assert-equal (tensor-canon-sum (list '- (tc-R 'a 'b 'c 'd) (tc-R 'b 'a 'd 'c))) 0)
  (assert-equal (tensor-canon-sum (list '+ (tc-t 'tc-A 'b 'a) (tc-t 'tc-A 'a 'b))) 0)
  (assert-equal (tensor-canon-sum (list '- (tc-t 'tc-S 'b 'a) (tc-t 'tc-S 'a 'b))) 0)
  ; не сокращается: R_{abcd} + R_{acbd} (разные классы), коэффициенты складываются
  (assert-equal (tensor-canon-sum (list '+ (tc-R 'a 'b 'c 'd) (tc-R 'a 'c 'b 'd)))
                (list '+ (tc-R 'a 'b 'c 'd) (tc-R 'a 'c 'b 'd)))
  (assert-equal (tensor-canon-sum (list '+ (tc-R 'a 'b 'c 'd) (tc-R 'c 'd 'a 'b))) (list '* 2 (tc-R 'a 'b 'c 'd)))
  (assert-equal (tensor-canon-sum (list '+ (list '* 2 (tc-R 'b 'a 'c 'd)) (list '* 'k (tc-R 'a 'b 'c 'd))))
                (list '* '(+ -2 k) (tc-R 'a 'b 'c 'd))))

(deftest "tensor-canon: моносимметрии S_{(ab)} T_c в разном порядке записи → одна форма"
  (let ((c1 (tensor-canon (list '* (tc-t 'tc-S 'b 'a) (tc-t 'tc-T 'c))))
        (c2 (tensor-canon (list '* (tc-t 'tc-T 'c) (tc-t 'tc-S 'a 'b))))
        (c3 (tensor-canon (list '* (tc-t 'tc-S 'a 'b) (tc-t 'tc-T 'c)))))
    (assert-equal c1 c2)
    (assert-equal c2 c3)
    (assert-equal c1 (list '* (tc-t 'tc-S 'a 'b) (tc-t 'tc-T 'c))))
  ; сумма с общим тензором T_c и разной записью S: коэффициенты собираются
  (assert-equal (tensor-canon-sum (list '+ (list '* (tc-t 'tc-S 'b 'a) (tc-t 'tc-T 'c))
                                       (list '* 3 (tc-t 'tc-T 'c) (tc-t 'tc-S 'a 'b))))
                (list '* 4 (tc-t 'tc-S 'a 'b) (tc-t 'tc-T 'c)))
  ; A_{ab} T_c: перестановка слотов даёт знак, множители по именам головы
  (assert-equal (tensor-canon (list '* (tc-t 'tc-T 'c) (tc-t 'tc-A 'b 'a)))
                (list '* -1 (tc-t 'tc-A 'a 'b) (tc-t 'tc-T 'c))))

(deftest "tensor-canon: два R с переставленными блоками — одна форма; три R — перестановка блоков и слотов"
  (let ((m1 (list '* (tc-R 'a 'b 'c 'd) (tc-R 'e 'f 'g 'h)))
        (m2 (list '* (tc-R 'e 'f 'g 'h) (tc-R 'a 'b 'c 'd)))
        (m3 (list '* (tc-R 'g 'h 'e 'f) (tc-R 'b 'a 'c 'd))))
    (assert-equal (tensor-canon m1) m1)
    (assert-equal (tensor-canon m2) m1)
    (assert-equal (tensor-canon m3) (list '* -1 (tc-R 'a 'b 'c 'd) (tc-R 'e 'f 'g 'h))))
  ; два R: наименьшее имя первым, даже если имена в блоках перемешаны
  (assert-equal (tensor-canon (list '* (tc-R 'x 'z 'y 'w) (tc-R 'a 'c 'b 'd)))
                (list '* -1 (tc-R 'a 'c 'b 'd) (tc-R 'w 'y 'x 'z)))
  (assert-equal (tensor-canon (list '* (tc-R 'x 'z 'w 'y) (tc-R 'a 'c 'b 'd)))
                (list '* (tc-R 'a 'c 'b 'd) (tc-R 'w 'y 'x 'z)))
  ; три Римана, полный разворот имён: канон единственный
  (let ((m (list '* (tc-R 'a 'b 'c 'd) (tc-R 'e 'f 'g 'h) (tc-R 'i 'j 'k 'l))))
    (assert-equal (tensor-canon m) m)
    (assert-equal (tensor-canon (list '* (tc-R 'l 'k 'j 'i) (tc-R 'h 'g 'f 'e) (tc-R 'd 'c 'b 'a))) m)
    (assert-equal (tensor-canon (list '* (tc-R 'k 'l 'i 'j) (tc-R 'a 'b 'd 'c) (tc-R 'g 'h 'e 'f)))
                  (list '* -1 (tc-R 'a 'b 'c 'd) (tc-R 'e 'f 'g 'h) (tc-R 'i 'j 'k 'l)))))

(deftest "tensor-canon: ноль — когда группа содержит и (π,+), и (π,−) для тождественной расстановки"
  ; симметрия + антисимметрия по тем же слотам: T = −T
  (assert-equal (tensor-canon (tc-t 'tc-Z 'a 'b)) 0)
  (assert-equal (tensor-canon (list '* 5 (tc-t 'tc-Z 'b 'a) (tc-t 'tc-T 'c))) 0)
  (assert-equal (tensor-canon-sum (list '+ (tc-t 'tc-Z 'a 'b) (tc-t 'tc-S 'a 'b))) (tc-t 'tc-S 'a 'b))
  ; без совпадающих индексов ноль даёт только такая «двойная» группа; Риман, ε, A, S нуля не дают
  (assert-true (not (equal? (tensor-canon (tc-R 'a 'b 'c 'd)) 0)))
  (assert-true (not (equal? (tensor-canon (tc-t 'tc-eps3 'c 'a 'b)) 0)))
  (assert-true (not (equal? (tensor-canon (tc-t 'tc-A 'a 'b)) 0)))
  ; ε_{cab} = ε_{abc} (циклическая — чётная), ε_{bac} = −ε_{abc}
  (assert-equal (tensor-canon (tc-t 'tc-eps3 'c 'a 'b)) (tc-t 'tc-eps3 'a 'b 'c))
  (assert-equal (tensor-canon (tc-t 'tc-eps3 'b 'a 'c)) (list '* -1 (tc-t 'tc-eps3 'a 'b 'c))))

(deftest "tensor-canon: порядок индексов — по имени, затем верхний раньше нижнего; вариантность едет с индексом"
  (assert-equal (tensor-canon '(tc-S (down b) (up a))) '(tc-S (up a) (down b)))
  (assert-equal (tensor-canon '(tc-S (up b) (down a))) '(tc-S (down a) (up b)))
  (assert-equal (tensor-canon '(Ric (down y) (up x))) '(Ric (up x) (down y)))
  (assert-equal (tensor-canon '(* 2 (tc-A (up b) (down a)))) '(* -2 (tc-A (down a) (up b))))
  ; тензор без симметрий не переставляется
  (assert-equal (tensor-canon '(tc-N (down c) (down a) (down b))) '(tc-N (down c) (down a) (down b)))
  ; два одинаковых несимметричных множителя — переставляются блоками
  (assert-equal (tensor-canon '(* (tc-N (down d) (down e) (down f)) (tc-N (down a) (down b) (down c))))
                '(* (tc-N (down a) (down b) (down c)) (tc-N (down d) (down e) (down f)))))

(deftest "tensor-canon: тензор с симметрией по части слотов и пара-симметрия"
  ; tc-Q: антисимметрия по слотам 2,3,4, слот 1 отдельно
  (assert-equal (tensor-canon (tc-t 'tc-Q 'z 'd 'c 'b)) (list '* -1 (tc-t 'tc-Q 'z 'b 'c 'd)))
  (assert-equal (tensor-canon (tc-t 'tc-Q 'a 'c 'd 'b)) (tc-t 'tc-Q 'a 'b 'c 'd))
  ; tc-W: S₂ ≀ S₂ — порядок группы 8, класс R_{(ab)(cd)}
  (assert-equal (group-order (tensor-symmetry-group 'tc-W)) 8)
  (assert-equal (tensor-canon (tc-t 'tc-W 'd 'c 'b 'a)) (tc-t 'tc-W 'a 'b 'c 'd))
  (assert-equal (tensor-canon (tc-t 'tc-W 'c 'd 'b 'a)) (tc-t 'tc-W 'a 'b 'c 'd))
  (assert-equal (tensor-canon (tc-t 'tc-W 'c 'd 'a 'b)) (tc-t 'tc-W 'a 'b 'c 'd)))

(deftest "tensor-canon: скаляры-множители, коэффициенты-выражения, скобки раскрываются, идемпотентность"
  (assert-equal (tensor-canon '(* 3 x (Rs))) '(* 3 x (Rs)))
  (assert-equal (tensor-canon '(* (Rs) (Rs))) '(* (Rs) (Rs)))
  (assert-equal (tensor-canon 7) 7)
  (assert-equal (tensor-canon-sum '(+ (Rs) (* -1 (Rs)))) 0)
  ; коэффициенты — выражения: складываются через simplify
  (assert-equal (tensor-canon-sum (list '+ (list '* 'p (tc-t 'tc-A 'b 'a)) (list '* 'q (tc-t 'tc-A 'a 'b))))
                (list '* '(+ (* -1 p) q) (tc-t 'tc-A 'a 'b)))
  ; скобки внутри произведения: (S_{ab} + A_{ab}) T_c
  (assert-equal (tensor-canon-sum (list '* (list '+ (tc-t 'tc-S 'b 'a) (tc-t 'tc-A 'b 'a)) (tc-t 'tc-T 'c)))
                (list '+ (list '* -1 (tc-t 'tc-A 'a 'b) (tc-t 'tc-T 'c)) (list '* (tc-t 'tc-S 'a 'b) (tc-t 'tc-T 'c))))
  ; унарный минус и разность
  (assert-equal (tensor-canon-sum (list '- (tc-t 'tc-A 'b 'a))) (tc-t 'tc-A 'a 'b))
  ; идемпотентность на случайных мономах
  (for-each (lambda (m) (assert-equal (tensor-canon (tensor-canon m)) (tensor-canon m)))
            (list (tc-R 'd 'b 'a 'c) (list '* (tc-R 'h 'g 'f 'e) (tc-t 'tc-A 'b 'a)) (tc-t 'tc-Q 'd 'c 'b 'a))))

(deftest "tensor-canon: ошибки — немой индекс (DG.3.3b), сумма в tensor-canon, неверное выражение"
  (assert-true (string-contains? (tc-msg (lambda () (tensor-canon '(Ric (down a) (up a))))) "DG.3.3b"))
  (assert-true (string-contains? (tc-msg (lambda () (tensor-canon '(* (tc-T (down a)) (tc-T (up a)))))) "DG.3.3b"))
  (assert-true (string-contains? (tc-msg (lambda () (tensor-canon '(+ (tc-T (down a)) (tc-U (down a)))))) "tensor-canon-sum"))
  (assert-true (tc-err? (lambda () (tensor-canon-sum '(+ (tc-T (down a)) (tc-T (down b)))))))
  (assert-true (tc-err? (lambda () (tensor-canon '(tc-undeclared (down a)))))))

; ---------- 2. перекрёстная проверка: компоненты ----------

(define (tc-names e) (map (lambda (i) (cadr i)) (tensor-free-indices e)))

; все наборы значений 0…n−1 длины k
(define (tc-assignments k n)
  (if (= k 0)
      '(())
      (append-map (lambda (v) (map (lambda (r) (cons v r)) (tc-assignments (- k 1) n))) (range n))))

; компонента выражения-тензора по значениям имён (в порядке свободных индексов выражения)
(define (tc-ref comps e assign)
  (let ((names (tc-names e)))
    (if (null? names)
        comps
        (apply tref (cons comps (map (lambda (nm) (cdr (assoc nm assign))) names))))))

; два выражения (с одинаковым набором свободных индексов) имеют одинаковые компоненты
(define (tc-same-comps? e1 e2 metric coords)
  (let* ((n (length coords))
         (names (tc-names e1))
         (c1 (tensor-components e1 metric coords))
         (c2 (tensor-components e2 metric coords)))
    (every? (lambda (vals)
              (let ((assign (map2 cons names vals)))
                (tc-zero? (list '+ (tc-ref c1 e1 assign) (list '* -1 (tc-ref c2 e2 assign))))))
            (tc-assignments (length names) n))))

(define tc-shapes
  '(((R) (4)) ((Ric) (2)) ((g) (2)) ((R g) (4 2)) ((R Ric) (4 2)) ((Ric Ric) (2 2)) ((g Ric) (2 2))
    ((R Rs) (4 0)) ((Ric g g) (2 2 2)) ((g R) (2 4))))

; случайный моном по форме: имена — случайные различные буквы, вариантность — случайная
(define (tc-random-mono shape)
  (let* ((heads (car shape)) (ranks (cadr shape)) (n (foldl + 0 ranks))
         (names (take (tc-shuffle tc-letters) n))
         (vars (map (lambda (i) (if (= (tc-rand 3) 0) 'up 'down)) (range n))))
    (tc-mono heads ranks names vars)))

(deftest "tensor-canon: 20 случайных мономов (R, Ric, g, Rs, любая вариантность) — канон и исходник дают те же компоненты на S³"
  (set! tc-seed 20261202)
  (for-each (lambda (k)
              (let* ((shape (nth tc-shapes (modulo k (length tc-shapes))))
                     (m (tc-random-mono shape))
                     (c (tensor-canon m)))
                (assert-true (not (equal? c 0)))
                (assert-true (tc-same-comps? m c tc-s3 tc-s3x))
                ; идемпотентность и устойчивость к перестановке записи множителей
                (assert-equal (tensor-canon c) c)))
            (range 20)))

(deftest "tensor-canon: R_{abcd} в произвольной записи и сумма с сокращением — компоненты Шварцшильда и S³ совпадают с каноном"
  (set! tc-seed 77)
  (for-each (lambda (k)
              (let* ((m (tc-random-mono '((R) (4)))) (c (tensor-canon m)))
                (assert-true (tc-same-comps? m c tc-sch tc-schx))
                (assert-true (tc-same-comps? m c tc-s3 tc-s3x))))
            (range 4))
  ; сумма с сокращением: R_{abcd} − R_{cdab} + R_{bacd}  →  −... проверка на Шварцшильде
  (let* ((e (list '+ (tc-R 'a 'b 'c 'd) (list '* -1 (tc-R 'c 'd 'a 'b)) (tc-R 'b 'a 'c 'd)))
         (c (tensor-canon-sum e)))
    (assert-equal c (list '* -1 (tc-R 'a 'b 'c 'd)))
    (assert-true (tc-same-comps? e c tc-sch tc-schx))))

; ---------- 3. перекрёстная проверка: числовые тензоры с заданными симметриями ----------

(define tc-dim 3)

; значение «исходного» несимметричного тензора в точке i (список индексов) — детерминированно, вразнобой
(define (tc-base-val tag i)
  (let loop ((l i) (acc (+ 3 tag)) (k 1))
    (if (null? l)
        (- (modulo acc 23) 11)
        (loop (cdr l) (+ (* acc 31) (* (+ (car l) 1) (+ 7 (* k k)))) (+ k 1)))))

; симметризация по группе тензора: sym(i) = Σ_{π с знаком s} s·base(i∘π), π — список образов слотов с 1
(define (tc-make-table name rank tag)
  (let ((perms (filter (lambda (p) (number? (tensor-slot-sign name p))) (tc-perms (tc-one-up rank))))
        (h (make-hash)))
    (for-each (lambda (i)
                (hash-set! h i (foldl (lambda (acc p)
                                        (+ acc (* (tensor-slot-sign name p)
                                                  (tc-base-val tag (map (lambda (k) (nth i (- k 1))) p)))))
                                      0 perms)))
              (tc-assignments rank tc-dim))
    h))

(define (tc-perms l)
  (if (null? l)
      '(())
      (append-map (lambda (x) (map (lambda (p) (cons x p)) (tc-perms (filter (lambda (y) (not (equal? x y))) l)))) l)))

(define tc-ranks (make-hash))
(for-each (lambda (p) (hash-set! tc-ranks (car p) (cadr p)))
          '((tc-S 2) (tc-A 2) (tc-T 1) (tc-U 1) (tc-P 3) (tc-Q 4) (tc-N 3) (tc-W 4) (R 4)))

(define tc-tables (make-hash))
(define (tc-table name)
  (let ((t (hash-ref tc-tables name #f)))
    (if t
        t
        (let ((nt (tc-make-table name (hash-ref tc-ranks name) (string-length (to-string name)))))
          (hash-set! tc-tables name nt)
          nt))))

; числовое значение выражения при значениях имён (плоская метрика: вариантность не влияет)
(define (tc-num e assign)
  (cond ((number? e) e)
        ((equal? (car e) '*) (foldl (lambda (acc f) (* acc (tc-num f assign))) 1 (cdr e)))
        ((equal? (car e) '+) (foldl (lambda (acc f) (+ acc (tc-num f assign))) 0 (cdr e)))
        (else (hash-ref (tc-table (car e)) (map (lambda (i) (cdr (assoc (cadr i) assign))) (cdr e))))))

(define (tc-num-same? e1 e2)
  (let ((names (tc-names e1)))
    (every? (lambda (vals) (= (tc-num e1 (map2 cons names vals)) (tc-num e2 (map2 cons names vals))))
            (tc-assignments (length names) tc-dim))))

(define tc-own-shapes
  '(((tc-S) (2)) ((tc-A) (2)) ((tc-P) (3)) ((tc-Q) (4)) ((tc-W) (4)) ((tc-N) (3)) ((tc-S tc-T) (2 1)) ((tc-A tc-S) (2 2))
    ((tc-S tc-S) (2 2)) ((tc-A tc-A) (2 2)) ((tc-P tc-T) (3 1)) ((tc-Q tc-T tc-U) (4 1 1)) ((tc-W tc-S) (4 2))
    ((tc-S tc-A tc-T) (2 2 1))))

(deftest "tensor-canon: 20 мономов со своими тензорами — числовые тензоры с заданными симметриями дают то же значение"
  (set! tc-seed 4242)
  (for-each (lambda (k)
              (let* ((shape (nth tc-own-shapes (modulo k (length tc-own-shapes))))
                     (m (tc-random-mono shape))
                     (c (tensor-canon m)))
                (assert-true (tc-num-same? m c))
                (assert-equal (tensor-canon c) c)))
            (range 28)))

(deftest "tensor-canon: перестановка слотов по tensor-slot-sign — канон исходного = знак · канон переставленного"
  (set! tc-seed 99)
  (for-each (lambda (name)
              (let* ((rank (hash-ref tc-ranks name)) (names (take (tc-shuffle tc-letters) rank)))
                (for-each (lambda (p)
                            (let ((s (tensor-slot-sign name p)))
                              (if (number? s)
                                  (let ((m (cons name (map (lambda (k) (tc-d (nth names (- k 1)))) p))))
                                    ; T(x₁…xₙ) = s·T(x_π(1)…x_π(n)) — m записан как T(x_π…)
                                    (assert-equal (tensor-canon-sum (cons name (map tc-d names)))
                                                  (tensor-canon-sum (list '* s m))))
                                  #t)))
                          (tc-perms (tc-one-up rank)))))
            '(tc-S tc-A tc-P tc-Q tc-W R)))

(deftest "tensor-canon: произведение трёх Риманов — быстро"
  (let ((m (list '* (tc-R 'l 'k 'j 'i) (tc-R 'h 'g 'f 'e) (tc-R 'd 'c 'b 'a))))
    (assert-equal (tensor-canon m) (list '* (tc-R 'a 'b 'c 'd) (tc-R 'e 'f 'g 'h) (tc-R 'i 'j 'k 'l))))
  ; сумма из шести слагаемых с перемешанными блоками — один моном с коэффициентом 6
  (let ((ms (map (lambda (p) (cons '* (map (lambda (b) (nth (list (tc-R 'a 'b 'c 'd) (tc-R 'e 'f 'g 'h) (tc-R 'i 'j 'k 'l)) b)) p)))
                 (tc-perms '(0 1 2)))))
    (assert-equal (tensor-canon-sum (cons '+ ms))
                  (list '* 6 (tc-R 'a 'b 'c 'd) (tc-R 'e 'f 'g 'h) (tc-R 'i 'j 'k 'l)))))
