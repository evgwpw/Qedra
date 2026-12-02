; tensor-abstract.lisp — тесты шага DG.3a: абстрактные тензорные выражения (lib/tensorabs.lisp).
; Индексы (up a)/(down a), проверка выражений, немые индексы, g/δ/ε, симметрии слотов (группа на n+2 точках со знаковой парой),
; мост к компонентам (curvature.lisp: сфера, Шварцшильд). Свои объявления — имена ta-… (объявления общие на процесс).

(define ta-s2 '((1 0) (0 (^ (sin th) 2))))
(define ta-s2x '(th ph))
(define ta-s3 '((1 0 0) (0 (^ (sin chi) 2) 0) (0 0 (* (^ (sin chi) 2) (^ (sin th) 2)))))
(define ta-s3x '(chi th ph))
(define ta-f '(+ 1 (* -2 (/ m r))))
(define ta-sch (list (list (list '* -1 ta-f) 0 0 0) (list 0 (list '^ ta-f -1) 0 0)
                     (list 0 0 '(^ r 2) 0) (list 0 0 0 '(* (^ r 2) (^ (sin th) 2)))))
(define ta-schx '(t r th ph))

(define (ta-flat t) (vector->list (tensor-data t)))
(define (ta-zero? e) (equal? (curvature-normalize e) 0))
; компоненты двух тензоров (или скаляров) совпадают после нормализации разности
(define (ta-same? a b)
  (if (tensor? a)
      (every? (lambda (p) (ta-zero? (list '+ (car p) (list '* -1 (cadr p))))) (map2 list (ta-flat a) (ta-flat b)))
      (ta-zero? (list '+ a (list '* -1 b)))))
(define (ta-err? thunk) (try (begin (thunk) #f) (lambda (e) #t)))
(define (ta-msg thunk) (try (begin (thunk) "") (lambda (e) (error-message e))))

; ---------- 1. индексы и выражения ----------

(deftest "tensor-abstract: свободные и немые индексы монома"
  (let ((e '(* 2 (R (up a) (down b) (down a) (down d)))))
    (assert-equal (tensor-free-indices e) '((down b) (down d)))
    (assert-equal (tensor-dummies e) '(a))
    (assert-true (tensor-check-expr e)))
  (assert-equal (tensor-free-indices '(* (Ric (down a) (down b)) (g (up b) (up c)))) '((down a) (up c)))
  (assert-equal (tensor-dummies '(* (Ric (down a) (down b)) (g (up b) (up c)))) '(b))
  (assert-equal (tensor-free-indices '(Rs)) '())
  (assert-equal (tensor-free-indices '(* 3 x (sin y))) '())
  ; след внутри одного терма
  (assert-equal (tensor-dummies '(Ric (down a) (up a))) '(a)))

(deftest "tensor-abstract: сумма — одинаковые свободные индексы (с вариантностью)"
  (assert-equal (tensor-free-indices '(+ (Ric (down a) (down b)) (* 3 (g (down b) (down a))))) '((down a) (down b)))
  (assert-equal (tensor-free-indices '(- (Ric (down a) (down b)) (g (down a) (down b)))) '((down a) (down b)))
  (assert-true (tensor-valid? '(+ (Ric (down a) (down b)) (* 2 (g (down a) (down b))))))
  (assert-true (not (tensor-valid? '(+ (Ric (down a) (down b)) (Ric (up a) (down b))))))
  (assert-true (not (tensor-valid? '(+ (Ric (down a) (down b)) (Rs)))))
  (assert-true (not (tensor-valid? '(+ (Ric (down a) (down b)) (Ric (down a) (down c)))))))

(deftest "tensor-abstract: ошибки с понятным сообщением"
  ; одинаковая вариантность дважды
  (assert-true (string-contains? (ta-msg (lambda () (tensor-check-expr '(* (Ric (down a) (down b)) (Ric (down a) (down c))))))
                                 "одинаковой вариантностью"))
  ; индекс трижды
  (assert-true (string-contains? (ta-msg (lambda () (tensor-check-expr '(* (Ric (down a) (down b)) (Ric (up b) (down c)) (g (down b) (down d))))))
                                 "3 раз"))
  ; разные свободные у слагаемых
  (assert-true (string-contains? (ta-msg (lambda () (tensor-check-expr '(+ (Ric (down a) (down b)) (Rs))))) "слагаемые"))
  ; не объявлен, неверный ранг, неиндексные аргументы, δ с одинаковой вариантностью, свободный индекс под функцией
  (assert-true (string-contains? (ta-msg (lambda () (tensor-check-expr '(ta-S (down a))))) "не объявлен"))
  (assert-true (string-contains? (ta-msg (lambda () (tensor-check-expr '(Ric (down a))))) "ранг"))
  (assert-true (ta-err? (lambda () (tensor-check-expr '(Ric a b)))))
  (assert-true (ta-err? (lambda () (tensor-check-expr '(delta (down a) (down b))))))
  (assert-true (ta-err? (lambda () (tensor-check-expr '(sin (Ric (down a) (down b))))))))

(deftest "tensor-abstract: переименование немых — d1, d2 … по порядку появления, не зависит от исходных имён"
  (assert-equal (tensor-rename-dummies '(* (Ric (down x) (down b)) (Ric (up x) (up y)) (Ric (down y) (down q))))
                '(* (Ric (down d1) (down b)) (Ric (up d1) (up d2)) (Ric (down d2) (down q))))
  ; два монома, различающиеся только именами немых, получают одну запись
  (assert-equal (tensor-rename-dummies '(* (R (up p) (down b) (down p) (down d)) (g (up b) (up d))))
                (tensor-rename-dummies '(* (R (up u) (down b) (down u) (down d)) (g (up b) (up d)))))
  ; нумерация заново в каждом слагаемом; свободные имена не занимаются
  (assert-equal (tensor-rename-dummies '(+ (* (Ric (down x) (down d1)) (g (up x) (down c))) (* (Ric (down y) (down d1)) (g (up y) (down c)))))
                '(+ (* (Ric (down d2) (down d1)) (g (up d2) (down c))) (* (Ric (down d2) (down d1)) (g (up d2) (down c)))))
  ; идемпотентность, вариантность сохраняется
  (let ((e (tensor-rename-dummies '(* (Ric (up x) (down y)) (g (down x) (up y))))))
    (assert-equal (tensor-rename-dummies e) e)
    (assert-equal e '(* (Ric (up d1) (down d2)) (g (down d1) (up d2)))))
  ; скобки внутри произведения — ошибка с подсказкой
  (assert-true (ta-err? (lambda () (tensor-rename-dummies '(* (+ (Ric (down a) (down b)) (g (down a) (down b))) (g (up b) (up c))))))))

; ---------- 2. g, δ, ε ----------

(deftest "tensor-abstract: подъём и опускание свёрткой с g"
  (assert-equal (tensor-raise '(Ric (down a) (down b)) 1) '(* (g (up a) (up m1)) (Ric (down m1) (down b))))
  (assert-equal (tensor-lower '(R (up a) (down b) (down c) (down d)) 1)
                '(* (g (down a) (down m1)) (R (up m1) (down b) (down c) (down d))))
  ; свободные индексы результата — те, что запрошены
  (assert-equal (tensor-free-indices (tensor-raise '(Ric (down a) (down b)) 1)) '((up a) (down b)))
  (assert-equal (tensor-free-indices (tensor-lower '(R (up a) (down b) (down c) (down d)) 1))
                '((down a) (down b) (down c) (down d)))
  ; уже нужной вариантности / слот вне диапазона
  (assert-true (ta-err? (lambda () (tensor-raise '(Ric (up a) (down b)) 1))))
  (assert-true (ta-err? (lambda () (tensor-lower '(Ric (down a) (down b)) 3))))
  ; опустить и снова поднять — после упрощения исходный тензор
  (assert-equal (tensor-simplify '(* (g (down a) (down m)) (g (up m) (up c)) (Ric (down c) (down b))))
                '(Ric (down a) (down b))))

(deftest "tensor-abstract: упрощение g, δ — g^a_b → δ^a_b, g_ab g^bc = δ_a^c, δ^a_b T_b → T_a"
  (assert-equal (tensor-simplify '(g (up a) (down b))) '(delta (up a) (down b)))
  (assert-equal (tensor-simplify '(g (down b) (up a))) '(delta (up a) (down b)))
  (assert-equal (tensor-simplify '(* (g (down a) (down b)) (g (up b) (up c)))) '(delta (up c) (down a)))
  (assert-equal (tensor-simplify '(* (delta (up a) (down b)) (Ric (up b) (down c)))) '(Ric (up a) (down c)))
  (assert-equal (tensor-simplify '(* (delta (up a) (down b)) (Ric (down a) (down c)))) '(Ric (down b) (down c)))
  (assert-equal (tensor-simplify '(* 2 (g (up a) (down b)) (Ric (up b) (down c)))) '(* 2 (Ric (up a) (down c))))
  (assert-equal (tensor-simplify '(* (delta (up a) (down b)) (delta (up b) (down c)))) '(delta (up a) (down c)))
  ; полная свёртка — след: размерность (если задана), иначе остаётся
  (assert-equal (tensor-simplify '(delta (up a) (down a)) 4) 4)
  (assert-equal (tensor-simplify '(* (g (down a) (down b)) (g (up a) (up b))) 4) 4)
  (assert-equal (tensor-simplify '(* (g (down a) (down b)) (g (up a) (up b)))) '(delta (up b) (down b)))
  ; g_{ab} T^{ab} → след T_a^a; в сумме упрощается каждое слагаемое
  (assert-equal (tensor-simplify '(+ (* (g (down a) (down b)) (Ric (up b) (down c))) (Ric (down a) (down c))))
                '(+ (Ric (down a) (down c)) (Ric (down a) (down c))))
  ; свободная δ остаётся, верхний индекс первым
  (assert-equal (tensor-simplify '(delta (down b) (up a))) '(delta (up a) (down b)))
  ; упрощение сохраняет свободные индексы
  (let ((e '(* (g (down a) (down m)) (R (up m) (down b) (down c) (down d)) (g (up d) (up e)))))
    (assert-equal (tensor-free-indices (tensor-simplify e)) (tensor-free-indices e))))

(deftest "tensor-abstract: ε — объявленная размерность, антисимметрия"
  (assert-equal (tensor-declare-eps 'ta-eps3 3) 'ta-eps3)
  (assert-true (tensor-check-expr '(ta-eps3 (down a) (down b) (down c))))
  (assert-true (ta-err? (lambda () (tensor-check-expr '(ta-eps3 (down a) (down b))))))
  ; повтор индекса одной вариантности в ε — ошибка (ε_{aab} не пишется как моном)
  (assert-true (ta-err? (lambda () (tensor-check-expr '(ta-eps3 (down a) (down a) (down b))))))
  (assert-equal (tensor-slot-equal? '(ta-eps3 (down a) (down b) (down c)) '(ta-eps3 (down b) (down c) (down a))) 1)
  (assert-equal (tensor-slot-equal? '(ta-eps3 (down a) (down b) (down c)) '(ta-eps3 (down b) (down a) (down c))) -1)
  (assert-equal (tensor-slot-equal? '(ta-eps3 (down a) (down b) (down c)) '(ta-eps3 (down c) (down b) (down a))) -1)
  ; полная антисимметрия по 3 слотам: группа с знаком — порядок 6
  (assert-equal (group-order (tensor-symmetry-group 'ta-eps3)) 6)
  (assert-true (ta-err? (lambda () (tensor-declare-eps 'ta-eps1 1)))))

; ---------- 3. симметрии ----------

(deftest "tensor-abstract: объявления симметрий — проверка аргументов"
  (assert-equal (tensor-declare 'ta-T2 2 '(symmetric 1 2)) 'ta-T2)
  (assert-true (ta-err? (lambda () (tensor-declare 'ta-bad 2 '(symmetric 1 3)))))
  (assert-true (ta-err? (lambda () (tensor-declare 'ta-bad 2 '(symmetric 1 1)))))
  (assert-true (ta-err? (lambda () (tensor-declare 'ta-bad 4 '(pair-symmetric (1 2) (2 3))))))
  (assert-true (ta-err? (lambda () (tensor-declare 'ta-bad 4 '(pair-symmetric (1 2) (3))))))
  (assert-true (ta-err? (lambda () (tensor-declare 'ta-bad 2 '(cyclic 1 2)))))
  (assert-true (ta-err? (lambda () (tensor-declare "ta-bad" 2))))
  (assert-true (ta-err? (lambda () (tensor-symmetry-group 'ta-undeclared)))))

(deftest "tensor-abstract: симметричный и антисимметричный тензор ранга 2 — группа слотов и знак"
  (tensor-declare 'ta-S 2 '(symmetric 1 2))
  (tensor-declare 'ta-A 2 '(antisymmetric 1 2))
  (assert-equal (group-order (tensor-symmetry-group 'ta-S)) 2)
  (assert-equal (group-order (tensor-symmetry-group 'ta-A)) 2)
  (assert-equal (tensor-slot-sign 'ta-S '(2 1)) 1)
  (assert-equal (tensor-slot-sign 'ta-A '(2 1)) -1)
  (assert-equal (tensor-slot-sign 'ta-A '(1 2)) 1)
  (assert-equal (tensor-slot-equal? '(ta-S (down a) (down b)) '(ta-S (down b) (down a))) 1)
  (assert-equal (tensor-slot-equal? '(ta-A (down a) (down b)) '(ta-A (down b) (down a))) -1)
  ; другая вариантность / другие индексы — не равны
  (assert-equal (tensor-slot-equal? '(ta-A (down a) (down b)) '(ta-A (down b) (up a))) #f)
  (assert-equal (tensor-slot-equal? '(ta-A (down a) (down b)) '(ta-A (down a) (down c))) #f)
  (assert-equal (tensor-slot-equal? '(ta-A (down a) (down b)) '(ta-S (down a) (down b))) #f)
  ; тензор без симметрий: только тождественная перестановка
  (tensor-declare 'ta-N 3)
  (assert-equal (group-order (tensor-symmetry-group 'ta-N)) 1)
  (assert-equal (tensor-slot-sign 'ta-N '(1 2 3)) 1)
  (assert-equal (tensor-slot-sign 'ta-N '(2 1 3)) #f))

(deftest "tensor-abstract: симметрия и антисимметрия вместе — тензор равен нулю ('zero)"
  (tensor-declare 'ta-Z 2 '(symmetric 1 2) '(antisymmetric 1 2))
  (assert-equal (tensor-slot-sign 'ta-Z '(1 2)) 'zero)
  (assert-equal (tensor-slot-sign 'ta-Z '(2 1)) 'zero))

(deftest "tensor-abstract: симметрия по части слотов тензора ранга 3 и 4 (symmetric 1 2 3, antisymmetric 2 3 4)"
  (tensor-declare 'ta-P 3 '(symmetric 1 2 3))
  (assert-equal (group-order (tensor-symmetry-group 'ta-P)) 6)
  (for-each (lambda (p) (assert-equal (tensor-slot-sign 'ta-P p) 1))
            '((1 2 3) (2 1 3) (3 2 1) (1 3 2) (2 3 1) (3 1 2)))
  (tensor-declare 'ta-Q 4 '(antisymmetric 2 3 4))
  (assert-equal (group-order (tensor-symmetry-group 'ta-Q)) 6)
  (assert-equal (tensor-slot-sign 'ta-Q '(1 3 2 4)) -1)
  (assert-equal (tensor-slot-sign 'ta-Q '(1 3 4 2)) 1)
  (assert-equal (tensor-slot-sign 'ta-Q '(2 1 3 4)) #f))

; все перестановки 1…n
(define (ta-perms l)
  (if (null? l)
      '(())
      (append-map (lambda (x) (map (lambda (p) (cons x p)) (ta-perms (filter (lambda (y) (not (equal? x y))) l)))) l)))

(deftest "tensor-abstract: Риман — группа порядка 8, 24 перестановки слотов: 4 со знаком +, 4 со знаком −, 16 не симметрии"
  (assert-equal (group-order (tensor-symmetry-group 'R)) 8)
  (let ((signs (map (lambda (p) (tensor-slot-sign 'R p)) (ta-perms '(1 2 3 4)))))
    (assert-equal (length signs) 24)
    (assert-equal (length (filter (lambda (s) (equal? s 1)) signs)) 4)
    (assert-equal (length (filter (lambda (s) (equal? s -1)) signs)) 4)
    (assert-equal (length (filter (lambda (s) (equal? s #f)) signs)) 16))
  ; конкретные знаки
  (assert-equal (tensor-slot-sign 'R '(1 2 3 4)) 1)
  (assert-equal (tensor-slot-sign 'R '(2 1 3 4)) -1)
  (assert-equal (tensor-slot-sign 'R '(1 2 4 3)) -1)
  (assert-equal (tensor-slot-sign 'R '(2 1 4 3)) 1)
  (assert-equal (tensor-slot-sign 'R '(3 4 1 2)) 1)
  (assert-equal (tensor-slot-sign 'R '(4 3 2 1)) 1)
  (assert-equal (tensor-slot-sign 'R '(3 4 2 1)) -1)
  (assert-equal (tensor-slot-sign 'R '(1 3 2 4)) #f)
  (assert-equal (tensor-slot-equal? '(R (down a) (down b) (down c) (down d)) '(R (down c) (down d) (down b) (down a))) -1)
  (assert-equal (tensor-slot-equal? '(R (down a) (down b) (down c) (down d)) '(R (down d) (down c) (down b) (down a))) 1)
  (assert-equal (tensor-slot-equal? '(R (down a) (down b) (down c) (down d)) '(R (down a) (down c) (down b) (down d))) #f)
  ; riemann-symmetry — то же, что у встроенного R
  (tensor-declare 'ta-R4 4 '(antisymmetric 1 2) '(antisymmetric 3 4) '(pair-symmetric (1 2) (3 4)))
  (assert-equal (map (lambda (p) (tensor-slot-sign 'ta-R4 p)) (ta-perms '(1 2 3 4)))
                (map (lambda (p) (tensor-slot-sign 'R p)) (ta-perms '(1 2 3 4))))
  (assert-equal (length riemann-symmetry) 3))

; ---------- 4. мост к компонентам ----------

(deftest "tensor-abstract: сфера S² — R^a_{bad} = Ric, скаляр R = 2, g^{bd}R^a_{bad} = Rs"
  (assert-true (ta-same? (tensor-components '(R (up a) (down b) (down a) (down d)) ta-s2 ta-s2x) (ricci ta-s2 ta-s2x)))
  (assert-true (ta-same? (tensor-components '(Ric (down b) (down d)) ta-s2 ta-s2x) (ricci ta-s2 ta-s2x)))
  (assert-equal (tensor-components '(Rs) ta-s2 ta-s2x) 2)
  (assert-equal (tensor-components '(* (g (up b) (up d)) (R (up a) (down b) (down a) (down d))) ta-s2 ta-s2x) 2)
  (assert-equal (tensor-components '(Ric (down a) (up a)) ta-s2 ta-s2x) 2)
  ; форма результата — тензор по свободным индексам
  (assert-equal (tensor-shape-list (tensor-components '(R (up a) (down b) (down c) (down d)) ta-s2 ta-s2x)) '(2 2 2 2))
  (assert-equal (tensor-shape-list (tensor-components '(* (g (up a) (up c)) (Ric (down c) (down b))) ta-s2 ta-s2x)) '(2 2)))

(deftest "tensor-abstract: подъём/опускание и упрощение согласованы с компонентами (S³)"
  (let* ((e1 '(Ric (up a) (down b)))
         (e2 '(* (g (up a) (up c)) (Ric (down c) (down b))))
         (e3 (tensor-simplify '(* (g (down a) (down m)) (g (up m) (up c)) (Ric (down c) (down b))))))
    (assert-true (ta-same? (tensor-components e1 ta-s3 ta-s3x) (tensor-components e2 ta-s3 ta-s3x)))
    (assert-true (ta-same? (tensor-components '(Ric (down a) (down b)) ta-s3 ta-s3x)
                           (tensor-components '(* (g (down a) (down m)) (g (up m) (up c)) (Ric (down c) (down b))) ta-s3 ta-s3x)))
    (assert-equal e3 '(Ric (down a) (down b))))
  ; δ и g с одним верхним, одним нижним индексом — единичная матрица
  (let ((d (tensor-components '(delta (up a) (down b)) ta-s3 ta-s3x))
        (g (tensor-components '(g (up a) (down b)) ta-s3 ta-s3x)))
    (assert-equal (ta-flat d) '(1 0 0 0 1 0 0 0 1))
    (assert-true (ta-same? d g)))
  ; след δ — размерность
  (assert-equal (tensor-components '(delta (up a) (down a)) ta-s3 ta-s3x) 3)
  ; Эйнштейн G_ab = Ric_ab − ½ R g_ab
  (assert-true (ta-same? (tensor-components '(G (down a) (down b)) ta-s3 ta-s3x)
                         (tensor-components '(+ (Ric (down a) (down b)) (* -1/2 (Rs) (g (down a) (down b)))) ta-s3 ta-s3x))))

; все четвёрки индексов 0…n−1
(define (ta-idx4 n)
  (let ((r (range n)))
    (append-map (lambda (a)
                  (append-map (lambda (b)
                                (append-map (lambda (c) (map (lambda (d) (list a b c d)) r)) r))
                              r))
                r)))

; компонента lo в точке i, слоты переставлены по p (образы слотов с 1)
(define (ta-perm-comp lo i p)
  (apply tref (cons lo (map (lambda (k) (nth i (- k 1))) p))))

; перестановка p — симметрия с знаком s на компонентах lo (s = #f — симметрией не является)
(define (ta-holds? lo p s idxs)
  (every? (lambda (i)
            (ta-zero? (list '+ (ta-perm-comp lo i p) (list '* -1 (if s s 1) (apply tref (cons lo i))))))
          idxs))

(deftest "tensor-abstract: симметрии Римана — на компонентах S³ все 24 перестановки слотов дают предсказанный знак"
  (let* ((lo (tensor-components '(* (g (down a) (down m)) (R (up m) (down b) (down c) (down d))) ta-s3 ta-s3x))
         (idxs (ta-idx4 3)))
    (for-each (lambda (p)
                (let ((s (tensor-slot-sign 'R p)))
                  (if s
                      (assert-true (ta-holds? lo p s idxs))
                      ; не симметрия: на сфере найдётся компонента с нарушением знака +
                      (assert-true (not (ta-holds? lo p #f idxs))))))
              (ta-perms '(1 2 3 4)))))

(deftest "tensor-abstract: Шварцшильд — R^a_{bad} = 0 (вакуум), Rs = 0, G_ab = 0; R_{trtr} ≠ 0"
  (let ((ric (tensor-components '(R (up a) (down b) (down a) (down d)) ta-sch ta-schx)))
    (assert-true (every? ta-zero? (ta-flat ric))))
  (assert-equal (tensor-components '(Rs) ta-sch ta-schx) 0)
  (assert-true (every? ta-zero? (ta-flat (tensor-components '(G (down a) (down b)) ta-sch ta-schx))))
  ; R_{abcd} через g: компонента (t r t r) = −2m/r³ — совпадает с riemann-lower
  (let ((lo (tensor-components '(* (g (down a) (down m)) (R (up m) (down b) (down c) (down d))) ta-sch ta-schx)))
    (assert-true (ta-same? lo (riemann-lower ta-sch ta-schx)))
    (assert-true (not (ta-zero? (tref lo 0 1 0 1))))))

(deftest "tensor-abstract: ошибки моста — неизвестный тензор, неверный вход"
  (tensor-declare 'ta-W 2)
  (assert-true (ta-err? (lambda () (tensor-components '(ta-W (down a) (down b)) ta-s2 ta-s2x))))
  (assert-true (ta-err? (lambda () (tensor-components '(Ric (down a) (down a) (down b)) ta-s2 ta-s2x))))
  ; метрика не по размерности координат
  (assert-true (ta-err? (lambda () (tensor-components '(Rs) ta-s2 '(th ph ch))))))
