; tensorabs.lisp — Шаг DG.3a: абстрактные тензорные выражения (индексы, немые индексы, метрика/δ/ε, симметрии слотов).
; Фундамент для канонизации (DG.3.3, Батлер — Португал); компонентный код — tensor.lisp / curvature.lisp.
;
; Представление
;   индекс — `(up a)` / `(down a)` (вариантность + имя-символ); тензор-терм — `(T idx …)`: голова — объявленное имя
;   (tensor-declare), аргументы — индексы; выражение — обычные `+`, `-`, `*` (числа и скаляры — коэффициенты) поверх термов:
;   `(* 2 (R (up a) (down b) (down a) (down d)))`. Построенное через `list`, а не через арифметику Lisp (она упрощает и сортирует).
;   Встроенные объявления: g (метрика, симметричная), delta (δ^a_b: верхний + нижний), Ric, G (Эйнштейн), Rs (скаляр, ранг 0),
;   R (R^a_{bcd}, riemann-symmetry); ε — tensor-declare-eps имя n (антисимметричный ранга n, размерность n).
; Свободный индекс — имя ровно один раз в мономе; немой — ровно два раза с разной вариантностью (верх + низ); иное — ошибка.
;   Слагаемые суммы имеют одинаковый набор свободных индексов (с вариантностью).
;
; Симметрии слотов (нумерация слотов с 1): (symmetric i j …), (antisymmetric i j …), (pair-symmetric (i j) (k l)) — обмен
;   пар слотов i↔k, j↔l. Группа слотов — группа `group.lisp` на n+2 точках: точки 1…n — слоты, точки n+1, n+2 — «знаковая пара»
;   (соглашение xPerm): образующая со знаком − меняет точки n+1 ↔ n+2, со знаком + — оставляет их. Знак — гомоморфизм в ±1:
;   «переставляет ли элемент знаковую пару». Соотношение: T(x₁…xₙ) = s · T(x_{π(1)}…x_{π(n)}) ⇔ элемент (π, s) лежит в группе.
;   Циклическое тождество Бьянки (R_{a[bcd]} = 0) — не перестановочная симметрия, здесь не кодируется (DG.3.3).

(module tensorabs
  (export tensor-declare tensor-declare-eps riemann-symmetry
          tensor-check-expr tensor-valid? tensor-free-indices tensor-dummies tensor-rename-dummies
          tensor-raise tensor-lower tensor-simplify
          tensor-symmetry-group tensor-slot-sign tensor-slot-equal?
          tensor-canon tensor-canon-sum
          tensor-components))

; ---------- индексы ----------

(define (tn-idx? x)
  (and (pair? x) (list? x) (= (length x) 2)
       (or (equal? (car x) 'up) (equal? (car x) 'down))
       (symbol? (cadr x))))
(define (tn-var i) (car i))
(define (tn-name i) (cadr i))
(define (tn-opp v) (if (equal? v 'up) 'down 'up))

(define (tn-uniq l)
  (let loop ((l l) (acc '()))
    (cond ((null? l) (reverse acc))
          ((member? (car l) acc) (loop (cdr l) acc))
          (else (loop (cdr l) (cons (car l) acc))))))

(define (tn-pos x l)
  (let loop ((l l) (i 0))
    (cond ((null? l) #f)
          ((equal? (car l) x) i)
          (else (loop (cdr l) (+ i 1))))))

; ---------- объявления ----------

(define tn-decls (make-hash))
(define (tn-decl name) (if (symbol? name) (hash-ref tn-decls name #f) #f))
(define (tn-need-decl name)
  (let ((d (tn-decl name)))
    (if d d (error "tensor: тензор не объявлен (tensor-declare)" name))))

(define riemann-symmetry '((antisymmetric 1 2) (antisymmetric 3 4) (pair-symmetric (1 2) (3 4))))

(define (tn-slots-ok? rank slots)
  (and (list? slots)
       (every? (lambda (s) (and (integer? s) (>= s 1) (<= s rank))) slots)
       (= (length slots) (length (tn-uniq slots)))))

(define (tn-check-spec name rank spec)
  (let ((kind (if (pair? spec) (car spec) #f)))
    (cond ((or (equal? kind 'symmetric) (equal? kind 'antisymmetric))
           (if (not (and (>= (length (cdr spec)) 2) (tn-slots-ok? rank (cdr spec))))
               (error "tensor-declare: слоты симметрии — не менее двух различных номеров от 1 до ранга" name spec)
               #t))
          ((equal? kind 'pair-symmetric)
           (if (not (and (= (length spec) 3) (tn-slots-ok? rank (append (cadr spec) (caddr spec)))
                         (= (length (cadr spec)) (length (caddr spec))) (> (length (cadr spec)) 0)))
               (error "tensor-declare: (pair-symmetric (i …) (k …)) — два непересекающихся списка слотов одной длины" name spec)
               #t))
          (else (error "tensor-declare: симметрия — symmetric, antisymmetric или pair-symmetric" name spec)))))

; (tensor-declare имя ранг спец…) → имя; повторное объявление заменяет прежнее
(define (tensor-declare name rank &rest specs)
  (if (not (and (symbol? name) (integer? rank) (>= rank 0)))
      (error "tensor-declare: имя — символ, ранг — целое ≥ 0" name rank)
      #t)
  (for-each (lambda (s) (tn-check-spec name rank s)) specs)
  (hash-set! tn-decls name (list rank specs))
  name)

; ε: антисимметричный по всем n слотам, размерность n
(define (tensor-declare-eps name n)
  (if (< n 2)
      (error "tensor-declare-eps: размерность не меньше 2" n)
      (tensor-declare name n (cons 'antisymmetric (map (lambda (i) (+ i 1)) (range n))))))

(tensor-declare 'g 2 '(symmetric 1 2))
(tensor-declare 'delta 2)
(tensor-declare 'Ric 2 '(symmetric 1 2))
(tensor-declare 'G 2 '(symmetric 1 2))
(tensor-declare 'Rs 0)
(apply tensor-declare (append (list 'R 4) riemann-symmetry))

; ---------- разбор выражений: свободные и немые индексы ----------

; occ — список индексов монома → (свободные немые-имена) в порядке первого появления; ошибки — понятным текстом
(define (tn-resolve occ)
  (let ((names (tn-uniq (map tn-name occ))))
    (let loop ((ns names) (fr '()) (du '()))
      (if (null? ns)
          (list (reverse fr) (reverse du))
          (let* ((n (car ns))
                 (os (filter (lambda (i) (equal? (tn-name i) n)) occ))
                 (c (length os)))
            (cond ((= c 1) (loop (cdr ns) (cons (car os) fr) du))
                  ((and (= c 2) (not (equal? (tn-var (car os)) (tn-var (cadr os)))))
                   (loop (cdr ns) fr (cons n du)))
                  ((= c 2)
                   (error (string-append "tensor: индекс " (to-string n) " встречается дважды с одинаковой вариантностью ("
                                         (to-string (tn-var (car os))) "): свёртка — только верх + низ")))
                  (else
                   (error (string-append "tensor: индекс " (to-string n) " встречается " (to-string c)
                                         " раз в одном мономе: допустимо один (свободный) или два (верх + низ)")))))))))

(define (tn-idx-args? e) (any? tn-idx? (cdr e)))

(define (tn-analyze-term e)
  (let ((d (tn-decl (car e))) (args (cdr e)))
    (cond ((not (every? tn-idx? args))
           (error "tensor: аргументы тензора — индексы (up a) / (down a)" e))
          ((not (= (length args) (car d)))
           (error (string-append "tensor: у тензора " (to-string (car e)) " ранг " (to-string (car d))
                                 ", получено индексов " (to-string (length args)))))
          ((and (equal? (car e) 'delta) (equal? (tn-var (car args)) (tn-var (cadr args))))
           (error "tensor: delta — верхний и нижний индекс (δ^a_b); одинаковые — это g" e))
          (else (tn-resolve args)))))

(define (tn-same-set? a b)
  (and (= (length a) (length b)) (every? (lambda (i) (member? i b)) a)))

(define (tn-analyze-sum terms)
  (let* ((as (map tn-analyze terms)) (f0 (car (car as))))
    (for-each (lambda (a)
                (if (not (tn-same-set? f0 (car a)))
                    (error (string-append "tensor: слагаемые с разными свободными индексами: "
                                          (to-string f0) " и " (to-string (car a))))
                    #t))
              (cdr as))
    (list f0 (append-map cadr as))))

; → (свободные немые) для выражения; немые — все по уровням (для суммы — объединение)
(define (tn-analyze e)
  (cond ((not (pair? e)) (list '() '()))
        ((tn-decl (car e)) (tn-analyze-term e))
        ((and (symbol? (car e)) (tn-idx-args? e))
         (error "tensor: тензор не объявлен (tensor-declare)" (car e)))
        ((equal? (car e) '+) (tn-analyze-sum (cdr e)))
        ((equal? (car e) '-) (if (null? (cddr e)) (tn-analyze (cadr e)) (tn-analyze-sum (cdr e))))
        ((equal? (car e) '*)
         (let* ((as (map tn-analyze (cdr e))) (r (tn-resolve (append-map car as))))
           (list (car r) (append (cadr r) (append-map cadr as)))))
        (else
         (for-each (lambda (a)
                     (if (not (null? (car (tn-analyze a))))
                         (error "tensor: аргумент скалярной функции имеет свободные индексы" e)
                         #t))
                   (cdr e))
         (list '() '()))))

(define (tensor-check-expr e) (tn-analyze e) #t)
(define (tensor-valid? e) (try (begin (tn-analyze e) #t) (lambda (er) #f)))
(define (tensor-free-indices e) (car (tn-analyze e)))
(define (tensor-dummies e) (tn-uniq (cadr (tn-analyze e))))

; ---------- переименование немых ----------

; все индексы монома в порядке записи; скобки-суммы внутри произведения не поддерживаются
(define (tn-occ-list e)
  (cond ((not (pair? e)) '())
        ((tn-decl (car e)) (cdr e))
        ((equal? (car e) '*)
         (append-map (lambda (f)
                       (if (and (pair? f) (member? (car f) '(+ -)))
                           (error "tensor-rename-dummies: раскройте скобки (сумма внутри произведения)" e)
                           (tn-occ-list f)))
                     (cdr e)))
        (else '())))

(define (tn-map-idx e f)
  (cond ((not (pair? e)) e)
        ((tn-decl (car e)) (cons (car e) (map f (cdr e))))
        ((member? (car e) '(+ - *)) (cons (car e) (map (lambda (x) (tn-map-idx x f)) (cdr e))))
        (else e)))

(define (tn-gen-name k used)
  (let ((s (string->symbol (string-append "d" (to-string k)))))
    (if (member? s used) (tn-gen-name (+ k 1) used) s)))

(define (tn-rename-term t free-names)
  (if (and (pair? t) (member? (car t) '(+ -)))
      (cons (car t) (map (lambda (x) (tn-rename-term x free-names)) (cdr t)))
      (let* ((occ (tn-occ-list t))
             (dums (cadr (tn-resolve occ)))
             (order (filter (lambda (n) (member? n dums)) (tn-uniq (map tn-name occ)))))
        (let loop ((ds order) (k 1) (m '()))
          (if (null? ds)
              (tn-map-idx t (lambda (i) (let ((p (assoc (tn-name i) m))) (if p (list (tn-var i) (cdr p)) i))))
              (let ((nm (tn-gen-name k free-names)))
                (loop (cdr ds) (+ k 1) (cons (cons (car ds) nm) m))))))))

; каноническая нумерация немых: d1, d2, … по порядку первого появления в мономе (нумерация — заново в каждом слагаемом);
; имена, занятые свободными индексами, пропускаются
(define (tensor-rename-dummies e)
  (let ((free-names (map tn-name (car (tn-analyze e)))))
    (tn-rename-term e free-names)))

; ---------- подъём / опускание, g и δ ----------

(define (tn-fresh-name used)
  (let loop ((k 1))
    (let ((s (string->symbol (string-append "m" (to-string k)))))
      (if (member? s used) (loop (+ k 1)) s))))

(define (tn-replace l k v) (append (take l k) (cons v (drop l (+ k 1)))))

; слот k (с 1) терма меняет вариантность: T_{…a…} → g^{am} T_{…m…}
(define (tn-move-slot term k want who)
  (tn-analyze term)
  (if (not (and (pair? term) (tn-decl (car term))))
      (error (string-append who ": ожидается тензор-терм") term)
      #t)
  (let* ((args (cdr term)))
    (if (not (and (integer? k) (>= k 1) (<= k (length args))))
        (error (string-append who ": номер слота вне диапазона") k)
        #t)
    (let* ((i (nth args (- k 1))) (m (tn-fresh-name (map tn-name args))))
      (if (not (equal? (tn-var i) (tn-opp want)))
          (error (string-append who ": индекс уже имеет нужную вариантность") i)
          #t)
      (list '* (list 'g (list want (tn-name i)) (list want m))
            (cons (car term) (tn-replace args (- k 1) (list (tn-var i) m)))))))

; (tensor-raise терм k): индекс слота k (нижний) → верхний свёрткой с g^{..}; (tensor-lower терм k) — наоборот
(define (tensor-raise term k) (tn-move-slot term k 'up "tensor-raise"))
(define (tensor-lower term k) (tn-move-slot term k 'down "tensor-lower"))

(define (tn-flatten fs)
  (append-map (lambda (f) (if (and (pair? f) (equal? (car f) '*)) (tn-flatten (cdr f)) (list f))) fs))

(define (tn-fnames f) (map tn-name (car (tn-analyze f))))

(define (tn-metric-like? f) (and (pair? f) (or (equal? (car f) 'g) (equal? (car f) 'delta))))

(define (tn-remove-at l k) (append (take l k) (drop l (+ k 1))))

; один шаг упрощения: свёртка g/δ с соседним множителем (множитель получает другой индекс g/δ) либо след → размерность;
; #f, если правил нет
(define (tn-simp-step fs dim)
  (let loop ((i 0))
    (if (>= i (length fs))
        #f
        (let ((f (nth fs i)))
          (if (not (tn-metric-like? f))
              (loop (+ i 1))
              (let* ((a1 (cadr f)) (a2 (caddr f)))
                (cond
                  ((equal? (tn-name a1) (tn-name a2))
                   (if dim
                       (append (tn-remove-at fs i) (list dim))
                       (loop (+ i 1))))
                  (else
                   (let try-slot ((slots (list (list a1 a2) (list a2 a1))))
                     (if (null? slots)
                         (loop (+ i 1))
                         (let* ((s (car (car slots))) (other (cadr (car slots))) (b (tn-name s))
                                (j (let find ((k 0))
                                     (cond ((>= k (length fs)) #f)
                                           ((and (not (= k i)) (member? b (tn-fnames (nth fs k)))) k)
                                           (else (find (+ k 1)))))))
                           (if j
                               (tn-replace (tn-remove-at fs i) (if (> j i) (- j 1) j)
                                           (tn-map-idx (nth fs j) (lambda (x) (if (equal? (tn-name x) b) other x))))
                               (try-slot (cdr slots))))))))))))))

; g с верхним и нижним индексом → δ (верхний первым); δ — верхний первым
(define (tn-normalize-metric f)
  (cond ((and (pair? f) (equal? (car f) 'g) (not (equal? (tn-var (cadr f)) (tn-var (caddr f)))))
         (tn-normalize-delta (list 'delta (cadr f) (caddr f))))
        ((and (pair? f) (equal? (car f) 'delta)) (tn-normalize-delta f))
        (else f)))
(define (tn-normalize-delta f)
  (if (equal? (tn-var (cadr f)) 'up) f (list 'delta (caddr f) (cadr f))))

(define (tn-mk-product fs)
  (let* ((nums (filter number? fs)) (others (filter (lambda (f) (not (number? f))) fs))
         (c (foldl * 1 nums)))
    (cond ((= c 0) 0)
          ((null? others) c)
          ((and (= c 1) (null? (cdr others))) (car others))
          ((= c 1) (cons '* others))
          (else (cons '* (cons c others))))))

(define (tn-simp-expr e dim)
  (cond ((not (pair? e)) e)
        ((member? (car e) '(+ -)) (cons (car e) (map (lambda (x) (tn-simp-expr x dim)) (cdr e))))
        ((or (equal? (car e) '*) (tn-decl (car e)))
         (let loop ((fs (if (equal? (car e) '*) (tn-flatten (cdr e)) (list e))))
           (let ((r (tn-simp-step fs dim)))
             (if r (loop r) (tn-mk-product (map tn-normalize-metric fs))))))
        (else e)))

; (tensor-simplify выражение [размерность]): g^a_b → δ^a_b; свёртка g и δ с множителем (g_{ab} T^{b…} → T_a…,
; δ^a_b T^{b…} → T^{a…}); g_{ab} g^{bc} → δ_a^c; след δ^a_a, g^a_a → размерность (если задана)
(define (tensor-simplify e &rest opt)
  (tn-analyze e)
  (tn-simp-expr e (if (null? opt) #f (car opt))))

; ---------- симметрии слотов ----------

; перестановка степени rank+2: образы слотов (0-based список), затем знаковая пара (поменяна, если neg?)
(define (tn-mkperm rank imgs neg?)
  (list->vector (append imgs (if neg? (list (+ rank 1) rank) (list rank (+ rank 1))))))

(define (tn-swap-imgs rank pairs)
  (let ((v (list->vector (range rank))))
    (for-each (lambda (p)
                (vset! v (- (car p) 1) (- (cdr p) 1))
                (vset! v (- (cdr p) 1) (- (car p) 1)))
              pairs)
    (vector->list v)))

(define (tn-spec-gens rank spec)
  (let ((kind (car spec)))
    (cond ((or (equal? kind 'symmetric) (equal? kind 'antisymmetric))
           (let ((slots (cdr spec)) (neg (equal? kind 'antisymmetric)))
             (map (lambda (k)
                    (tn-mkperm rank (tn-swap-imgs rank (list (cons (nth slots k) (nth slots (+ k 1))))) neg))
                  (range (- (length slots) 1)))))
          (else
           (list (tn-mkperm rank (tn-swap-imgs rank (map2 cons (cadr spec) (caddr spec))) #f))))))

; (tensor-symmetry-group имя) → группа group.lisp (образующие, степень ранг+2) — слоты + знаковая пара
(define (tensor-symmetry-group name)
  (let ((d (tn-need-decl name)))
    (list (append-map (lambda (s) (tn-spec-gens (car d) s)) (cadr d)) (+ (car d) 2))))

; (tensor-slot-sign имя π): π — список образов слотов (с 1); T(x₁…xₙ) = s·T(x_π(1)…x_π(n)): 1, −1,
; 'zero (оба знака — тензор равен нулю), #f (перестановка не есть симметрия)
(define (tensor-slot-sign name perm)
  (let* ((d (tn-need-decl name)) (rank (car d)))
    (if (not (and (list? perm) (= (length perm) rank) (tn-slots-ok? rank perm)))
        (error "tensor-slot-sign: перестановка — список образов слотов 1…ранг" perm)
        #t)
    (let* ((G (tensor-symmetry-group name)) (imgs (map (lambda (x) (- x 1)) perm))
           (plus (group-member? G (tn-mkperm rank imgs #f)))
           (minus (group-member? G (tn-mkperm rank imgs #t))))
      (cond ((and plus minus) 'zero) (plus 1) (minus -1) (else #f)))))

; два терма одного тензора без немых/повторных индексов: t2 = s·t1 по симметрии слотов → s (1, −1, 'zero), иначе #f
(define (tensor-slot-equal? t1 t2)
  (tn-analyze t1)
  (tn-analyze t2)
  (if (not (and (pair? t1) (pair? t2) (equal? (car t1) (car t2)) (tn-decl (car t1))))
      #f
      (let ((a1 (cdr t1)) (a2 (cdr t2)))
        (if (not (= (length (tn-uniq (map tn-name a1))) (length a1)))
            (error "tensor-slot-equal?: терм с повторными индексами — только монома без немых" t1)
            #t)
        (let ((js (map (lambda (i) (tn-pos i a1)) a2)))
          (if (or (not (= (length a1) (length a2))) (any? (lambda (j) (not j)) js))
              #f
              (tensor-slot-sign (car t1) (map (lambda (j) (+ j 1)) js)))))))

; ---------- канонизация мономов без немых индексов (DG.3.3a) ----------
;
; Алгоритм (Батлер, «Fundamental Algorithms for Permutation Groups»; Португал, «An algorithm to simplify tensor
; expressions», Comput. Phys. Commun. 115 (1998)): слоты всех множителей монома — точки 0…N−1, точки N, N+1 — знаковая
; пара. Группа монома: симметрии слотов каждого множителя (со знаком) и перестановки блоков одинаковых множителей
; (знак +: тензоры коммутируют), всё — на N+2 точках. Моном — расстановка a индексов по слотам; T(a) = s(π)·T(a∘π)
; для (π, ·) из группы, s(π) = −1, если π меняет знаковую пару. Канон — лексикографически наименьшая a∘π.
; Поиск по цепочке стабилизаторов с возрастающей базой b₁ < b₂ < … (group-bsgs-ordered): на уровне i точка b_i
; получает образ δ из орбиты — берём δ с наименьшим индексом a[δ]; π = h·u_δ (h фиксирует b_i), a ← a∘u_δ,
; знак умножается на знак u_δ. Точки между базовыми определяются выбранными образами. Уровни с базовой точкой ≥ N
; (элемент, фиксирующий все слоты и меняющий знаковую пару) означают T = −T, то есть 0.
; Порядок индексов: по имени (string<? от имени символа), затем (up …) раньше (down …). Порядок множителей: по имени
; головы (устойчиво); равные головы упорядочивает сам поиск. Немые индексы — ниже (двойной смежный класс, DG.3.3b);
; без немых буквы — только свободные, поиск совпадает с поиском DG.3.3a.

(define (tn-lbl<? x y)
  (let ((nx (to-string (tn-name x))) (ny (to-string (tn-name y))))
    (cond ((string<? nx ny) #t)
          ((string<? ny nx) #f)
          (else (and (equal? (tn-var x) 'up) (equal? (tn-var y) 'down))))))

; образующая тензора (вектор степени rank+2) → образующая монома на N+2 точках, блок слотов с позиции off
(define (tn-embed-gen g rank off n)
  (let ((v (list->vector (range (+ n 2)))))
    (for-each (lambda (i) (vset! v (+ off i) (+ off (vref g i)))) (range rank))
    (if (not (= (vref g rank) rank))
        (begin (vset! v n (+ n 1)) (vset! v (+ n 1) n))
        #t)
    v))

; обмен соседних блоков одинаковых множителей: ранг r, блоки с позиций off и off+r
(define (tn-block-swap r off n)
  (let ((v (list->vector (range (+ n 2)))))
    (for-each (lambda (i)
                (vset! v (+ off i) (+ off r i))
                (vset! v (+ off r i) (+ off i)))
              (range r))
    v))

(define (tn-mono-gens terms n)
  (let loop ((ts terms) (off 0) (acc '()) (prev #f))
    (if (null? ts)
        (reverse acc)
        (let* ((t (car ts)) (r (length (cdr t)))
               (own (map (lambda (g) (tn-embed-gen g r off n)) (car (tensor-symmetry-group (car t)))))
               (swp (if (and prev (equal? (car prev) (car t)) (> r 0))
                        (list (tn-block-swap r (- off r) n))
                        '())))
          (loop (cdr ts) (+ off r) (append swp (reverse own) acc) t)))))

(define tn-bsgs-cache (make-hash))

; цепочка стабилизаторов для набора множителей; ключ включает объявления (повторное объявление меняет группу)
(define (tn-mono-bsgs terms n)
  (let ((key (map (lambda (t) (cons (car t) (tn-decl (car t)))) terms)))
    (let ((b (hash-ref tn-bsgs-cache key #f)))
      (if b
          b
          (let ((r (group-bsgs-ordered (tn-mono-gens terms n) (+ n 2))))
            (hash-set! tn-bsgs-cache key r)
            r)))))

; ---------- немые индексы: двойной смежный класс S·g·D (DG.3.3b) ----------
;
; Немые пары — «цвета» слотов: D = перестановки имён немых пар и обмен верх/низ внутри пары (метрика g встроена, поэтому
; T^a S_a = T_a S^a). Нормальная форма расстановки (слово): свободный индекс — буква (0 имя вариантность); немая пара при
; просмотре слева направо: первое появление — (2), второе — ссылка (1 k), k — номер пары по порядку первых появлений.
; Слово не зависит от имён и вариантности немых, то есть оно — функция класса по D. Порядок букв: свободные < ссылки < новые.
; Канон = слово, минимальное по орбите S (знак — по знаковой паре). Поиск — по цепочке стабилизаторов (Португал: на каждом
; уровне базы отсекаются образы с большей буквой): буква в базовой точке p зависит только от образа δ (позиции левее p
; неподвижны) — ссылка, если партнёр δ левее p; все «новые» буквы равны, поэтому ветвимся только по ним. Одно слово
; с обоими знаками — моном равен нулю.

(define (tn-free-letter c) (list 0 (to-string (tn-name c)) (if (equal? (tn-var c) 'up) 0 1)))

(define (tn-letter<? x y)
  (cond ((< (car x) (car y)) #t)
        ((> (car x) (car y)) #f)
        ((= (car x) 0) (cond ((string<? (cadr x) (cadr y)) #t)
                             ((string<? (cadr y) (cadr x)) #f)
                             (else (< (caddr x) (caddr y)))))
        ((= (car x) 1) (< (cadr x) (cadr y)))
        (else #f)))

(define (tn-word<? w1 w2)
  (cond ((null? w1) #f)
        ((tn-letter<? (car w1) (car w2)) #t)
        ((tn-letter<? (car w2) (car w1)) #f)
        (else (tn-word<? (cdr w1) (cdr w2)))))

; немые имена в порядке первого появления среди позиций 0…p−1
(define (tn-seen a p free)
  (let loop ((j 0) (seen '()))
    (if (>= j p)
        seen
        (let ((nm (tn-name (vref a j))))
          (loop (+ j 1) (if (or (member? nm free) (member? nm seen)) seen (append seen (list nm))))))))

(define (tn-cand-letter c seen free)
  (let ((nm (tn-name c)))
    (if (member? nm free)
        (tn-free-letter c)
        (let ((k (tn-pos nm seen))) (if k (list 1 k) (list 2))))))

(define (tn-word a n free)
  (let loop ((j 0) (seen '()) (acc '()))
    (if (= j n)
        (reverse acc)
        (let* ((c (vref a j)) (nm (tn-name c)))
          (if (member? nm free)
              (loop (+ j 1) seen (cons (tn-free-letter c) acc))
              (let ((k (tn-pos nm seen)))
                (if k
                    (loop (+ j 1) seen (cons (list 1 k) acc))
                    (loop (+ j 1) (append seen (list nm)) (cons (list 2) acc)))))))))

; best — вектор (слово расстановка знак нуль?)
(define (tn-bump! best w a sign)
  (let ((bw (vref best 0)))
    (cond ((not bw) (vset! best 0 w) (vset! best 1 a) (vset! best 2 sign) (vset! best 3 #f))
          ((tn-word<? w bw) (vset! best 0 w) (vset! best 1 a) (vset! best 2 sign) (vset! best 3 #f))
          ((and (equal? w bw) (not (= sign (vref best 2)))) (vset! best 3 #t))
          (else #t))))

(define (tn-dfs levels a sign n free best)
  (if (null? levels)
      (tn-bump! best (tn-word a n free) a sign)
      (let* ((lv (car levels)) (p (- (nth lv 0) 1))
             (seen (tn-seen a p free)) (trans (nth lv 3))
             (letters (map (lambda (d) (cons d (tn-cand-letter (vref a d) seen free))) (nth lv 2)))
             (mn (foldl (lambda (m x) (if (tn-letter<? (cdr x) m) (cdr x) m)) (cdr (car letters)) (cdr letters))))
        (for-each (lambda (x)
                    (if (equal? (cdr x) mn)
                        (let ((u (hash-ref trans (car x))))
                          (tn-dfs (cdr levels) (list->vector (map (lambda (j) (vref a (vref u j))) (range n)))
                                  (if (= (vref u n) n) sign (- sign)) n free best))
                        #t))
                  letters))))

; немые — d1, d2, … по порядку первого появления (имена свободных пропускаются); первое появление — нижний, второе — верхний
(define (tn-label-dummies al free)
  (let loop ((l al) (m '()) (used free) (k 1) (acc '()))
    (if (null? l)
        (reverse acc)
        (let* ((c (car l)) (nm (tn-name c)))
          (cond ((member? nm free) (loop (cdr l) m used k (cons c acc)))
                ((assoc nm m) (loop (cdr l) m used k (cons (list 'up (cdr (assoc nm m))) acc)))
                (else (let ((s (tn-gen-name k used)))
                        (loop (cdr l) (cons (cons nm s) m) (cons s used) (+ k 1) (cons (list 'down s) acc)))))))))

; множители монома (термы с индексами, отсортированы по голове), free — имена свободных → (знак термы) или 0
(define (tn-canon-mono terms free)
  (let* ((n (foldl + 0 (map (lambda (t) (length (cdr t))) terms)))
         (levels (cadr (tn-mono-bsgs terms n))))
    (if (any? (lambda (lv) (>= (- (nth lv 0) 1) n)) levels)
        0
        (let ((best (make-vector 4 #f)))
          (tn-dfs levels (list->vector (append-map cdr terms)) 1 n free best)
          (if (vref best 3)
              0
              (let ((al (tn-label-dummies (vector->list (vref best 1)) free)))
                (let rebuild ((ts terms) (l al) (acc '()))
                  (if (null? ts)
                      (list (vref best 2) (reverse acc))
                      (let ((r (length (cdr (car ts)))))
                        (rebuild (cdr ts) (drop l r)
                                 (cons (tn-normalize-metric (cons (car (car ts)) (take l r))) acc)))))))))))

; свёртка внутри одного тензора: R^a_{bac} → Ric_{bc} (знак — по симметриям слотов; пара в антисимметричной паре → 0),
; Ric^a_a → Rs; прочие — #f (их свёртку учитывает двойной класс: например, антисимметричный тензор → 0)
(define (tn-dup-pair args)
  (let ((names (map tn-name args)) (n (length args)))
    (let loop ((i 0))
      (if (>= i n)
          #f
          (let ((j (let f ((j (+ i 1)))
                     (cond ((>= j n) #f) ((equal? (nth names j) (nth names i)) j) (else (f (+ j 1)))))))
            (if j (list i j) (loop (+ i 1))))))))

(define (tn-sc-term t)
  (let ((p (if (member? (car t) '(R Ric)) (tn-dup-pair (cdr t)) #f)) (args (cdr t)))
    (cond ((not p) #f)
          ((equal? (car t) 'Ric) (list 1 (list 'Rs)))
          (else
           (let* ((i (car p)) (j (cadr p))
                  (rest (filter (lambda (k) (and (not (= k i)) (not (= k j)))) (range 4)))
                  (k (car rest)) (l (cadr rest)))
             (let loop ((as (list (list i k j l) (list i l j k) (list j k i l) (list j l i k))))
               (if (null? as)
                   0
                   (let ((s (tensor-slot-sign 'R (map (lambda (x) (+ x 1)) (car as)))))
                     (cond ((equal? s 'zero) 0)
                           (s (list s (list 'Ric (nth args k) (nth args l))))
                           (else (loop (cdr as))))))))))))

(define (tn-simp-all fs)
  (let ((r (tn-simp-step fs #f)))
    (if r (tn-simp-all r) (map tn-normalize-metric fs))))

; множители → (знак термы) | 0: свёртки с g/δ, затем свёртки внутри R и Ric — до неподвижной точки
(define (tn-reduce terms)
  (let loop ((ts (tn-simp-all terms)) (sign 1))
    (let ((hit (let find ((i 0))
                 (if (>= i (length ts))
                     #f
                     (let ((r (tn-sc-term (nth ts i))))
                       (if r (list i r) (find (+ i 1))))))))
      (cond ((not hit) (list sign ts))
            ((equal? (cadr hit) 0) 0)
            (else (loop (tn-simp-all (tn-replace ts (car hit) (cadr (cadr hit)))) (* sign (car (cadr hit)))))))))

; выражение → список мономов ((коэффициенты…) . (тензор-термы…)); скобки раскрываются
(define (tn-monos e)
  (cond ((not (pair? e)) (list (cons (list e) '())))
        ((tn-decl (car e)) (list (cons '() (list e))))
        ((equal? (car e) '+) (append-map tn-monos (cdr e)))
        ((equal? (car e) '-)
         (if (null? (cddr e))
             (map (lambda (m) (cons (cons -1 (car m)) (cdr m))) (tn-monos (cadr e)))
             (append (tn-monos (cadr e))
                     (append-map (lambda (x) (map (lambda (m) (cons (cons -1 (car m)) (cdr m))) (tn-monos x))) (cddr e)))))
        ((equal? (car e) '*)
         (foldl (lambda (acc f)
                  (let ((fs (tn-monos f)))
                    (append-map (lambda (m1) (map (lambda (m2) (cons (append (car m1) (car m2)) (append (cdr m1) (cdr m2)))) fs))
                                acc)))
                (list (cons '() '()))
                (cdr e)))
        (else (list (cons (list e) '())))))

(define (tn-coef cl) (if (null? cl) 1 (simplify (cons '* cl))))

(define (tn-head<? a b) (string<? (to-string (car a)) (to-string (car b))))

; моном → (коэффициент термы) | 0
(define (tn-canon-term m)
  (let ((r0 (tn-reduce (cdr m))))
    (if (equal? r0 0)
        0
        (let* ((terms (sort (cadr r0) tn-head<?))
               (free (map tn-name (car (tn-resolve (append-map cdr terms)))))
               (c (tn-canon-mono terms free)))
          (if (equal? c 0)
              0
              (list (tn-coef (cons (* (car r0) (car c)) (car m))) (cadr c)))))))

(define (tn-build-term c terms)
  (cond ((null? terms) c)
        ((equal? c 1) (if (null? (cdr terms)) (car terms) (cons '* terms)))
        ((and (pair? c) (equal? (car c) '*)) (cons '* (append (cdr c) terms)))
        (else (cons '* (cons c terms)))))

; (tensor-canon-sum e): канонизация каждого слагаемого (e раскрывается в сумму мономов) и сбор подобных;
; коэффициенты — обычные выражения без индексов (simplify); 0, если всё сократилось
(define (tensor-canon-sum e)
  (tn-analyze e)
  (let ((acc (make-hash)) (keys '()))
    (for-each (lambda (m)
                (let ((c (tn-canon-term m)))
                  (if (not (equal? c 0))
                      (let ((old (hash-ref acc (cadr c) #f)))
                        (if old
                            (hash-set! acc (cadr c) (cons (car c) old))
                            (begin (set! keys (cons (cadr c) keys))
                                   (hash-set! acc (cadr c) (list (car c)))))))))
              (tn-monos e))
    (let* ((items (filter (lambda (p) (not (equal? (cdr p) 0)))
                          (map (lambda (k) (cons k (simplify (cons '+ (reverse (hash-ref acc k)))))) keys)))
           (sorted (sort items (lambda (p q) (string<? (to-string (car p)) (to-string (car q))))))
           (res (map (lambda (p) (tn-build-term (cdr p) (car p))) sorted)))
      (cond ((null? res) 0)
            ((null? (cdr res)) (car res))
            (else (cons '+ res))))))

; (tensor-canon m): канон монома (число·тензоры без немых); сумма — через tensor-canon-sum
(define (tensor-canon m)
  (let ((ms (tn-monos m)))
    (if (not (null? (cdr ms)))
        (error "tensor-canon: ожидается моном; для суммы — tensor-canon-sum" m)
        (tensor-canon-sum m))))

; ---------- мост к компонентам ----------

(define (tn-canon name)
  (cond ((equal? name 'R) '(up down down down))
        ((member? name '(Ric G g)) '(down down))
        ((equal? name 'Rs) '())
        ((equal? name 'delta) '(up down))
        (else (error "tensor-components: для тензора нет компонент (есть g, delta, R, Ric, G, Rs)" name))))

(define (tn-first-diff a b)
  (let loop ((i 0) (a a) (b b))
    (cond ((null? a) #f)
          ((equal? (car a) (car b)) (loop (+ i 1) (cdr a) (cdr b)))
          (else i))))

; ctx — (метрика обратная координаты n база кеш)
(define (tn-base-tensor name ctx)
  (let ((base (nth ctx 5)))
    (let ((v (hash-ref base name #f)))
      (if v
          v
          (let ((x (cond ((equal? name 'R) (riemann (nth ctx 0) (nth ctx 2)))
                         ((equal? name 'Ric) (ricci (nth ctx 0) (nth ctx 2)))
                         ((equal? name 'G) (einstein (nth ctx 0) (nth ctx 2)))
                         ((equal? name 'Rs) (ricci-scalar (nth ctx 0) (nth ctx 2)))
                         (else (error "tensor-components: нет компонент" name)))))
            (hash-set! base name x)
            x)))))

(define (tn-comp name vars vals ctx)
  (cond
    ((equal? name 'delta) (if (= (car vals) (cadr vals)) 1 0))
    (else
     (let* ((canon (tn-canon name)) (k (tn-first-diff vars canon)) (n (nth ctx 3)))
       (if k
           (let ((mat (if (equal? (nth vars k) 'up) (nth ctx 1) (nth ctx 0))))
             (foldl (lambda (acc m)
                      (+ acc (* (nth (nth mat (nth vals k)) m)
                                (tn-comp name (tn-replace vars k (nth canon k)) (tn-replace vals k m) ctx))))
                    0 (range n)))
           (cond ((equal? name 'g) (nth (nth (nth ctx 0) (car vals)) (cadr vals)))
                 ((equal? name 'Rs) (tn-base-tensor name ctx))
                 (else (apply tref (cons (tn-base-tensor name ctx) vals)))))))))

(define (tn-sum-over dums env n body)
  (if (null? dums)
      (body env)
      (foldl (lambda (acc v) (+ acc (tn-sum-over (cdr dums) (cons (cons (car dums) v) env) n body)))
             0 (range n))))

(define (tn-env-ref name env)
  (let ((p (assoc name env)))
    (if p (cdr p) (error "tensor-components: индекс без значения" name))))

(define (tn-ev e env ctx)
  (let ((n (nth ctx 3)))
    (cond
      ((not (pair? e)) e)
      ((tn-decl (car e))
       (let ((dums (cadr (tn-analyze e))))
         (tn-sum-over dums env n
                      (lambda (env2)
                        (let ((args (cdr e)))
                          (tn-comp (car e) (map tn-var args) (map (lambda (i) (tn-env-ref (tn-name i) env2)) args) ctx))))))
      ((equal? (car e) '+) (foldl (lambda (acc x) (+ acc (tn-ev x env ctx))) 0 (cdr e)))
      ((equal? (car e) '-)
       (if (null? (cddr e))
           (* -1 (tn-ev (cadr e) env ctx))
           (foldl (lambda (acc x) (- acc (tn-ev x env ctx))) (tn-ev (cadr e) env ctx) (cddr e))))
      ((equal? (car e) '*)
       (let ((dums (cadr (tn-resolve (append-map car (map tn-analyze (cdr e)))))))
         (tn-sum-over dums env n
                      (lambda (env2) (foldl (lambda (acc f) (* acc (tn-ev f env2 ctx))) 1 (cdr e))))))
      (else e))))

; (tensor-components выражение метрика координаты): компоненты выражения (в порядке свободных индексов) — тензор формы
; (n … n) либо скаляр; метрика g_{ab} — матрица; тензоры R (R^a_{bcd}), Ric, G, Rs берутся из curvature.lisp, любой
; вариантности — подъёмом/опусканием суммой с g; немые индексы суммируются по 0…n−1; компоненты нормализуются
(define (tensor-components e metric coords)
  (let* ((free (car (tn-analyze e)))
         (gl (if (tensor? metric) (tensor->list metric) metric))
         (ginv (tensor->list (metric-inverse gl coords)))
         (n (length coords))
         (ctx (list gl ginv coords n #f (make-hash))))
    (if (null? free)
        (curvature-normalize (tn-ev e '() ctx))
        (make-tensor (map (lambda (i) n) free)
                     (lambda (idx)
                       (curvature-normalize
                        (tn-ev e (map2 (lambda (i v) (cons (tn-name i) v)) free idx) ctx)))))))
