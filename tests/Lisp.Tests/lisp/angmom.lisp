; angmom.lisp — тесты шага LL.5a: угловой момент (Клебш — Гордан, 3j, 6j, 9j, D-функции Вигнера).
; Эталоны: ⟨½ ½; ½ −½ | 1 0⟩ = 1/√2, таблица 1 ⊗ ½, ⟨1 0; 1 0 | 2 0⟩ = √(2/3); 3j и 6j из справочных таблиц
; ((1 1 2; 0 0 0) = √(2/15), (2 2 2; 0 0 0) = −√(2/35), {1 1 1; 1 1 1} = 1/6, {2 2 2; 2 2 2} = −3/70, …); d^{1/2}, d^1 явным видом.
; Сертификаты — независимые тождества: ортогональность и лестница таблицы КГ (точно, радикальными суммами), симметрии 3j и 6j,
; 6j как сумма четырёх 3j, Бидденхарн — Эллиотт, редукция 9j к 6j, унитарность и групповое свойство D, d^l_{m0} ↔ Y_l^m.
; Подделки (фаза, нарушение правил отбора, переставленные аргументы 6j, смещённая матрица d) → #f.

(define (amt-num x) (eval-num x))
(define (amt-close? a b) (< (abs (- a b)) 0.000000001))
(define (amt-sq e) (simplify (list '^ e 2)))

(deftest "angmom: эталоны КГ — ½⊗½, 1⊗1, таблица 1⊗½"
  (assert-equal (clebsch-gordan 1/2 1/2 1/2 -1/2 1 0) (simplify '(* 1/2 (^ 2 1/2))))
  (assert-equal (clebsch-gordan 1/2 -1/2 1/2 1/2 1 0) (simplify '(* 1/2 (^ 2 1/2))))
  (assert-equal (clebsch-gordan 1/2 1/2 1/2 -1/2 0 0) (simplify '(* 1/2 (^ 2 1/2))))
  (assert-equal (clebsch-gordan 1/2 -1/2 1/2 1/2 0 0) (simplify '(* -1/2 (^ 2 1/2))))
  (assert-equal (clebsch-gordan 1 0 1 0 2 0) (simplify '(* 1/3 (^ 6 1/2))))
  (assert-equal (clebsch-gordan 1 0 1 0 1 0) 0)
  (assert-equal (clebsch-gordan 1 1 1 -1 0 0) (simplify '(* 1/3 (^ 3 1/2))))
  (assert-equal (clebsch-gordan 1 0 1 0 0 0) (simplify '(* -1/3 (^ 3 1/2))))
  (assert-equal (clebsch-gordan 1 1 1/2 -1/2 3/2 1/2) (simplify '(* 1/3 (^ 3 1/2))))
  (assert-equal (clebsch-gordan 1 1 1/2 -1/2 1/2 1/2) (simplify '(* 1/3 (^ 6 1/2))))
  (assert-equal (clebsch-gordan 1 0 1/2 1/2 1/2 1/2) (simplify '(* -1/3 (^ 3 1/2))))
  (assert-equal (clebsch-gordan 1 1 1/2 1/2 3/2 3/2) 1)
  (assert-equal (clebsch-gordan 1 -1 1/2 -1/2 3/2 -3/2) 1))

(deftest "angmom: правила отбора — 0 вне треугольника, при M ≠ m1+m2, неверной целочисленности и |m| > j"
  (assert-equal (clebsch-gordan 1 0 1 0 3 0) 0)                 ; нарушен треугольник
  (assert-equal (clebsch-gordan 1 1 1 0 1 0) 0)                 ; M ≠ m1 + m2
  (assert-equal (clebsch-gordan 1 1 1/2 1/2 1 3/2) 0)           ; J − M не целое
  (assert-equal (clebsch-gordan 1 1 1 1 1 2) 0)                 ; |M| > J
  (assert-equal (clebsch-gordan 1 1/2 1 -1/2 1 0) 0)            ; j1 − m1 не целое
  (assert-equal (clebsch-gordan 1 0 1 0 1/2 0) 0)               ; сумма j1+j2+J нецелая
  (assert-true (angmom-triangle? 1 1 2))
  (assert-equal (angmom-triangle? 1 1 3) #f)
  (assert-equal (angmom-triangle? 1/2 1 1) #f)
  (assert-true (angmom-projection? 3/2 -1/2))
  (assert-equal (angmom-projection? 3/2 0) #f)
  (assert-error (clebsch-gordan 1/3 0 1 0 1 0))                 ; j не полуцелое
  (assert-error (clebsch-gordan -1 0 1 0 1 0))
  (assert-error (clebsch-gordan 1 0.5 1 0 1 0.5)))

(deftest "angmom: симметрия КГ и крайняя (J = j1 + j2) формула через биномиальные коэффициенты"
  ; ⟨j1 m1; j2 m2|J M⟩ = (−1)^{j1+j2−J} ⟨j2 m2; j1 m1|J M⟩
  (assert-equal (clebsch-gordan 3/2 1/2 1 0 1/2 1/2)
                (simplify (list '* (if (= 0 (remainder (- (+ 3/2 1) 1/2) 2)) 1 -1) (clebsch-gordan 1 0 3/2 1/2 1/2 1/2))))
  (assert-equal (clebsch-gordan 2 1 3/2 -1/2 5/2 1/2)
                (simplify (list '* (if (= 0 (remainder (- (+ 2 3/2) 5/2) 2)) 1 -1) (clebsch-gordan 3/2 -1/2 2 1 5/2 1/2))))
  ; J = j1 + j2: ⟨j1 m1; j2 m2|J M⟩² = C(2j1, j1+m1) C(2j2, j2+m2) / C(2J, J+M)
  (assert-equal (amt-sq (clebsch-gordan 7 2 5 -3 12 -1))
                (/ (* (/ (factorial 14) (* (factorial 9) (factorial 5))) (/ (factorial 10) (* (factorial 2) (factorial 8))))
                   (/ (factorial 24) (* (factorial 11) (factorial 13)))))
  (assert-equal (clebsch-gordan 7 7 5 5 12 12) 1))

(deftest "angmom: таблица КГ — ортогональность, лестница и фаза Кондона — Шортли (точно)"
  (assert-true (clebsch-gordan-table-check 1/2 1/2 (clebsch-gordan-table 1/2 1/2)))
  (assert-true (clebsch-gordan-table-check 1 1/2 (clebsch-gordan-table 1 1/2)))
  (assert-true (clebsch-gordan-table-check 1 1 (clebsch-gordan-table 1 1)))
  (assert-true (clebsch-gordan-table-check 3/2 1 (clebsch-gordan-table 3/2 1)))
  (assert-true (clebsch-gordan-table-check 2 3/2 (clebsch-gordan-table 2 3/2)))
  (assert-true (clebsch-gordan-table-check 5/2 2 (clebsch-gordan-table 5/2 2)))
  (assert-true (clebsch-gordan-table-check 0 3/2 (clebsch-gordan-table 0 3/2)))
  (assert-equal (length (clebsch-gordan-table 1 1/2)) 10))

(deftest "angmom: подделки таблицы КГ → #f (фаза, один знак, пропуск, треугольник, повтор)"
  (let ((tab (clebsch-gordan-table 1 1)))
    ; весь блок J = 0 с обратным знаком: ортогональность цела, фаза Кондона — Шортли нарушена
    (assert-equal (clebsch-gordan-table-check
                   1 1 (map (lambda (r) (if (= 0 (nth r 2)) (list (nth r 0) (nth r 1) (nth r 2) (nth r 3) (simplify (list '* -1 (nth r 4)))) r)) tab))
                  #f)
    ; блок J = 1 с обратным знаком
    (assert-equal (clebsch-gordan-table-check
                   1 1 (map (lambda (r) (if (= 1 (nth r 2)) (list (nth r 0) (nth r 1) (nth r 2) (nth r 3) (simplify (list '* -1 (nth r 4)))) r)) tab))
                  #f)
    ; один знак
    (assert-equal (clebsch-gordan-table-check
                   1 1 (cons (list 0 0 2 0 (simplify (list '* -1 (nth (car (filter (lambda (r) (and (= 0 (nth r 0)) (= 2 (nth r 2)))) tab)) 4))))
                             (filter (lambda (r) (not (and (= 0 (nth r 0)) (= 2 (nth r 2))))) tab)))
                  #f)
    ; пропущена запись
    (assert-equal (clebsch-gordan-table-check 1 1 (cdr tab)) #f)
    ; запись нарушает треугольник
    (assert-equal (clebsch-gordan-table-check 1 1 (cons '(0 0 3 0 1) tab)) #f)
    ; нулевая запись вне правил отбора допустима, ненулевая — нет
    (assert-true (clebsch-gordan-table-check 1 1 (cons '(1 1 2 0 0) tab)))
    (assert-equal (clebsch-gordan-table-check 1 1 (cons '(1 1 2 0 1/2) tab)) #f)
    ; повтор записи
    (assert-equal (clebsch-gordan-table-check 1 1 (cons (car tab) tab)) #f)))

(deftest "angmom: эталоны 3j из справочных таблиц"
  (assert-equal (wigner-3j 1 1 0 0 0 0) (simplify '(* -1/3 (^ 3 1/2))))
  (assert-equal (wigner-3j 1 1 2 0 0 0) (simplify '(* 1/15 (^ 30 1/2))))
  (assert-equal (wigner-3j 1 1 1 1 -1 0) (simplify '(* 1/6 (^ 6 1/2))))
  (assert-equal (wigner-3j 2 2 2 0 0 0) (simplify '(* -1/35 (^ 70 1/2))))
  (assert-equal (wigner-3j 1/2 1/2 1 1/2 -1/2 0) (simplify '(* 1/6 (^ 6 1/2))))
  (assert-equal (wigner-3j 1/2 1/2 0 1/2 -1/2 0) (simplify '(* 1/2 (^ 2 1/2))))
  (assert-equal (wigner-3j 1 1 1 0 0 0) 0)                       ; j1+j2+j3 нечётно при m = 0
  (assert-equal (wigner-3j 1 1 2 1 -1 1) 0)                      ; Σm ≠ 0
  (assert-equal (wigner-3j 1 1 3 0 0 0) 0)                       ; треугольник
  ; (j j 0; m −m 0) = (−1)^{j−m}/√(2j+1)
  (assert-equal (wigner-3j 3/2 3/2 0 1/2 -1/2 0) (simplify '(* -1/2 (^ 1 1/2))))
  (assert-equal (wigner-3j 2 2 0 1 -1 0) (simplify '(* -1/5 (^ 5 1/2)))))

(deftest "angmom: 3j — сертификат (симметрии, связь с КГ, правило сумм) и подделки"
  (assert-true (wigner-3j-check 1 1 2 0 0 0 (wigner-3j 1 1 2 0 0 0)))
  (assert-true (wigner-3j-check 1 1 2 1 -1 0 (wigner-3j 1 1 2 1 -1 0)))
  (assert-true (wigner-3j-check 3/2 1 1/2 1/2 0 -1/2 (wigner-3j 3/2 1 1/2 1/2 0 -1/2)))
  (assert-true (wigner-3j-check 5 4 3 1 -2 1 (wigner-3j 5 4 3 1 -2 1)))
  (assert-true (wigner-3j-check 2 3/2 3/2 1 -1/2 -1/2 (wigner-3j 2 3/2 3/2 1 -1/2 -1/2)))
  ; нулевое значение вне правил отбора верно, ненулевое — нет
  (assert-true (wigner-3j-check 1 1 3 0 0 0 0))
  (assert-equal (wigner-3j-check 1 1 3 0 0 0 1/2) #f)            ; нарушение треугольника с ненулевым ответом
  (assert-equal (wigner-3j-check 1 1 1 1 -1 1 1/2) #f)           ; Σm ≠ 0 с ненулевым ответом
  (assert-equal (wigner-3j-check 1 1 2 1 -1 0 (simplify (list '* -1 (wigner-3j 1 1 2 1 -1 0)))) #f)   ; неверная фаза
  (assert-equal (wigner-3j-check 1 1 2 0 0 0 (simplify '(* 1/6 (^ 6 1/2)))) #f)   ; неверная величина
  (assert-equal (wigner-3j-check 1 1 2 0 0 0 0) #f))              ; нуль там, где значение ненулевое

(deftest "angmom: симметрии 3j на сетке (нечётная перестановка — (−1)^J, смена знаков m — (−1)^J)"
  (let ((bad 0))
    (for-each
     (lambda (j1)
       (for-each
        (lambda (j2)
          (for-each
           (lambda (j3)
             (if (angmom-triangle? j1 j2 j3)
                 (for-each
                  (lambda (m1)
                    (for-each
                     (lambda (m2)
                       (let ((m3 (- 0 (+ m1 m2))))
                         (if (angmom-projection? j3 m3)
                             (let ((v (wigner-3j j1 j2 j3 m1 m2 m3))
                                   (sg (if (= 0 (remainder (+ j1 j2 j3) 2)) 1 -1)))
                               (if (not (and (equal? v (simplify (list '* sg (wigner-3j j2 j1 j3 m2 m1 m3))))
                                             (equal? v (wigner-3j j2 j3 j1 m2 m3 m1))
                                             (equal? v (simplify (list '* sg (wigner-3j j1 j2 j3 (- 0 m1) (- 0 m2) (- 0 m3)))))))
                                   (set! bad (+ bad 1))))
                             #t)))
                     '(-1 -1/2 0 1/2 1)))
                  '(-1 -1/2 0 1/2 1))
                 #t))
           '(1/2 1 3/2)))
        '(1/2 1 3/2)))
     '(1/2 1 3/2))
    (assert-equal bad 0)))

(deftest "angmom: эталоны 6j из справочных таблиц и правила отбора"
  (assert-equal (wigner-6j 1 1 1 1 1 1) 1/6)
  (assert-equal (wigner-6j 1 1 1 1 1 2) 1/6)
  (assert-equal (wigner-6j 1 1 2 1 1 2) 1/30)
  (assert-equal (wigner-6j 2 2 2 2 2 2) -3/70)
  (assert-equal (wigner-6j 1/2 1/2 1 1/2 1/2 1) 1/6)
  (assert-equal (wigner-6j 1 1 1 1 1 0) -1/3)                     ; {a b c; b a 0} = (−1)^{a+b+c}/√((2a+1)(2b+1))
  (assert-equal (wigner-6j 1 2 2 2 1 1) (simplify '(* 1/30 (^ 5 1/2))))
  (assert-equal (wigner-6j 1 1 3 1 1 1) 0)                        ; треугольник (1 1 3)
  (assert-equal (wigner-6j 1/2 1/2 1/2 1/2 1/2 1/2) 0))           ; j1+j2+j3 нецелая

(deftest "angmom: 6j — сертификат (формула Рака = сумма четырёх 3j, симметрии, ортогональность) и подделки"
  (assert-true (wigner-6j-check 1 1 1 1 1 1 (wigner-6j 1 1 1 1 1 1)))
  (assert-true (wigner-6j-check 2 1 2 1 2 3 (wigner-6j 2 1 2 1 2 3)))
  (assert-true (wigner-6j-check 3/2 1 1/2 1 3/2 1 (wigner-6j 3/2 1 1/2 1 3/2 1)))
  (assert-true (wigner-6j-check 1 2 2 2 1 1 (wigner-6j 1 2 2 2 1 1)))
  (assert-true (wigner-6j-check 1 1 3 1 1 1 0))
  ; переставленные аргументы без симметрии: значение {1 2 2; 1 2 1} вместо {1 2 2; 2 1 1}
  (assert-equal (wigner-6j-check 1 2 2 2 1 1 (wigner-6j 1 2 2 1 2 1)) #f)
  (assert-equal (wigner-6j-check 1 1 1 1 1 1 -1/6) #f)            ; знак
  (assert-equal (wigner-6j-check 1 1 1 1 1 1 1/5) #f)             ; величина
  (assert-equal (wigner-6j-check 1 1 3 1 1 1 1/6) #f)             ; треугольник нарушен, ответ ненулевой
  (assert-equal (wigner-6j-check 2 2 2 2 2 2 3/70) #f))

(deftest "angmom: Бидденхарн — Эллиотт и 9j: редукция к 6j, симметрии"
  ; Σ_x (−1)^{S+x}(2x+1){a b x; c d p}{c d x; e f q}{e f x; b a r} = {p q r; e a d}{p q r; f b c}, S = a+…+r
  (define (be a b c d e f p q r)
    (let* ((S (+ a b c d e f p q r))
           (lhs (foldl (lambda (acc x)
                         (+ acc (* (if (= 0 (remainder (+ S x) 2)) 1 -1) (+ (* 2 x) 1)
                                   (amt-num (wigner-6j a b x c d p)) (amt-num (wigner-6j c d x e f q)) (amt-num (wigner-6j e f x b a r)))))
                       0.0 (range 8)))
           (rhs (* (amt-num (wigner-6j p q r e a d)) (amt-num (wigner-6j p q r f b c)))))
      (amt-close? lhs rhs)))
  (assert-true (be 1 1 1 1 1 1 1 1 1))
  (assert-true (be 1 1 1 1 1 1 1 1 2))
  (assert-true (be 1 2 1 1 1 2 1 1 1))
  (assert-true (be 1/2 1 1 1/2 1 1/2 1 1/2 1))
  ; 9j с нулём: {a b c; d e c; g g 0} = (−1)^{b+c+d+g}/√((2c+1)(2g+1)) {a b c; e d g}
  (define (nine-zero a b c d e g)
    (amt-close? (amt-num (wigner-9j a b c d e c g g 0))
               (* (if (= 0 (remainder (+ b c d g) 2)) 1 -1) (/ 1.0 (sqrt (* (+ (* 2 c) 1.0) (+ (* 2 g) 1.0))))
                  (amt-num (wigner-6j a b c e d g)))))
  (assert-true (nine-zero 1 1 1 1 1 1))
  (assert-true (nine-zero 1 1 1 2 2 1))
  (assert-true (nine-zero 2 1 1 1 2 1))
  (assert-equal (wigner-9j 1 1 1 1 1 1 1 1 1) 0)                  ; сумма всех девяти нечётна, перестановка строк меняет знак
  (assert-true (wigner-9j-check 1 1 2 1 1 1 1 1 1 (wigner-9j 1 1 2 1 1 1 1 1 1)))
  (assert-true (wigner-9j-check 2 2 2 2 1 2 2 2 2 (wigner-9j 2 2 2 2 1 2 2 2 2)))
  (assert-equal (wigner-9j-check 1 1 2 1 1 1 1 1 1 (simplify (list '* -1 (wigner-9j 1 1 2 1 1 1 1 1 1)))) #f)
  (assert-equal (wigner-9j 1 1 3 1 1 1 1 1 1) 0))

(deftest "angmom: d-функции — явный вид d^{1/2} и d^1, частные значения"
  (assert-equal (wigner-small-d 1/2 1/2 1/2 'b) (simplify '(cos (* 1/2 b))))
  (assert-equal (wigner-small-d 1/2 1/2 -1/2 'b) (simplify '(* -1 (sin (* 1/2 b)))))
  (assert-equal (wigner-small-d 1/2 -1/2 1/2 'b) (simplify '(sin (* 1/2 b))))
  (assert-equal (wigner-small-d 1/2 -1/2 -1/2 'b) (simplify '(cos (* 1/2 b))))
  (assert-equal (wigner-small-d 1 1 1 0) 1)
  (assert-equal (wigner-small-d 1 1 0 0) 0)
  (assert-equal (wigner-small-d 3/2 1/2 1/2 0) 1)
  (assert-equal (wigner-small-d 1 2 0 'b) 0)                      ; |m'| > j
  ; d^1 числами при β = 0.7
  (let ((b 0.7))
    (assert-true (amt-close? (wigner-small-d 1 1 1 b) (/ (+ 1.0 (cos b)) 2.0)))
    (assert-true (amt-close? (wigner-small-d 1 1 0 b) (/ (- 0.0 (sin b)) (sqrt 2.0))))
    (assert-true (amt-close? (wigner-small-d 1 1 -1 b) (/ (- 1.0 (cos b)) 2.0)))
    (assert-true (amt-close? (wigner-small-d 1 0 0 b) (cos b)))
    (assert-true (amt-close? (amt-num (subst '(b 0.7) (wigner-small-d 1 0 0 'b))) (cos b)))
    (assert-true (amt-close? (amt-num (subst '(b 0.7) (wigner-small-d 1 1 -1 'b))) (/ (- 1.0 (cos b)) 2.0)))))

(deftest "angmom: матрица d — унитарность, симметрии, групповое свойство по y, d^l_{m0} ↔ P_l^m (specfun)"
  (assert-true (wigner-small-d-matrix-check 1/2 0.7 (wigner-small-d-matrix 1/2 0.7)))
  (assert-true (wigner-small-d-matrix-check 1 0.7 (wigner-small-d-matrix 1 0.7)))
  (assert-true (wigner-small-d-matrix-check 3/2 0.7 (wigner-small-d-matrix 3/2 0.7)))
  (assert-true (wigner-small-d-matrix-check 2 1.3 (wigner-small-d-matrix 2 1.3)))
  (assert-true (wigner-small-d-matrix-check 5/2 2.9 (wigner-small-d-matrix 5/2 2.9)))
  (assert-true (wigner-small-d-matrix-check 3 0.4 (wigner-small-d-matrix 3 0.4)))
  (assert-true (wigner-small-d-matrix-check 1 0.0 (wigner-small-d-matrix 1 0.0)))
  (assert-equal (length (wigner-small-d-matrix 3/2 'b)) 4)
  ; d(0) = единичная матрица
  (assert-equal (wigner-small-d-matrix 1 0) '((1 0 0) (0 1 0) (0 0 1))))

(deftest "angmom: подделки матрицы d → #f (знак, перестановка, другой угол, не та форма)"
  (let ((d (wigner-small-d-matrix 1 0.7)))
    (assert-equal (wigner-small-d-matrix-check 1 0.7 (wigner-small-d-matrix 1 0.8)) #f)       ; другой угол
    (assert-equal (wigner-small-d-matrix-check
                   1 0.7 (cons (cons (- 0.0 (car (car d))) (cdr (car d))) (cdr d)))
                  #f)                                                                          ; знак одного элемента
    (assert-equal (wigner-small-d-matrix-check 1 0.7 (reverse d)) #f)                          ; перестановка строк
    (assert-equal (wigner-small-d-matrix-check 1 0.7 (map (lambda (r) (map (lambda (x) (- 0.0 x)) r)) d)) #f)   ; общий знак
    (assert-equal (wigner-small-d-matrix-check 1 0.7 (cdr d)) #f)))                            ; не та форма

(deftest "angmom: d^l_{m0}(θ) = √((l−m)!/(l+m)!) P_l^m(cos θ) = √(4π/(2l+1)) Y_l^m(θ, 0) (specfun)"
  (let ((chk (lambda (l m th)
               (let* ((e (spherical-y l m 'th 0))
                      (y (amt-num (subst (list 'th th) e)))
                      (d (wigner-small-d l m 0 th)))
                 (and (amt-close? y (* (sqrt (/ (+ (* 2.0 l) 1.0) (* 4.0 3.141592653589793))) d))
                      (amt-close? d (* (sqrt (/ (amt-num (factorial (- l m))) (amt-num (factorial (+ l m)))))
                                      (amt-num (legendre-p l m (cos th))))))))))
    (assert-true (chk 1 0 0.9))
    (assert-true (chk 2 1 0.7))
    (assert-true (chk 2 -1 0.7))
    (assert-true (chk 3 2 1.1))
    (assert-true (chk 3 -2 0.9))
    (assert-true (chk 4 3 0.4))))

(deftest "angmom: полные D — вид, диагональность при β = 0, групповое свойство D(R1)D(R2) = D(R1R2), подделка"
  ; D^{1/2}_{++} = e^{−i(α+γ)/2} cos(β/2); D^1_{1,0} = −e^{−iα} sin β/√2
  (assert-true (amt-close? (amt-num (list 'abs (list '+ (wigner-big-d 1/2 1/2 1/2 0.3 0.8 1.1)
                                                   (list '* -1 (cos 0.4) (list 'exp (list '* -1 '%i 0.7))))))
                          0.0))
  (assert-true (amt-close? (amt-num (list 'abs (list '+ (wigner-big-d 1 1 0 0.3 0.8 1.1)
                                                   (list '* (/ (sin 0.8) (sqrt 2.0)) (list 'exp (list '* -1 '%i 0.3))))))
                          0.0))
  (assert-equal (wigner-big-d 1/2 1/2 -1/2 'a 'b 'g)
                (simplify (list '* (list 'exp (list '* -1/2 '%i 'a)) (list '* -1 (list 'sin (list '* 1/2 'b))) (list 'exp (list '* 1/2 '%i 'g)))))
  (assert-equal (wigner-big-d 1 1 1 0 0 0) 1)
  (assert-equal (wigner-big-d 1 1 0 0 0 0) 0)
  (assert-equal (wigner-big-d 1 3 0 'a 'b 'g) 0)
  (assert-equal (length (wigner-big-d-matrix 1/2 'a 'b 'g)) 2)
  (assert-true (wigner-big-d-group-check 1/2 '(0.3 0.8 1.1) '(0.5 1.2 -0.4)))
  (assert-true (wigner-big-d-group-check 1 '(0.3 0.8 1.1) '(0.5 1.2 -0.4)))
  (assert-true (wigner-big-d-group-check 3/2 '(0.3 0.8 1.1) '(0.5 1.2 -0.4)))
  (assert-true (wigner-big-d-group-check 2 '(0.3 0.8 1.1) '(0.5 1.2 -0.4)))
  (assert-true (wigner-big-d-group-check 5/2 '(2.0 1.9 -1.1) '(1.5 2.4 0.4)))
  (assert-true (wigner-big-d-group-check 3/2 '(0.3 0.0 1.1) '(0.5 3.141592653589793 -0.4)))
  (assert-equal (wigner-big-d-group-check 2 '(0.3 0.8 1.1) '(0.5 1.2 -0.4) '(0.3 0.8 1.1)) #f)
  (assert-equal (wigner-big-d-group-check 1/2 '(0.3 0.8 1.1) '(0.5 1.2 -0.4) '(0.8 1.2 -0.4)) #f)
  ; единица: R·1 = R с теми же углами
  (let ((r (wigner-euler-compose '(0.3 0.8 1.1) '(0.0 0.0 0.0))))
    (assert-true (amt-close? (nth r 0) 0.3))
    (assert-true (amt-close? (nth r 1) 0.8))
    (assert-true (amt-close? (nth r 2) 1.1))))

(deftest "angmom: большие j (≥ 7) — КГ, 3j, 6j точно и быстро (знак·√рационального)"
  (let ((v (clebsch-gordan 10 3 10 -2 15 1)))
    (assert-equal v (simplify '(* -73/2927463 (^ 38057019 1/2))))
    (assert-true (< (amt-num (- 0 v)) 1.0))
    (assert-true (wigner-3j-check 7 6 5 2 -1 -1 (wigner-3j 7 6 5 2 -1 -1)))
    (assert-true (wigner-6j-check 6 6 6 5 5 5 (wigner-6j 6 6 6 5 5 5)))))
