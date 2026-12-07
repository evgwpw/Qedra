; pde-bvp.lisp — краевые задачи, часть 1 (PDE.6b.1): Нейман/Робен с данными, неоднородные уравнения,
; сдвиг на функцию с краевыми данными g(t) и принцип Дюамеля; прямоугольник с Нейманом и Пуассон; круг и шар (Нейман, Пуассон);
; тепло в круге с теплоизолированной границей (нули J₀′ = −J₁).

(define bv-uv '(u x t))
(define bv-dom '((x 0 1) (t 0 inf)))
(define bv-heat '(= u_t u_xx))
(define bv-wave '(= u_tt u_xx))

(define (bv-rhs r) (caddr (car (pde-solutions r))))
(define (bv-has? e s) (or (equal? e s) (and (pair? e) (any? (lambda (z) (bv-has? z s)) e))))
(define (bv-rep e from to) (cond ((equal? e from) to) ((pair? e) (map (lambda (z) (bv-rep z from to)) e)) (else e)))
(define (bv-solve eq &rest args) (apply pdsolve (append (list eq bv-uv) args)))
(define (bv-chk eq rhs &rest args)
  (apply pdsolve-check (append (list eq (list '= bv-uv rhs) bv-uv) args)))
(define (bv-num e) (eval-num (subst '((pi 3.141592653589793)) e)))
(define (bv-close? a b) (< (abs (- (bv-num a) (bv-num b))) 1e-9))
; несуммируемая часть ответа (слагаемые верхнего уровня без ряда)
(define (bv-closed rhs) (simplify (cons '+ (filter (lambda (z) (not (bv-has? z 'sum))) (cdr rhs)))))

; ---------- тепло и волна: Нейман с данными ----------

(deftest "PDE.6b.1: тепло, u_x(0,t) = 1, u_x(1,t) = 3 — сдвиг x + x², поток растит среднее (2t), сертификат partial"
  (let* ((cs (list '(= (u_x 0 t) 1) '(= (u_x 1 t) 3) '(= (u x 0) 0)))
         (r (apply bv-solve (append (list bv-heat) cs (list '(x 0 1) '(t 0 inf)))))
         (rhs (bv-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    ; замкнутая часть при t = 0: x + x² − 5/6 (среднее начальных данных после сдвига)
    (assert-true (bv-close? (subst '((x 0.3) (t 0)) (bv-closed rhs)) (subst '((x 0.3)) '(+ x (^ x 2) -5/6))))
    ; средняя температура растёт со скоростью суммарного потока 3 − 1 = 2
    (assert-true (bv-close? (subst '((x 0.3) (t 1)) (bv-closed rhs)) (subst '((x 0.3)) '(+ x (^ x 2) -5/6 2))))))

(deftest "PDE.6b.1: Нейман с данными — подделки (знак потока, пропущенная константа, неверная скорость роста) → #f"
  (let* ((cs (list '(= (u_x 0 t) 1) '(= (u_x 1 t) 3) '(= (u x 0) 0)))
         (r (apply bv-solve (append (list bv-heat) cs (list '(x 0 1) '(t 0 inf)))))
         (rhs (bv-rhs r))
         (chk (lambda (e) (apply bv-chk (append (list bv-heat e) cs (list '(x 0 1) '(t 0 inf)))))))
    (assert-equal (chk rhs) 'partial)
    ; знак суммарного потока
    (assert-equal (chk (bv-rep rhs '(* 2 t) '(* -2 t))) #f)
    ; пропущена константа разрешимости/среднего (−5/6)
    (assert-equal (chk (bv-rep rhs -5/6 0)) #f)
    ; неверный поток: u_x(1,t) = −3 при том же ответе
    (assert-equal (apply bv-chk (append (list bv-heat rhs '(= (u_x 0 t) 1) '(= (u_x 1 t) -3) '(= (u x 0) 0) '(x 0 1) '(t 0 inf)))) #f)
    ; без скорости роста среднего
    (assert-equal (chk (bv-rep rhs '(* 2 t) 0)) #f)))

(deftest "PDE.6b.1: волна, u_x(0,t) = u_x(1,t) = 1 — сдвиг x, ряд по cos nπx, сертификат partial"
  (let* ((cs (list '(= (u_x 0 t) 1) '(= (u_x 1 t) 1) '(= (u x 0) 0) '(= (u_t x 0) 0)))
         (r (apply bv-solve (append (list bv-wave) cs (list '(x 0 1) '(t 0 inf)))))
         (rhs (bv-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    ; замкнутая часть: x − 1/2 (среднее −x равно −1/2)
    (assert-true (bv-close? (subst '((x 0.3)) (bv-closed rhs)) (subst '((x 0.3)) '(+ x -1/2))))
    (assert-equal (apply bv-chk (append (list bv-wave (bv-rep rhs -1/2 0)) cs (list '(x 0 1) '(t 0 inf)))) #f)))

(deftest "PDE.6b.1: волна, поток на концах разный: u_x(0,t) = 0, u_x(1,t) = 2 — квадратичный сдвиг и t² в среднем"
  (let* ((cs (list '(= (u_x 0 t) 0) '(= (u_x 1 t) 2) '(= (u x 0) 0) '(= (u_t x 0) 0)))
         (r (apply bv-solve (append (list bv-wave) cs (list '(x 0 1) '(t 0 inf)))))
         (rhs (bv-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    ; средняя величина растёт как t² (c²·поток·t²/(2L) = t²)
    (assert-true (bv-close? (subst '((x 0.5) (t 2)) (bv-closed rhs)) (subst '((x 0.5)) '(+ (^ x 2) -1/3 4))))))

; ---------- Робен: Тихонов — Самарский ----------

(deftest "PDE.6b.1: стержень с теплоизолированным концом и теплообменом на другом: u_x(0,t) = 0, u_x(1,t) + 2 u(1,t) = 4"
  (let* ((cs (list '(= (u_x 0 t) 0) '(= (+ (u_x 1 t) (* 2 (u 1 t))) 4) '(= (u x 0) 0)))
         (r (apply bv-solve (append (list bv-heat) cs (list '(x 0 1) '(t 0 inf)))))
         (rhs (bv-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-true (member? (pde-field r :check) '(numeric partial)))
    (assert-true (bv-has? rhs 'eigen-root))
    ; стационарная температура — температура среды 2 (h·T = 4, h = 2)
    (assert-true (bv-close? (bv-closed rhs) 2))
    ; подделка: стационарная часть — 4 вместо 2
    (assert-equal (apply bv-chk (append (list bv-heat (bv-rep rhs 2 4)) cs (list '(x 0 1) '(t 0 inf)))) #f)
    ; подделка: Робен с другим знаком в ответе от другой задачи
    (assert-equal (apply bv-chk (append (list bv-heat rhs '(= (u_x 0 t) 0) '(= (+ (u_x 1 t) (* -2 (u 1 t))) 4) '(= (u x 0) 0) '(x 0 1) '(t 0 inf)))) #f)))

; ---------- неоднородная граница g(t): сдвиг и Дюамель ----------

(deftest "PDE.6b.1: тепло, u(0,t) = t, u(1,t) = 0 — сдвиг t(1 − x), Дюамель по времени, partial; подделки"
  (let* ((cs (list '(= (u 0 t) t) '(= (u 1 t) 0) '(= (u x 0) 0)))
         (r (apply bv-solve (append (list bv-heat) cs (list '(x 0 1) '(t 0 inf)))))
         (rhs (bv-rhs r))
         (chk (lambda (e) (apply bv-chk (append (list bv-heat e) cs (list '(x 0 1) '(t 0 inf)))))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (bv-close? (subst '((x 0.4) (t 0.7)) (bv-closed rhs)) (subst '((x 0.4) (t 0.7)) '(* t (- 1 x)))))
    (assert-equal (chk '(+ (* t (- 1 x))
                           (sum (* (sin (* n pi x)) (* 2 (^ n -3) (^ pi -3) (+ (exp (* -1 (^ n 2) (^ pi 2) t)) -1))) n 1 inf)))
                  'partial)
    ; Дюамель без интеграла по времени: источник учтён множителем t вместо свёртки с e^{−n²π²(t−s)}
    (assert-equal (chk '(+ (* t (- 1 x)) (sum (* (sin (* n pi x)) (* -2 (^ n -1) (^ pi -1) t)) n 1 inf))) #f)
    ; нет затухающего слагаемого — начальное условие нарушено
    (assert-equal (chk '(+ (* t (- 1 x)) (sum (* (sin (* n pi x)) (* -2 (^ n -3) (^ pi -3))) n 1 inf))) #f)
    ; знак поправки
    (assert-equal (chk '(+ (* t (- 1 x))
                           (sum (* (sin (* n pi x)) (* -2 (^ n -3) (^ pi -3) (+ (exp (* -1 (^ n 2) (^ pi 2) t)) -1))) n 1 inf)))
                  #f)
    ; сдвиг без g(t): стационарная часть t опущена
    (assert-equal (chk (bv-rep rhs '(* -1 t x) '(* -1 x))) #f)))

(deftest "PDE.6b.1: волна, u(0,t) = sin t, u(1,t) = 0, u_t(x,0) = 1 — сдвиг и Дюамель для волны, partial"
  (let* ((cs (list '(= (u 0 t) (sin t)) '(= (u 1 t) 0) '(= (u x 0) 0) '(= (u_t x 0) 1)))
         (r (apply bv-solve (append (list bv-wave) cs (list '(x 0 1) '(t 0 inf)))))
         (rhs (bv-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (bv-close? (subst '((x 0.4) (t 0.7)) (bv-closed rhs)) (subst '((x 0.4) (t 0.7)) '(* (sin t) (- 1 x)))))
    (assert-equal (apply bv-chk (append (list bv-wave (bv-rep rhs '(sin t) '(cos t))) cs (list '(x 0 1) '(t 0 inf)))) #f)))

(deftest "PDE.6b.1: Робен с g(t): u_x(0,t) = 0, u_x(1,t) + 2u(1,t) = t — ряд по корням, numeric"
  (let ((r (bv-solve bv-heat '(= (u_x 0 t) 0) '(= (+ (u_x 1 t) (* 2 (u 1 t))) t) '(= (u x 0) 0) '(x 0 1) '(t 0 inf))))
    (assert-equal (pde-status r) 'ok)
    (assert-true (member? (pde-field r :check) '(numeric partial)))
    (assert-true (bv-has? (bv-rhs r) 'eigen-root))))

; ---------- неоднородное уравнение: источник ----------

(deftest "PDE.6b.1: тепло с источником sin(πx/L) — единственная мода, замкнутый ответ (1 − e^{−a²π²t/L²}) L² sin(πx/L)/(a²π²)"
  (let* ((eq '(= u_t (+ (* (^ a 2) u_xx) (sin (/ (* pi x) L)))))
         (cs (list '(= (u 0 t) 0) '(= (u L t) 0) '(= (u x 0) 0)))
         (r (apply bv-solve (append (list eq) cs (list '(x 0 L) '(t 0 inf)))))
         (rhs (bv-rhs r))
         (good '(* (^ L 2) (^ a -2) (^ pi -2) (sin (/ (* pi x) L)) (- 1 (exp (* -1 (^ a 2) (^ pi 2) t (^ L -2))))))
         (pts '((x 0.6) (t 0.8) (L 1.7) (a 1.3) (pi 3.141592653589793))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-true (not (bv-has? rhs 'sum)))
    (assert-true (< (abs (- (eval-num (subst pts rhs)) (eval-num (subst pts good)))) 1e-12))
    (let ((chk (lambda (e) (apply pdsolve-check (append (list eq (list '= bv-uv e) bv-uv) cs (list '(x 0 L) '(t 0 inf)))))))
      (assert-equal (chk good) #t)
      ; только стационарная часть (без затухающего слагаемого): начальное условие нарушено
      (assert-equal (chk '(* (^ L 2) (^ a -2) (^ pi -2) (sin (/ (* pi x) L)))) #f)
      ; ошибка в множителе (L вместо L²)
      (assert-equal (chk (bv-rep good '(^ L 2) 'L)) #f))))

(deftest "PDE.6b.1: Дюамель — источник, зависящий от t: u_t = u_xx + t sin(πx), Дирихле, u(x,0) = 0; подделка без интеграла по времени"
  (let* ((eq '(= u_t (+ u_xx (* t (sin (* pi x))))))
         (cs (list '(= (u 0 t) 0) '(= (u 1 t) 0) '(= (u x 0) 0)))
         (r (apply bv-solve (append (list eq) cs (list '(x 0 1) '(t 0 inf)))))
         (rhs (bv-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-true (bv-has? rhs 'exp))
    (assert-true (member? (pde-field r :check) '(#t partial)))
    ; u = sin(πx)·T(t), T′ + π²T = t → T = t/π² − 1/π⁴ + e^{−π²t}/π⁴
    (let ((good '(* (sin (* pi x)) (+ (/ t (^ pi 2)) (* -1 (^ pi -4)) (* (^ pi -4) (exp (* -1 (^ pi 2) t)))))))
      (assert-equal (apply pdsolve-check (append (list eq (list '= bv-uv good) bv-uv) cs (list '(x 0 1) '(t 0 inf)))) #t)
      ; источник учтён без интеграла: T = t/π² (стационарное «квазистатическое» приближение)
      (assert-equal (apply pdsolve-check (append (list eq (list '= bv-uv '(* (sin (* pi x)) (/ t (^ pi 2)))) bv-uv) cs (list '(x 0 1) '(t 0 inf)))) #f))))

(deftest "PDE.6b.1: отказы — g(t) неизвестная функция (интеграл Дюамеля не вычислен), данные от x, чистый Нейман без начальных данных"
  (let ((r (bv-solve bv-heat '(= (u 0 t) (g t)) '(= (u 1 t) 0) '(= (u x 0) 0) '(x 0 1) '(t 0 inf))))
    (assert-equal (pde-status r) 'unknown)
    (assert-true (string-contains? (pde-field r :comment) "Дюамеля")))
  (let ((r (bv-solve bv-heat '(= (u 0 t) x) '(= (u 1 t) 0) '(= (u x 0) 0) '(x 0 1) '(t 0 inf))))
    (assert-equal (pde-status r) 'unknown)))

; ---------- прямоугольник: Нейман, Робен, Пуассон ----------

(define bv-uvy '(u x y))
(define bv-lap '(= (+ u_xx u_yy) 0))
(define bv-dom2 '((x 0 1) (y 0 1)))
(define (bv-solve2 eq &rest conds) (apply pdsolve (append (list eq bv-uvy) conds (list '(x 0 1) '(y 0 1)))))
(define (bv-chk2 eq rhs &rest conds)
  (apply pdsolve-check (append (list eq (list '= bv-uvy rhs) bv-uvy) conds (list '(x 0 1) '(y 0 1)))))
(define bv-pts2 '((x 0.37) (y 0.64) (pi 3.141592653589793)))
(define (bv-val2 e) (eval-num (subst bv-pts2 e)))

(deftest "PDE.6b.1: Лаплас в квадрате — Дирихле на трёх сторонах, u_y(x,1) = sin πx: замкнуто sin πx sh πy/(π ch π), подделки"
  (let* ((cs (list '(= (u 0 y) 0) '(= (u 1 y) 0) '(= (u x 0) 0) '(= (u_y x 1) (sin (* pi x)))))
         (r (apply bv-solve2 (cons bv-lap cs)))
         (good '(* (^ pi -1) (^ (cosh pi) -1) (sin (* pi x)) (sinh (* pi y)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-true (< (abs (- (bv-val2 (bv-rhs r)) (bv-val2 good))) 1e-12))
    (let ((chk (lambda (e) (apply bv-chk2 (cons bv-lap (cons e cs))))))
      (assert-equal (chk good) #t)
      ; знак потока
      (assert-equal (chk (list '* -1 good)) #f)
      ; ch вместо sh в знаменателе — это условие Дирихле, а не Неймана
      (assert-equal (chk '(* (^ pi -1) (^ (sinh pi) -1) (sin (* pi x)) (sinh (* pi y)))) #f))))

(deftest "PDE.6b.1: Лаплас — Нейман на всех сторонах: условие разрешимости, ответ с точностью до C1"
  (let* ((cs (list '(= (u_x 0 y) 0) '(= (u_x 1 y) 0) '(= (u_y x 0) 0) '(= (u_y x 1) (cos (* pi x)))))
         (cr (capture-conditions (lambda () (apply bv-solve2 (cons bv-lap cs)))))
         (r (car cr)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-equal (pde-field r :constants) '(C1))
    (assert-true (bv-has? (bv-rhs r) 'C1))
    (assert-true (assoc '(pde-up-to-constant C1) (cadr cr)))
    (let ((chk (lambda (e) (apply bv-chk2 (cons bv-lap (cons e cs))))))
      (assert-equal (chk '(* (^ pi -1) (^ (sinh pi) -1) (cos (* pi x)) (cosh (* pi y)))) #t)
      (assert-equal (chk '(+ 7 (* (^ pi -1) (^ (sinh pi) -1) (cos (* pi x)) (cosh (* pi y))))) #t)
      (assert-equal (chk '(* -1 (^ pi -1) (^ (sinh pi) -1) (cos (* pi x)) (cosh (* pi y)))) #f)
      (assert-equal (chk '(* (^ pi -1) (^ (sinh pi) -1) (cos (* pi x)) (sinh (* pi y)))) #f))))

(deftest "PDE.6b.1: Нейман — средние потоков: u_x = 1, 3 на x = 0, 1; u_y = 1, −1 на y = 0, 1 → C1 + x + x² + y − y²"
  (let* ((cs (list '(= (u_x 0 y) 1) '(= (u_x 1 y) 3) '(= (u_y x 0) 1) '(= (u_y x 1) -1)))
         (r (apply bv-solve2 (cons bv-lap cs))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-true (< (abs (- (bv-val2 (subst '((C1 0)) (bv-rhs r))) (bv-val2 '(+ x (^ x 2) y (* -1 (^ y 2)))))) 1e-12))
    ; подделки: неверный знак при y², пропущенный квадрат
    (let ((chk (lambda (e) (apply bv-chk2 (cons bv-lap (cons e cs))))))
      (assert-equal (chk '(+ x (^ x 2) y (^ y 2))) #f)
      (assert-equal (chk '(+ x y)) #f))))

(deftest "PDE.6b.1: Нейман — данные с ненулевым средним и неполные потоки: ряд + многочлен, partial"
  (let* ((cs (list '(= (u_x 0 y) 0) '(= (u_x 1 y) -1/2) '(= (u_y x 0) 0) '(= (u_y x 1) x)))
         (r (apply bv-solve2 (cons bv-lap cs)))
         (rhs (bv-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (bv-has? rhs 'sum))
    ; без многочлена средних поток нарушен
    (assert-equal (apply bv-chk2 (cons bv-lap (cons (bv-rep rhs '(^ y 2) 0) cs))) #f)))

(deftest "PDE.6b.1: Нейман — несовместные данные (суммарный поток ≠ 0): inconsistent с причиной"
  (let ((r (bv-solve2 bv-lap '(= (u_x 0 y) 0) '(= (u_x 1 y) 0) '(= (u_y x 0) 0) '(= (u_y x 1) 1))))
    (assert-equal (pde-status r) 'inconsistent)
    (assert-true (string-contains? (pde-field r :comment) "суммарный поток")))
  (let ((r (bv-solve2 bv-lap '(= (u_x 0 y) 1) '(= (u_x 1 y) 1) '(= (u_y x 0) 1) '(= (u_y x 1) 1))))
    (assert-equal (pde-status r) 'ok)))

(deftest "PDE.6b.1: Робен на стороне прямоугольника: u_y + 2u = sin πx при y = 1 — замкнуто"
  (let* ((cs (list '(= (u 0 y) 0) '(= (u 1 y) 0) '(= (u x 0) 0) '(= (+ (u_y x 1) (* 2 (u x 1))) (sin (* pi x)))))
         (r (apply bv-solve2 (cons bv-lap cs))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-equal (apply bv-chk2 (cons bv-lap (cons (bv-rep (bv-rhs r) 2 -2) cs))) #f)))

(deftest "PDE.6b.1: Пуассон в квадрате — Δu = −1, u = 0 на границе: ряд Σ cₙ sin(nπx)(…), partial, значение в центре ≈ 0.0737"
  (let* ((eq '(= (+ u_xx u_yy) -1))
         (cs (list '(= (u 0 y) 0) '(= (u 1 y) 0) '(= (u x 0) 0) '(= (u x 1) 0)))
         (r (apply bv-solve2 (cons eq cs)))
         (rhs (bv-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (bv-has? rhs 'sum))
    (let ((r40 (apply bv-solve2 (append (list eq) cs (list :terms 40)))))
      (assert-true (< (abs (- (eval-num (subst '((x 0.5) (y 0.5) (pi 3.141592653589793)) (bv-rhs r40))) 0.0736713)) 1e-4)))
    ; подделки: другая правая часть (Δu = −2), неверный знак, пропущен sh-слагаемый (условие на сторонах нарушено)
    (let ((chk (lambda (e) (apply bv-chk2 (cons eq (cons e cs))))))
      (assert-equal (chk rhs) 'partial)
      (assert-equal (apply bv-chk2 (cons '(= (+ u_xx u_yy) -2) (cons rhs cs))) #f)
      (assert-equal (chk (list '* -1 rhs)) #f)
      (assert-equal (chk (bv-rep rhs '(^ (sinh (* n pi)) -1) 0)) #f))))

(deftest "PDE.6b.1: Пуассон в прямоугольнике [0,a]×[0,b] с символьными сторонами — ряд с sh(nπy/a)/sh(nπb/a), partial"
  (let* ((eq '(= (+ u_xx u_yy) -1))
         (cs (list '(= (u 0 y) 0) '(= (u a y) 0) '(= (u x 0) 0) '(= (u x b) 0)))
         (r (apply pdsolve (append (list eq bv-uvy) cs (list '(x 0 a) '(y 0 b))))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (bv-has? (bv-rhs r) 'sinh))))

(deftest "PDE.6b.1: Пуассон — источник sin πx (одна мода, замкнуто) и источник xy с данными на стороне"
  (let* ((cs (list '(= (u 0 y) 0) '(= (u 1 y) 0) '(= (u x 0) 0) '(= (u x 1) 0)))
         (r (apply bv-solve2 (cons '(= (+ u_xx u_yy) (* -2 (sin (* pi x)))) cs))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-true (not (bv-has? (bv-rhs r) 'sum))))
  (let* ((cs (list '(= (u 0 y) 0) '(= (u 1 y) 0) '(= (u x 0) 0) '(= (u x 1) x)))
         (r (apply bv-solve2 (cons '(= (+ u_xx u_yy) (* x y)) cs))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)))

(deftest "PDE.6b.1: Пуассон на прямоугольнике — Нейман не поддержан: unknown с причиной"
  (let ((r (bv-solve2 '(= (+ u_xx u_yy) -1) '(= (u_x 0 y) 0) '(= (u_x 1 y) 0) '(= (u_y x 0) 0) '(= (u_y x 1) 1))))
    (assert-equal (pde-status r) 'unknown)
    (assert-true (string-contains? (pde-field r :comment) "Дирихле"))))

; ---------- круг и шар ----------

(define bv-polar '(= (+ u_rr (/ u_r r) (/ u_phiphi (^ r 2))) 0))
(define bv-puv '(u r phi))
(define bv-ball '(= (+ u_rr (/ (* 2 u_r) r) (/ u_thetatheta (^ r 2)) (/ (* (cos theta) u_theta) (* (^ r 2) (sin theta)))) 0))
(define bv-buv '(u r theta))
(define (bv-pchk eq ans &rest args) (apply pdsolve-check (append (list eq (list '= bv-puv ans) bv-puv) args)))
(define (bv-bchk eq ans &rest args) (apply pdsolve-check (append (list eq (list '= bv-buv ans) bv-buv) args)))
(define bv-ppts '((R 1.3) (r 0.7) (phi 0.9) (theta 0.8) (C1 0)))
(define (bv-pv e) (eval-num (subst bv-ppts e)))

(deftest "PDE.6b.1: круг, Нейман u_r(R, φ) = cos 2φ — u = C1 + r² cos 2φ/(2R), решение до константы; подделки"
  (let* ((cr (capture-conditions (lambda () (pdsolve bv-polar bv-puv '(= (u_r R phi) (cos (* 2 phi))) '(r 0 R)))))
         (r (car cr)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-equal (pde-field r :constants) '(C1))
    (assert-true (< (abs (- (bv-pv (bv-rhs r)) (bv-pv '(* 1/2 (^ R -1) (^ r 2) (cos (* 2 phi)))))) 1e-12))
    (assert-true (assoc '(pde-up-to-constant C1) (cadr cr)))
    (let ((chk (lambda (e) (bv-pchk bv-polar e '(= (u_r R phi) (cos (* 2 phi))) '(bounded (u r phi) (= r 0)) '(r 0 R)))))
      (assert-equal (chk '(* 1/2 (^ R -1) (^ r 2) (cos (* 2 phi)))) #t)
      (assert-equal (chk '(+ 5 (* 1/2 (^ R -1) (^ r 2) (cos (* 2 phi))))) #t)
      ; неверный знак потока, неверная степень, множитель R пропущен
      (assert-equal (chk '(* -1/2 (^ R -1) (^ r 2) (cos (* 2 phi)))) #f)
      (assert-equal (chk '(* 1/2 (^ R -1) (^ r 3) (cos (* 2 phi)))) #f)
      (assert-equal (chk '(* 1/2 (^ r 2) (cos (* 2 phi)))) #f))))

(deftest "PDE.6b.1: круг, Нейман — сумма гармоник, вне круга; несовместные данные (среднее ≠ 0) — inconsistent"
  (let ((r (pdsolve bv-polar bv-puv '(= (u_r R phi) (+ (* 3 (sin phi)) (cos (* 2 phi)))) '(r 0 R)))
        (e (pdsolve bv-polar bv-puv '(= (u_r R phi) (cos phi)) '(r R inf)))
        (bad (pdsolve bv-polar bv-puv '(= (u_r R phi) (+ 1 (cos phi))) '(r 0 R))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-true (< (abs (- (bv-pv (bv-rhs r)) (bv-pv '(+ (* 3 r (sin phi)) (* 1/2 (^ R -1) (^ r 2) (cos (* 2 phi))))))) 1e-12))
    (assert-equal (pde-status e) 'ok)
    (assert-true (< (abs (- (bv-pv (bv-rhs e)) (bv-pv '(* -1 (^ R 2) (^ r -1) (cos phi))))) 1e-12))
    (assert-equal (pde-status bad) 'inconsistent)
    (assert-true (string-contains? (pde-field bad :comment) "суммарный поток"))))

(deftest "PDE.6b.1: Пуассон в круге — Δu = −1, u(R) = 0: (R² − r²)/4; источник r cos φ с данными cos 2φ"
  (let ((r (pdsolve '(= (+ u_rr (/ u_r r) (/ u_phiphi (^ r 2))) -1) bv-puv '(= (u R phi) 0) '(r 0 R)))
        (eq2 '(= (+ u_rr (/ u_r r) (/ u_phiphi (^ r 2))) (* r (cos phi)))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-true (< (abs (- (bv-pv (bv-rhs r)) (bv-pv '(/ (- (^ R 2) (^ r 2)) 4)))) 1e-12))
    ; подделки: другой коэффициент и знак
    (let ((chk (lambda (e) (bv-pchk '(= (+ u_rr (/ u_r r) (/ u_phiphi (^ r 2))) -1) e '(= (u R phi) 0) '(bounded (u r phi) (= r 0)) '(r 0 R)))))
      (assert-equal (chk '(/ (- (^ R 2) (^ r 2)) 4)) #t)
      (assert-equal (chk '(/ (- (^ R 2) (^ r 2)) 2)) #f)
      (assert-equal (chk '(/ (- (^ r 2) (^ R 2)) 4)) #f))
    (let ((r2 (pdsolve eq2 bv-puv '(= (u R phi) (cos (* 2 phi))) '(r 0 R))))
      (assert-equal (pde-status r2) 'ok)
      (assert-equal (pde-field r2 :check) #t)
      (assert-true (< (abs (- (bv-pv (bv-rhs r2))
                              (bv-pv '(+ (* (^ R -2) (^ r 2) (cos (* 2 phi))) (* 1/8 (cos phi) (- (^ r 3) (* (^ R 2) r)))))))
                      1e-12)))))

(deftest "PDE.6b.1: шар, Нейман u_r(R,θ) = cos θ — u = C1 + r cos θ; l = 2; вне шара; несовместные данные"
  (let ((r (pdsolve bv-ball bv-buv '(= (u_r R theta) (cos theta)) '(r 0 R)))
        (r2 (pdsolve bv-ball bv-buv '(= (u_r R theta) (- (* 3 (^ (cos theta) 2)) 1)) '(r 0 R)))
        (e (pdsolve bv-ball bv-buv '(= (u_r R theta) (cos theta)) '(r R inf)))
        (bad (pdsolve bv-ball bv-buv '(= (u_r R theta) (+ 1 (cos theta))) '(r 0 R))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-equal (pde-field r :constants) '(C1))
    (assert-true (< (abs (- (bv-pv (bv-rhs r)) (bv-pv '(* r (cos theta))))) 1e-12))
    ; P_2: 3cos²θ − 1 = 2P_2, u = (R/2)(r/R)² · 2 P_2
    (assert-equal (pde-status r2) 'ok)
    (assert-true (< (abs (- (bv-pv (bv-rhs r2)) (bv-pv '(* (^ R -1) (^ r 2) (- (* 3/2 (^ (cos theta) 2)) 1/2))))) 1e-12))
    (assert-equal (pde-status e) 'ok)
    (assert-true (< (abs (- (bv-pv (bv-rhs e)) (bv-pv '(* -1/2 (^ R 3) (^ r -2) (cos theta))))) 1e-12))
    (assert-equal (pde-status bad) 'inconsistent)
    (let ((chk (lambda (a) (bv-bchk bv-ball a '(= (u_r R theta) (cos theta)) '(bounded (u r theta) (= r 0)) '(r 0 R)))))
      (assert-equal (chk '(* r (cos theta))) #t)
      (assert-equal (chk '(* -1 r (cos theta))) #f)
      (assert-equal (chk '(* (^ r 2) (cos theta))) #f))))

(deftest "PDE.6b.1: Пуассон в шаре — Δu = 1, u(R) = 0: (r² − R²)/6; с данными cos θ"
  (let* ((eq '(= (+ u_rr (/ (* 2 u_r) r) (/ u_thetatheta (^ r 2)) (/ (* (cos theta) u_theta) (* (^ r 2) (sin theta)))) 1))
         (r (pdsolve eq bv-buv '(= (u R theta) 0) '(r 0 R)))
         (r2 (pdsolve eq bv-buv '(= (u R theta) (cos theta)) '(r 0 R))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) #t)
    (assert-true (< (abs (- (bv-pv (bv-rhs r)) (bv-pv '(/ (- (^ r 2) (^ R 2)) 6)))) 1e-12))
    (assert-equal (pde-status r2) 'ok)
    (assert-equal (pde-field r2 :check) #t)
    (assert-true (< (abs (- (bv-pv (bv-rhs r2)) (bv-pv '(+ (/ (- (^ r 2) (^ R 2)) 6) (* (^ R -1) r (cos theta)))))) 1e-12))
    (assert-equal (bv-bchk eq '(/ (- (^ r 2) (^ R 2)) 3) '(= (u R theta) 0) '(bounded (u r theta) (= r 0)) '(r 0 R)) #f)))

(deftest "PDE.6b.1: тепло в круге с теплоизолированной границей u_r(R,t) = 0 — нули J₁ (J₀′ = −J₁), постоянная — среднее; подделки"
  (let* ((uv2 '(u r t))
         (eq '(= u_t (+ u_rr (/ u_r r))))
         (cs (list '(= (u_r 1 t) 0) '(= (u r 0) (^ r 2))))
         (r (apply pdsolve (append (list eq uv2) cs (list '(r 0 1)))))
         (rhs (bv-rhs r)))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-true (bv-has? rhs '(bessel-zero 1 n)))
    ; нулевая мода — среднее u(r,0) = r² по кругу: 1/2
    (assert-equal (cadr rhs) 1/2)
    (let ((chk (lambda (e) (apply pdsolve-check (append (list eq (list '= uv2 e) uv2) cs (list '(r 0 1) '(t 0 inf)))))))
      (assert-equal (chk rhs) 'partial)
      ; среднее потеряно
      (assert-equal (chk (caddr rhs)) #f)
      ; нули J₀ вместо нулей J₁ — условие Неймана нарушено
      (assert-equal (chk (bv-rep rhs '(bessel-zero 1 n) '(bessel-zero 0 n))) #f)
      ; знак затухания
      (assert-equal (chk (bv-rep rhs '(* -1 1 (^ (bessel-zero 1 n) 2) t (^ 1 -2)) '(* (^ (bessel-zero 1 n) 2) t))) #f))
    ; постоянные начальные данные — стационарно (среднее)
    (let ((c (pdsolve eq uv2 '(= (u_r 1 t) 0) '(= (u r 0) 5) '(r 0 1))))
      (assert-equal (pde-status c) 'ok)
      (assert-equal (bv-rhs c) 5))))

(deftest "PDE.6b.1: тепло в круге, u_r(R,t) = 0, символьные R и k: f = 1 − r²/R² → среднее 1/2"
  (let ((r (pdsolve '(= u_t (* k (+ u_rr (/ u_r r)))) '(u r t) '(= (u_r R t) 0) '(= (u r 0) (- 1 (/ (^ r 2) (^ R 2)))) '(r 0 R))))
    (assert-equal (pde-status r) 'ok)
    (assert-equal (pde-field r :check) 'partial)
    (assert-equal (cadr (bv-rhs r)) 1/2)))
