; king.lisp — определённые интегралы по симметрии отрезка (шаг MIT.BEE.OFF; «свойство короля» учебных приёмов)
;
; Два отображения φ отрезка [a, b]: отражение x → a + b − x и сдвиг на полуотрезок x → x + (b − a)/2 (на [a, a + h], h = (b−a)/2).
; Если f(x) + f(φ(x)) = c (постоянная), то I = c·(b − a)/2 (отражение: 2·I = ∫ (f(x) + f(a+b−x)) dx = c·(b − a);
; сдвиг: I = ∫_a^{a+h} (f(x) + f(x+h)) dx = c·h). Частные случаи: c = 0 (нечётность относительно середины: f(−x) = −f(x) на [−L, L],
; sin(sin x − x) на [0, 2π]; tan(cos x) на [0, 2π] — сдвиг на π) и c = 1 (1/(1 + tan^p x) на [0, π/2], √x/(√(2012−x) + √x)).
; Предпроверка — по числовым точкам (дёшево: нет постоянной суммы — сразу отказ, прежний путь не затронут; точки, где вычисление
; не удалось (переполнение tan^2017 у концов), пропускаются, годных точек не меньше 5). Постоянная — точно (simplify), иначе рациональный
; кандидат со знаменателем ≤ 1000. Значение сверяется квадратурой ИСХОДНОЙ подынтегральной (int-quad-agrees?, допуск 1e-6) —
; кандидат, не совпавший с интегралом, отвергается; расходимость (definite-convergence) и неограниченность на точках — отказ.
; Для (−∞, ∞) только отражение, c = 0 и доказанная сходимость (квадратуры нет). С floor/ceiling не применяется (см. kg-try).
; Отказ → прежний путь. Внутренние имена: kg-.

(module integrate
  (export))

(define kg-ts '(0.113 0.231 0.347 0.463 0.581 0.697 0.809 0.923 0.3 0.4 0.55 0.6 0.7))
(define kg-bound 1000000.0)

; рациональное число со знаменателем ≤ 1000, совпадающее с v до 1e-9 | #f
(define (kg-rational v)
  (let loop ((d 1))
    (if (> d 1000)
        #f
        (let ((n (floor (+ (* v d) 0.5))))
          (if (< (abs (- (* v d) n)) (* 0.000000001 d)) (/ n d) (loop (+ d 1)))))))

; числовая предпроверка: f(p) + f(φ(p)) одно и то же число во всех годных точках → это число | #f
(define (kg-const-num e x pts img)
  (let* ((raw (map (lambda (p) (cons (ifl-at e x p) (ifl-at e x (img p)))) pts))
         (good (filter (lambda (pr) (and (car pr) (cdr pr))) raw)))
    ; INT.CHECK.SIGN (mit_bee_official/426): x^2024·(1 − x^2025)^2025 в точках 0,1…0,9 ≈ 1e-300…0: «сумма постоянна = 0» —
    ; недоказательство, а квадратура с абсолютным допуском 1e-6 принимала 0 вместо 1/(2025·2026) ≈ 2,4e-7. Нужна точка, где
    ; сами значения не малы.
    (and (>= (length good) 5)
         (any? (lambda (pr) (> (+ (abs (car pr)) (abs (cdr pr))) 0.001)) good)
         (every? (lambda (pr) (and (< (abs (car pr)) kg-bound) (< (abs (cdr pr)) kg-bound))) good)
         (let* ((vs (map (lambda (pr) (+ (car pr) (cdr pr))) good))
                (c (/ (apply + vs) (length vs))))
           (and (every? (lambda (v) (<= (abs (- v c)) (* 0.00000001 (+ 1 (abs c))))) vs) c)))))

; shift? — сдвиг на полуотрезок (точки — на нижней половине), иначе отражение
(define (kg-try-map e x a b na nb inf2 shift?)
  (let* ((h (if inf2 0 (- nb na)))
         (sn (if inf2 0.0 (+ na nb)))
         (pts (cond (inf2 '(0.3 1.1 2.7 5.3 9.1 0.7 1.9))
                    (shift? (map (lambda (t) (+ na (* (/ h 2) t))) kg-ts))
                    (else (map (lambda (t) (+ na (* h t))) kg-ts))))
         (img (if shift? (lambda (p) (+ p (/ h 2))) (lambda (p) (- sn p))))
         (cn (kg-const-num e x pts img)))
    (and cn
         (let* ((cv (definite-convergence e x a b))
                (xi (if shift?
                        (simplify (list '+ x (list '/ (list '- b a) 2)))
                        (simplify (list '- (if inf2 0 (simplify (list '+ a b))) x))))
                (s (simplify (list '+ e (replace-expr e x xi))))
                (c (if (x-free? s x) s (kg-rational cn))))
           (and c
                (not (and (pair? cv) (equal? (car cv) 'divergent)))
                (if inf2
                    (and (equal? c 0) (equal? cv 'convergent) 0)
                    (let ((v (simplify (list '* c (list '/ (list '- b a) 2)))))
                      (and (int-quad-agrees? e x a b v '()) v))))))))

(define (kg-try e x a b)
  (let* ((inf2 (and (equal? a '-inf) (equal? b 'inf)))
         (na (and (not (int-inf? a)) (int-num a)))
         (nb (and (not (int-inf? b)) (int-num b))))
    (and (or inf2 (and na nb (< na nb)))
         (not (x-free? e x))
         ; floor/ceiling — кусочно-постоянная с тысячами кусков: числовые точки не доказывают постоянство суммы (ceiling(2025/floor x) −
         ; floor(2025/ceiling x) на [1, 2025]: сумма 2 на 13 точках, но 1014 на (1, 2)), квадратура на скачках не сверяет — отказ
         (not (ifl-has? e))
         ; многочлен берётся обычным путём (у линейного f сумма постоянна, но форма ответа c·(b−a)/2 иная: π(2π−2) вместо 2π² − 2π)
         (not (polynomial? e x))
         (or (kg-try-map e x a b na nb inf2 #f)
             (and (not inf2) (kg-try-map e x a b na nb inf2 #t))))))
