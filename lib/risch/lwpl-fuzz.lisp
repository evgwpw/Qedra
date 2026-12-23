; lib/risch/lwpl-fuzz.lisp — RISCH.LW.PL, подзадача П4: генератор подделок для W(u) и Li_s(u).
; Загружается явно из теста: (load "lib/risch/lwpl-fuzz.lisp") — как lib/risch/ne-fuzz.lisp.
;
; Чистая подделка: случайная элементарная G (детерминированное зерно) с одним из атомов lambert_w(u) или
; polylog(s, u), f = G′ через существующий diff. Для f функции П2/П3 обязаны вернуть ответ (проверенный int-check)
; или #f, но не сертификат «неэлементарно» (f элементарно интегрируема по построению).
; Смешанная подделка: f = G′ + N, N заведомо неэлементарна (e^{x²}, eˣ/x, sin x/x, 1/log x) — здесь ответа быть не должно,
; а сертификат (после встройки П5) обязан сохраниться.
; Вид u — из классов П1, которые покрывают П2 (u = a·x, a+b·x, a·x^n, a/x) и П3 (u = a·x^n, a/x^m).

(define lwpl-seed 20261220)
(define (lwpl-reset! s) (set! lwpl-seed s))
; линейный конгруэнтный генератор (параметры ANSI C), старшие биты — детерминированное зерно
(define (lwpl-rand n)
  (set! lwpl-seed (modulo (+ (* lwpl-seed 1103515245) 12345) 2147483648))
  (modulo (quotient lwpl-seed 65536) n))
(define (lwpl-pick l) (nth l (lwpl-rand (length l))))

(define lwpl-coefs '(1 2 3 -1 -2 5 1/2 -3/2 2/3 -3/4))
(define lwpl-wu '(x (* a x) (+ a (* b x)) (* a (^ x 2)) (* a (^ x 3)) (/ a x)))
(define lwpl-liu '((* a x) (* a (^ x 2)) (* a (^ x 3)) (/ a x) (/ a (^ x 2))))
(define lwpl-ne-list '((exp (^ x 2)) (/ (exp x) x) (/ (sin x) x) (/ 1 (log x))))

(define (lwpl-wpow w n) (if (= n 1) w (list '^ w n)))
(define (lwpl-xpow m) (if (= m 0) 1 (list '^ 'x m)))

; G с lambert_w(u): x^m·W^n, x^m/(1+W)^n, W^n/x^j, (x+k)·W^n
(define (lwpl-w-g)
  (let* ((u (lwpl-pick lwpl-wu)) (w (list 'lambert_w u))
         (c (lwpl-pick lwpl-coefs)) (m (lwpl-rand 4)) (n (+ 1 (lwpl-rand 3)))
         (j (+ 1 (lwpl-rand 3))) (k (lwpl-pick '(1 2 -1 -2))) (t (lwpl-rand 4)))
    (cond ((= t 0) (simplify (list '* c (lwpl-xpow m) (lwpl-wpow w n))))
          ((= t 1) (simplify (list '* c (lwpl-xpow m) (list '^ (list '+ 1 w) (- n)))))
          ((= t 2) (simplify (list '* c (lwpl-wpow w n) (list '^ 'x (- j)))))
          (else (simplify (list '* c (list '+ 'x k) (lwpl-wpow w n)))))))

; G с polylog(s, u): x^m·Li_s, Li_s/x^j, (x+k)·Li_s, (x²+kx+l)·Li_s (s = 2..4)
(define (lwpl-li-g)
  (let* ((u (lwpl-pick lwpl-liu)) (s (+ 2 (lwpl-rand 3)))
         (li (list 'polylog s u))
         (c (lwpl-pick lwpl-coefs)) (m (lwpl-rand 4))
         (j (+ 1 (lwpl-rand 3))) (k (lwpl-pick '(1 2 -1 -2)))
         (l (lwpl-pick '(0 1 2 3))) (t (lwpl-rand 4)))
    (cond ((= t 0) (simplify (list '* c (lwpl-xpow m) li)))
          ((= t 1) (simplify (list '* c li (list '^ 'x (- j)))))
          ((= t 2) (simplify (list '* c (list '+ 'x k) li)))
          (else (simplify (list '* c (list '+ (list '^ 'x 2) (list '* k 'x) l) li))))))

; n подделок одного вида; G пересобирается, пока diff не даст ненулевой f
(define (lwpl-make-pure kind n)
  (let loop ((i 0) (acc '()))
    (if (= i n)
        (reverse acc)
        (let* ((G (if (equal? kind 'w) (lwpl-w-g) (lwpl-li-g)))
               (f (try (simplify (diff 'x G)) (lambda (err) #f))))
          (if (and G f (not (equal? f 0))
                   (if (equal? kind 'w) (contains-sym? G 'lambert_w) (contains-sym? G 'polylog)))
              (loop (+ i 1) (cons (list f G) acc))
              (loop i acc))))))

; (lwpl-fakes) → 60 пар (f G): 30 с lambert_w, 30 с polylog; f = G′; зерно детерминировано.
(define (lwpl-fakes)
  (lwpl-reset! 20261220)
  (append (lwpl-make-pure 'w 30) (lwpl-make-pure 'li 30)))

; (lwpl-mixed-fakes) → 12 пар (f G): по 6 W и Li, f = G′ + N (N по кругу из lwpl-ne-list).
(define (lwpl-mixed-fakes)
  (lwpl-reset! 20261221)
  (let ((pure (append (lwpl-make-pure 'w 6) (lwpl-make-pure 'li 6))))
    (let loop ((l pure) (i 0) (acc '()))
      (if (null? l)
          (reverse acc)
          (let* ((G (cadr (car l)))
                 (N (nth lwpl-ne-list (modulo i (length lwpl-ne-list))))
                 (f (simplify (list '+ (diff 'x G) N))))
            (loop (cdr l) (+ i 1) (cons (list f G) acc)))))))

; --- символьные подделки (аудит сертификатов RISCH.LW.PL; research/risch/lwpl-cert.md) ---
; Назначение: сертификат «неэлементарно в классе …» не должен выдаваться на f = G′ с СИМВОЛЬНЫМИ
; показателями (m — множитель (d·x)^m, q — показатель x^q в аргументе W/Li). Формы G взяты из таблицы A
; записки (34 polylog-задачи с hyper( в эталоне) и их W-аналогов: там эталон требует гипергеометрической
; функции или класса «элементарные + Li» с ответом Li_{s+1}; f = G′ обязан получить ответ (проверенный
; int-check) или #f, но не сертификат. Показатели m, q — символы (не числа), поэтому класс ₂F₁-подобный.
(define lwpl-sym-gs
  (list
    ; polylog: x^m·Li_s(a·x), (d·x)^m·Li_s(a·x^2 / a·x^3), x^m·Li_s(a·x^q), (d·x)^m·Li_s(a·x^q)
    (list '* (list '^ 'x 'm) (list 'polylog 2 (list '* 'a 'x)))
    (list '* (list '^ 'x 'm) (list 'polylog 3 (list '* 'a 'x)))
    (list '* (list '^ (list '* 'd 'x) 'm) (list 'polylog 2 (list '* 'a (list '^ 'x 2))))
    (list '* (list '^ 'x 'm) (list 'polylog 2 (list '* 'a (list '^ 'x 'q))))
    (list '* (list '^ 'x 'm) (list 'polylog 3 (list '* 'a (list '^ 'x 'q))))
    (list '* (list '^ (list '* 'd 'x) 'm) (list 'polylog 4 (list '* 'a (list '^ 'x 3))))
    (list '* (list '^ 'x 'm) (list 'polylog 4 (list '* 'a (list '^ 'x 2))))
    (list '* (list '^ (list '* 'd 'x) 'm) (list 'polylog 3 (list '* 'a (list '^ 'x 'q))))
    ; lambert_w: x^m·W(a·x), (d·x)^m·W(a+b·x), x^m·W(a·x^2), (d·x)^m·W(a·x^q), x^m·W(a/x), x^q·W(a·x^q)
    (list '* (list '^ 'x 'm) (list 'lambert_w (list '* 'a 'x)))
    (list '* (list '^ (list '* 'd 'x) 'm) (list 'lambert_w (list '+ 'a (list '* 'b 'x))))
    (list '* (list '^ 'x 'm) (list 'lambert_w (list '* 'a (list '^ 'x 2))))
    (list '* (list '^ (list '* 'd 'x) 'm) (list 'lambert_w (list '* 'a (list '^ 'x 'q))))
    (list '* (list '^ 'x 'm) (list 'lambert_w (list '/ 'a 'x)))
    (list '* (list '^ 'x 'q) (list 'lambert_w (list '* 'a (list '^ 'x 'q))))))

; (lwpl-sym-fakes) → список пар (f G) с символьными показателями: f = G′, G содержит W/Li.
; f считается pl-diff (polylog.lisp): правило polylog-deriv оставляет в произведении остаток (diff u v),
; который pl-diff/pl-resolve снимает; для W остатка нет. Пара пропускается, если производная вырождена
; (f = 0 или остался невычисленный (diff …)) — G при этом не теряется, просто не попадает в список.
; Зерно фиксировано (lwpl-reset!), список G детерминированный — результат воспроизводим.
(define (lwpl-sym-fakes)
  (lwpl-reset! 20261222)
  (let loop ((l lwpl-sym-gs) (acc '()))
    (if (null? l)
        (reverse acc)
        (let* ((G (car l))
               (f (try (pl-diff 'x G) (lambda (err) (try (simplify (diff 'x G)) (lambda (e2) #f))))))
          (if (and f (not (equal? f 0)) (not (contains-sym? f 'diff))
                   (or (contains-sym? G 'polylog) (contains-sym? G 'lambert_w)))
              (loop (cdr l) (cons (list f G) acc))
              (loop (cdr l) acc))))))
