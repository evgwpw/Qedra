; pwabs.lisp — определённые интегралы с abs (шаг MIT.BEE.OFF), по образцу floor.lisp
;
; Идея: на отрезке [a, b] найти точки смены знака аргумента каждого «листового» узла (abs u) — нули числителя и знаменателя u
; (точные корни: solve; семейства x = x0 + k·T перечисляются по целым k внутри отрезка), разбить на куски, где знак u постоянен;
; на куске (abs u) заменяется на u или −u (знак — по трём внутренним точкам, должны совпасть), остаток интегрируется обычным
; integrate (быстрые формулы floor.lisp для многочлена и константы), ответ — сумма по кускам.
; Полнота точек: численный просмотр u по сетке — каждая смена знака между соседними узлами сетки обязана накрываться
; найденным точным корнем (иначе отказ #f, а не догадка). Итог сверяется квадратурой Гаусса — Лежандра ИСХОДНОЙ подынтегральной
; (ifl-verify). Отказ → вызывающий идёт прежним путём (невычисленная форма). Внутренние имена: pw-.
; Вложенные abs: куски считаются рекурсивно (внешний узел становится листовым после подстановки значений внутренних).

(module integrate
  (export))

(define pw-max-pieces 1500)

(define (pw-node? t) (and (pair? t) (equal? (car t) 'abs) (= (length t) 2)))
(define (pw-has? e) (and (pair? e) (or (pw-node? e) (any? pw-has? (cdr e)))))
(define (pw-leaf-nodes e)
  (cond ((not (pair? e)) '())
        ((and (pw-node? e) (not (pw-has? (cadr e)))) (list e))
        (else (ifl-uniq (append-map pw-leaf-nodes (cdr e))))))

; ---------- точные корни ----------
; семейство r(k), k — целый параметр solve (x = x0 + k·T): значения внутри (pa, pb) → список (число . точное) | #f
(define (pw-family r k pa pb)
  (let ((v0 (ifl-num (replace-expr r k 0))) (v1 (ifl-num (replace-expr r k 1))) (v2 (ifl-num (replace-expr r k 2))))
    (and v0 v1 v2
         (let ((d (- v1 v0)))
           (and (not (= d 0))
                (<= (abs (- v2 (+ v0 (* 2 d)))) (* 0.000000001 (+ 1 (abs v2))))
                (let* ((k1 (floor (/ (- pa v0) d))) (k2 (floor (/ (- pb v0) d)))
                       (klo (- (min k1 k2) 1)) (khi (+ (max k1 k2) 1)))
                  (and (<= (- khi klo) pw-max-pieces)
                       (let loop ((kk klo) (acc '()))
                         (if (> kk khi)
                             acc
                             (let* ((ex (simplify (replace-expr r k kk))) (v (ifl-num ex)))
                               (loop (+ kk 1) (if (and v (> v pa) (< v pb)) (cons (cons v ex) acc) acc))))))))))))

(define (pw-expand-root r x pa pb)
  (if (contains-sym? r 'root)
      #f
      (let ((ps (int-symbols r x)))
        (cond ((null? ps) (let ((v (ifl-num r))) (if (and v (> v pa) (< v pb)) (list (cons v (simplify r))) '())))
              ((pair? (cdr ps)) #f)
              (else (pw-family r (car ps) pa pb))))))

(define (pw-solve f x pa pb)
  (let ((S (try (let ((r (solve f x))) (and (equal? (type-of r) 'set) (set->list r))) (lambda (er) #f))))
    (and S
         (let ((parts (map (lambda (r) (pw-expand-root r x pa pb)) S)))
           (and (every? (lambda (r) r) parts) (apply append parts))))))

; полнота: каждая смена знака u на сетке накрыта найденным корнем
(define (pw-scan-ok? u x pa pb pts)
  (let* ((n (max 600 (* 8 (length pts))))
         (inner (ifl-samples pa pb n))
         (ss (append (if (< pa -100000000000.0) '() (list pa)) inner (if (> pb 100000000000.0) '() (list pb))))
         (vs (map (lambda (s) (ifl-at u x s)) ss))
         (known (map car pts)))
    (let loop ((s ss) (v vs) (prev #f))
      (cond ((null? s) #t)
            ((or (not (car v)) (= (car v) 0.0)) (loop (cdr s) (cdr v) prev))
            ((and prev (< (* (cdr prev) (car v)) 0)
                  (not (any? (lambda (r) (and (>= r (- (car prev) (* 0.000000001 (+ 1 (abs r)))))
                                              (<= r (+ (car s) (* 0.000000001 (+ 1 (abs r)))))))
                             known)))
             #f)
            (else (loop (cdr s) (cdr v) (cons (car s) (car v))))))))

; точки смены знака u внутри (p, q): список (позиция . точное x) | #f
(define (pw-breaks u x p q)
  (let ((pa (ifl-pos p)) (pb (ifl-pos q)))
    (and pa pb
         (if (x-free? u x)
             '()
             (let* ((tg (try (together u) (lambda (er) u)))
                    (parts (list (try (numer tg) (lambda (er) tg)) (try (denom tg) (lambda (er) 1))))
                    (rs (map (lambda (f) (if (x-free? f x) '() (pw-solve f x pa pb))) parts)))
               (and (every? (lambda (r) r) rs)
                    (let ((pts (ifl-merge-points (apply append rs))))
                      (and (pw-scan-ok? u x pa pb pts) pts))))))))

; ---------- куски ----------
; значение узла (abs u) на куске (pl, pr): u или −u | #f
(define (pw-node-val node x pl pr)
  (let* ((pa (ifl-pos pl)) (pb (ifl-pos pr)) (u (cadr node)))
    (and pa pb
         (let* ((ss (cond ((and (< pb 100000000000.0) (> pa -100000000000.0))
                           (map (lambda (t) (+ pa (* (- pb pa) t))) '(0.25 0.5 0.75)))
                          ((< pb 100000000000.0) (map (lambda (d) (- pb d)) '(10.0 1000.0 100000.0)))
                          ((> pa -100000000000.0) (map (lambda (d) (+ pa d)) '(10.0 1000.0 100000.0)))
                          (else '(-100.0 0.3 100.0))))
                (vs (map (lambda (s) (ifl-at u x s)) ss)))
           (and (every? (lambda (v) (and v (not (= v 0.0)))) vs)
                (cond ((every? (lambda (v) (> v 0)) vs) u)
                      ((every? (lambda (v) (< v 0)) vs) (list '* -1 u))
                      (else #f)))))))

; → список кусков (p q e') без abs | #f
(define (pw-pieces e x p q)
  (let ((nodes (pw-leaf-nodes e)))
    (if (null? nodes)
        (list (list p q e))
        (let ((bs (map (lambda (n) (pw-breaks (cadr n) x p q)) nodes)))
          (and (every? (lambda (b) b) bs)
               (let* ((pts (ifl-merge-points (apply append bs)))
                      (cuts (append (list (cons (ifl-pos p) p)) pts (list (cons (ifl-pos q) q)))))
                 (and (<= (length cuts) (+ pw-max-pieces 2))
                      (let loop ((cs cuts) (acc '()))
                        (if (null? (cdr cs))
                            (and (<= (length acc) pw-max-pieces) (reverse acc))
                            (let* ((pl (cdr (car cs))) (pr (cdr (cadr cs)))
                                   (vals (map (lambda (n) (pw-node-val n x pl pr)) nodes)))
                              (and (every? (lambda (v) v) vals)
                                   (let* ((e1 (simplify (ifl-subst-all e nodes vals))) (sub (pw-pieces e1 x pl pr)))
                                     (and sub (loop (cdr cs) (append (reverse sub) acc)))))))))))))))

(define (pw-compute e x a b)
  (set! ifl-slow-count 0)
  (set! ifl-templates '())
  (let ((pieces (pw-pieces (simplify e) x a b)))
    (and pieces (pair? pieces)
         (let ((vals (map (lambda (pc) (ifl-piece-int (caddr pc) x (car pc) (cadr pc) #f)) pieces)))
           (and (every? (lambda (v) v) vals)
                (let ((total (ifl-final (ifl-sum vals))))
                  (and (ifl-verify e x pieces vals) total)))))))

; определённый интеграл: значение или невычисленная форма (integrate e x a b)
(define (pw-definite e x a b)
  (let ((na (ifl-pos a)) (nb (ifl-pos b)))
    (cond ((not (and na nb)) (list 'integrate e x a b))
          ((< nb na) (let ((r (pw-definite e x b a))) (if (int-unevaluated? r) (list 'integrate e x a b) (simplify (- r)))))
          ((= na nb) 0)
          (else (or (int-guard (lambda () (pw-compute e x a b))) (list 'integrate e x a b))))))
