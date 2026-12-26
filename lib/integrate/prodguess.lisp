; integrate/prodguess.lisp — MIT.FAST: сумма произведений как полная производная V·B.
; Подынтегральное f = t₁ + t₂ + …; для каждого слагаемого tᵢ = A·B (A — подмножество его x-зависимых множителей, B — остальное)
; берётся V = ∫A dx (короткая попытка каскада) и пробуется F = V·B: F′ = A·B + V·B′. Если проверка дифференцированием (int-check)
; принимает F как первообразную всей суммы f — ответ. Пример (mit_bee_official/451):
;   sin x·sin(sin x)·sin(cos x) + cos x·cos(sin x)·cos(cos x) = (sin(sin x)·cos(cos x))′:
;   A = cos x·cos(sin x), V = sin(sin x), B = cos(cos x).
; Это запасная ступень (после отказа каскада, int-quick-fallbacks): решённые задачи она не меняет. Ответ принимает int-check.
(module integrate)

(define pg-max-xfactors 4)    ; не больше стольких x-зависимых множителей в слагаемом (2^k подмножеств)
(define pg-max-candidates 24) ; всего пробных F на задачу
(define pg-inner-secs 0.4)    ; номинальные секунды на ∫A

; все непустые собственные подмножества списка (порядок элементов сохраняется)
(define (pg-subsets l)
  (if (null? l)
      '(())
      (let ((rest (pg-subsets (cdr l))))
        (append (map (lambda (s) (cons (car l) s)) rest) rest))))
(define (pg-proper-subsets l)
  (filter (lambda (s) (and (pair? s) (< (length s) (length l)))) (pg-subsets l)))

(define (pg-factors t) (if (and (op-expr? t) (equal? (car t) '*)) (cdr t) (list t)))
(define (pg-mul fs) (cond ((null? fs) 1) ((null? (cdr fs)) (car fs)) (else (cons '* fs))))

; кандидаты (A . B) по слагаемому: A — подмножество x-зависимых множителей
(define (pg-splits t x)
  (let* ((fs (pg-factors t)) (xs (filter (lambda (f) (not (x-free? f x))) fs)) (cs (filter (lambda (f) (x-free? f x)) fs)))
    (if (or (< (length xs) 2) (> (length xs) pg-max-xfactors))
        '()
        (map (lambda (a) (cons (pg-mul a) (pg-mul (append cs (filter (lambda (f) (not (member? f a))) xs)))))
             (pg-proper-subsets xs)))))

(define (int-prod-guess f x)
  (and (op-expr? f) (equal? (car f) '+) (> (length f) 2)
       (let loop ((cands (take (append-map (lambda (t) (pg-splits t x)) (cdr f)) pg-max-candidates)))
         (if (null? cands)
             #f
             (let* ((a (car (car cands))) (b (cdr (car cands)))
                    (v (int-capped pg-inner-secs (lambda () (int-go (simplify a) x 1)))))
               (or (and v (not (equal? v 'unknown)) (not (int-has-integrate? v))
                        (let ((F (simplify (list '* v b))))
                          (and (int-check F f x) F)))
                   (loop (cdr cands))))))))

(define (int-prod-fallback f x)
  (and (not (int-ne-proved? f x))
       (let ((r (with-step ('int-rewrite "Сумма произведений — полная производная" (int-form f x)
                                       :comment "запасная ступень: слагаемое A·B, V = ∫A, F = V·B; проверка дифференцированием приняла F как первообразную всей суммы"
                                       :after (lambda (v) (if v (int-p v) "")))
                  (int-guard-raw (lambda () (int-prod-guess f x))))))
         (and r (not (equal? r 'unknown)) (not (int-has-integrate? r)) r))))
