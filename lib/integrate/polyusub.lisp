; integrate/polyusub.lisp — MIT.FAST: подстановка u = ∫(числитель) для дроби N(x)/D(x) с многочленами.
; Если g(x) = ∫N dx (многочлен степени k ≥ 2) и знаменатель — многочлен от g: D(x) = G(g(x)) (разложение по степеням g делением с
; остатком, все остатки — постоянные), то N dx = dg и ∫ N/D dx = ∫ du/G(u) при u = g(x).
; Пример: (2017·x^2016 + 2018·x^2017)/(1 + (x^2017 + x^2018)²) = d(x^2017 + x^2018)/(1 + (x^2017 + x^2018)²) → atan(x^2017 + x^2018);
; прямое разложение на простые дроби (степень 4036) не нужно. Тождество точное; ответ проверяет каскад (int-final).
(module integrate)

; коэффициенты разложения D по степеням g: (r0 r1 … rm) с D = Σ r_i g^i, все r_i — числа; #f, если остаток не постоянный
(define (pu-expand-in D g x)
  (let loop ((cur D) (acc '()) (steps 0))
    (cond ((> steps 400) #f)
          ((number? cur) (reverse (cons cur acc)))
          (else
           (let ((r (poly-remainder cur g x)) (q (poly-quotient cur g x)))
             (and (number? r) (not (equal? q 0))
                  (loop q (cons r acc) (+ steps 1))))))))

; до списка стратегий — только при степени знаменателя ≥ pu-early-degree (ниже прямой путь — простые дроби, ЛРТ — быстрее и даёт
; привычную форму); в списке стратегий (int-poly-usub) — без порога
(define pu-early-degree 30)
(define (int-poly-usub-early e x d) (int-poly-usub-min e x d pu-early-degree))
(define (int-poly-usub e x d) (int-poly-usub-min e x d 2))
(define (int-poly-usub-min e x d mindeg)
  (and (< d 2) (op-expr? e)
       (let* ((tg (int-guard (lambda () (together e)))))
         (and tg
              (let ((N (numer tg)) (D (denom tg)))
                (and (polynomial? N x) (polynomial? D x)
                     (let ((kn (degree N x)) (kd (degree D x)))
                       ;; необходимое условие D = G(g), g′ = N: D′ = G′(g)·N, то есть N делит D′ — дёшево, до интеграла g и деления на g
                       (and (>= kn 1) (>= kd mindeg) (equal? (poly-remainder (diff x D) N x) 0)
                            (let* ((g (int-poly-integral N x)) (k (degree g x)))
                              (and (>= k 2) (= (mod kd k) 0)
                                   (let ((cs (pu-expand-in D g x)))
                                     ;; G линейный (D = d0 + d1·g) берётся только в раннем вызове: при малой степени это простая подстановка int-usub
                                     (and cs (> (length cs) (if (>= mindeg pu-early-degree) 1 2))
                                          (let* ((u (int-uvar d))
                                                 (G (simplify (cons '+ (map2 (lambda (c i) (list '* c (list '^ u i))) cs (range (length cs))))))
                                                 (r (int-go (list '^ G -1) u (+ d 1))))
                                            (and r (not (contains-sym? r 'integrate))
                                                 (simplify (replace-expr r u g))))))))))))))))

(int-add-strategy int-poly-usub)
