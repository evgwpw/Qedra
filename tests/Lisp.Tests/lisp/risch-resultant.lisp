; RISCH.RESULTANT: резольвента ЛРТ по значениям z (интерполяция) и S_c = НОД(d, a − c·Dd) для константных корней без ПРС.
; Башня ℚ(x)(log x): θ = %t1. Внутренние имена — risch::rs-…

(define rr-A (risch::rs-extend (risch::rs-tower 'x) '%t1 'log 'x))
(define (rr-P e) (risch::rs-from-expr e '%t1))
(define rr-d (rr-P '(- (^ %t1 2) 1)))
(define rr-a (rr-P '(* -2 (^ x -1))))
(define rr-Dd (risch::rs-deriv-poly rr-A rr-d))
(define rr-b (risch::rs-sub (risch::rs-rem rr-a rr-d) (risch::rs-scale rr-Dd risch::rs-z)))
(define (rr-zero? e) (risch::rs-zero? (risch::rs-nf e)))

(deftest "risch-resultant/1: резольвента по значениям z совпадает с резольвентой Евклидом (−2/x/(θ² − 1): z² − 1 с точностью до множителя)"
  (let ((r1 (risch::rs-resultant rr-d rr-b)) (r2 (risch::rs-resultant-z rr-d rr-b)) (r3 (risch::rs-resultant-interp rr-d rr-b)))
    (assert-true (rr-zero? (list '+ r1 (list '* -1 r2))))
    (assert-true (rr-zero? (list '+ r1 (list '* -1 r3))))
    (assert-equal (degree r3 risch::rs-z) 2)))

(deftest "risch-resultant/2: два константных корня ±1 — одна пара (Q S) без ПРС (S склеен по корням), S степени 1, флаг «элементарно»"
  (let* ((r (risch::rs-residue-reduce rr-A rr-a rr-d)) (es (car r)))
    (assert-equal (cadr r) #t)
    (assert-equal (length es) 1)
    (assert-equal (car (car es)) (list 1 0 -1))
    (assert-equal (risch::rs-deg (cadr (car es))) 1)
    (let ((F (risch::rs-residue-integral rr-A rr-a rr-d 't '((%t1 (log x))))))
      (assert-true (int-check (car F) '(* -2 (^ x -1) (^ (- (^ (log x) 2) 1) -1)) 'x)))))

(deftest "risch-resultant/3: подделка — Q = z² − 2 (корни не из K): быстрый путь не срабатывает (#f), остаётся ПРС"
  (assert-equal (risch::rs-lrt-linear-S rr-d rr-b (list 1 0 -2) 1) #f))

(deftest "risch-resultant/4: подделка — Q = z² − 1, но кратность m = 2 (НОД степени 1): быстрый путь отвергает (#f)"
  (assert-equal (risch::rs-lrt-linear-S rr-d rr-b (list 1 0 -1) 2) #f)
  (assert-true (pair? (risch::rs-lrt-linear-S rr-d rr-b (list 1 0 -1) 1))))

(deftest "risch-resultant/5: hebisch/7783 — ln(1 + (x − 390625/ln x)/ln(x ln 3) + x): две константы-вычета ±1, ответ эталону (источник) равен с точностью до константы (было: отказ за 30 с)"
  (let* ((f (math-eval "(x*log(x)^2*log(x*log(3))^2+(x*log(x)^2+390625)*log(x*log(3))-x*log(x)^2+390625*log(x))/((x^2+x)*log(x)^2*log(x*log(3))^2+(x^2*log(x)^2-390625*x*log(x))*log(x*log(3)))"))
         (ref (math-eval "log(1+(x-390625/log(x))/log(x*log(3))+x)"))
         (r (risch-integrate f 'x)))
    (assert-true (pair? r))
    (assert-true (not (contains-sym? r 'integrate)))
    (assert-true (int-check ref f 'x))
    (assert-true (int-check r f 'x))))
