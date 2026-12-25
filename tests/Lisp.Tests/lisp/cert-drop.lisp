; CERT.DROP — резольвента ЛРТ (rs-resultant-z): бюджет Евклида и память вызовов (reduce.lisp).
; Причина потери сертификатов r253 → r254: Евклид стоит 32–60 млн работы (больше прежнего порога 24 млн), отказ по бюджету повторялся в каждом
; из трёх вызовов за задачу, а вычисление по значениям не успевало и прерывалось бюджетом ступени — ступень впустую съедала время.
; Башня ℚ(x)(log x): θ = %t1, как в risch-resultant.lisp (имена с префиксом cd-, окружение общее).

(define cd-A (risch::rs-extend (risch::rs-tower 'x) '%t1 'log 'x))
(define (cd-P e) (risch::rs-from-expr e '%t1))
(define cd-d (cd-P '(- (^ %t1 2) 1)))
(define cd-a (cd-P '(* -2 (^ x -1))))
(define cd-Dd (risch::rs-deriv-poly cd-A cd-d))
(define cd-b (risch::rs-sub (risch::rs-rem cd-a cd-d) (risch::rs-scale cd-Dd risch::rs-z)))
(define (cd-zero? e) (risch::rs-zero? (risch::rs-nf e)))

(deftest "cert-drop/1: память резольвенты — второй вызов с теми же (d, b) берёт запись, значение то же, что у Евклида"
  (set! risch::rs-resultant-memo '())
  (let* ((r1 (risch::rs-resultant-z cd-d cd-b)) (hit (assoc (cons cd-d cd-b) risch::rs-resultant-memo)))
    (assert-true hit)
    (assert-true (cd-zero? (list '+ r1 (list '* -1 (risch::rs-resultant cd-d cd-b)))))
    (assert-equal (risch::rs-resultant-z cd-d cd-b) r1)
    (assert-equal (length risch::rs-resultant-memo) 1)))

(deftest "cert-drop/2: подделка — запись «Евклид отказал» (interp) ведёт по значениям: результат тот же, запись заменяется значением"
  (set! risch::rs-resultant-memo (list (cons (cons cd-d cd-b) 'interp)))
  (let ((r (risch::rs-resultant-z cd-d cd-b)))
    (assert-true (cd-zero? (list '+ r (list '* -1 (risch::rs-resultant cd-d cd-b)))))
    (assert-true (not (equal? (cdr (assoc (cons cd-d cd-b) risch::rs-resultant-memo)) 'interp)))))

(deftest "cert-drop/3: подделка — запись другой пары (d, b) не отдаётся: ответ считается заново и отличается от подложенного"
  (set! risch::rs-resultant-memo (list (cons (cons cd-d (list 1 2)) 12345)))
  (let ((r (risch::rs-resultant-z cd-d cd-b)))
    (assert-true (not (equal? r 12345)))
    (assert-true (cd-zero? (list '+ r (list '* -1 (risch::rs-resultant cd-d cd-b)))))))

(deftest "cert-drop/4: память ограничена 8 записями"
  (set! risch::rs-resultant-memo '())
  (for-each (lambda (k) (risch::rs-resultant-memo-put! (list k) (list 1) k)) (range 20))
  (assert-equal (length risch::rs-resultant-memo) 8)
  (assert-equal (cdr (car risch::rs-resultant-memo)) 19))

(deftest "cert-drop/5: бюджет Евклида без числовых ядер не меньше стоимости на sech(c+dx)/((a+b sinh(c+dx))(e1+fx)) и coth/csch (31–70 млн; прежние 24 млн отказывали), с числовыми ядрами — прежние 24 млн"
  (assert-true (>= risch::rs-resultant-direct-work 80000000))
  (assert-equal risch::rs-resultant-direct-work-const 24000000))

(deftest "cert-drop/5б: числовое ядро — константа ветви %bcN (7783), %ceN/%rsE, log/exp от рационального числа; параметры a, c, e1 и переменная резольвенты %rsz — не ядро"
  (assert-true (risch::rs-const-kernel? (list (list '+ 'x (list '* 2 '%bc1)) 1)))
  (assert-true (risch::rs-const-kernel? (list '%ce2 1)))
  (assert-true (not (risch::rs-const-kernel? (list '%rsz '%t1))))
  (assert-true (risch::rs-const-kernel? (list (list '+ 'x (list 'log 3)) 1)))
  (assert-true (risch::rs-const-kernel? (list (list '* 2 (list '^ 'E 25)))))
  (assert-true (risch::rs-const-kernel? (list 1 (list '* 'a (list 'exp 25)))))
  (assert-true (not (risch::rs-const-kernel? (list (list '+ 'x (list 'log 'a)) (list 'exp 'c) 1)))))

; Сквозная проверка (sech(c+dx)/((a+b sinh(c+dx))(e1+fx)): неэлементарность за бюджет каскада, 12–20 с) — в тест не входит (Slow требует правки
; списка slowCases в F#); смотреть по tools/coord/rerun-lost.mjs на research/integration-suites/cert-drop.tsv и по пилоту.
