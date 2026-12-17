; RISCH.NE.AUDIT — подделки для сертификата «нет элементарной первообразной» (генератор lib/risch/ne-fuzz.lisp).
; Подделка f = G′ (G — случайная элементарная, детерминированное зерно) обязана получать от Риша ответ или «не знаю», но не
; сертификат; заведомо неэлементарные (e^{x²}, eˣ/x, sin x/x, 1/log x, log x·sin x) и смешанные G′ + N — сертификат.
; Неэлементарные идут первыми: состояние процесса (кэши) не должно менять вердикт следующих задач (ловушка кэша tan-системы).
(load "lib/risch/ne-fuzz.lisp")

(define (nft-verdicts fakes secs) (map (lambda (fk) (list (car fk) (nf-risch-one (cadddr fk) secs))) fakes))
(define (nft-certs vs) (map car (filter (lambda (v) (equal? (cadr v) #t)) vs)))
(define (nft-take-per-type fakes n)
  (filter (lambda (fk) (< (string->number (last (string-split (car fk) "-"))) n)) fakes))

(deftest "risch-ne-fuzz: кэш tan-системы — вердикт eˣ·sin x не зависит от предыдущей log x·sin x"
  (assert-equal (risch-nonelementary? (math-read "log(x)*sin(x)") 'x) #t)
  (assert-equal (risch-nonelementary? (math-read "log(x)*cos(x)") 'x) #t)
  (assert-equal (risch-nonelementary? (math-read "exp(x)*sin(x)") 'x) #f)
  (assert-equal (risch-nonelementary? (math-read "exp(x)*cos(x)") 'x) #f))

(deftest "risch-ne-fuzz: быстрая часть — по 2 подделки каждого типа без сертификата, неэлементарные с сертификатом"
  (let* ((pure (nft-verdicts (nf-pure-fakes) 10))
         (trap (nft-verdicts (nf-trap-fakes) 10))
         (fakes (nft-verdicts (nft-take-per-type (nf-fakes 16 20261217) 2) 5)))
    (assert-equal (nft-certs trap) '())
    (assert-equal (nft-certs fakes) '())
    (assert-equal (length (nft-certs pure)) (length pure))))

; полный набор: 14 типов × 16 = 224 подделки + 30 смешанных + 8 чистых (зёрна research/risch/ne-fuzz.lisp)
(deftest "risch-ne-fuzz: полный набор — 224 подделки без сертификата, смешанные с сертификатом"
  (let* ((pure (nft-verdicts (nf-pure-fakes) 20))
         (mixed (nft-verdicts (nf-mixed-fakes 6 17122026) 20))
         (fakes (nft-verdicts (append (nf-trap-fakes) (nf-fakes 16 20261217)) 20))
         (mixed-cert (nft-certs mixed)))
    (assert-equal (length fakes) 230)
    (assert-equal (nft-certs fakes) '())
    (assert-equal (length (nft-certs pure)) (length pure))
    ; смешанные: сертификат, кроме тех, где Риш не берёт и саму элементарную часть (радикалы — «не знаю»)
    (assert-true (>= (length mixed-cert) 23))
    (assert-true (every? (lambda (v) (or (equal? (cadr v) #t) (equal? (cadr v) 'unknown))) mixed))))
