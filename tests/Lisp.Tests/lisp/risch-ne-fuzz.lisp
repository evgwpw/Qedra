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

; RISCH.ONLY.FIX: связанные показатели (x^m, x^(m·p+m+n+1), (…)^p) — элементарны при всех параметрах; G′ = f проверено
; численно при x > 0 независимо от Риша; сертификат «неэлементарно» (обычный или генерический) — ложен
(deftest "risch-ne-fuzz: связанные показатели — 10 подделок, первообразная верна, сертификата нет"
  (let ((fakes (nf-linked-fakes)))
    (assert-equal (length fakes) 10)
    (assert-true (every? (lambda (fk) (nf-pair-ok? (cadddr fk) (caddr fk))) fakes))
    (assert-equal (nft-certs (nft-verdicts fakes 20)) '())))

; RISCH.FALSENE.603: exp-константы в разных записях (exp(r)·exp(v) и exp(r+v), exp(r1)·exp(r2) и exp(r1+r2+v)),
; log(c/x), log(x²), log(log(c/x)). f = G′ с выписанной элементарной G (nf-expconst-ok? — численно) — сертификат ложен;
; ловушка именно в предпроверке Риша (rs-precheck-ne, частичные решения выключены), как в integrate/hebisch/603.
(deftest "risch-ne-fuzz: exp-константы (exp(r)·exp(v), exp(r+v)), log(c/x), log(x²), log(log(c/x)) — 6 подделок без сертификата"
  (let* ((fakes (nf-expconst-fakes 6 20261221))
         (bad (filter (lambda (fk)
                        (equal? (try (risch::rs-precheck-ne (integrate::int-norm (math-read (cadddr fk))) 'x)
                                     (lambda (e) 'err))
                                #t))
                      fakes)))
    (assert-equal (length fakes) 6)
    (assert-true (every? (lambda (fk) (nf-expconst-ok? (cadddr fk) (caddr fk))) fakes))
    (assert-equal (map car bad) '())))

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
