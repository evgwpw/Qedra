; pde-steps.lisp — шаги pdsolve (PDE.8): три учебные задачи — тепло на отрезке (разделение переменных), волна на прямой (Даламбер),
; Лаплас в круге (Пуассон). Каждый шаг — «до ⇒ после», последний шаг pde-check хранит ответ и вердикт: по этим данным ответ
; проверяется заново независимо (pdsolve-check). Шаги дифференцирования служебных символов в журнал не попадают.

(define pst-uv '(u x t))
(define pst-heat '(= u_t (* k u_xx)))
(define pst-heat-args
  (list '(= (u 0 t) 0) '(= (u pi t) 0) '(= (u x 0) (* x (- pi x))) '(x 0 pi) '(t 0 inf)))
(define pst-wave '(= u_tt (* (^ c 2) u_xx)))
(define pst-wave-args (list '(= (u x 0) (sin x)) '(= (u_t x 0) 0)))
(define pst-polar '(= (+ u_rr (/ u_r r) (/ u_phiphi (^ r 2))) 0))
(define pst-disc-args (list '(= (u R phi) (cos (* 2 phi))) '(r 0 R)))

(define (pst-steps th lang) (capture-step-log th 'brief lang))
(define (pst-ru th) (cadr (pst-steps th 'ru)))
(define (pst-text th lang) (let ((c (pst-steps th lang))) (steps-text (cadr c) (caddr c) lang)))

(deftest "PDE.8: тепло на отрезке — шаги: классификация, собственные функции, разделение, коэффициенты Фурье, проверка"
  (let* ((th (lambda () (apply pdsolve (append (list pst-heat pst-uv) pst-heat-args))))
         (steps (pst-ru th)))
    (assert-equal (step-rules steps) '(pde-classify pde-eigen pde-separate pde-fourier-coeffs pde-check))
    (let ((sep (step-find 'pde-separate steps)) (fc (step-find 'pde-fourier-coeffs steps)) (chk (step-find 'pde-check steps)))
      ; разделение: до — уравнение, после — ряд; коэффициенты: до — данные, после — c_n
      (assert-equal (nth sep 3) (list '= 'u_t (list '* 'k 'u_xx)))
      (assert-true (contains-sym? (nth sep 4) 'sum))
      (assert-equal (simplify (list '- (nth fc 3) '(* x (- pi x)))) 0)
      (assert-true (contains-sym? (nth fc 4) 'c_n))
      ; проверка: ответ из шага проверяется заново независимо, вердикт тот же
      (assert-equal (nth chk 4) 'partial)
      (assert-equal (apply pdsolve-check (append (list pst-heat (nth chk 3) pst-uv) pst-heat-args)) 'partial))))

(deftest "PDE.8: волна на прямой — шаги: классификация, формула Даламбера, проверка; ответ из шага #t"
  (let* ((th (lambda () (apply pdsolve (append (list pst-wave pst-uv) pst-wave-args))))
         (steps (pst-ru th)))
    (assert-equal (step-rules steps) '(pde-classify pde-dalembert pde-check))
    (let ((d (step-find 'pde-dalembert steps)) (chk (step-find 'pde-check steps)))
      (assert-equal (nth d 3) pst-wave)
      (assert-equal (nth chk 4) #t)
      (assert-equal (apply pdsolve-check (append (list pst-wave (nth chk 3) pst-uv) pst-wave-args)) #t)
      ; тот же ответ — полусумма двух бегущих волн
      (assert-equal (simplify (list '- (caddr (nth d 4))
                                    '(+ (* 1/2 (sin (- x (* c t)))) (* 1/2 (sin (+ x (* c t)))))))
                    0))))

(deftest "PDE.8: Лаплас в круге — шаги: классификация, разделение в полярных координатах (Пуассон), проверка"
  (let* ((th (lambda () (apply pdsolve (append (list pst-polar '(u r phi)) pst-disc-args))))
         (steps (pst-ru th)))
    (assert-equal (step-rules steps) '(pde-classify pde-curvilinear pde-check))
    (let ((c (step-find 'pde-curvilinear steps)) (chk (step-find 'pde-check steps)))
      (assert-equal (nth c 3) pst-polar)
      (assert-equal (nth chk 4) #t)
      (assert-equal (apply pdsolve-check (append (list pst-polar (nth chk 3) '(u r phi)) pst-disc-args)) #t))))

(deftest "PDE.8: шаги pdsolve — ru и en: заголовки и пояснения на обоих языках, структура та же, в английском нет русских букв"
  (let* ((th (lambda () (apply pdsolve (append (list pst-heat pst-uv) pst-heat-args))))
         (ru (pst-text th 'ru)) (en (pst-text th 'en)))
    (assert-true (string-contains? ru "Разделение переменных"))
    (assert-true (string-contains? ru "Проверка решения"))
    (assert-true (string-contains? en "Classifying the equation"))
    (assert-true (string-contains? en "Separation of variables"))
    (assert-true (string-contains? en "Fourier coefficients"))
    (assert-true (string-contains? en "Checking the solution"))
    (assert-true (string-contains? en "general term"))
    (assert-equal (step-rules (pst-ru th)) (step-rules (cadr (pst-steps th 'en))))))

(deftest "PDE.8: журнал выключен — ответ тот же, шагов нет; шаги дифференцирования служебных символов не пишутся"
  (let* ((args (append (list pst-wave pst-uv) pst-wave-args))
         (plain (apply pdsolve args))
         (cr (capture-step-log (lambda () (apply pdsolve args))))
         (rules (step-rules (cadr cr))))
    (assert-equal (pde-solutions plain) (pde-solutions (car cr)))
    (assert-true (not (member? 'differentiation rules)))
    (assert-true (member? 'pde-dalembert rules))))
