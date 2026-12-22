; rubi/utils-c.lisp — утилиты, нужные только правилам главы 4 (карточка C задания RUBI.CH, фаза 2).
; Файл грузит движок (lib/rubi/engine.lisp, rubi-chapter-utils) перед правилами главы 4.
; Источник: Rubi 4.17.3.0, commit 61e9c18ea248061cd83c67882f7c91a73cef912d, IntegrationUtilityFunctions.m.
; Здесь только то, чего в общем utils.lisp нет вовсе; общие утилиты (Known*IntegrandQ, InertTrigQ,
; TrigSimplifyQ) определены в utils.lisp и здесь не переопределяются.
(module rubi)

; Есть ли в выражении голова тригонометрии (активной: sin…csc, sinh…csch). Инертные головы порта —
; отдельные символы i-sin…i-csc (RUBI.INERT.HEADS), их проверяют rubi-inert-trig-free-q и rubi-inert-head-q.
(define (rubi-has-trig-head? u)
  (cond ((not (pair? u)) #f)
        ((member? (car u) (rubi-trig-heads)) #t)
        (else (any? rubi-has-trig-head? (cdr u)))))

; InertTrigFreeQ[u] — IUF.m:6173: u свободно от инертных тригонометрических функций (шесть строчных голов).
; Индексы выражений на пути бывают в обеих записях: правые части правил дают активные головы, а подзадача
; проходит шлюз DeactivateTrig и уже инертна. Поэтому «свободно» = нет ни инертных, ни активных голов.
(define (rubi-inert-trig-free-q u)
  (not (or (rubi-inert-head-present? u) (rubi-has-trig-head? u))))

; Правило 4.7.5 #70 (ExpandTrig, IUF.m:6148) в источнике срабатывает только на инертную тригонометрию
; (условие Not[InertTrigFreeQ[u]] — шесть строчных голов); активные Sin/Cos его не запускают. В порте
; инертные головы — символы i-sin…i-csc; к ним добавлены оставленные головами sec/csc/tan/cot активной
; записи (RUBI.FLAGS.A) — иначе раскрытие шло бы и на активном cos/(a+b sin)^n (класс K3: форму
; (a+b sin)^-2 терял 4.7.6 #19).
(define (rubi-inert-head-q u)
  (cond ((not (pair? u)) #f)
        ((member? (car u) (rubi-inert-trig-heads)) #t)
        ((member? (car u) (list 'sec 'csc 'tan 'cot)) #t)
        (else (any? rubi-inert-head-q (cdr u)))))

; FunctionOfTrigOfLinearQ[u,x] — IUF.m:4358-4361, две клаузы-синонима (RUBI-21: раньше здесь была одна
; своя проверка «есть голова тригонометрии и всё выражение из + - * / ^ и тригонометрии линейных
; аргументов» — она мягче источника: на 4.1.10/244 (e1+f*x)*sin(c+d*x)/(a+b*sin(c+d*x))^2 источник даёт
; False, порт — #t):
;   1) MatchQ[u, (c_.+d_.*x)^m_.*(a_.+b_.*trig_[e_.+f_.*x])^n_. /;
;        FreeQ[{a,b,c,d,e,f,m,n},x] && (TrigQ[trig] || HyperbolicQ[trig])];
;   2) Not[MemberQ[{Null,False}, FunctionOfTrig[u,Null,x]]] && AlgebraicTrigFunctionQ[u,x].
; Клауза 1 — образец-произведение: Plus/Times в источнике плоские, ^m_. и ^n_. — Optional с умолчанием 1
; (без показателя — сам множитель), поэтому образец совпадает и с одним множителем; проверяем структурно.
(define (rubi-foq-power-parts v)              ; (base . n) для base^n; sqrt(u) — это Power[u, 1/2] источника
  (cond ((rubi-powerq v) (cons (cadr v) (caddr v)))
        ((and (pair? v) (equal? (car v) 'sqrt) (= (length v) 2)) (cons (cadr v) 1/2))
        (else (cons v 1))))
(define (rubi-foq-linear-power-q v x)        ; (c_.+d_.*x)^m_. при FreeQ[c,d,m,x]
  (let ((p (rubi-foq-power-parts v)))
    (and (rubi-freeq (cdr p) x) (rubi-linear-match-q (car p) x))))
(define (rubi-foq-trig-term-q t x)            ; b_.*trig_[e_.+f_.*x] при FreeQ[b,e,f,x]
  (let ((fs (if (rubi-productq t) (cdr t) (list t))))
    (let loop ((l fs) (hit 0) (ok #t))
      (cond ((null? l) (and ok (= hit 1)))
            ((and (pair? (car l)) (= (length (car l)) 2) (member? (car (car l)) (rubi-trig-heads))
                  (rubi-linear-match-q (cadr (car l)) x))
             (if (= hit 0) (loop (cdr l) 1 ok) (loop (cdr l) hit #f)))
            ((rubi-freeq (car l) x) (loop (cdr l) hit ok))
            (else (loop (cdr l) hit #f))))))
(define (rubi-foq-trig-power-q v x)           ; (a_.+b_.*trig_[e_.+f_.*x])^n_. при FreeQ[a,b,e,f,n,x]
  (let* ((p (rubi-foq-power-parts v))
         (base (car p))
         (n (cdr p))
         (ts (if (rubi-sumq base) (cdr base) (list base))))
    (and (rubi-freeq n x)
         (let loop ((l ts) (hit 0) (ok #t))
           (cond ((null? l) (and ok (= hit 1)))
                 ((rubi-foq-trig-term-q (car l) x)
                  (if (= hit 0) (loop (cdr l) 1 ok) (loop (cdr l) hit #f)))
                 ((rubi-freeq (car l) x) (loop (cdr l) hit ok))
                 (else (loop (cdr l) hit #f)))))))
(define (rubi-foq-product-shape-q u x)
  (cond ((rubi-foq-linear-power-q u x) #t)    ; вторая Optional-группа опущена (умолчание 1)
        ((rubi-foq-trig-power-q u x) #t)      ; первая Optional-группа опущена
        ((rubi-productq u)
         (let loop ((l (cdr u)) (acc '()))
           (and (pair? l)
                (or (and (rubi-foq-trig-power-q (car l) x)
                         (rubi-foq-linear-power-q (rubi-times-of (append acc (cdr l))) x))
                    (loop (cdr l) (append acc (list (car l))))))))
        (else #f)))
(define (rubi-function-of-trig-of-linear-q u x)
  (or (rubi-foq-product-shape-q u x)
      (let ((w (rubi-function-of-trig-v u 'null x)))   ; FunctionOfTrig[u,Null,x] — трёхаргументная форма,
        (and w (not (equal? w 'null))                  ; без ActivateTrig и без замены Null на False
             (rubi-algebraic-trig-function-q u x)))))
