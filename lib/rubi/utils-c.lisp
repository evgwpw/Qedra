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

; Алгебраическая функция от тригонометрии: только + - * / ^ и тригонометрия, у каждой — линейный аргумент
; (свободный от x аргумент — тоже линейный: e+0*x)
(define (rubi-trig-of-linear-q u x)
  (cond ((not (pair? u)) #t)
        ((member? (car u) (rubi-trig-heads))
         (or (rubi-freeq (cadr u) x) (rubi-linearq (cadr u) x)))
        ((member? (car u) (list '+ '- '* '/ '^))
         (every? (lambda (e) (rubi-trig-of-linear-q e x)) (cdr u)))
        (else #f)))

; FunctionOfTrigOfLinearQ[u,x] — IUF.m:4358: u — алгебраическая функция от тригонометрии
; линейной функции x (в исходнике — клауза (c+d*x)^m*(a+b*trig[e+f*x])^n или AlgebraicTrigFunctionQ).
(define (rubi-function-of-trig-of-linear-q u x)
  (and (rubi-has-trig-head? u) (rubi-trig-of-linear-q u x)))
