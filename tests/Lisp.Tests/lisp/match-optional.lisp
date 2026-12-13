; RUBI.MATCH: необязательные аргументы образцов (?a. — Optional исходника Rubi с Default головы), шаг RUBI.MATCH.
; Семантика повторяет атрибуты исходника Rubi: Plus и Times — OneIdentity (отсутствующая часть допустима:
; 0 в Plus, 1 в Times, причём и для переменной без точки), Power — НЕ OneIdentity (показатель без точки
; обязан присутствовать; вырождение к 1 разрешено только для ?n.).
; Образцы без точек (написаны вручную, шаг AC.2) работают как раньше: при :identities отсутствие части
; заменяет нейтральный элемент у любой переменной.

; сопоставление «как в движке Rubi»: подготовленный образец + нормализованное выражение (явный режим разметки)
(define (mo-match pat e) (ac-match-prepared (ac-build-prepared pat) (ac-strip-units (ac-norm e)) #f))

(deftest "match-optional: ?a. в сумме получает 0, ?b. в произведении — 1"
  (assert-equal (mo-match '(+ ?a. (* ?b (sin x))) '(* 2 (sin x))) '((?a 0) (?b 2)))
  ; обязательный множитель в ПРОИЗВЕДЕНИИ тоже может выродиться к 1 (Rubi: w_ — «остаток, возможно пустой»)
  (assert-equal (mo-match '(+ ?a. (* ?b (sin x))) '(sin x)) '((?a 0) (?b 1)))
  (assert-equal (mo-match '(+ ?a. (* ?b. (sin x))) '(sin x)) '((?a 0) (?b 1)))
  (assert-equal (mo-match '(+ ?a. (* ?b (sin x))) '(+ 3 (* 2 (sin x)))) '((?a 3) (?b 2)))
  ; в сумме (Plus — OneIdentity) слагаемое без точки тоже вырождается к 0: на этом держатся правила главы 4
  ; (∫sec: 1/(a + b_. sin) при a = 0), а дефект RUBI.ELL1.3 (1/0 в правой части) отсекает сам движок
  (assert-equal (mo-match '(+ ?a (* ?b (sin x))) '(sin x)) '((?a 0) (?b 1)))
  (assert-equal (mo-match '(* ?a. (cos ?x)) '(cos x)) '((?a 1) (?x x))))

(deftest "match-optional: где вырождение разрешено, а где нет"
  (assert-equal (mo-match '(+ ?a (* ?b (sin x))) '(* 2 (sin x))) '((?a 0) (?b 2)))
  (assert-equal (mo-match '(+ ?a (* ?b (sin x))) '(sin x)) '((?a 0) (?b 1)))
  ; в произведении обязательный множитель вырождается к 1
  (assert-equal (mo-match '(* ?a (sin x)) '(sin x)) '((?a 1)))
  (assert-equal (mo-match '(+ ?a (* ?b (sin x))) '(+ 3 (* 2 (sin x)))) '((?a 3) (?b 2))))

(deftest "match-optional: показатель степени u^m. — m=1 у не-степени, m обязателен без точки"
  (assert-equal (mo-match '(^ ?u ?n.) 'x) '((?u x) (?n 1)))
  (assert-equal (mo-match '(^ ?u ?n.) '(^ x 2)) '((?u x) (?n 2)))
  (assert-equal (mo-match '(^ ?u. ?n.) '(/ 1 x)) '((?u x) (?n -1)))
  ; Power не OneIdentity: показатель без точки обязан присутствовать. Иначе E^(atanh(a x)) разбирается как
  ; (a_ + b_. x^n_)^q с a = E — ложное совпадение правила 1.4.1 #42 (регрессия главы 7, RUBI.MATCH.3)
  (assert-equal (mo-match '(^ ?u ?n) 'x) #f)
  (assert-equal (mo-match '(^ ?u ?n) '(^ x 2)) '((?u x) (?n 2))))

(deftest "match-optional: линейный аргумент тригонометрии (c_. + d_.*x) при c=0 и d=1"
  ; ∫sin(x)^2 — правило 4.1.1.1 #1: (sin(c_. + d_.*x))^n
  (assert-equal (mo-match '(^ (sin (+ ?c. (* ?d. x))) ?n) '(^ (sin x) 2)) '((?c 0) (?d 1) (?n 2)))
  (assert-equal (mo-match '(^ (sin (+ ?c. (* ?d. x))) ?n) '(^ (sin (+ 1 (* 3 x))) 2)) '((?c 1) (?d 3) (?n 2)))
  ; c_ без точки — тоже сумма (Plus OneIdentity), значит c = 0 допустим
  (assert-equal (mo-match '(^ (sin (+ ?c (* ?d. x))) ?n) '(^ (sin x) 2)) '((?c 0) (?d 1) (?n 2))))

(deftest "match-optional: вложенные и оба отсутствующих, повторная переменная"
  (assert-equal (mo-match '(+ ?a. (* ?b. (^ (sin ?x) ?n.))) '(^ (sin y) 2)) '((?a 0) (?b 1) (?x y) (?n 2)))
  (assert-equal (mo-match '(* ?a. ?b. (cos ?x)) '(cos y)) '((?a 1) (?b 1) (?x y)))
  ; та же переменная дважды — согласованность
  (assert-equal (mo-match '(+ ?a. (* ?b. (sin x))) '(* 2 (sin x))) '((?a 0) (?b 2)))
  (assert-equal (mo-match '(+ ?a. (* ?b. (sin ?x)) (* ?c. (sin ?x))) '(+ (* 2 (sin y)) (* 3 (sin z)))) #f))

(deftest "match-optional: сумма с обязательным слагаемым вырождается (Plus OneIdentity)"
  ; образец правила 1.2.2.2 #35: a_ + b_.*x^2 + c_.*x^4 — a без точки, но Plus OneIdentity → a = 0
  (let ((p '(+ ?a (* ?b. (^ x 2)) (* ?c. (^ x 4)))))
    (assert-equal (mo-match p '(+ (* b (^ x 2)) (* c (^ x 4)))) '((?a 0) (?b b) (?c c)))
    (assert-equal (mo-match p '(+ a (* b (^ x 2)) (* c (^ x 4)))) '((?a a) (?b b) (?c c)))
    ; ?c. без своего слагаемого не даёт c = 1: множитель x^4 обязан присутствовать (1 подставляется только
    ; когда весь множитель — одна необязательная переменная)
    (assert-equal (mo-match p '(+ a (* b (^ x 2)))) #f)
    (assert-equal (mo-match '(* ?a. (cos ?x)) '(cos y)) '((?a 1) (?x y)))))

(deftest "match-optional: инвариант подстановки — ac-subst по привязкам даёт исходное выражение"
  (let ((p '(+ ?a. (* ?b. (^ (sin ?x) ?n.)))))
    (for-each (lambda (e)
                (let ((b (mo-match p e)))
                  (assert-true (pair? b))
                  (assert-equal (simplify (ac-subst p b)) (simplify e))))
              '((^ (sin y) 2) (sin y) (+ 1 (sin y)) (* 3 (^ (sin y) 4)) (+ 2 (* 5 (sin y)))))))

(deftest "match-optional: (g+h*(d+e*x+f*Sqrt[v])^n)^p. при p = 1 — основание-сумма берёт степень целиком (F#- и Lisp-путь)"
  ; RUBI.MATCH.C132: правила 1.4.3 #14–#16 (источник 1.4.3 …m:131/137/143)
  (let ((p '(^ (+ ?g. (* ?h. (^ (+ ?d. (* ?e. x) (* ?f. (sqrt ?v))) ?n))) ?p.))
        (e '(^ (+ x (* 2 (sqrt (+ 1 (^ x 2))))) 3))
        (nat match::*ac-native*))
    (let ((a (mo-match p e))
          (b (begin (set! match::*ac-native* #f) (mo-match p e))))
      (set! match::*ac-native* nat)
      (assert-equal a '((?g 0) (?h 1) (?d 0) (?e 1) (?f 2) (?v (+ 1 (^ x 2))) (?n 3) (?p 1)))
      (assert-equal a b))))

(deftest "match-optional: старые образцы без точек работают как раньше (:identities — любая переменная)"
  (assert-equal (ac-match '(* ?a ?b) 'x :identities #t) '((?a x) (?b 1)))
  (assert-equal (ac-match '(+ ?a ?b) 'x :identities #t) '((?a x) (?b 0)))
  ; без :identities отсутствие аргумента по-прежнему неудача
  (assert-equal (ac-match '(* ?a ?b) 'x) #f)
  ; явный режим (движок Rubi) на образце без разметки: размечать нечего — обязательны все
  (assert-equal (mo-match '(+ ?a (* ?b (sin x))) '(sin x)) '((?a 0) (?b 1)))
  (assert-equal (mo-match '(+ ?a (* ?b. (sin x))) '(+ 5 (sin x))) '((?a 5) (?b 1))))

; MATCH.FLAT: Plus и Times — Flat (источник): образец узла берёт ГРУППУ из >= 2 аргументов; одна семантика, F#-ядро и Lisp-путь
(define (mo-both f)
  (let ((a (f)) (b (begin (set! match::*ac-native* #f) (f))))
    (set! match::*ac-native* #t)
    (assert-equal a b)
    a))

(deftest "match-optional: Flat — ?u в Plus берёт сумму слагаемых, ?u в Times — произведение (оба пути)"
  ; 1.3.3 #14-#16: (+ ?u (* ?f. (^ ?v 1/2))) против (+ d x (* f sqrt)) — t_1_3_2/344, 354, 350, 345
  (assert-equal (mo-both (lambda () (mo-match (quote (+ ?u (* ?f. (^ ?v 1/2)))) (quote (+ d x (* f (^ y 1/2)))))))
                (quote ((?u (+ d x)) (?f f) (?v y))))
  (assert-equal (mo-both (lambda () (mo-match (quote (* ?u (log ?v))) (quote (* a b (log x))))))
                (quote ((?u (* a b)) (?v x))))
  ; (^ (* ...) ?r.) при r = 1 берёт произведение оставшихся множителей
  (assert-equal (mo-both (lambda () (mo-match (quote (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.)))
                                              (quote (* (+ a (* b x)) (^ (+ c (* d x)) -1))))))
                (quote ((?e 1) (?f 1) (?a a) (?b b) (?p 1) (?c c) (?d d) (?q -1) (?r 1)))))

(deftest "match-optional: Flat — группе нужен остаток для обязательных образцов, обычный ac-match считает аргументы строго"
  ; a_ без точки не совпадает с пустой подпоследовательностью: ни одно решение не отдаёт a = 0 при двух слагаемых
  (let ((all (mo-both (lambda () (ac-match-prepared (ac-build-prepared (quote (+ ?a (* ?b. ?v)))) (ac-strip-units (ac-norm (quote (+ f (* g x))))) #f #f #t)))))
    (assert-true (pair? all))
    (assert-true (not (any? (lambda (s) (equal? (cadr (assoc (quote ?a) s)) 0)) all))))
  (assert-equal (ac-match (quote (+ ?a ?b)) (quote (+ x y z))) #f)
  (assert-equal (ac-match (quote (+ ?a ?b)) (quote (+ x y z)) :identities #t) #f))
