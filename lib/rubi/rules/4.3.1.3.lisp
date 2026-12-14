(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "4.3.1.3" '(
  ("Rubi 4.3.1.3 #1" (* (^ (i-sin (+ ?e. (* ?f. x))) ?m) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?n)) #t (i-tan + i-sin) 2 () inert)
  ("Rubi 4.3.1.3 #2" (* (^ (i-sin (+ ?e. (* ?f. x))) ?m.) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?n.)) #t (i-tan + i-sin) 2 () inert)
  ("Rubi 4.3.1.3 #3" (* (^ (i-sin (+ ?e. (* ?f. x))) ?m.) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?n.)) #t (i-tan + i-sin) 2 () inert)
  ("Rubi 4.3.1.3 #4" (* (^ (* ?d. (i-csc (+ ?e. (* ?f. x)))) ?m) (^ (+ ?a. (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?n.)) #t (i-tan i-csc) 2 () inert)
  ("Rubi 4.3.1.3 #5" (* (^ (i-cos (+ ?e. (* ?f. x))) ?m.) (^ (i-sin (+ ?e. (* ?f. x))) ?p.) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?n.)) #t (i-tan + i-sin i-cos) 3 () inert)
  ("Rubi 4.3.1.3 #6" (* (^ (i-sin (+ ?e. (* ?f. x))) ?m.) (^ (i-cos (+ ?e. (* ?f. x))) ?p.) (^ (+ ?a (* ?b. (i-cot (+ ?e. (* ?f. x))))) ?n.)) #t (i-cot + i-cos i-sin) 3 () inert)))
