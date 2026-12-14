(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.3 Tangent/4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "4.3.2.3" '(
  ("Rubi 4.3.2.3 #1" (* (^ (* ?g. (i-tan (+ ?e. (* ?f. x)))) ?p.) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?m) (^ (+ ?c (* ?d. (i-tan (+ ?e. (* ?f. x))))) ?n)) #t (i-tan + i-tan + i-tan) 3 () inert)
  ("Rubi 4.3.2.3 #2" (* (^ (* ?g. (i-cot (+ ?e. (* ?f. x)))) ?p) (^ (+ ?a. (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?m.) (^ (+ ?c (* ?d. (i-tan (+ ?e. (* ?f. x))))) ?n.)) #t (i-tan + i-tan i-cot) 3 () inert)
  ("Rubi 4.3.2.3 #3" (* (^ (* ?g. (i-tan (+ ?e. (* ?f. x)))) ?p) (^ (+ ?a. (* ?b. (i-cot (+ ?e. (* ?f. x))))) ?m.) (^ (+ ?c (* ?d. (i-cot (+ ?e. (* ?f. x))))) ?n.)) #t (i-cot + i-cot i-tan) 3 () inert)
  ("Rubi 4.3.2.3 #4" (* (^ (* ?g. (^ (i-tan (+ ?e. (* ?f. x))) ?q)) ?p) (^ (+ ?a. (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?m.) (^ (+ ?c (* ?d. (i-tan (+ ?e. (* ?f. x))))) ?n.)) #t (i-tan + i-tan i-tan) 3 () inert)
  ("Rubi 4.3.2.3 #5" (* (^ (* ?g. (i-tan (+ ?e. (* ?f. x)))) ?p.) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?m.) (^ (+ ?c (* ?d. (i-cot (+ ?e. (* ?f. x))))) ?n.)) #t (i-cot + i-tan + i-tan) 3 () inert)
  ("Rubi 4.3.2.3 #6" (* (^ (i-tan (+ ?e. (* ?f. x))) ?p.) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?m.) (^ (+ ?c (* ?d. (i-cot (+ ?e. (* ?f. x))))) ?n)) #t (i-cot + i-tan + i-tan) 3 () inert)
  ("Rubi 4.3.2.3 #7" (* (^ (* ?g. (i-tan (+ ?e. (* ?f. x)))) ?p) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?m.) (^ (+ ?c (* ?d. (i-cot (+ ?e. (* ?f. x))))) ?n)) #t (i-cot + i-tan + i-tan) 3 () inert)
  ("Rubi 4.3.2.3 #8" (* (^ (* ?g. (i-tan (+ ?e. (* ?f. x)))) ?p.) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?m) (^ (+ ?c (* ?d. (i-cot (+ ?e. (* ?f. x))))) ?n)) #t (i-cot + i-tan + i-tan) 3 () inert)))
