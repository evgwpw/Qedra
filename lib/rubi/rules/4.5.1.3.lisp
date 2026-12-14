(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "4.5.1.3" '(
  ("Rubi 4.5.1.3 #1" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p.) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) ?m.)) #t (i-csc + i-cos) 2 () inert)
  ("Rubi 4.5.1.3 #2" (* (^ (i-cos (+ ?e. (* ?f. x))) ?p.) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) ?m)) #t (i-csc + i-cos) 2 () inert)
  ("Rubi 4.5.1.3 #3" (* (^ (i-cos (+ ?e. (* ?f. x))) ?p.) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) ?m)) #t (i-csc + i-cos) 2 () inert)
  ("Rubi 4.5.1.3 #4" (/ (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) ?m) (^ (i-cos (+ ?e. (* ?f. x))) 2)) #t (i-cos i-csc +) 0 (2) inert)
  ("Rubi 4.5.1.3 #5" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p.) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) ?m)) #t (i-csc + i-cos) 2 () inert)
  ("Rubi 4.5.1.3 #6" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p.) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) ?m.)) #t (i-csc + i-cos) 2 () inert)
  ("Rubi 4.5.1.3 #7" (* (^ (* ?g. (i-sec (+ ?e. (* ?f. x)))) ?p) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) ?m.)) #t (i-csc + i-sec) 2 () inert)))
