(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "4.1.0.3" '(
  ("Rubi 4.1.0.3 #1" (* (^ (* ?a. (i-csc (+ ?e. (* ?f. x)))) ?m) (^ (* ?b. (i-sec (+ ?e. (* ?f. x)))) ?n)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #2" (* (^ (i-csc (+ ?e. (* ?f. x))) ?m.) (^ (i-sec (+ ?e. (* ?f. x))) ?n.)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #3" (* (^ (* ?a. (i-csc (+ ?e. (* ?f. x)))) ?m) (^ (i-sec (+ ?e. (* ?f. x))) ?n.)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #4" (* (^ (* ?a. (i-sec (+ ?e. (* ?f. x)))) ?m) (^ (i-csc (+ ?e. (* ?f. x))) ?n.)) #t (i-csc i-sec) 2 () inert)
  ("Rubi 4.1.0.3 #5" (* (^ (* ?a. (i-csc (+ ?e. (* ?f. x)))) ?m) (^ (* ?b. (i-sec (+ ?e. (* ?f. x)))) ?n)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #6" (* (^ (* ?a. (i-csc (+ ?e. (* ?f. x)))) ?m) (^ (* ?b. (i-sec (+ ?e. (* ?f. x)))) ?n)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #7" (* (^ (* ?a. (i-csc (+ ?e. (* ?f. x)))) ?m) (^ (* ?b. (i-sec (+ ?e. (* ?f. x)))) ?n.)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #8" (* (^ (* ?a. (i-csc (+ ?e. (* ?f. x)))) ?m.) (^ (* ?b. (i-sec (+ ?e. (* ?f. x)))) ?n)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #9" (* (^ (* ?a. (i-csc (+ ?e. (* ?f. x)))) ?m) (^ (* ?b. (i-sec (+ ?e. (* ?f. x)))) ?n.)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #10" (* (^ (* ?a. (i-csc (+ ?e. (* ?f. x)))) ?m.) (^ (* ?b. (i-sec (+ ?e. (* ?f. x)))) ?n)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #11" (* (^ (* ?a. (i-csc (+ ?e. (* ?f. x)))) ?m) (^ (* ?b. (i-sec (+ ?e. (* ?f. x)))) ?n)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #12" (* (^ (* ?a. (i-csc (+ ?e. (* ?f. x)))) ?m) (^ (* ?b. (i-sec (+ ?e. (* ?f. x)))) ?n)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #13" (* (^ (* ?a. (i-csc (+ ?e. (* ?f. x)))) ?m) (^ (* ?b. (i-sec (+ ?e. (* ?f. x)))) ?n)) #t (i-sec i-csc) 2 () inert)
  ("Rubi 4.1.0.3 #14" (* (^ (* ?a. (i-sec (+ ?e. (* ?f. x)))) ?m) (^ (* ?b. (i-csc (+ ?e. (* ?f. x)))) ?n)) #t (i-csc i-sec) 2 () inert)))
