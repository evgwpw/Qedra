(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.1.2.2 #3" (* (^ (i-cos (+ ?e. (* ?f. x))) ?p) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) ?n.) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.2.2 #7" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) ?n.) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.2.2 #10" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin + i-cos) 3 (-1/2 -1/2) inert)
  ("Rubi 4.1.2.2 #35" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.2.2 #66" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (i-sin (+ ?e. (* ?f. x))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.2.2 #67" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.2.2 #68" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.2.2 #69" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.2.2 #70" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.2.2 #71" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.2.2 #72" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.2.2 #73" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) 1/2) (^ (i-sin (+ ?e. (* ?f. x))) -1/2) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1 -1/2 1/2) inert)
  ("Rubi 4.1.2.2 #74" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) 1/2) (^ (* ?d (i-sin (+ ?e. (* ?f. x)))) -1/2) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1 -1/2 1/2) inert)
  ("Rubi 4.1.2.2 #75" (* (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) 1/2) (^ (i-cos (+ ?e. (* ?f. x))) -1/2) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-cos i-sin) 3 (-1 -1/2 1/2) inert)
  ("Rubi 4.1.2.2 #76" (* (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) 1/2) (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) -1/2) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-cos i-sin) 3 (-1 -1/2 1/2) inert)
  ("Rubi 4.1.2.2 #77" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.2.2 #78" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-cos) 3 (-1) inert)))
