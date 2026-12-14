(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.1.5 #4" (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1) (i-sin i-cos +) 0 (-1) inert)
  ("Rubi 4.1.5 #5" (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -2) (i-sin i-cos +) 0 (-2) inert)
  ("Rubi 4.1.5 #23" (* (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) ?n) (^ (i-sin (+ ?c. (* ?d. x))) -1)) (i-sin i-sin i-cos +) 2 (-1) inert)
  ("Rubi 4.1.5 #24" (* (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) ?n) (^ (i-cos (+ ?c. (* ?d. x))) -1)) (i-cos i-sin i-cos +) 2 (-1) inert)
  ("Rubi 4.1.5 #27" (* (i-sin (+ ?c. (* ?d. x))) (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1)) (i-sin i-cos + i-sin) 2 (-1) inert)
  ("Rubi 4.1.5 #28" (* (i-cos (+ ?c. (* ?d. x))) (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1)) (i-sin i-cos + i-cos) 2 (-1) inert)
  ("Rubi 4.1.5 #29" (* (^ (i-sin (+ ?c. (* ?d. x))) ?m) (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1)) (i-sin i-cos + i-sin) 2 (-1) inert)
  ("Rubi 4.1.5 #30" (* (^ (i-cos (+ ?c. (* ?d. x))) ?m) (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1)) (i-sin i-cos + i-cos) 2 (-1) inert)
  ("Rubi 4.1.5 #31" (* (^ (i-sin (+ ?c. (* ?d. x))) -1) (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1)) (i-sin i-cos + i-sin) 2 (-1 -1) inert)
  ("Rubi 4.1.5 #32" (* (^ (i-cos (+ ?c. (* ?d. x))) -1) (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1)) (i-sin i-cos + i-cos) 2 (-1 -1) inert)
  ("Rubi 4.1.5 #33" (* (^ (i-sin (+ ?c. (* ?d. x))) ?m) (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1)) (i-sin i-cos + i-sin) 2 (-1) inert)
  ("Rubi 4.1.5 #34" (* (^ (i-cos (+ ?c. (* ?d. x))) ?m) (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1)) (i-sin i-cos + i-cos) 2 (-1) inert)
  ("Rubi 4.1.5 #35" (* (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) ?n) (^ (i-sin (+ ?c. (* ?d. x))) -1)) (i-sin i-sin i-cos +) 2 (-1) inert)
  ("Rubi 4.1.5 #36" (* (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) ?n) (^ (i-cos (+ ?c. (* ?d. x))) -1)) (i-cos i-sin i-cos +) 2 (-1) inert)
  ("Rubi 4.1.5 #41" (* (^ (i-cos (+ ?c. (* ?d. x))) ?m.) (^ (i-sin (+ ?c. (* ?d. x))) ?n.) (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1)) (i-sin i-cos + i-sin i-cos) 3 (-1) inert)
  ("Rubi 4.1.5 #42" (* (^ (i-cos (+ ?c. (* ?d. x))) ?m.) (^ (i-sin (+ ?c. (* ?d. x))) ?n.) (^ (+ (* ?a. (i-cos (+ ?c. (* ?d. x)))) (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1)) (i-sin i-cos + i-sin i-cos) 3 (-1) inert)))
