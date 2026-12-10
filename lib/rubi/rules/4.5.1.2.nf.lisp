(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.5.1.2 #3" (* (^ (csc (+ ?e. (* ?f. x))) 2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc) 2 (-1 2) inert)
  ("Rubi 4.5.1.2 #4" (* (^ (csc (+ ?e. (* ?f. x))) 3) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc) 2 (-1 3) inert)
  ("Rubi 4.5.1.2 #8" (* (csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc) 2 (-1) inert)
  ("Rubi 4.5.1.2 #32" (* (^ (* ?d. (csc (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc) 2 (-1) inert)
  ("Rubi 4.5.1.2 #33" (* (^ (* ?d. (csc (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc) 2 (-1) inert)
  ("Rubi 4.5.1.2 #34" (* (^ (* ?d. (csc (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc) 2 (-1) inert)
  ("Rubi 4.5.1.2 #35" (* (^ (* ?d. (csc (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2)) (csc + csc) 2 (-1/2 3/2) inert)
  ("Rubi 4.5.1.2 #45" (* (csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc) 2 (-1) inert)
  ("Rubi 4.5.1.2 #63" (* (^ (* ?d. (csc (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc) 2 (-1 3/2) inert)
  ("Rubi 4.5.1.2 #64" (* (^ (* ?d. (csc (+ ?e. (* ?f. x)))) 5/2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc) 2 (-1 5/2) inert)
  ("Rubi 4.5.1.2 #65" (* (^ (* ?d. (csc (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc) 2 (-1) inert)
  ("Rubi 4.5.1.2 #67" (* (^ (* ?d. (csc (+ ?e. (* ?f. x)))) ?n) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc) 2 (-1) inert)
  ("Rubi 4.5.1.2 #73" (* (^ (* ?d. (csc (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2)) (csc + csc) 2 (-1/2 3/2) inert)
  ("Rubi 4.5.1.2 #78" (* (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) 3/2) (^ (* ?d. (csc (+ ?e. (* ?f. x)))) ?n)) (csc csc +) 2 (3/2) inert)
  ("Rubi 4.5.1.2 #82" (* (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) 3/2) (^ (* ?d. (csc (+ ?e. (* ?f. x)))) -1/2)) (csc csc +) 2 (-1/2 3/2) inert)))
