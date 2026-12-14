(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.5.2.2 #21" (* (^ (* ?g. (i-csc (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) 1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1 1/2 3/2) inert)
  ("Rubi 4.5.2.2 #22" (* (^ (* ?g. (i-csc (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) 1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1 1/2 3/2) inert)
  ("Rubi 4.5.2.2 #23" (* (i-csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1 -1/2) inert)
  ("Rubi 4.5.2.2 #24" (* (i-csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1 -1/2) inert)
  ("Rubi 4.5.2.2 #25" (* (^ (* ?g. (i-csc (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1 -1/2 3/2) inert)
  ("Rubi 4.5.2.2 #26" (* (^ (* ?g. (i-csc (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1 -1/2 3/2) inert)
  ("Rubi 4.5.2.2 #27" (* (^ (i-csc (+ ?e. (* ?f. x))) 2) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1 -1/2 2) inert)
  ("Rubi 4.5.2.2 #28" (* (^ (i-csc (+ ?e. (* ?f. x))) 2) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1 -1/2 2) inert)
  ("Rubi 4.5.2.2 #29" (* (^ (* ?g. (i-csc (+ ?e. (* ?f. x)))) 5/2) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1 -1/2 5/2) inert)
  ("Rubi 4.5.2.2 #30" (* (^ (* ?g. (i-csc (+ ?e. (* ?f. x)))) 5/2) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1 -1/2 5/2) inert)
  ("Rubi 4.5.2.2 #34" (* (i-csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1/2)) (i-csc + i-csc + i-csc) 3 (-1/2 -1/2) inert)
  ("Rubi 4.5.2.2 #35" (* (i-csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1/2)) (i-csc + i-csc + i-csc) 3 (-1/2 -1/2) inert)
  ("Rubi 4.5.2.2 #36" (* (^ (i-csc (+ ?e. (* ?f. x))) 2) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -1/2)) (i-csc + i-csc + i-csc) 3 (-1/2 -1/2 2) inert)
  ("Rubi 4.5.2.2 #37" (* (i-csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) 1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -3/2)) (i-csc + i-csc + i-csc) 3 (-3/2 1/2) inert)
  ("Rubi 4.5.2.2 #45" (* (i-sec (+ ?e. (* ?f. x))) (+ ?A (* ?B. (i-sec (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-sec (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-sec (+ ?e. (* ?f. x))))) -3/2)) (i-sec + i-sec + i-sec + i-sec) 4 (-3/2 -1/2) inert)
  ("Rubi 4.5.2.2 #46" (* (i-csc (+ ?e. (* ?f. x))) (+ ?A (* ?B. (i-csc (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-csc (+ ?e. (* ?f. x))))) -3/2)) (i-csc + i-csc + i-csc + i-csc) 4 (-3/2 -1/2) inert)))
