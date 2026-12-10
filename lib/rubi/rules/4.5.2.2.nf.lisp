(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.5.2.2 #21" (* (^ (* ?g. (csc (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) 1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc + csc) 3 (-1 1/2 3/2) inert)
  ("Rubi 4.5.2.2 #22" (* (^ (* ?g. (csc (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) 1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc + csc) 3 (-1 1/2 3/2) inert)
  ("Rubi 4.5.2.2 #23" (* (csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc + csc) 3 (-1 -1/2) inert)
  ("Rubi 4.5.2.2 #24" (* (csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc + csc) 3 (-1 -1/2) inert)
  ("Rubi 4.5.2.2 #25" (* (^ (* ?g. (csc (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc + csc) 3 (-1 -1/2 3/2) inert)
  ("Rubi 4.5.2.2 #26" (* (^ (* ?g. (csc (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc + csc) 3 (-1 -1/2 3/2) inert)
  ("Rubi 4.5.2.2 #27" (* (^ (csc (+ ?e. (* ?f. x))) 2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc + csc) 3 (-1 -1/2 2) inert)
  ("Rubi 4.5.2.2 #28" (* (^ (csc (+ ?e. (* ?f. x))) 2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc + csc) 3 (-1 -1/2 2) inert)
  ("Rubi 4.5.2.2 #29" (* (^ (* ?g. (csc (+ ?e. (* ?f. x)))) 5/2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc + csc) 3 (-1 -1/2 5/2) inert)
  ("Rubi 4.5.2.2 #30" (* (^ (* ?g. (csc (+ ?e. (* ?f. x)))) 5/2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1)) (csc + csc + csc) 3 (-1 -1/2 5/2) inert)
  ("Rubi 4.5.2.2 #34" (* (csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1/2)) (csc + csc + csc) 3 (-1/2 -1/2) inert)
  ("Rubi 4.5.2.2 #35" (* (csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1/2)) (csc + csc + csc) 3 (-1/2 -1/2) inert)
  ("Rubi 4.5.2.2 #36" (* (^ (csc (+ ?e. (* ?f. x))) 2) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -1/2)) (csc + csc + csc) 3 (-1/2 -1/2 2) inert)
  ("Rubi 4.5.2.2 #37" (* (csc (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) 1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -3/2)) (csc + csc + csc) 3 (-3/2 1/2) inert)
  ("Rubi 4.5.2.2 #45" (* (sec (+ ?e. (* ?f. x))) (+ ?A (* ?B. (sec (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (sec (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (sec (+ ?e. (* ?f. x))))) -3/2)) (sec + sec + sec + sec) 4 (-3/2 -1/2) inert)
  ("Rubi 4.5.2.2 #46" (* (csc (+ ?e. (* ?f. x))) (+ ?A (* ?B. (csc (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (csc (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (csc (+ ?e. (* ?f. x))))) -3/2)) (csc + csc + csc + csc) 4 (-3/2 -1/2) inert)))
