(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 1.1.1.2 #2" (* (^ (+ ?a (* ?b. x)) -1) (^ (+ ?c (* ?d. x)) -1)) (+ +) 2 (-1 -1) neutral)
  ("Rubi 1.1.1.2 #3" (* (^ (+ ?a. (* ?b. x)) -1) (^ (+ ?c. (* ?d. x)) -1)) () 2 (-1 -1) neutral)
  ("Rubi 1.1.1.2 #6" (* (^ (+ ?a (* ?b. x)) -3/2) (^ (+ ?c (* ?d. x)) -3/2)) (+ +) 2 (-3/2 -3/2) neutral)
  ("Rubi 1.1.1.2 #15" (* (^ (+ ?a (* ?b. x)) -9/4) (^ (+ ?c (* ?d. x)) -1/4)) (+ +) 2 (-1/4 -9/4) neutral)
  ("Rubi 1.1.1.2 #17" (* (^ (+ ?a (* ?b. x)) -5/4) (^ (+ ?c (* ?d. x)) -1/4)) (+ +) 2 (-1/4 -5/4) neutral)
  ("Rubi 1.1.1.2 #24" (* (^ (+ ?a. (* ?b. x)) -1) (^ (+ ?c. (* ?d. x)) -1/3)) () 2 (-1/3 -1) neutral)
  ("Rubi 1.1.1.2 #25" (* (^ (+ ?a. (* ?b. x)) -1) (^ (+ ?c. (* ?d. x)) -1/3)) () 2 (-1/3 -1) neutral)
  ("Rubi 1.1.1.2 #26" (* (^ (+ ?a. (* ?b. x)) -1) (^ (+ ?c. (* ?d. x)) -2/3)) () 2 (-2/3 -1) neutral)
  ("Rubi 1.1.1.2 #27" (* (^ (+ ?a. (* ?b. x)) -1) (^ (+ ?c. (* ?d. x)) -2/3)) () 2 (-2/3 -1) neutral)
  ("Rubi 1.1.1.2 #28" (* (^ (+ ?a. (* ?b. x)) -1/3) (^ (+ ?c. (* ?d. x)) -2/3)) () 2 (-2/3 -1/3) neutral)
  ("Rubi 1.1.1.2 #29" (* (^ (+ ?a. (* ?b. x)) -1/3) (^ (+ ?c. (* ?d. x)) -2/3)) () 2 (-2/3 -1/3) neutral)))
