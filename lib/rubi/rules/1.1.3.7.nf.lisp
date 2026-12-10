(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 1.1.3.7 #7" (* ?P4 (^ (+ ?a (* ?b. (^ x 4))) -3/2)) (+) 1 (4 -3/2) neutral)
  ("Rubi 1.1.3.7 #8" (* ?P6 (^ (+ ?a (* ?b. (^ x 4))) -3/2)) (+) 1 (4 -3/2) neutral)
  ("Rubi 1.1.3.7 #10" (* (+ ?A (* ?B. x)) (^ (+ ?a (* ?b. (^ x 3))) -1)) (+ +) 2 (3 -1) neutral)
  ("Rubi 1.1.3.7 #11" (* (+ ?A (* ?B. x)) (^ (+ ?a (* ?b. (^ x 3))) -1)) (+ +) 2 (3 -1) neutral)
  ("Rubi 1.1.3.7 #12" (* (+ ?A (* ?B. x)) (^ (+ ?a (* ?b. (^ x 3))) -1)) (+ +) 2 (3 -1) neutral)
  ("Rubi 1.1.3.7 #13" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #14" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #15" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #16" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #17" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #18" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #19" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #20" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #21" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #22" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #23" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #24" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #25" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #26" (* ?P2 (^ (+ ?a (* ?b. (^ x 3))) -1)) (+) 1 (3 -1) neutral)
  ("Rubi 1.1.3.7 #27" (* ?Pq (^ (+ ?a (* ?b. (^ x ?n))) -1)) (+) 1 (-1) neutral)
  ("Rubi 1.1.3.7 #36" (* ?Pq (^ x -1) (^ (+ ?a (* ?b. (^ x ?n))) -1/2)) (+) 2 (-1/2 -1) neutral)
  ("Rubi 1.1.3.7 #39" (* ?Pq (^ (+ ?a (* ?b. (^ x ?n))) -1)) (+) 1 (-1) neutral)))
