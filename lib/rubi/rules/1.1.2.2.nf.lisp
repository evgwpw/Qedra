(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 1.1.2.2 #1" (* x (^ (+ ?a (* ?b. (^ x 2))) -1)) (+) 2 (2 -1) neutral)
  ("Rubi 1.1.2.2 #10" (* (^ (* ?c. x) 1/2) (^ (+ ?a (* ?b. (^ x 2))) -5/4)) (+) 2 (2 -5/4 1/2) neutral)
  ("Rubi 1.1.2.2 #11" (* (^ (* ?c. x) ?m) (^ (+ ?a (* ?b. (^ x 2))) -5/4)) (+) 2 (2 -5/4) neutral)
  ("Rubi 1.1.2.2 #12" (* (^ (* ?c. x) ?m) (^ (+ ?a (* ?b. (^ x 2))) -5/4)) (+) 2 (2 -5/4) neutral)
  ("Rubi 1.1.2.2 #15" (* (^ x ?m) (^ (+ ?a (* ?b. (^ x 2))) -1)) (+) 2 (2 -1) neutral)
  ("Rubi 1.1.2.2 #16" (* (^ (* ?c x) 1/2) (^ (+ ?a (* ?b. (^ x 2))) -1/4)) (+) 2 (2 -1/4 1/2) neutral)
  ("Rubi 1.1.2.2 #17" (* (^ (* ?c x) 1/2) (^ (+ ?a (* ?b. (^ x 2))) -1/4)) (+) 2 (2 -1/4 1/2) neutral)
  ("Rubi 1.1.2.2 #18" (* (^ (* ?c. x) -3/2) (^ (+ ?a (* ?b. (^ x 2))) -1/4)) (+) 2 (2 -1/4 -3/2) neutral)
  ("Rubi 1.1.2.2 #19" (* (^ (* ?c. x) -3/2) (^ (+ ?a (* ?b. (^ x 2))) -1/4)) (+) 2 (2 -1/4 -3/2) neutral)
  ("Rubi 1.1.2.2 #36" (* (^ x ?m.) (^ (+ ?a (* ?b. (^ x 2))) -1)) (+) 2 (2 -1) neutral)
  ("Rubi 1.1.2.2 #37" (* (^ x ?m) (^ (+ ?a (* ?b. (^ x 2))) -1)) (+) 2 (2 -1) neutral)
  ("Rubi 1.1.2.2 #38" (* (^ (* ?c x) ?m) (^ (+ ?a (* ?b. (^ x 2))) -1)) (+) 2 (2 -1) neutral)))
