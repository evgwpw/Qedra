(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 1.2.1.1 #7" (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) -3/2) (+) 0 (2 -3/2) neutral)
  ("Rubi 1.2.1.1 #9" (^ (+ (* ?b. x) (* ?c. (^ x 2))) -1) (+) 0 (2 -1) neutral)
  ("Rubi 1.2.1.1 #10" (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) -1) (+) 0 (2 -1) neutral)
  ("Rubi 1.2.1.1 #11" (^ (+ ?a (* ?b. x) (* ?c. (^ x 2))) -1) (+) 0 (2 -1) neutral)
  ("Rubi 1.2.1.1 #12" (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) -1) (+) 0 (2 -1) neutral)))
