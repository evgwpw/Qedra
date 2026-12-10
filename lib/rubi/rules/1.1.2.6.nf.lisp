(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 1.1.2.6 #12" (* (^ (* ?g. x) ?m.) (^ (+ ?a (* ?b. (^ x 2))) ?p) (+ ?e (* ?f. (^ x 2))) (^ (+ ?c (* ?d. (^ x 2))) -1)) (+ + +) 4 (2 -1 2 2) neutral)
  ("Rubi 1.1.2.6 #18" (* (^ (* ?g. x) ?m.) (^ (+ ?a (* ?b. (^ x 2))) ?p) (+ ?e (* ?f. (^ x 2))) (^ (+ ?c (* ?d. (^ x 2))) -1)) (+ + +) 4 (2 -1 2 2) neutral)))
