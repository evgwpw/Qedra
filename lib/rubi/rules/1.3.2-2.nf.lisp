(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 1.3.2-2 #10" (* (+ ?A. (* ?B. x) (* ?C. (^ x 2))) (^ (+ ?a (* ?b. x) (* ?c. (^ x 2)) (* ?d. (^ x 3)) (* ?e. (^ x 4))) -1)) (+ +) 2 (4 3 2 -1 2) neutral)
  ("Rubi 1.3.2-2 #11" (* (+ ?A. (* ?C. (^ x 2))) (^ (+ ?a (* ?b. x) (* ?c. (^ x 2)) (* ?d. (^ x 3)) (* ?e. (^ x 4))) -1)) (+) 2 (4 3 2 -1 2) neutral)
  ("Rubi 1.3.2-2 #12" (* (+ ?A. (* ?B. x) (* ?C. (^ x 2))) (^ (+ ?a (* ?b. x) (* ?c. (^ x 2)) (* ?d. (^ x 3)) (* ?e. (^ x 4))) -1)) (+ +) 2 (4 3 2 -1 2) neutral)
  ("Rubi 1.3.2-2 #13" (* (+ ?A. (* ?C. (^ x 2))) (^ (+ ?a (* ?b. x) (* ?c. (^ x 2)) (* ?d. (^ x 3)) (* ?e. (^ x 4))) -1)) (+) 2 (4 3 2 -1 2) neutral)
  ("Rubi 1.3.2-2 #17" (* (+ ?f (* ?g. (^ x 2))) (^ (+ ?d (* ?e. x) (* ?d. (^ x 2))) -1) (^ (+ ?a (* ?b. x) (* ?c. (^ x 2)) (* ?b. (^ x 3)) (* ?a. (^ x 4))) -1/2)) (+ + +) 3 (4 3 2 -1/2 2 -1 2) neutral)
  ("Rubi 1.3.2-2 #18" (* (+ ?f (* ?g. (^ x 2))) (^ (+ ?d (* ?e. x) (* ?d. (^ x 2))) -1) (^ (+ ?a (* ?b. x) (* ?c. (^ x 2)) (* ?b. (^ x 3)) (* ?a. (^ x 4))) -1/2)) (+ + +) 3 (4 3 2 -1/2 2 -1 2) neutral)))
