(module rubi)
; Rubi 4.17.3.0 — 5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 5.1.3 #11" (* (^ (+ ?a. (* ?b. (asin (* ?c. x)))) ?n.) (^ (+ ?d (* ?e. (^ x 2))) -3/2)) (+ asin) 2 (2 -3/2) neutral)
  ("Rubi 5.1.3 #12" (* (^ (+ ?a. (* ?b. (acos (* ?c. x)))) ?n.) (^ (+ ?d (* ?e. (^ x 2))) -3/2)) (+ acos) 2 (2 -3/2) neutral)
  ("Rubi 5.1.3 #15" (* (^ (+ ?a. (* ?b. (asin (* ?c. x)))) ?n.) (^ (+ ?d (* ?e. (^ x 2))) -1)) (+ asin) 2 (2 -1) neutral)
  ("Rubi 5.1.3 #16" (* (^ (+ ?a. (* ?b. (acos (* ?c. x)))) ?n.) (^ (+ ?d (* ?e. (^ x 2))) -1)) (+ acos) 2 (2 -1) neutral)))
