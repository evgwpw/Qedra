(module rubi)
; Rubi 4.17.3.0 — 7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 7.3.7 #3" (* (atanh (+ ?a. (* ?b. (^ x ?n.)))) (^ x -1)) (atanh) 2 (-1) neutral)
  ("Rubi 7.3.7 #4" (* (acoth (+ ?a. (* ?b. (^ x ?n.)))) (^ x -1)) (acoth) 2 (-1) neutral)
  ("Rubi 7.3.7 #11" (* ?u. (^ (atanh (* ?c. (^ (+ ?a. (* ?b. (^ x ?n.))) -1))) ?m.)) (atanh) 1 (-1) neutral)
  ("Rubi 7.3.7 #12" (* ?u. (^ (acoth (* ?c. (^ (+ ?a. (* ?b. (^ x ?n.))) -1))) ?m.)) (acoth) 1 (-1) neutral)))
