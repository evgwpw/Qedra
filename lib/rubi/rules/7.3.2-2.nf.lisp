(module rubi)
; Rubi 4.17.3.0 — 7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 7.3.2-2 #13" (* (atanh (+ ?c (* ?d. x))) (^ (+ ?e (* ?f. (^ x ?n.))) -1)) (+ + atanh) 2 (-1) neutral)
  ("Rubi 7.3.2-2 #14" (* (acoth (+ ?c (* ?d. x))) (^ (+ ?e (* ?f. (^ x ?n.))) -1)) (+ + acoth) 2 (-1) neutral)
  ("Rubi 7.3.2-2 #15" (* (atanh (+ ?c (* ?d. x))) (^ (+ ?e (* ?f. (^ x ?n))) -1)) (+ + atanh) 2 (-1) neutral)
  ("Rubi 7.3.2-2 #16" (* (acoth (+ ?c (* ?d. x))) (^ (+ ?e (* ?f. (^ x ?n))) -1)) (+ + acoth) 2 (-1) neutral)))
