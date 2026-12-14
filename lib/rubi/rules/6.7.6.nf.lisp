(module rubi)
; Rubi 4.17.3.0 — 6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 6.7.6 #23" (* (^ (+ ?e. (* ?f. x)) ?m.) (tanh (+ ?c. (* ?d. x))) (sech (+ ?c. (* ?d. x))) (^ (+ ?a (* ?b. (sech (+ ?c. (* ?d. x))))) ?n.)) (sech + sech tanh) 4 () active)
  ("Rubi 6.7.6 #24" (* (^ (+ ?e. (* ?f. x)) ?m.) (coth (+ ?c. (* ?d. x))) (csch (+ ?c. (* ?d. x))) (^ (+ ?a (* ?b. (csch (+ ?c. (* ?d. x))))) ?n.)) (csch + csch coth) 4 () active)))
