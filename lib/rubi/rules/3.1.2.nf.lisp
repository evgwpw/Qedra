(module rubi)
; Rubi 4.17.3.0 — 3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 3.1.2 #1" (* (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) (^ x -1)) (log) 2 (-1) neutral)
  ("Rubi 3.1.2 #2" (* (^ (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) ?p.) (^ x -1)) (log) 2 (-1) neutral)
  ("Rubi 3.1.2 #7" (* (^ x ?m.) (^ (log (* ?c. (^ x ?n))) -1)) (log) 2 (-1) neutral)
  ("Rubi 3.1.2 #8" (* (^ (* ?d x) ?m.) (^ (log (* ?c. (^ x ?n))) -1)) (log) 2 (-1) neutral)))
