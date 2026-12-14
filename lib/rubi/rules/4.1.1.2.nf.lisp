(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.1.1.2 #16" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-cos) 2 (-1) inert)
  ("Rubi 4.1.1.2 #17" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) ?p) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-cos) 2 (-1) inert)
  ("Rubi 4.1.1.2 #19" (* (^ (* ?g. (i-cos (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-cos) 2 (-1/2 3/2) inert)))
