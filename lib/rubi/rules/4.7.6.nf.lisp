(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.7.6 #23" (* (^ (+ ?e. (* ?f. x)) ?m.) (tan (+ ?c. (* ?d. x))) (sec (+ ?c. (* ?d. x))) (^ (+ ?a (* ?b. (sec (+ ?c. (* ?d. x))))) ?n.)) (sec + sec tan) 4 () active)
  ("Rubi 4.7.6 #24" (* (^ (+ ?e. (* ?f. x)) ?m.) (cot (+ ?c. (* ?d. x))) (csc (+ ?c. (* ?d. x))) (^ (+ ?a (* ?b. (csc (+ ?c. (* ?d. x))))) ?n.)) (csc + csc cot) 4 () active)))
