(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.7.4 #26" (* (^ (* ?g. (i-sin (+ ?c. (* ?d. x)))) ?p) (^ (i-cos (+ ?a. (* ?b. x))) -1)) (i-cos i-sin) 2 (-1) inert)
  ("Rubi 4.7.4 #27" (* (^ (* ?g. (i-sin (+ ?c. (* ?d. x)))) ?p) (^ (i-sin (+ ?a. (* ?b. x))) -1)) (i-sin i-sin) 2 (-1) inert)))
