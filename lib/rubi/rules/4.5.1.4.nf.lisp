(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.5.1.4 #5" (* (+ ?a (* ?b. (i-csc (+ ?c. (* ?d. x))))) (^ (i-cot (+ ?c. (* ?d. x))) -1)) (i-cot i-csc +) 2 (-1) inert)
  ("Rubi 4.5.1.4 #13" (* (^ (* ?e. (i-cot (+ ?c. (* ?d. x)))) ?m) (^ (+ ?a (* ?b. (i-csc (+ ?c. (* ?d. x))))) -1)) (i-csc + i-cot) 2 (-1) inert)
  ("Rubi 4.5.1.4 #15" (* (^ (* ?e. (i-cot (+ ?c. (* ?d. x)))) ?m) (^ (+ ?a (* ?b. (i-csc (+ ?c. (* ?d. x))))) -1)) (i-csc + i-cot) 2 (-1) inert)))
