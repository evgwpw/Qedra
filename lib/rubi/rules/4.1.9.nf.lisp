(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.1.9 #5" (^ (+ ?a. (* ?b. (^ (i-sin (+ ?d. (* ?e. x))) ?n.)) (* ?c. (^ (i-sin (+ ?d. (* ?e. x))) ?n2.))) -1) (i-sin i-sin +) 0 (-1) inert)
  ("Rubi 4.1.9 #6" (^ (+ ?a. (* ?b. (^ (i-cos (+ ?d. (* ?e. x))) ?n.)) (* ?c. (^ (i-cos (+ ?d. (* ?e. x))) ?n2.))) -1) (i-cos i-cos +) 0 (-1) inert)
  ("Rubi 4.1.9 #49" (* (+ ?A (* ?B. (i-sin (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-sin (+ ?d. (* ?e. x)))) (* ?c. (^ (i-sin (+ ?d. (* ?e. x))) 2))) -1)) (i-sin i-sin + i-sin +) 2 (2 -1) inert)
  ("Rubi 4.1.9 #50" (* (+ ?A (* ?B. (i-cos (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (^ (i-cos (+ ?d. (* ?e. x))) 2))) -1)) (i-cos i-cos + i-cos +) 2 (2 -1) inert)))
