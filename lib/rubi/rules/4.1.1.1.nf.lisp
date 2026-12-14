(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.1.1.1 #2" (^ (i-sin (+ ?c. (* 1/2 ?d. x))) 2) (i-sin) 0 (2) inert)
  ("Rubi 4.1.1.1 #5" (i-sin (+ ?c. (* 1/2 pi) (* ?d. x))) (+ i-sin) 0 () inert)
  ("Rubi 4.1.1.1 #15" (^ (+ ?a (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1) (i-sin +) 0 (-1) inert)
  ("Rubi 4.1.1.1 #24" (^ (+ ?a (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1) (i-sin +) 0 (-1) inert)
  ("Rubi 4.1.1.1 #25" (^ (+ ?a (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1) (i-sin +) 0 (-1) inert)
  ("Rubi 4.1.1.1 #26" (^ (+ ?a (* ?b. (i-sin (+ ?c. (* 1/2 pi) (* ?d. x))))) -1) (+ i-sin +) 0 (-1) inert)
  ("Rubi 4.1.1.1 #27" (^ (+ ?a (* ?b. (i-sin (+ ?c. (* ?d. x))))) -1) (i-sin +) 0 (-1) inert)))
