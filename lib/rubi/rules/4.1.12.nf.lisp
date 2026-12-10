(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.1.12 #25" (* (sin (* ?d. (^ x ?n))) (^ x -1)) (sin) 2 (-1) active)
  ("Rubi 4.1.12 #26" (* (cos (* ?d. (^ x ?n))) (^ x -1)) (cos) 2 (-1) active)
  ("Rubi 4.1.12 #27" (* (sin (+ ?c (* ?d. (^ x ?n)))) (^ x -1)) (+ sin) 2 (-1) active)
  ("Rubi 4.1.12 #28" (* (cos (+ ?c (* ?d. (^ x ?n)))) (^ x -1)) (+ cos) 2 (-1) active)
  ("Rubi 4.1.12 #41" (* (^ x ?m.) (^ (sin (+ ?a. (* 1/2 ?b. (^ x ?n)))) 2)) (sin) 2 (2) active)
  ("Rubi 4.1.12 #42" (* (^ x ?m.) (^ (cos (+ ?a. (* 1/2 ?b. (^ x ?n)))) 2)) (cos) 2 (2) active)))
