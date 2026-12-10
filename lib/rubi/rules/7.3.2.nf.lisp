(module rubi)
; Rubi 4.17.3.0 — 7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 7.3.2 #1" (* (+ ?a. (* ?b. (atanh (* ?c. x)))) (^ x -1)) (atanh) 2 (-1) neutral)
  ("Rubi 7.3.2 #2" (* (+ ?a. (* ?b. (acoth (* ?c. x)))) (^ x -1)) (acoth) 2 (-1) neutral)
  ("Rubi 7.3.2 #3" (* (^ (+ ?a. (* ?b. (atanh (* ?c. x)))) ?p) (^ x -1)) (atanh) 2 (-1) neutral)
  ("Rubi 7.3.2 #4" (* (^ (+ ?a. (* ?b. (acoth (* ?c. x)))) ?p) (^ x -1)) (acoth) 2 (-1) neutral)
  ("Rubi 7.3.2 #5" (* (^ (+ ?a. (* ?b. (atanh (* ?c. (^ x ?n))))) ?p.) (^ x -1)) (atanh) 2 (-1) neutral)
  ("Rubi 7.3.2 #6" (* (^ (+ ?a. (* ?b. (acoth (* ?c. (^ x ?n))))) ?p.) (^ x -1)) (acoth) 2 (-1) neutral)))
