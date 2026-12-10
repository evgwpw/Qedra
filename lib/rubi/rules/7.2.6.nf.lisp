(module rubi)
; Rubi 4.17.3.0 — 7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 7.2.6 #8" (^ (+ ?a. (* ?b. (acosh (+ 1 (* ?d. (^ x 2)))))) -1) (+ acosh) 0 (2 -1) neutral)
  ("Rubi 7.2.6 #9" (^ (+ ?a. (* ?b. (acosh (+ -1 (* ?d. (^ x 2)))))) -1) (+ acosh) 0 (2 -1) neutral)
  ("Rubi 7.2.6 #12" (^ (+ ?a. (* ?b. (acosh (+ 1 (* ?d. (^ x 2)))))) -3/2) (+ acosh) 0 (2 -3/2) neutral)
  ("Rubi 7.2.6 #13" (^ (+ ?a. (* ?b. (acosh (+ -1 (* ?d. (^ x 2)))))) -3/2) (+ acosh) 0 (2 -3/2) neutral)
  ("Rubi 7.2.6 #14" (^ (+ ?a. (* ?b. (acosh (+ 1 (* ?d. (^ x 2)))))) -2) (+ acosh) 0 (2 -2) neutral)
  ("Rubi 7.2.6 #15" (^ (+ ?a. (* ?b. (acosh (+ -1 (* ?d. (^ x 2)))))) -2) (+ acosh) 0 (2 -2) neutral)
  ("Rubi 7.2.6 #17" (* (^ (acosh (* ?a. (^ x ?p))) ?n.) (^ x -1)) (acosh) 2 (-1) neutral)
  ("Rubi 7.2.6 #18" (* ?u. (^ (acosh (* ?c. (^ (+ ?a. (* ?b. (^ x ?n.))) -1))) ?m.)) (acosh) 1 (-1) neutral)))
