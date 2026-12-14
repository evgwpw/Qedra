(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.3.1.2 #14" (* (^ (* ?d. (i-sec (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) -1/2)) (i-tan + i-sec) 2 (-1/2 3/2) inert)
  ("Rubi 4.3.1.2 #22" (* (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) 2) (^ (i-sec (+ ?e. (* ?f. x))) -1)) (i-sec i-tan +) 2 (-1 2) inert)
  ("Rubi 4.3.1.2 #24" (* (i-sec (+ ?e. (* ?f. x))) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) -1)) (i-tan + i-sec) 2 (-1) inert)
  ("Rubi 4.3.1.2 #25" (* (^ (* ?d. (i-sec (+ ?e. (* ?f. x)))) ?m) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) -1)) (i-tan + i-sec) 2 (-1) inert)
  ("Rubi 4.3.1.2 #26" (* (^ (* ?d. (i-sec (+ ?e. (* ?f. x)))) ?m) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) -1)) (i-tan + i-sec) 2 (-1) inert)
  ("Rubi 4.3.1.2 #29" (* (^ (* ?d. (i-cos (+ ?e. (* ?f. x)))) -3/2) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) -1/2)) (i-tan + i-cos) 2 (-1/2 -3/2) inert)))
