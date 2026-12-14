(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.3.9 #5" (^ (+ ?a. (* ?b. (^ (i-tan (+ ?d. (* ?e. x))) ?n.)) (* ?c. (^ (i-tan (+ ?d. (* ?e. x))) ?n2.))) -1) (i-tan i-tan +) 0 (-1) inert)
  ("Rubi 4.3.9 #6" (^ (+ ?a. (* ?b. (^ (i-cot (+ ?d. (* ?e. x))) ?n.)) (* ?c. (^ (i-cot (+ ?d. (* ?e. x))) ?n2.))) -1) (i-cot i-cot +) 0 (-1) inert)
  ("Rubi 4.3.9 #31" (* (+ ?A (* ?B. (i-tan (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-tan (+ ?d. (* ?e. x)))) (* ?c. (^ (i-tan (+ ?d. (* ?e. x))) 2))) -1)) (i-tan i-tan + i-tan +) 2 (2 -1) inert)
  ("Rubi 4.3.9 #32" (* (+ ?A (* ?B. (i-cot (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cot (+ ?d. (* ?e. x)))) (* ?c. (^ (i-cot (+ ?d. (* ?e. x))) 2))) -1)) (i-cot i-cot + i-cot +) 2 (2 -1) inert)))
