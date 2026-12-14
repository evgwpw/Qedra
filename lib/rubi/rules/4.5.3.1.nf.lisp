(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.5.3.1 #3" (* (i-csc (+ ?e. (* ?f. x))) (+ ?A (* ?B. (i-csc (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1) inert)
  ("Rubi 4.5.3.1 #40" (* (+ ?A (* ?B. (i-csc (+ ?e. (* ?f. x))))) (^ (* ?d. (i-csc (+ ?e. (* ?f. x)))) -1/2) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1/2)) (i-csc + i-csc i-csc +) 3 (-1/2 -1/2) inert)
  ("Rubi 4.5.3.1 #43" (* (^ (* ?d. (i-csc (+ ?e. (* ?f. x)))) ?n) (+ ?A (* ?B. (i-csc (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-csc (+ ?e. (* ?f. x))))) -1)) (i-csc + i-csc + i-csc) 3 (-1) inert)))
