(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.3.3.1 #2" (* (+ ?c. (* ?d. (i-tan (+ ?e. (* ?f. x))))) (+ ?A. (* ?B. (i-tan (+ ?e. (* ?f. x))))) (^ (+ ?a. (* ?b. (i-tan (+ ?e. (* ?f. x))))) -1)) (i-tan i-tan i-tan) 3 (-1) inert)
  ("Rubi 4.3.3.1 #13" (* (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) ?m) (+ ?A. (* ?B. (i-tan (+ ?e. (* ?f. x))))) (^ (+ ?c. (* ?d. (i-tan (+ ?e. (* ?f. x))))) -1)) (i-tan i-tan i-tan +) 3 (-1) inert)
  ("Rubi 4.3.3.1 #19" (* (^ (+ ?a. (* ?b. (i-tan (+ ?e. (* ?f. x))))) 2) (+ ?A. (* ?B. (i-tan (+ ?e. (* ?f. x))))) (^ (+ ?c. (* ?d. (i-tan (+ ?e. (* ?f. x))))) -1)) (i-tan i-tan i-tan) 3 (-1 2) inert)
  ("Rubi 4.3.3.1 #24" (* (+ ?A. (* ?B. (i-tan (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) -1) (^ (+ ?c. (* ?d. (i-tan (+ ?e. (* ?f. x))))) -1)) (i-tan i-tan + i-tan) 3 (-1 -1) inert)
  ("Rubi 4.3.3.1 #26" (* (^ (+ ?c. (* ?d. (i-tan (+ ?e. (* ?f. x))))) ?n) (+ ?A. (* ?B. (i-tan (+ ?e. (* ?f. x))))) (^ (+ ?a. (* ?b. (i-tan (+ ?e. (* ?f. x))))) -1)) (i-tan i-tan i-tan) 3 (-1) inert)))
