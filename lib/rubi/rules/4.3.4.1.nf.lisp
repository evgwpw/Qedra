(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.3.4.1 #7" (* (+ ?A (* ?B. (i-tan (+ ?e. (* ?f. x)))) (* ?C. (^ (i-tan (+ ?e. (* ?f. x))) 2))) (^ (+ ?a. (* ?b. (i-tan (+ ?e. (* ?f. x))))) -1)) (i-tan i-tan i-tan +) 2 (-1 2) inert)
  ("Rubi 4.3.4.1 #8" (* (+ ?A (* ?B. (i-tan (+ ?e. (* ?f. x)))) (* ?C. (^ (i-tan (+ ?e. (* ?f. x))) 2))) (^ (i-tan (+ ?e. (* ?f. x))) -1)) (i-tan i-tan i-tan +) 2 (-1 2) inert)
  ("Rubi 4.3.4.1 #9" (* (+ ?A (* ?C. (^ (i-tan (+ ?e. (* ?f. x))) 2))) (^ (i-tan (+ ?e. (* ?f. x))) -1)) (i-tan i-tan +) 2 (-1 2) inert)
  ("Rubi 4.3.4.1 #10" (* (+ ?A (* ?B. (i-tan (+ ?e. (* ?f. x)))) (* ?C. (^ (i-tan (+ ?e. (* ?f. x))) 2))) (^ (+ ?a. (* ?b. (i-tan (+ ?e. (* ?f. x))))) -1)) (i-tan i-tan i-tan +) 2 (-1 2) inert)
  ("Rubi 4.3.4.1 #11" (* (+ ?A (* ?C. (^ (i-tan (+ ?e. (* ?f. x))) 2))) (^ (+ ?a (* ?b. (i-tan (+ ?e. (* ?f. x))))) -1)) (i-tan + i-tan +) 2 (-1 2) inert)))
