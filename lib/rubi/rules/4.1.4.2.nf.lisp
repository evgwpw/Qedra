(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.1.4.2 #23" (* (+ ?A. (* ?B. (sin (+ ?e. (* ?f. x)))) (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a (* ?b. (sin (+ ?e. (* ?f. x))))) -3/2) (^ (* ?d. (sin (+ ?e. (* ?f. x)))) -1/2)) (sin sin + sin sin +) 3 (-1/2 -3/2 2) inert)
  ("Rubi 4.1.4.2 #24" (* (+ ?A. (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a (* ?b. (sin (+ ?e. (* ?f. x))))) -3/2) (^ (* ?d. (sin (+ ?e. (* ?f. x)))) -1/2)) (sin sin + sin) 3 (-1/2 -3/2 2) inert)
  ("Rubi 4.1.4.2 #25" (* (+ ?A. (* ?B. (sin (+ ?e. (* ?f. x)))) (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a. (* ?b. (sin (+ ?e. (* ?f. x))))) -3/2) (^ (+ ?c. (* ?d. (sin (+ ?e. (* ?f. x))))) -1/2)) (sin sin sin sin +) 3 (-1/2 -3/2 2) inert)
  ("Rubi 4.1.4.2 #26" (* (+ ?A. (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a. (* ?b. (sin (+ ?e. (* ?f. x))))) -3/2) (^ (+ ?c. (* ?d. (sin (+ ?e. (* ?f. x))))) -1/2)) (sin sin sin) 3 (-1/2 -3/2 2) inert)
  ("Rubi 4.1.4.2 #29" (* (+ ?A. (* ?B. (sin (+ ?e. (* ?f. x)))) (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a (* ?b. (sin (+ ?e. (* ?f. x))))) -1) (^ (+ ?c. (* ?d. (sin (+ ?e. (* ?f. x))))) -1)) (sin sin + sin sin +) 3 (-1 -1 2) inert)
  ("Rubi 4.1.4.2 #30" (* (+ ?A. (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a (* ?b. (sin (+ ?e. (* ?f. x))))) -1) (^ (+ ?c. (* ?d. (sin (+ ?e. (* ?f. x))))) -1)) (sin sin + sin) 3 (-1 -1 2) inert)
  ("Rubi 4.1.4.2 #31" (* (+ ?A. (* ?B. (sin (+ ?e. (* ?f. x)))) (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a. (* ?b. (sin (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c. (* ?d. (sin (+ ?e. (* ?f. x))))) -1)) (sin sin sin sin +) 3 (-1 -1/2 2) inert)
  ("Rubi 4.1.4.2 #32" (* (+ ?A. (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a. (* ?b. (sin (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c. (* ?d. (sin (+ ?e. (* ?f. x))))) -1)) (sin sin sin) 3 (-1 -1/2 2) inert)
  ("Rubi 4.1.4.2 #33" (* (+ ?A. (* ?B. (sin (+ ?e. (* ?f. x)))) (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a. (* ?b. (sin (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (sin (+ ?e. (* ?f. x))))) -1/2)) (sin + sin sin sin +) 3 (-1/2 -1/2 2) inert)
  ("Rubi 4.1.4.2 #34" (* (+ ?A. (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a. (* ?b. (sin (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (sin (+ ?e. (* ?f. x))))) -1/2)) (sin + sin sin) 3 (-1/2 -1/2 2) inert)
  ("Rubi 4.1.4.2 #35" (* (^ (* ?d. (sin (+ ?e. (* ?f. x)))) ?n.) (+ ?A. (* ?B. (sin (+ ?e. (* ?f. x)))) (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a (* ?b. (sin (+ ?e. (* ?f. x))))) -1)) (sin + sin sin + sin) 3 (-1 2) inert)
  ("Rubi 4.1.4.2 #36" (* (^ (* ?d. (sin (+ ?e. (* ?f. x)))) ?n.) (+ ?A. (* ?C. (^ (sin (+ ?e. (* ?f. x))) 2))) (^ (+ ?a (* ?b. (sin (+ ?e. (* ?f. x))))) -1)) (sin + sin sin) 3 (-1 2) inert)))
