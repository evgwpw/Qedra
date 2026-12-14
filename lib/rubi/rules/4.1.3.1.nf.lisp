(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.1.3.1 #4" (* (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin + i-sin) 3 (-1/2 -1/2) inert)
  ("Rubi 4.1.3.1 #17" (* (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin i-sin + i-sin) 3 (-1/2 -1/2) inert)
  ("Rubi 4.1.3.1 #20" (* (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin i-sin + i-sin) 3 (-1 -1/2) inert)
  ("Rubi 4.1.3.1 #21" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m) (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin i-sin i-sin +) 3 (-1) inert)
  ("Rubi 4.1.3.1 #26" (* (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) 1/2) (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (* ?b. (i-sin (+ ?e. (* ?f. x)))) -3/2)) (i-sin i-sin i-sin +) 3 (-3/2 1/2) inert)
  ("Rubi 4.1.3.1 #27" (* (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) 1/2) (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -3/2)) (i-sin + i-sin i-sin) 3 (-3/2 1/2) inert)
  ("Rubi 4.1.3.1 #28" (* (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -3/2) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) -1/2)) (i-sin i-sin + i-sin) 3 (-1/2 -3/2) inert)
  ("Rubi 4.1.3.1 #29" (* (+ ?A (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (* ?b. (i-sin (+ ?e. (* ?f. x)))) -3/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin i-sin +) 3 (-1/2 -3/2) inert)
  ("Rubi 4.1.3.1 #30" (* (+ ?A (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (* ?b. (i-sin (+ ?e. (* ?f. x)))) -3/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin i-sin +) 3 (-1/2 -3/2) inert)
  ("Rubi 4.1.3.1 #31" (* (+ ?A (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -3/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin + i-sin +) 3 (-1/2 -3/2) inert)
  ("Rubi 4.1.3.1 #32" (* (+ ?A (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -3/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin + i-sin +) 3 (-1/2 -3/2) inert)
  ("Rubi 4.1.3.1 #33" (* (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) -3/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin i-sin) 3 (-1/2 -3/2) inert)
  ("Rubi 4.1.3.1 #36" (* (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin i-sin i-sin) 3 (-1 -1) inert)
  ("Rubi 4.1.3.1 #37" (* (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m) (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin i-sin i-sin) 3 (-1) inert)
  ("Rubi 4.1.3.1 #39" (* (+ ?A (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (i-sin (+ ?e. (* ?f. x))) -1/2) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin i-sin +) 3 (-1/2 -1/2) inert)
  ("Rubi 4.1.3.1 #40" (* (+ ?A (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1/2) (^ (* ?d (i-sin (+ ?e. (* ?f. x)))) -1/2)) (i-sin i-sin + i-sin +) 3 (-1/2 -1/2) inert)
  ("Rubi 4.1.3.1 #41" (* (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin i-sin + i-sin) 3 (-1/2 -1/2) inert)))
