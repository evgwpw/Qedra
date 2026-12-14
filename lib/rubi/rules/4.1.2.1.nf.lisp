(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.1.2.1 #2" (* (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin i-sin) 2 (-1) inert)
  ("Rubi 4.1.2.1 #13" (* (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) 2) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin i-sin) 2 (-1 2) inert)
  ("Rubi 4.1.2.1 #14" (* (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin i-sin) 2 (-1 -1) inert)
  ("Rubi 4.1.2.1 #34" (* (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin) 2 (-1) inert)
  ("Rubi 4.1.2.1 #35" (* (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin) 2 (-1) inert)
  ("Rubi 4.1.2.1 #36" (* (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) ?n) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin) 2 (-1) inert)
  ("Rubi 4.1.2.1 #38" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -3/2)) (i-sin i-sin +) 2 (-3/2 1/2) inert)
  ("Rubi 4.1.2.1 #61" (* (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) 1/2) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -3/2)) (i-sin + i-sin) 2 (-3/2 1/2) inert)
  ("Rubi 4.1.2.1 #62" (* (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) -3/2)) (i-sin i-sin +) 2 (-3/2 1/2) inert)
  ("Rubi 4.1.2.1 #64" (* (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -3/2)) (i-sin + i-sin) 2 (-3/2 3/2) inert)
  ("Rubi 4.1.2.1 #65" (* (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) 3/2) (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) -3/2)) (i-sin i-sin +) 2 (-3/2 3/2) inert)
  ("Rubi 4.1.2.1 #67" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -3/2) (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) -1/2)) (i-sin i-sin +) 2 (-1/2 -3/2) inert)
  ("Rubi 4.1.2.1 #68" (* (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) -3/2) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin i-sin) 2 (-1/2 -3/2) inert)
  ("Rubi 4.1.2.1 #71" (* (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) 3/2) (^ (+ ?c. (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin i-sin) 2 (-1 3/2) inert)
  ("Rubi 4.1.2.1 #87" (* (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) 3/2) (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin i-sin) 2 (-1/2 3/2) inert)
  ("Rubi 4.1.2.1 #90" (* (^ (* ?d. (i-sin (+ ?e. (* ?f. x)))) ?n.) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin) 2 (-1) inert)))
