(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.1.6 #3" (^ (+ ?a (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1) (i-sin i-cos +) 0 (-1) inert)
  ("Rubi 4.1.6 #10" (^ (+ ?a (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1) (i-sin i-cos +) 0 (-1) inert)
  ("Rubi 4.1.6 #11" (^ (+ ?a (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1) (i-sin i-cos +) 0 (-1) inert)
  ("Rubi 4.1.6 #12" (^ (+ ?a (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1) (i-sin i-cos +) 0 (-1) inert)
  ("Rubi 4.1.6 #13" (^ (+ ?a (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1) (i-sin i-cos +) 0 (-1) inert)
  ("Rubi 4.1.6 #17" (^ (+ ?a (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -3/2) (i-sin i-cos +) 0 (-3/2) inert)
  ("Rubi 4.1.6 #19" (* (+ ?A. (* ?B. (i-cos (+ ?d. (* ?e. x)))) (* ?C. (i-sin (+ ?d. (* ?e. x))))) (^ (+ ?a (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1)) (i-sin i-cos + i-sin i-cos +) 2 (-1) inert)
  ("Rubi 4.1.6 #20" (* (+ ?A. (* ?C. (i-sin (+ ?d. (* ?e. x))))) (^ (+ ?a (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1)) (i-sin i-cos + i-sin) 2 (-1) inert)
  ("Rubi 4.1.6 #21" (* (+ ?A. (* ?B. (i-cos (+ ?d. (* ?e. x))))) (^ (+ ?a (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1)) (i-sin i-cos + i-cos) 2 (-1) inert)
  ("Rubi 4.1.6 #22" (* (+ ?A. (* ?B. (i-cos (+ ?d. (* ?e. x)))) (* ?C. (i-sin (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1)) (i-sin i-cos + i-sin i-cos +) 2 (-1) inert)
  ("Rubi 4.1.6 #23" (* (+ ?A. (* ?C. (i-sin (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1)) (i-sin i-cos + i-sin) 2 (-1) inert)
  ("Rubi 4.1.6 #24" (* (+ ?A. (* ?B. (i-cos (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1)) (i-sin i-cos + i-cos) 2 (-1) inert)
  ("Rubi 4.1.6 #25" (* (+ ?A. (* ?B. (i-cos (+ ?d. (* ?e. x)))) (* ?C. (i-sin (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1)) (i-sin i-cos + i-sin i-cos +) 2 (-1) inert)
  ("Rubi 4.1.6 #26" (* (+ ?A. (* ?C. (i-sin (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1)) (i-sin i-cos + i-sin) 2 (-1) inert)
  ("Rubi 4.1.6 #27" (* (+ ?A. (* ?B. (i-cos (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -1)) (i-sin i-cos + i-cos) 2 (-1) inert)
  ("Rubi 4.1.6 #39" (* (+ ?A. (* ?B. (i-cos (+ ?d. (* ?e. x)))) (* ?C. (i-sin (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -2)) (i-sin i-cos + i-sin i-cos +) 2 (-2) inert)
  ("Rubi 4.1.6 #40" (* (+ ?A. (* ?C. (i-sin (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -2)) (i-sin i-cos + i-sin) 2 (-2) inert)
  ("Rubi 4.1.6 #41" (* (+ ?A. (* ?B. (i-cos (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -2)) (i-sin i-cos + i-cos) 2 (-2) inert)
  ("Rubi 4.1.6 #42" (* (+ ?A. (* ?B. (i-cos (+ ?d. (* ?e. x)))) (* ?C. (i-sin (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -2)) (i-sin i-cos + i-sin i-cos +) 2 (-2) inert)
  ("Rubi 4.1.6 #43" (* (+ ?A. (* ?C. (i-sin (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -2)) (i-sin i-cos + i-sin) 2 (-2) inert)
  ("Rubi 4.1.6 #44" (* (+ ?A. (* ?B. (i-cos (+ ?d. (* ?e. x))))) (^ (+ ?a. (* ?b. (i-cos (+ ?d. (* ?e. x)))) (* ?c. (i-sin (+ ?d. (* ?e. x))))) -2)) (i-sin i-cos + i-cos) 2 (-2) inert)
  ("Rubi 4.1.6 #48" (^ (+ ?a. (* ?b. (i-sec (+ ?d. (* ?e. x)))) (* ?c. (i-tan (+ ?d. (* ?e. x))))) -1) (i-tan i-sec +) 0 (-1) inert)
  ("Rubi 4.1.6 #49" (^ (+ ?a. (* ?b. (i-csc (+ ?d. (* ?e. x)))) (* ?c. (i-cot (+ ?d. (* ?e. x))))) -1) (i-cot i-csc +) 0 (-1) inert)))
