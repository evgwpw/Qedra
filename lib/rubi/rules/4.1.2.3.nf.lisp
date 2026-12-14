(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 4.1.2.3 #3" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (* ?g. (i-sin (+ ?e. (* ?f. x)))) -1/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-sin +) 3 (-1 -1/2 1/2) inert)
  ("Rubi 4.1.2.3 #4" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (i-sin (+ ?e. (* ?f. x))) -1/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-sin +) 3 (-1 -1/2 1/2) inert)
  ("Rubi 4.1.2.3 #5" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (* ?g. (i-sin (+ ?e. (* ?f. x)))) -1/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-sin +) 3 (-1 -1/2 1/2) inert)
  ("Rubi 4.1.2.3 #6" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (* ?g. (i-sin (+ ?e. (* ?f. x)))) -1/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-sin +) 3 (-1 -1/2 1/2) inert)
  ("Rubi 4.1.2.3 #7" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (i-sin (+ ?e. (* ?f. x))) -1) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-sin +) 3 (-1 -1 1/2) inert)
  ("Rubi 4.1.2.3 #8" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (i-sin (+ ?e. (* ?f. x))) -1) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin i-sin +) 3 (-1 -1 1/2) inert)
  ("Rubi 4.1.2.3 #9" (* (^ (* ?g. (i-sin (+ ?e. (* ?f. x)))) 1/2) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin + i-sin) 3 (-1 -1/2 1/2) inert)
  ("Rubi 4.1.2.3 #10" (* (^ (* ?g. (i-sin (+ ?e. (* ?f. x)))) 1/2) (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) -1/2) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1)) (i-sin + i-sin + i-sin) 3 (-1 -1/2 1/2) inert)
  ("Rubi 4.1.2.3 #15" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (i-sin (+ ?e. (* ?f. x))) -1) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin i-sin +) 3 (-1/2 -1 1/2) inert)
  ("Rubi 4.1.2.3 #16" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (i-sin (+ ?e. (* ?f. x))) -1) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin i-sin +) 3 (-1/2 -1 1/2) inert)
  ("Rubi 4.1.2.3 #17" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (i-sin (+ ?e. (* ?f. x))) -1) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin i-sin +) 3 (-1/2 -1 1/2) inert)
  ("Rubi 4.1.2.3 #18" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) 1/2) (^ (i-sin (+ ?e. (* ?f. x))) -1) (^ (+ ?c (* ?d. (i-sin (+ ?e. (* ?f. x))))) -1/2)) (i-sin + i-sin i-sin +) 3 (-1/2 -1 1/2) inert)))
