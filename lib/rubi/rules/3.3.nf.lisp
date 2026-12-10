(module rubi)
; Rubi 4.17.3.0 — 3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 3.3 #3" (* (log (* ?c. (+ ?d (* ?e. (^ x ?n.))))) (^ x -1)) (+ log) 2 (-1) neutral)
  ("Rubi 3.3 #4" (* (+ ?a. (* ?b. (log (* ?c. (+ ?d (* ?e. x)))))) (^ x -1)) (+ log) 2 (-1) neutral)
  ("Rubi 3.3 #5" (* (+ ?a. (* ?b. (log (* ?c. (+ ?d (* ?e. x)))))) (^ (+ ?f. (* ?g. x)) -1)) (+ log) 2 (-1) neutral)
  ("Rubi 3.3 #6" (* (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) (^ (+ ?f. (* ?g. x)) -1)) (+ log) 2 (-1) neutral)
  ("Rubi 3.3 #8" (* (^ (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) ?p) (^ (+ ?f. (* ?g. x)) -1)) (+ log) 2 (-1) neutral)
  ("Rubi 3.3 #9" (* (^ (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) ?p) (^ (+ ?f. (* ?g. x)) -2)) (+ log) 2 (-2) neutral)
  ("Rubi 3.3 #11" (* (^ (+ ?f. (* ?g. x)) ?q.) (^ (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) -1)) (+ log) 2 (-1) neutral)
  ("Rubi 3.3 #14" (* (log (* ?c. (^ (+ ?d (* ?e. x)) -1))) (^ (+ ?f (* ?g. (^ x 2))) -1)) (+ + log) 2 (2 -1 -1) neutral)
  ("Rubi 3.3 #15" (* (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) -1))))) (^ (+ ?f (* ?g. (^ x 2))) -1)) (+ + log) 2 (2 -1 -1) neutral)
  ("Rubi 3.3 #17" (* (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) (^ (+ ?f1 (* ?g1. x)) -1/2) (^ (+ ?f2 (* ?g2. x)) -1/2)) (+ + + log) 3 (-1/2 -1/2) neutral)
  ("Rubi 3.3 #19" (* (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) (^ (+ ?f1 (* ?g1. x)) -1/2) (^ (+ ?f2 (* ?g2. x)) -1/2)) (+ + + log) 3 (-1/2 -1/2) neutral)
  ("Rubi 3.3 #22" (* (^ x ?m.) (log (* ?c. (+ ?d (* ?e. x)))) (^ (+ ?f (* ?g. x)) -1)) (+ + log) 3 (-1) neutral)
  ("Rubi 3.3 #24" (* (^ x ?m.) (^ (+ ?f (* ?g. (^ x -1))) ?q.) (^ (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) ?p.)) (+ log +) 3 (-1) neutral)
  ("Rubi 3.3 #37" (* (log (* ?f. (^ x ?m.))) (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) (^ x -1)) (+ log log) 3 (-1) neutral)
  ("Rubi 3.3 #39" (* (log (* ?f. (^ x ?m.))) (^ (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) ?p.) (^ x -1)) (+ log log) 3 (-1) neutral)
  ("Rubi 3.3 #47" (* (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) (+ ?f. (* ?g. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) (^ x -1)) (+ log + log) 3 (-1) neutral)
  ("Rubi 3.3 #49" (* (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) (+ ?f. (* ?g. (log (* ?h. (^ (+ ?i. (* ?j. x)) ?m.))))) (^ x -1)) (log + log) 3 (-1) neutral)
  ("Rubi 3.3 #50" (* (log (+ ?a (* ?b. x))) (log (+ ?c (* ?d. x))) (^ x -1)) (+ log + log) 3 (-1) neutral)
  ("Rubi 3.3 #51" (* (log ?v) (log ?w) (^ x -1)) (log log) 3 (-1) neutral)
  ("Rubi 3.3 #52" (* (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))) (log (* ?h. (^ (+ ?i. (* ?j. x)) ?m.))) (^ x -1)) (log + log) 3 (-1) neutral)
  ("Rubi 3.3 #53" (* (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) (+ ?f (* ?g. (log (* ?h. (^ (+ ?i. (* ?j. x)) ?m.))))) (^ x -1)) (log + + log) 3 (-1) neutral)
  ("Rubi 3.3 #57" (* (polylog ?k (+ ?h (* ?i. x))) (^ (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d (* ?e. x)) ?n.))))) ?p.) (^ (+ ?f (* ?g. x)) -1)) (+ + log + polylog) 3 (-1) neutral)))
