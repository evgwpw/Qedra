(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 1.3.4 #8" (* ?u. (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 1 (-1) neutral)
  ("Rubi 1.3.4 #9" (* ?u. (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 1 (-1) neutral)
  ("Rubi 1.3.4 #10" (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p) (+) 0 (-1) neutral)
  ("Rubi 1.3.4 #11" (* (^ x ?m.) (^ (* ?e. (+ ?a. (* ?b. x)) (^ (+ ?c (* ?d. x)) -1)) ?p)) (+) 2 (-1) neutral)
  ("Rubi 1.3.4 #12" (* (^ x ?m.) (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 2 (-1) neutral)
  ("Rubi 1.3.4 #13" (* (^ (* ?f x) ?m) (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 2 (-1) neutral)
  ("Rubi 1.3.4 #14" (* (^ ?u ?r.) (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 2 (-1) neutral)
  ("Rubi 1.3.4 #15" (* (^ x ?m.) (^ ?u ?r.) (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 3 (-1) neutral)
  ("Rubi 1.3.4 #16" (* ?u. (^ (+ ?a (* ?b. (^ (+ ?c (* ?d. (^ x ?n))) -1))) ?p)) (+ +) 1 (-1) neutral)
  ("Rubi 1.3.4 #18" (^ (+ ?a. (* ?b. (^ (* ?c. (^ x -1)) ?n))) ?p) () 0 (-1) neutral)
  ("Rubi 1.3.4 #19" (* (^ x ?m.) (^ (+ ?a. (* ?b. (^ (* ?c. (^ x -1)) ?n))) ?p)) () 2 (-1) neutral)
  ("Rubi 1.3.4 #20" (* (^ (* ?d. x) ?m) (^ (+ ?a. (* ?b. (^ (* ?c. (^ x -1)) ?n))) ?p)) () 2 (-1) neutral)
  ("Rubi 1.3.4 #21" (^ (+ ?a. (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ (* ?d. (^ x -1)) ?n2.))) ?p) (+) 0 (-1 -1) neutral)
  ("Rubi 1.3.4 #22" (* (^ x ?m.) (^ (+ ?a (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ (* ?d. (^ x -1)) ?n2.))) ?p)) (+) 2 (-1 -1) neutral)
  ("Rubi 1.3.4 #23" (* (^ (* ?e. x) ?m) (^ (+ ?a (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ (* ?d. (^ x -1)) ?n2.))) ?p)) (+) 2 (-1 -1) neutral)
  ("Rubi 1.3.4 #24" (^ (+ ?a. (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ x ?n2.))) ?p) (+) 0 (-1) neutral)
  ("Rubi 1.3.4 #25" (* (^ x ?m.) (^ (+ ?a (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ x ?n2.))) ?p)) (+) 2 (-1) neutral)
  ("Rubi 1.3.4 #26" (* (^ (* ?e. x) ?m) (^ (+ ?a (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ x ?n2.))) ?p)) (+) 2 (-1) neutral)))
