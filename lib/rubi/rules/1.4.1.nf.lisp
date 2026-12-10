(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 1.4.1 #18" (* ?Pp (^ ?Qq -1)) () 1 (-1) neutral)
  ("Rubi 1.4.1 #47" (* ?u. (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 1 (-1) neutral)
  ("Rubi 1.4.1 #48" (* ?u. (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 1 (-1) neutral)
  ("Rubi 1.4.1 #49" (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p) (+) 0 (-1) neutral)
  ("Rubi 1.4.1 #50" (* (^ x ?m.) (^ (* ?e. (+ ?a. (* ?b. x)) (^ (+ ?c (* ?d. x)) -1)) ?p)) (+) 2 (-1) neutral)
  ("Rubi 1.4.1 #51" (* (^ x ?m.) (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 2 (-1) neutral)
  ("Rubi 1.4.1 #52" (* (^ (* ?f x) ?m) (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 2 (-1) neutral)
  ("Rubi 1.4.1 #53" (* (^ ?u ?r.) (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 2 (-1) neutral)
  ("Rubi 1.4.1 #54" (* (^ x ?m.) (^ ?u ?r.) (^ (* ?e. (+ ?a. (* ?b. (^ x ?n.))) (^ (+ ?c (* ?d. (^ x ?n.))) -1)) ?p)) (+) 3 (-1) neutral)
  ("Rubi 1.4.1 #55" (* ?u. (^ (+ ?a (* ?b. (^ (+ ?c (* ?d. (^ x ?n))) -1))) ?p)) (+ +) 1 (-1) neutral)
  ("Rubi 1.4.1 #57" (^ (+ ?a. (* ?b. (^ (* ?c. (^ x -1)) ?n))) ?p) () 0 (-1) neutral)
  ("Rubi 1.4.1 #58" (* (^ x ?m.) (^ (+ ?a. (* ?b. (^ (* ?c. (^ x -1)) ?n))) ?p)) () 2 (-1) neutral)
  ("Rubi 1.4.1 #59" (* (^ (* ?d. x) ?m) (^ (+ ?a. (* ?b. (^ (* ?c. (^ x -1)) ?n))) ?p)) () 2 (-1) neutral)
  ("Rubi 1.4.1 #60" (^ (+ ?a. (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ (* ?d. (^ x -1)) ?n2.))) ?p) (+) 0 (-1 -1) neutral)
  ("Rubi 1.4.1 #61" (* (^ x ?m.) (^ (+ ?a (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ (* ?d. (^ x -1)) ?n2.))) ?p)) (+) 2 (-1 -1) neutral)
  ("Rubi 1.4.1 #62" (* (^ (* ?e. x) ?m) (^ (+ ?a (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ (* ?d. (^ x -1)) ?n2.))) ?p)) (+) 2 (-1 -1) neutral)
  ("Rubi 1.4.1 #63" (^ (+ ?a. (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ x ?n2.))) ?p) (+) 0 (-1) neutral)
  ("Rubi 1.4.1 #64" (* (^ x ?m.) (^ (+ ?a (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ x ?n2.))) ?p)) (+) 2 (-1) neutral)
  ("Rubi 1.4.1 #65" (* (^ (* ?e. x) ?m) (^ (+ ?a (* ?b. (^ (* ?d. (^ x -1)) ?n)) (* ?c. (^ x ?n2.))) ?p)) (+) 2 (-1) neutral)))
