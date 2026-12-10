(module rubi)
; Rubi 4.17.3.0 — 2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "2.1" '(
  ("Rubi 2.1 #1" (* (^ (+ ?c. (* ?d. x)) ?m.) (^ (* ?b. (^ ?F (* ?g. (+ ?e. (* ?f. x))))) ?n.)) #t () 2 () neutral)
  ("Rubi 2.1 #2" (* (^ (+ ?c. (* ?d. x)) ?m) (^ (* ?b. (^ ?F (* ?g. (+ ?e. (* ?f. x))))) ?n.)) #t () 2 () neutral)
  ("Rubi 2.1 #3" (/ (^ ?F (* ?g. (+ ?e. (* ?f. x)))) (+ ?c. (* ?d. x))) #t () 0 () neutral)
  ("Rubi 2.1 #4" (* (^ (+ ?c. (* ?d. x)) ?m.) (^ ?F (* ?g. (+ ?e. (* ?f. x))))) #t () 2 () neutral)
  ("Rubi 2.1 #5" (* (^ ?F (* ?g. (+ ?e. (* ?f. x)))) (^ (+ ?c. (* ?d. x)) -1/2)) #t () 2 (-1/2) neutral)
  ("Rubi 2.1 #6" (* (^ (+ ?c. (* ?d. x)) ?m) (^ ?F (* ?g. (+ ?e. (* ?f. x))))) #t () 2 () neutral)
  ("Rubi 2.1 #7" (* (^ (+ ?c. (* ?d. x)) ?m.) (^ (* ?b. (^ ?F (* ?g. (+ ?e. (* ?f. x))))) ?n)) #t () 2 () neutral)
  ("Rubi 2.1 #8" (* (^ (+ ?c. (* ?d. x)) ?m.) (^ (+ ?a (* ?b. (^ (^ ?F (* ?g. (+ ?e. (* ?f. x)))) ?n.))) ?p.)) #t (+) 2 () neutral)
  ("Rubi 2.1 #9" (/ (^ (+ ?c. (* ?d. x)) ?m.) (+ ?a (* ?b. (^ (^ ?F (* ?g. (+ ?e. (* ?f. x)))) ?n.)))) #t (+) 0 () neutral)
  ("Rubi 2.1 #10" (* (^ (+ ?c. (* ?d. x)) ?m.) (^ (+ ?a (* ?b. (^ (^ ?F (* ?g. (+ ?e. (* ?f. x)))) ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 2.1 #11" (* (^ (+ ?c. (* ?d. x)) ?m.) (^ (+ ?a (* ?b. (^ (^ ?F (* ?g. (+ ?e. (* ?f. x)))) ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 2.1 #12" (* (^ ?u ?m.) (^ (+ ?a. (* ?b. (^ (^ ?F (* ?g. ?v)) ?n.))) ?p.)) #t () 2 () neutral)
  ("Rubi 2.1 #13" (* (^ ?u ?m.) (^ (+ ?a. (* ?b. (^ (^ ?F (* ?g. ?v)) ?n.))) ?p.)) #t () 2 () neutral)
  ("Rubi 2.1 #14" (* (^ (+ ?c. (* ?d. x)) ?m.) (^ (+ ?a (* ?b. (^ (^ ?F (* ?g. (+ ?e. (* ?f. x)))) ?n.))) ?p.)) #t (+) 2 () neutral)))
