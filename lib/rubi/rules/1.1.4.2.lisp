(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "1.1.4.2" '(
  ("Rubi 1.1.4.2 #1" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #2" (* (^ (* ?c. x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #3" (* (^ (* ?c. x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #4" (* (^ (* ?c. x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #5" (* (^ (* ?c x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #6" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #7" (* (^ (* ?c x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #8" (* (^ (* ?c. x) ?m) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #9" (* (^ (* ?c. x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #10" (* (^ (* ?c. x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #11" (* (^ (* ?c. x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #12" (* (^ (* ?c. x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #13" (* (^ (* ?c. x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #14" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #15" (* (^ (* ?c x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #16" (* (^ (* ?c. x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #17" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) -1/2)) #t (+) 2 (-1/2) neutral)
  ("Rubi 1.1.4.2 #18" (* (^ (* ?c. x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #19" (* (^ (* ?c x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #20" (* (^ (* ?c. x) ?m.) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?n.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.1.4.2 #21" (* (^ ?u ?m.) (^ (+ (* ?a. (^ ?v ?j.)) (* ?b. (^ ?v ?n.))) ?p.)) #t (+) 2 () neutral)))
