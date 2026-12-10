(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "1.2.4.2" '(
  ("Rubi 1.2.4.2 #1" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p.)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #2" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p.)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #3" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) -1/2)) #t (+) 2 (-1/2) neutral)
  ("Rubi 1.2.4.2 #4" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) -1/2)) #t (+) 2 (-1/2) neutral)
  ("Rubi 1.2.4.2 #5" (/ (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) (/ 3 2))) #t (+) 0 () neutral)
  ("Rubi 1.2.4.2 #6" (/ (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) (/ 3 2))) #t (+) 0 () neutral)
  ("Rubi 1.2.4.2 #7" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #8" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #9" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #10" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #11" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #12" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #13" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #14" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #15" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #16" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #17" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #18" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #19" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #20" (* (^ x ?m.) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) ?p)) #t (+) 2 () neutral)
  ("Rubi 1.2.4.2 #21" (* (^ ?u ?m.) (^ (+ (* ?a. (^ ?u ?q.)) (* ?b. (^ ?u ?n.)) (* ?c. (^ ?u ?r.))) ?p.)) #t (+) 2 () neutral)))
