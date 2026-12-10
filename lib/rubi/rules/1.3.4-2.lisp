(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "1.3.4-2" '(
  ("Rubi 1.3.4-2 #1" (* (^ (+ ?g (* ?h. x)) ?m.) (^ ?Pn ?p.)) #t (+) 2 () neutral)
  ("Rubi 1.3.4-2 #2" (* (^ ?u ?m.) (^ ?Pn ?p.)) #t () 2 () neutral)
  ("Rubi 1.3.4-2 #3" (* (^ (+ ?g (* ?h. x)) ?m.) (^ ?Pn ?p.) (^ ?Qn ?q.)) #t (+) 3 () neutral)
  ("Rubi 1.3.4-2 #4" (* (^ ?u ?m.) (^ ?Pn ?p.) (^ ?Qn ?q.)) #t () 3 () neutral)
  ("Rubi 1.3.4-2 #5" (* (^ (+ ?g (* ?h. x)) ?m.) (^ ?Pn ?p.) (^ ?Qn ?q.) (^ ?Rn ?r.)) #t (+) 4 () neutral)
  ("Rubi 1.3.4-2 #6" (* (^ ?u ?m.) (^ ?Pn ?p.) (^ ?Qn ?q.) (^ ?Rn ?r.)) #t () 4 () neutral)
  ("Rubi 1.3.4-2 #7" (* (^ (+ ?g (* ?h. x)) ?m.) (^ ?Pn ?p.)) #t (+) 2 () neutral)
  ("Rubi 1.3.4-2 #8" (* (^ ?u ?m.) (^ ?Pn ?p.)) #t () 2 () neutral)
  ("Rubi 1.3.4-2 #9" (* (^ (+ ?g (* ?h. x)) ?m.) (^ ?Pn ?p.)) #t (+) 2 () neutral)
  ("Rubi 1.3.4-2 #10" (* (^ ?u ?m.) (^ ?Pn ?p.)) #t () 2 () neutral)
  ("Rubi 1.3.4-2 #11" (* (^ ?v 1/2) (^ (+ ?d (* ?e. (^ x 4))) -1)) #t (+) 2 (4 -1 1/2) neutral)
  ("Rubi 1.3.4-2 #12" (* (^ (+ ?a (* ?b. (^ x 2)) (* ?c. (^ x 4))) 1/2) (^ (+ ?d (* ?e. (^ x 4))) -1)) #t (+ +) 2 (4 -1 4 2 1/2) neutral)
  ("Rubi 1.3.4-2 #13" (/ (+ ?A (* ?B. (^ x ?n))) (+ ?a (* ?b. (^ x 2)) (* ?c. (^ x ?n)) (* ?d. (^ x ?n2)))) #t (+ +) 0 (2) neutral)
  ("Rubi 1.3.4-2 #14" (/ (* (^ x ?m.) (+ ?A (* ?B. (^ x ?n.)))) (+ ?a (* ?b. (^ x ?k.)) (* ?c. (^ x ?n.)) (* ?d. (^ x ?n2)))) #t (+ +) 0 () neutral)
  ("Rubi 1.3.4-2 #15" (/ (+ ?a (* ?b. (^ x 2)) (* ?c. (^ x 4))) (+ ?d (* ?e. (^ x 2)) (* ?f. (^ x 4)) (* ?g. (^ x 6)))) #t (+ +) 0 (6 4 2 4 2) neutral)
  ("Rubi 1.3.4-2 #16" (/ (+ ?a (* ?c. (^ x 4))) (+ ?d (* ?e. (^ x 2)) (* ?f. (^ x 4)) (* ?g. (^ x 6)))) #t (+ +) 0 (6 4 2 4) neutral)
  ("Rubi 1.3.4-2 #17" (/ ?Pm ?Qn) #t () 0 () neutral)
  ("Rubi 1.3.4-2 #18" (* ?Pm (^ ?Qn ?p)) #t () 1 () neutral)
  ("Rubi 1.3.4-2 #19" (/ ?Pm ?Qn) #t () 0 () neutral)
  ("Rubi 1.3.4-2 #20" (* ?Pm (^ ?Qn ?p)) #t () 1 () neutral)
  ("Rubi 1.3.4-2 #21" (* ?Pm (^ ?Qn ?p.)) #t () 1 () neutral)))
