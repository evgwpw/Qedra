(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "1.2.4.4" '(
  ("Rubi 1.2.4.4 #1" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #2" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #3" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #4" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #5" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #6" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #7" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #8" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #9" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #10" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #11" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #12" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #13" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?r.))) (^ (+ (* ?a. (^ x ?q.)) (* ?c. (^ x ?j.))) ?p.)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #14" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?j.))) (^ (+ (* ?a. (^ x ?q.)) (* ?b. (^ x ?n.)) (* ?c. (^ x ?r.))) -1/2)) #t (+ +) 3 (-1/2) neutral)
  ("Rubi 1.2.4.4 #15" (* (^ x ?m.) (+ ?A (* ?B. (^ x ?q))) (^ (+ (* ?a. (^ x ?j.)) (* ?b. (^ x ?k.)) (* ?c. (^ x ?n.))) ?p)) #t (+ +) 3 () neutral)
  ("Rubi 1.2.4.4 #16" (* (^ ?u ?m.) (+ ?A (* ?B. (^ ?u ?j.))) (^ (+ (* ?a. (^ ?u ?q.)) (* ?b. (^ ?u ?n.)) (* ?c. (^ ?u ?r.))) ?p.)) #t (+ +) 3 () neutral)))
