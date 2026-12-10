(module rubi)
; Rubi 4.17.3.0 — 3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "3.1.3" '(
  ("Rubi 3.1.3 #1" (* (^ (+ ?d (* ?e. (^ x ?r.))) ?q.) (+ ?a. (* ?b. (log (* ?c. (^ x ?n.)))))) #t (log +) 2 () neutral)
  ("Rubi 3.1.3 #2" (* (^ (+ ?d (* ?e. (^ x ?r.))) ?q.) (+ ?a. (* ?b. (log (* ?c. (^ x ?n.)))))) #t (log +) 2 () neutral)
  ("Rubi 3.1.3 #3" (* (^ (+ ?d (* ?e. (^ x ?r.))) ?q) (+ ?a. (* ?b. (log (* ?c. (^ x ?n.)))))) #t (log +) 2 () neutral)
  ("Rubi 3.1.3 #4" (/ (log (* ?c. x)) (+ ?d (* ?e. x))) #t (+ log) 0 () neutral)
  ("Rubi 3.1.3 #5" (/ (+ ?a. (* ?b. (log (* ?c. x)))) (+ ?d (* ?e. x))) #t (+ log) 0 () neutral)
  ("Rubi 3.1.3 #6" (/ (^ (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) ?p.) (+ ?d (* ?e. x))) #t (+ log) 0 () neutral)
  ("Rubi 3.1.3 #7" (/ (^ (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) ?p.) (^ (+ ?d (* ?e. x)) 2)) #t (+ log) 0 (2) neutral)
  ("Rubi 3.1.3 #8" (* (^ (+ ?d (* ?e. x)) ?q.) (^ (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) ?p.)) #t (log +) 2 () neutral)
  ("Rubi 3.1.3 #9" (* (^ (+ ?d (* ?e. x)) ?q.) (^ (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) ?p)) #t (log +) 2 () neutral)
  ("Rubi 3.1.3 #10" (* (^ (+ ?d (* ?e. (^ x 2))) ?q.) (+ ?a. (* ?b. (log (* ?c. (^ x ?n.)))))) #t (log +) 2 (2) neutral)
  ("Rubi 3.1.3 #11" (/ (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) (^ (+ ?d (* ?e. (^ x 2))) (/ 3 2))) #t (+ log) 0 (2) neutral)
  ("Rubi 3.1.3 #12" (* (^ (+ ?d (* ?e. (^ x 2))) ?q) (+ ?a. (* ?b. (log (* ?c. (^ x ?n.)))))) #t (log +) 2 (2) neutral)
  ("Rubi 3.1.3 #13" (/ (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) (+ ?d (* ?e. (^ x 2)))) #t (+ log) 0 (2) neutral)
  ("Rubi 3.1.3 #14" (* (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) (^ (+ ?d (* ?e. (^ x 2))) -1/2)) #t (+ log) 2 (2 -1/2) neutral)
  ("Rubi 3.1.3 #15" (* (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) (^ (+ ?d (* ?e. (^ x 2))) -1/2)) #t (+ log) 2 (2 -1/2) neutral)
  ("Rubi 3.1.3 #16" (* (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) (^ (+ ?d (* ?e. (^ x 2))) -1/2)) #t (+ log) 2 (2 -1/2) neutral)
  ("Rubi 3.1.3 #17" (* (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) (* (^ (+ ?d1 (* ?e1. x)) -1/2) (^ (+ ?d2 (* ?e2. x)) -1/2))) #t (+ + log) 2 (-1/2 -1/2) neutral)
  ("Rubi 3.1.3 #18" (* (^ (+ ?d (* ?e. (^ x ?r.))) ?q.) (+ ?a. (* ?b. (log (* ?c. (^ x ?n.)))))) #t (log +) 2 () neutral)
  ("Rubi 3.1.3 #19" (* (^ (+ ?d (* ?e. (^ x ?r.))) ?q.) (^ (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) ?p.)) #t (log +) 2 () neutral)
  ("Rubi 3.1.3 #20" (* (^ (+ ?d (* ?e. (^ x ?r.))) ?q.) (^ (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) ?p.)) #t (log +) 2 () neutral)
  ("Rubi 3.1.3 #21" (* (^ ?u ?q.) (^ (+ ?a. (* ?b. (log (* ?c. (^ x ?n.))))) ?p.)) #t (log) 2 () neutral)))
