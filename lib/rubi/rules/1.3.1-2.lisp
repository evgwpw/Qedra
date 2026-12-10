(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "1.3.1-2" '(
  ("Rubi 1.3.1-2 #1" (* ?u. (^ ?Px ?p)) #t () 1 () neutral)
  ("Rubi 1.3.1-2 #2" (^ (+ ?a. (* ?b. x) (* ?d. (^ x 3))) ?p) #t (+) 0 (3) neutral)
  ("Rubi 1.3.1-2 #3" (^ (+ ?a. (* ?b. x) (* ?d. (^ x 3))) ?p) #t (+) 0 (3) neutral)
  ("Rubi 1.3.1-2 #4" (^ (+ ?a. (* ?b. x) (* ?d. (^ x 3))) ?p) #t (+) 0 (3) neutral)
  ("Rubi 1.3.1-2 #5" (^ (+ ?a. (* ?b. x) (* ?d. (^ x 3))) ?p) #t (+) 0 (3) neutral)
  ("Rubi 1.3.1-2 #6" (^ ?Px ?p) #t () 0 () neutral)
  ("Rubi 1.3.1-2 #7" (^ ?Px ?p) #t () 0 () neutral)
  ("Rubi 1.3.1-2 #8" (^ ?Px ?p) #t () 0 () neutral)
  ("Rubi 1.3.1-2 #9" (^ ?Px ?p) #t () 0 () neutral)
  ("Rubi 1.3.1-2 #10" (^ ?Px ?p) #t () 0 () neutral)
  ("Rubi 1.3.1-2 #11" (^ ?Px ?p) #t () 0 () neutral)
  ("Rubi 1.3.1-2 #12" (* (^ (+ ?e. (* ?f. x)) ?m.) (^ (+ ?a (* ?b. x) (* ?d. (^ x 3))) ?p.)) #t (+) 2 (3) neutral)
  ("Rubi 1.3.1-2 #13" (* (^ (+ ?e. (* ?f. x)) ?m.) (^ (+ ?a (* ?b. x) (* ?d. (^ x 3))) ?p)) #t (+) 2 (3) neutral)
  ("Rubi 1.3.1-2 #14" (* (^ (+ ?e. (* ?f. x)) ?m.) (^ (+ ?a (* ?b. x) (* ?d. (^ x 3))) ?p.)) #t (+) 2 (3) neutral)
  ("Rubi 1.3.1-2 #15" (* (^ (+ ?e. (* ?f. x)) ?m.) (^ (+ ?a (* ?b. x) (* ?d. (^ x 3))) ?p)) #t (+) 2 (3) neutral)
  ("Rubi 1.3.1-2 #16" (* (^ (+ ?e. (* ?f. x)) ?m.) (^ (+ ?a (* ?b. x) (* ?d. (^ x 3))) ?p)) #t (+) 2 (3) neutral)
  ("Rubi 1.3.1-2 #17" (* (^ (+ ?e. (* ?f. x)) ?m.) (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2)) (* ?d. (^ x 3))) ?p)) #t (+) 2 (3 2) neutral)
  ("Rubi 1.3.1-2 #18" (* (^ (+ ?e. (* ?f. x)) ?m.) (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2)) (* ?d. (^ x 3))) ?p)) #t (+) 2 (3 2) neutral)
  ("Rubi 1.3.1-2 #19" (* (^ (+ ?e. (* ?f. x)) ?m.) (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2)) (* ?d. (^ x 3))) ?p)) #t (+) 2 (3 2) neutral)
  ("Rubi 1.3.1-2 #20" (* (^ (+ ?e. (* ?f. x)) ?m.) (^ ?P3 ?p.)) #t () 2 () neutral)))
