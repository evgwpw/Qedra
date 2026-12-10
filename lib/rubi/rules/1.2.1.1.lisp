(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "1.2.1.1" '(
  ("Rubi 1.2.1.1 #1" (^ (+ ?a (* ?b. x) (* ?c. (^ x 2))) ?p) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #2" (^ (+ ?a (* ?b. x) (* ?c. (^ x 2))) -1/2) #t (+) 0 (2 -1/2) neutral)
  ("Rubi 1.2.1.1 #3" (^ (+ ?a (* ?b. x) (* ?c. (^ x 2))) ?p) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #4" (^ (+ ?a (* ?b. x) (* ?c. (^ x 2))) ?p) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #5" (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) ?p) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #6" (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) ?p) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #7" (/ 1 (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) (/ 3 2))) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #8" (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) ?p) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #9" (/ 1 (+ (* ?b. x) (* ?c. (^ x 2)))) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #10" (/ 1 (+ ?a. (* ?b. x) (* ?c. (^ x 2)))) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #11" (/ 1 (+ ?a (* ?b. x) (* ?c. (^ x 2)))) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #12" (/ 1 (+ ?a. (* ?b. x) (* ?c. (^ x 2)))) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #13" (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) ?p) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #14" (^ (+ (* ?b. x) (* ?c. (^ x 2))) -1/2) #t (+) 0 (2 -1/2) neutral)
  ("Rubi 1.2.1.1 #15" (^ (+ ?a (* ?b. x) (* ?c. (^ x 2))) -1/2) #t (+) 0 (2 -1/2) neutral)
  ("Rubi 1.2.1.1 #16" (^ (+ (* ?b. x) (* ?c. (^ x 2))) ?p) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #17" (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) ?p) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #18" (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) ?p) #t (+) 0 (2) neutral)
  ("Rubi 1.2.1.1 #19" (^ (+ ?a. (* ?b. ?u) (* ?c. (^ ?u 2))) ?p) #t (+) 0 (2) neutral)))
