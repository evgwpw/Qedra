(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.y P(x) (c x)^m (a+b x^2)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "1.1.2" '(
  ("Rubi 1.1.2 #1" (* (^ x ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p.)) #t (+) 2 (2) neutral)
  ("Rubi 1.1.2 #2" (* (^ (* ?c. x) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p.)) #t (+) 2 (2) neutral)
  ("Rubi 1.1.2 #3" (* (^ (* ?c. x) ?m.) ?P2 (^ (+ ?a (* ?b. (^ x 2))) ?p.)) #t (+) 2 (2) neutral)
  ("Rubi 1.1.2 #4" (* (^ (* ?c. x) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p.)) #t (+) 2 (2) neutral)
  ("Rubi 1.1.2 #5" (* (^ x ?m) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+) 2 (2) neutral)
  ("Rubi 1.1.2 #6" (* (^ (* ?c. x) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+) 2 (2) neutral)
  ("Rubi 1.1.2 #7" (* (^ (* ?c. x) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+) 2 (2) neutral)
  ("Rubi 1.1.2 #8" (* (^ (* ?c. x) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+) 2 (2) neutral)
  ("Rubi 1.1.2 #9" (* (^ (* ?c. x) ?m) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+) 2 (2) neutral)
  ("Rubi 1.1.2 #10" (* (^ (* ?c. x) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p.)) #t (+) 2 (2) neutral)
  ("Rubi 1.1.2 #11" (* (^ (* ?c. x) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+) 2 (2) neutral)))
