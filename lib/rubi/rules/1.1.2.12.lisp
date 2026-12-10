(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "1.1.2.12" '(
  ("Rubi 1.1.2.12 #1" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p.)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #2" (* (^ (+ ?d (* ?e. x)) ?m.) ?P2 (^ (+ ?a (* ?b. (^ x 2))) ?p.)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #3" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p.)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #4" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p.)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #5" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #6" (* (^ (+ ?d (* ?e. x)) ?m) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #7" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #8" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p.)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #9" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #10" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #11" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #12" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #13" (* (^ (+ ?d (* ?e. x)) ?m) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #14" (* (^ x ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+) 2 (2) neutral)
  ("Rubi 1.1.2.12 #15" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p)) #t (+ +) 2 (2) neutral)
  ("Rubi 1.1.2.12 #16" (* (^ (+ ?d (* ?e. x)) ?m.) ?Pq (^ (+ ?a (* ?b. (^ x 2))) ?p.)) #t (+ +) 2 (2) neutral)))
