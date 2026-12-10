(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 P(x) (a+b x+c x^2)^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "1.2.1.6-2" '(
  ("Rubi 1.2.1.6-2 #1" (* ?Pq (^ (+ ?a (* ?b. x) (* ?c. (^ x 2))) ?p.)) #t (+) 1 (2) neutral)
  ("Rubi 1.2.1.6-2 #2" (* ?Pq (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) ?p)) #t (+) 1 (2) neutral)
  ("Rubi 1.2.1.6-2 #3" (* ?Pq (^ (+ ?a (* ?b. x) (* ?c. (^ x 2))) ?p)) #t (+) 1 (2) neutral)
  ("Rubi 1.2.1.6-2 #4" (* ?Pq (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) ?p)) #t (+) 1 (2) neutral)
  ("Rubi 1.2.1.6-2 #5" (* ?Pq (^ (+ ?a. (* ?b. x) (* ?c. (^ x 2))) ?p)) #t (+) 1 (2) neutral)))
