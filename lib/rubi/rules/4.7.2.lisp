(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "4.7.2" '(
  ("Rubi 4.7.2 #1" (* ?u (^ (* ?c. (i-cot (+ ?a. (* ?b. x)))) ?m.) (^ (* ?d. (i-tan (+ ?a. (* ?b. x)))) ?n.)) #t (i-tan i-cot) 2 () inert)
  ("Rubi 4.7.2 #2" (* ?u (^ (* ?c. (i-tan (+ ?a. (* ?b. x)))) ?m.) (^ (* ?d. (i-cos (+ ?a. (* ?b. x)))) ?n.)) #t (i-cos i-tan) 2 () inert)
  ("Rubi 4.7.2 #3" (* ?u (^ (* ?c. (i-cot (+ ?a. (* ?b. x)))) ?m.)) #t (i-cot) 1 () inert)
  ("Rubi 4.7.2 #4" (* ?u (^ (* ?c. (i-tan (+ ?a. (* ?b. x)))) ?m.)) #t (i-tan) 1 () inert)
  ("Rubi 4.7.2 #5" (* ?u (^ (* ?c. (i-tan (+ ?a. (* ?b. x)))) ?n.) (+ ?A (* ?B. (i-cot (+ ?a. (* ?b. x)))))) #t (i-cot + i-tan) 2 () inert)
  ("Rubi 4.7.2 #6" (* ?u (^ (* ?c. (i-cot (+ ?a. (* ?b. x)))) ?n.) (+ ?A (* ?B. (i-tan (+ ?a. (* ?b. x)))))) #t (i-tan + i-cot) 2 () inert)
  ("Rubi 4.7.2 #7" (* ?u (+ ?A (* ?B. (i-cot (+ ?a. (* ?b. x)))))) #t (i-cot +) 1 () inert)
  ("Rubi 4.7.2 #8" (* ?u (+ ?A (* ?B. (i-tan (+ ?a. (* ?b. x)))))) #t (i-tan +) 1 () inert)
  ("Rubi 4.7.2 #9" (* ?u. (^ (* ?c. (i-tan (+ ?a. (* ?b. x)))) ?n.) (+ ?A. (* ?B. (i-cot (+ ?a. (* ?b. x)))) (* ?C. (^ (i-cot (+ ?a. (* ?b. x))) 2)))) #t (i-cot i-cot + i-tan) 2 (2) inert)
  ("Rubi 4.7.2 #10" (* ?u. (^ (* ?c. (i-cot (+ ?a. (* ?b. x)))) ?n.) (+ ?A. (* ?B. (i-tan (+ ?a. (* ?b. x)))) (* ?C. (^ (i-tan (+ ?a. (* ?b. x))) 2)))) #t (i-tan i-tan + i-cot) 2 (2) inert)
  ("Rubi 4.7.2 #11" (* ?u. (^ (* ?c. (i-tan (+ ?a. (* ?b. x)))) ?n.) (+ ?A (* ?C. (^ (i-cot (+ ?a. (* ?b. x))) 2)))) #t (i-cot + i-tan) 2 (2) inert)
  ("Rubi 4.7.2 #12" (* ?u. (^ (* ?c. (i-cot (+ ?a. (* ?b. x)))) ?n.) (+ ?A (* ?C. (^ (i-tan (+ ?a. (* ?b. x))) 2)))) #t (i-tan + i-cot) 2 (2) inert)
  ("Rubi 4.7.2 #13" (* ?u (+ ?A. (* ?B. (i-cot (+ ?a. (* ?b. x)))) (* ?C. (^ (i-cot (+ ?a. (* ?b. x))) 2)))) #t (i-cot i-cot +) 1 (2) inert)
  ("Rubi 4.7.2 #14" (* ?u (+ ?A. (* ?B. (i-tan (+ ?a. (* ?b. x)))) (* ?C. (^ (i-tan (+ ?a. (* ?b. x))) 2)))) #t (i-tan i-tan +) 1 (2) inert)
  ("Rubi 4.7.2 #15" (* ?u (+ ?A (* ?C. (^ (i-cot (+ ?a. (* ?b. x))) 2)))) #t (i-cot +) 1 (2) inert)
  ("Rubi 4.7.2 #16" (* ?u (+ ?A (* ?C. (^ (i-tan (+ ?a. (* ?b. x))) 2)))) #t (i-tan +) 1 (2) inert)
  ("Rubi 4.7.2 #17" (* ?u (+ ?A. (* ?B. (i-tan (+ ?a. (* ?b. x)))) (* ?C. (i-cot (+ ?a. (* ?b. x)))))) #t (i-cot i-tan +) 1 () inert)
  ("Rubi 4.7.2 #18" (* ?u (+ (* ?A. (^ (i-tan (+ ?a. (* ?b. x))) ?n.)) (* ?B. (^ (i-tan (+ ?a. (* ?b. x))) ?n1)) (* ?C. (^ (i-tan (+ ?a. (* ?b. x))) ?n2)))) #t (i-tan i-tan i-tan +) 1 () inert)
  ("Rubi 4.7.2 #19" (* ?u (+ (* ?A. (^ (i-cot (+ ?a. (* ?b. x))) ?n.)) (* ?B. (^ (i-cot (+ ?a. (* ?b. x))) ?n1)) (* ?C. (^ (i-cot (+ ?a. (* ?b. x))) ?n2)))) #t (i-cot i-cot i-cot +) 1 () inert)))
