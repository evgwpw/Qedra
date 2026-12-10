(module rubi)
; Rubi 4.17.3.0 — 3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "3.2.2" '(
  ("Rubi 3.2.2 #1" (* (^ (+ ?f. (* ?g. x)) ?m.) (+ ?h. (* ?i. x)) (+ ?A. (* ?B. (log (* ?e. (^ (/ (+ ?a. (* ?b. x)) (+ ?c. (* ?d. x))) ?n.)))))) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #2" (* (^ (+ ?f. (* ?g. x)) ?m.) (+ ?h. (* ?i. x)) (+ ?A. (* ?B. (log (* ?e. (^ (+ ?a. (* ?b. x)) ?n.) (^ (+ ?c. (* ?d. x)) ?mn)))))) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #3" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (/ (+ ?a. (* ?b. x)) (+ ?c. (* ?d. x))) ?n.))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #4" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (+ ?a. (* ?b. x)) ?n.) (^ (+ ?c. (* ?d. x)) ?mn))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #5" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (/ (+ ?a. (* ?b. x)) (+ ?c. (* ?d. x))) ?n.))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #6" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (+ ?a. (* ?b. x)) ?n.) (^ (+ ?c. (* ?d. x)) ?mn))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #7" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (/ (+ ?a. (* ?b. x)) (+ ?c. (* ?d. x))) ?n.))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #8" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (+ ?a. (* ?b. x)) ?n.) (^ (+ ?c. (* ?d. x)) ?mn))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #9" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (/ (+ ?a. (* ?b. x)) (+ ?c. (* ?d. x))) ?n.))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #10" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (+ ?a. (* ?b. x)) ?n.) (^ (+ ?c. (* ?d. x)) ?mn))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #11" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (/ (+ ?a. (* ?b. x)) (+ ?c. (* ?d. x))) ?n.))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #12" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (+ ?a. (* ?b. x)) ?n.) (^ (+ ?c. (* ?d. x)) ?mn))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #13" (* (^ ?w ?m.) (^ ?y ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (/ ?u ?v) ?n.))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #14" (* (^ ?w ?m.) (^ ?y ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ ?u ?n.) (^ ?v ?mn))))) ?p.)) #t (log) 3 () neutral)
  ("Rubi 3.2.2 #15" (* ?w. (^ (+ ?A. (* ?B. (log (* ?e. (^ ?u ?n.) (^ ?v ?mn))))) ?p.)) #t (log) 1 () neutral)
  ("Rubi 3.2.2 #16" (* (^ (+ ?f. (* ?g. x) (* ?h. (^ x 2))) ?m.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (/ (+ ?a. (* ?b. x)) (+ ?c. (* ?d. x))) ?n.))))) ?p.)) #t (log +) 2 (2) neutral)
  ("Rubi 3.2.2 #17" (* (^ (+ ?f. (* ?g. x) (* ?h. (^ x 2))) ?m.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (+ ?a. (* ?b. x)) ?n.) (^ (+ ?c. (* ?d. x)) ?mn))))) ?p.)) #t (log +) 2 (2) neutral)
  ("Rubi 3.2.2 #18" (* (^ ?P2x ?m.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (/ (+ ?a. (* ?b. x)) (+ ?c. (* ?d. x))) ?n.))))) ?p.)) #t (log) 2 () neutral)
  ("Rubi 3.2.2 #19" (* (^ ?P2x ?m.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (+ ?a. (* ?b. x)) ?n.) (^ (+ ?c. (* ?d. x)) ?mn))))) ?p.)) #t (log) 2 () neutral)))
