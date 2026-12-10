(module rubi)
; Rubi 4.17.3.0 — 3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 3.2.2 #1" (* (^ (+ ?f. (* ?g. x)) ?m.) (+ ?h. (* ?i. x)) (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.)))))) (log) 3 (-1) neutral)
  ("Rubi 3.2.2 #3" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.)) (log) 3 (-1) neutral)
  ("Rubi 3.2.2 #5" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.)) (log) 3 (-1) neutral)
  ("Rubi 3.2.2 #7" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.)) (log) 3 (-1) neutral)
  ("Rubi 3.2.2 #9" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.)) (log) 3 (-1) neutral)
  ("Rubi 3.2.2 #11" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?h. (* ?i. x)) ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.)) (log) 3 (-1) neutral)
  ("Rubi 3.2.2 #13" (* (^ ?w ?m.) (^ ?y ?q.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* ?u (^ ?v -1)) ?n.))))) ?p.)) (log) 3 (-1) neutral)
  ("Rubi 3.2.2 #16" (* (^ (+ ?f. (* ?g. x) (* ?h. (^ x 2))) ?m.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.)) (log +) 2 (-1 2) neutral)
  ("Rubi 3.2.2 #18" (* (^ ?P2x ?m.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.)) (log) 2 (-1) neutral)))
