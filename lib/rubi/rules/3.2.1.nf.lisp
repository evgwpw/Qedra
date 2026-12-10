(module rubi)
; Rubi 4.17.3.0 — 3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 3.2.1 #1" (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.) (log) 0 (-1) neutral)
  ("Rubi 3.2.1 #3" (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p) (log) 0 (-1) neutral)
  ("Rubi 3.2.1 #5" (^ (+ ?A. (* ?B. (log (* ?e. (^ (* ?u (^ ?v -1)) ?n.))))) ?p.) (log) 0 (-1) neutral)
  ("Rubi 3.2.1 #7" (* (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) (^ (+ ?f. (* ?g. x)) -1)) (log) 2 (-1 -1) neutral)
  ("Rubi 3.2.1 #8" (* (+ ?A. (* ?B. (log (* ?e. (^ (+ ?a. (* ?b. x)) ?n.) (^ (+ ?c. (* ?d. x)) ?mn))))) (^ (+ ?f. (* ?g. x)) -1)) (log) 2 (-1) neutral)
  ("Rubi 3.2.1 #9" (* (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) (^ (+ ?f. (* ?g. x)) -1)) (log) 2 (-1 -1) neutral)
  ("Rubi 3.2.1 #10" (* (+ ?A. (* ?B. (log (* ?e. (^ (+ ?a. (* ?b. x)) ?n.) (^ (+ ?c. (* ?d. x)) ?mn))))) (^ (+ ?f. (* ?g. x)) -1)) (log) 2 (-1) neutral)
  ("Rubi 3.2.1 #11" (* (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) (^ (+ ?f. (* ?g. x)) -1)) (log) 2 (-1 -1) neutral)
  ("Rubi 3.2.1 #12" (* (+ ?A. (* ?B. (log (* ?e. (^ (+ ?a. (* ?b. x)) ?n.) (^ (+ ?c. (* ?d. x)) ?mn))))) (^ (+ ?f. (* ?g. x)) -1)) (log) 2 (-1) neutral)
  ("Rubi 3.2.1 #13" (* (^ (+ ?f. (* ?g. x)) ?m.) (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.)))))) (log) 2 (-1) neutral)
  ("Rubi 3.2.1 #15" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.)) (log) 2 (-1) neutral)
  ("Rubi 3.2.1 #17" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.)) (log) 2 (-1) neutral)
  ("Rubi 3.2.1 #19" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.)) (log) 2 (-1) neutral)
  ("Rubi 3.2.1 #21" (* (^ (+ ?f. (* ?g. x)) ?m.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* (+ ?a. (* ?b. x)) (^ (+ ?c. (* ?d. x)) -1)) ?n.))))) ?p.)) (log) 2 (-1) neutral)
  ("Rubi 3.2.1 #23" (* (^ ?w ?m.) (^ (+ ?A. (* ?B. (log (* ?e. (^ (* ?u (^ ?v -1)) ?n.))))) ?p.)) (log) 2 (-1) neutral)))
