(module rubi)
; Rubi 4.17.3.0 — 3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "3.2.3" '(
  ("Rubi 3.2.3 #1" (* ?u. (^ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) ?s.)) #t (log) 1 () neutral)
  ("Rubi 3.2.3 #2" (^ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) ?s.) #t (log) 0 () neutral)
  ("Rubi 3.2.3 #3" (/ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) (+ ?g. (* ?h. x))) #t (log) 0 () neutral)
  ("Rubi 3.2.3 #4" (* (^ (+ ?g. (* ?h. x)) ?m.) (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.)))) #t (log) 2 () neutral)
  ("Rubi 3.2.3 #5" (/ (^ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) 2) (+ ?g. (* ?h. x))) #t (log) 0 (2) neutral)
  ("Rubi 3.2.3 #6" (/ (^ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) 2) (+ ?g. (* ?h. x))) #t (log) 0 (2) neutral)
  ("Rubi 3.2.3 #7" (* (^ (+ ?g. (* ?h. x)) ?m.) (^ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) ?s)) #t (log) 2 () neutral)
  ("Rubi 3.2.3 #8" (/ (* (^ (+ ?s. (* ?t. (log (* ?i. (^ (+ ?g. (* ?h. x)) ?n.))))) ?m.) (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.)))) (+ ?j. (* ?k. x))) #t (log log) 0 () neutral)
  ("Rubi 3.2.3 #9" (/ (* (+ ?s. (* ?t. (log (* ?i. (^ (+ ?g. (* ?h. x)) ?n.))))) (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.)))) (+ ?j. (* ?k. x))) #t (log log) 0 () neutral)
  ("Rubi 3.2.3 #10" (/ (* (^ (+ ?s. (* ?t. (log (* ?i. (^ (+ ?g. (* ?h. x)) ?n.))))) ?m.) (^ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) ?u.)) (+ ?j. (* ?k. x))) #t (log log) 0 () neutral)
  ("Rubi 3.2.3 #11" (* ?u (log ?v) (^ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) ?s.)) #t (log log) 2 () neutral)
  ("Rubi 3.2.3 #12" (* ?v (log (* ?i. (^ (* ?j. (^ (+ ?g. (* ?h. x)) ?t.)) ?u.))) (^ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) ?s.)) #t (log log) 2 () neutral)
  ("Rubi 3.2.3 #13" (* ?u (polylog ?n ?v) (^ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) ?s.)) #t (log polylog) 2 () neutral)
  ("Rubi 3.2.3 #14" (* (^ (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d. (* ?e. x)) 1/2) (^ (+ ?f. (* ?g. x)) -1/2))))) ?n.) (^ (+ ?A. (* ?B. x) (* ?C. (^ x 2))) -1)) #t (+ log) 2 (2 -1 -1/2 1/2) neutral)
  ("Rubi 3.2.3 #15" (* (^ (+ ?a. (* ?b. (log (* ?c. (^ (+ ?d. (* ?e. x)) 1/2) (^ (+ ?f. (* ?g. x)) -1/2))))) ?n.) (^ (+ ?A. (* ?C. (^ x 2))) -1)) #t (log) 2 (2 -1 -1/2 1/2) neutral)
  ("Rubi 3.2.3 #16" (* ?RFx. (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.)))) #t (log) 1 () neutral)
  ("Rubi 3.2.3 #17" (* ?RFx (^ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) ?s.)) #t (log) 1 () neutral)
  ("Rubi 3.2.3 #18" (* ?RFx (^ (log (* ?e. (^ (* ?f. (^ (+ ?a. (* ?b. x)) ?p.) (^ (+ ?c. (* ?d. x)) ?q.)) ?r.))) ?s.)) #t (log) 1 () neutral)
  ("Rubi 3.2.3 #19" (* ?u. (^ (log (* ?e. (^ (* ?f. (^ ?v ?p.) (^ ?w ?q.)) ?r.))) ?s.)) #t (log) 1 () neutral)
  ("Rubi 3.2.3 #20" (* ?u. (^ (log (* ?e. (^ (* ?f. (+ ?g (/ ?v. ?w))) ?r.))) ?s.)) #t (+ log) 1 () neutral)))
