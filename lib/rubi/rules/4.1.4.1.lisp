(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2).m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "4.1.4.1" '(
  ("Rubi 4.1.4.1 #1" (* (^ (* ?b. (i-sin (+ ?e. (* ?f. x)))) ?m.) (+ (* ?B. (i-sin (+ ?e. (* ?f. x)))) (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin + i-sin) 2 (2) inert)
  ("Rubi 4.1.4.1 #2" (* (^ (* ?b. (i-sin (+ ?e. (* ?f. x)))) ?m.) (+ ?A (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin + i-sin) 2 (2) inert)
  ("Rubi 4.1.4.1 #3" (* (^ (* ?b. (i-sin (+ ?e. (* ?f. x)))) ?m) (+ ?A (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin + i-sin) 2 (2) inert)
  ("Rubi 4.1.4.1 #4" (* (^ (i-sin (+ ?e. (* ?f. x))) ?m.) (+ ?A (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin + i-sin) 2 (2) inert)
  ("Rubi 4.1.4.1 #5" (* (^ (* ?b. (i-sin (+ ?e. (* ?f. x)))) ?m.) (+ ?A (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin + i-sin) 2 (2) inert)
  ("Rubi 4.1.4.1 #6" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m.) (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x)))) (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin + i-sin +) 2 (2) inert)
  ("Rubi 4.1.4.1 #7" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m.) (+ ?A. (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin +) 2 (2) inert)
  ("Rubi 4.1.4.1 #8" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m.) (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x)))) (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin + i-sin +) 2 (2) inert)
  ("Rubi 4.1.4.1 #9" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m.) (+ ?A. (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin +) 2 (2) inert)
  ("Rubi 4.1.4.1 #10" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m) (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x)))) (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin + i-sin +) 2 (2) inert)
  ("Rubi 4.1.4.1 #11" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m) (+ ?A. (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin +) 2 (2) inert)
  ("Rubi 4.1.4.1 #12" (* (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m) (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x)))) (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin + i-sin) 2 (2) inert)
  ("Rubi 4.1.4.1 #13" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m) (+ ?A. (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin +) 2 (2) inert)
  ("Rubi 4.1.4.1 #14" (* (^ (+ ?a. (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m.) (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x)))) (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin + i-sin) 2 (2) inert)
  ("Rubi 4.1.4.1 #15" (* (^ (+ ?a (* ?b. (i-sin (+ ?e. (* ?f. x))))) ?m.) (+ ?A. (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin +) 2 (2) inert)
  ("Rubi 4.1.4.1 #16" (* (^ (* ?b. (^ (i-sin (+ ?e. (* ?f. x))) ?p)) ?m) (+ ?A. (* ?B. (i-sin (+ ?e. (* ?f. x)))) (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin + i-sin) 2 (2) inert)
  ("Rubi 4.1.4.1 #17" (* (^ (* ?b. (^ (i-cos (+ ?e. (* ?f. x))) ?p)) ?m) (+ ?A. (* ?B. (i-cos (+ ?e. (* ?f. x)))) (* ?C. (^ (i-cos (+ ?e. (* ?f. x))) 2)))) #t (i-cos i-cos + i-cos) 2 (2) inert)
  ("Rubi 4.1.4.1 #18" (* (^ (* ?b. (^ (i-sin (+ ?e. (* ?f. x))) ?p)) ?m) (+ ?A. (* ?C. (^ (i-sin (+ ?e. (* ?f. x))) 2)))) #t (i-sin i-sin) 2 (2) inert)
  ("Rubi 4.1.4.1 #19" (* (^ (* ?b. (^ (i-cos (+ ?e. (* ?f. x))) ?p)) ?m) (+ ?A. (* ?C. (^ (i-cos (+ ?e. (* ?f. x))) 2)))) #t (i-cos i-cos) 2 (2) inert)))
