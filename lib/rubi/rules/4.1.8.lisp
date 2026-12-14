(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "4.1.8" '(
  ("Rubi 4.1.8 #1" (* (^ (i-sin (+ ?d. (* ?e. x))) ?m) (^ (+ ?a (* ?b. (^ (i-cos (+ ?d. (* ?e. x))) ?p)) (* ?c. (^ (i-sin (+ ?d. (* ?e. x))) ?q))) ?n)) #t (i-sin i-cos + i-sin) 2 () inert)
  ("Rubi 4.1.8 #2" (* (^ (i-cos (+ ?d. (* ?e. x))) ?m) (^ (+ ?a (* ?b. (^ (i-sin (+ ?d. (* ?e. x))) ?p)) (* ?c. (^ (i-cos (+ ?d. (* ?e. x))) ?q))) ?n)) #t (i-cos i-sin + i-cos) 2 () inert)
  ("Rubi 4.1.8 #3" (* (^ (i-sin (+ ?d. (* ?e. x))) ?m) (^ (+ ?a (* ?b. (^ (i-cos (+ ?d. (* ?e. x))) ?p)) (* ?c. (^ (i-sin (+ ?d. (* ?e. x))) ?q))) ?n)) #t (i-sin i-cos + i-sin) 2 () inert)
  ("Rubi 4.1.8 #4" (* (^ (i-cos (+ ?d. (* ?e. x))) ?m) (^ (+ ?a (* ?b. (^ (i-sin (+ ?d. (* ?e. x))) ?p)) (* ?c. (^ (i-cos (+ ?d. (* ?e. x))) ?q))) ?n)) #t (i-cos i-sin + i-cos) 2 () inert)
  ("Rubi 4.1.8 #5" (* (^ (i-sin (+ ?d. (* ?e. x))) ?m) (^ (+ ?a (* ?b. (^ (i-cos (+ ?d. (* ?e. x))) ?p)) (* ?c. (^ (i-sin (+ ?d. (* ?e. x))) ?q))) ?n)) #t (i-sin i-cos + i-sin) 2 () inert)
  ("Rubi 4.1.8 #6" (* (^ (i-cos (+ ?d. (* ?e. x))) ?m) (^ (+ ?a (* ?b. (^ (i-sin (+ ?d. (* ?e. x))) ?p)) (* ?c. (^ (i-cos (+ ?d. (* ?e. x))) ?q))) ?n)) #t (i-cos i-sin + i-cos) 2 () inert)
  ("Rubi 4.1.8 #7" (* (^ (i-sin (+ ?d. (* ?e. x))) ?m) (^ (+ ?a (* ?b. (^ (i-cos (+ ?d. (* ?e. x))) ?p)) (* ?c. (^ (i-sin (+ ?d. (* ?e. x))) ?q))) ?n)) #t (i-sin i-cos + i-sin) 2 () inert)
  ("Rubi 4.1.8 #8" (* (^ (i-cos (+ ?d. (* ?e. x))) ?m) (^ (+ ?a (* ?b. (^ (i-sin (+ ?d. (* ?e. x))) ?p)) (* ?c. (^ (i-cos (+ ?d. (* ?e. x))) ?q))) ?n)) #t (i-cos i-sin + i-cos) 2 () inert)))
