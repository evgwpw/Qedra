(module rubi)
; Rubi 4.17.3.0 — 4 Trig functions/4.7 Miscellaneous/(a sin(m x) + b cos(n x))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Данные для индекса: ("id" образец есть-условие обязательные-головы мин-множителей показатели класс); образец нормализован (tools/rubi/precompute.mjs); условия и правые части - в <файл>.body.lisp.
(rubi-rules-data "(a sin(m x) + b cos(n x))^p.m" '(
  ("Rubi (a sin(m x) + b cos(n x))^p.m #1" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-sin (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-sin i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #2" (^ (+ (* ?a. (i-cos (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-cos +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #3" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-sin (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-sin i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #4" (^ (+ (* ?a. (i-cos (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-cos +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #5" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-sin (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-sin i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #6" (^ (+ (* ?a. (i-cos (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-cos +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #7" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-sin (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-sin i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #8" (^ (+ (* ?a. (i-cos (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-cos +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #9" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #10" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #11" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #12" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-sin (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-sin i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #13" (^ (+ (* ?a. (i-cos (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-cos +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #14" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-sin (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-sin i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #15" (^ (+ (* ?a. (i-cos (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-cos +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #16" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-sin (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-sin i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #17" (^ (+ (* ?a. (i-cos (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-cos +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #18" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-sin (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-sin i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #19" (^ (+ (* ?a. (i-cos (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-cos +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #20" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #21" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-sin +) 0 () inert)
  ("Rubi (a sin(m x) + b cos(n x))^p.m #22" (^ (+ (* ?a. (i-sin (* ?m. (+ ?c. (* ?d. x))))) (* ?b. (i-cos (* ?n. (+ ?c. (* ?d. x)))))) ?p) #t (i-cos i-sin +) 0 () inert)))
