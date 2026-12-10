(module rubi)
; Rubi 4.17.3.0 — 1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m
; Copyright (c) 2018 Rule-Based-Integration Organization (MIT); текст лицензии — lib/rubi/LICENSE-RUBI.txt
; Сгенерировано tools/rubi из github.com/RuleBasedIntegration/Rubi @ 61e9c18ea248061cd83c67882f7c91a73cef912d; не править руками.
; Отличия единой формы: ("id" образец головы мин-множителей показатели класс); образцы уже нормализованы (rubi-nf, tools/rubi/precompute.mjs). Файл читается всегда.
(rubi-rules-nf-data '(
  ("Rubi 1.2.3.3 #23" (* (+ ?d (* ?e. (^ x ?n))) (^ (+ ?a (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #24" (* (+ ?d (* ?e. (^ x ?n))) (^ (+ ?a (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #25" (* (+ ?d (* ?e. (^ x ?n))) (^ (+ ?a (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #26" (* (+ ?d (* ?e. (^ x 3))) (^ (+ ?a (* ?c. (^ x 6))) -1)) (+ +) 2 (6 -1 3) neutral)
  ("Rubi 1.2.3.3 #27" (* (+ ?d (* ?e. (^ x ?n))) (^ (+ ?a (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #28" (* (+ ?d (* ?e. (^ x ?n))) (^ (+ ?a (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #29" (* (+ ?d (* ?e. (^ x ?n))) (^ (+ ?a (* ?b. (^ x ?n)) (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #30" (* (+ ?d (* ?e. (^ x ?n))) (^ (+ ?a (* ?b. (^ x ?n)) (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #31" (* (+ ?d (* ?e. (^ x ?n))) (^ (+ ?a (* ?b. (^ x ?n)) (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #32" (* (+ ?d (* ?e. (^ x ?n))) (^ (+ ?a (* ?b. (^ x ?n)) (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #33" (* (+ ?d (* ?e. (^ x ?n))) (^ (+ ?a (* ?b. (^ x ?n)) (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #34" (* (^ (+ ?d (* ?e. (^ x ?n))) ?q) (^ (+ ?a (* ?b. (^ x ?n)) (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #35" (* (^ (+ ?d (* ?e. (^ x ?n))) ?q) (^ (+ ?a (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #36" (* (^ (+ ?d (* ?e. (^ x ?n))) ?q) (^ (+ ?a (* ?b. (^ x ?n)) (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #37" (* (^ (+ ?d (* ?e. (^ x ?n))) ?q) (^ (+ ?a (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #38" (* (^ (+ ?d (* ?e. (^ x ?n))) ?q) (^ (+ ?a (* ?b. (^ x ?n)) (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)
  ("Rubi 1.2.3.3 #39" (* (^ (+ ?d (* ?e. (^ x ?n))) ?q) (^ (+ ?a (* ?c. (^ x ?n2))) -1)) (+ +) 2 (-1) neutral)))
