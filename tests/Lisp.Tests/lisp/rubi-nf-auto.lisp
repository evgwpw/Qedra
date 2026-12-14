; tests/Lisp.Tests/lisp/rubi-nf-auto.lisp — RUBI.RHS.SOURCE-FORM, P0: автовычисления формы источника.
; Каждая проверка — строка таблицы research/rubi/autoeval.md (§1 пары голов, §3 чётность и сдвиг) и того,
; что система источника НЕ делает (§2: sin²+cos², 1+tan², раскрытие Tan^n).
(load "lib/rubi/nf.lisp")

(define (nf-is e want) (assert-equal (rubi-nf e) want))

(deftest "rubi-nf/auto §1: Sin^m·Cos^n — выдача по таблице знаков"
  ; m>0, n<0: Tan^k · Sin^(m−k) · Sec^(−n−k)
  (nf-is '(* (sin x) (sec x)) '(tan x))
  (nf-is '(* (^ (sin x) 2) (^ (cos x) -1)) '(* (tan x) (sin x)))
  (nf-is '(* (^ (sin x) 3) (sec x)) '(* (tan x) (^ (sin x) 2)))
  ; m<0, n>0: Cot^k · Csc^(−m−k) · Cos^(n−k)
  (nf-is '(* (cos x) (csc x)) '(cot x))
  (nf-is '(* (^ (cos x) 3) (^ (sin x) -2)) '(* (^ (cot x) 2) (cos x)))
  ; m≥0, n≥0 и m≤0, n≤0
  (nf-is '(* (tan x) (cos x)) '(sin x))
  (nf-is '(* (cot x) (sin x)) '(cos x))
  (nf-is '(* (sin x) (csc x)) 1)
  (nf-is '(* (cos x) (sec x)) 1)
  ; целые степени одной головы: отрицательная степень — другая голова
  (nf-is '(^ (sec x) -1) '(cos x))
  (nf-is '(^ (cos x) -1) '(sec x))
  (nf-is '(^ (sin x) -1) '(csc x))
  (nf-is '(^ (csc x) -1) '(sin x))
  (nf-is '(^ (tan x) -1) '(cot x))
  (nf-is '(^ (cot x) -1) '(tan x)))

(deftest "rubi-nf/auto §1: целые положительные степени голов не раскрываются"
  (nf-is '(^ (tan x) 2) '(^ (tan x) 2))
  (nf-is '(^ (cot x) 2) '(^ (cot x) 2))
  (nf-is '(^ (sec x) 2) '(^ (sec x) 2))
  (nf-is '(^ (csc x) 3) '(^ (csc x) 3)))

(deftest "rubi-nf/auto §1: границы — дробные и символьные показатели не участвуют"
  (nf-is '(* (^ (sin x) 1/2) (csc x)) '(* (^ (sin x) 1/2) (csc x)))
  (nf-is '(* (sin x) (^ (sec x) n)) '(* (sin x) (^ (sec x) n)))
  (nf-is '(* (sin y) (sec x)) '(* (sin y) (sec x))))

(deftest "rubi-nf/auto §1: гиперболические головы — та же модель"
  (nf-is '(* (sinh x) (csch x)) 1)
  (nf-is '(* (cosh x) (sech x)) 1)
  (nf-is '(* (tanh x) (cosh x)) '(sinh x))
  (nf-is '(* (coth x) (sinh x)) '(cosh x))
  (nf-is '(* (sinh x) (sech x)) '(tanh x))
  (nf-is '(* (cosh x) (csch x)) '(coth x))
  (nf-is '(* (^ (cosh x) 2) (^ (sech x) 3)) '(sech x))
  (nf-is '(^ (sech x) -1) '(cosh x))
  ; положительные степени остаются (Sech·Tanh, Coth·Csch — есть в ответах набора)
  (nf-is '(* (sech x) (tanh x)) '(* (tanh x) (sech x)))
  (nf-is '(* (coth x) (csch x)) '(* (coth x) (csch x))))

(deftest "rubi-nf/auto §2: чего система источника не делает"
  (nf-is '(+ (^ (sin x) 2) (^ (cos x) 2)) '(+ (^ (sin x) 2) (^ (cos x) 2)))
  (nf-is '(+ 1 (^ (tan x) 2)) '(+ 1 (^ (tan x) 2))))

(deftest "rubi-nf/auto §3: −(a+b) → −a−b, (c x)^p, E^(c Log z)"
  (nf-is '(* -1 (+ a b)) '(+ (* -1 a) (* -1 b)))
  (nf-is '(^ (* 2 x) 1/2) '(* (^ 2 1/2) (^ x 1/2)))
  (nf-is '(^ (* -2 x) 1/2) '(^ (* -2 x) 1/2))
  (nf-is '(^ E (* 2 (log z))) '(^ z 2)))

(deftest "rubi-nf/auto: форма идемпотентна на новых правилах"
  (for-each
   (lambda (e) (assert-equal (rubi-nf (rubi-nf e)) (rubi-nf e)))
   (list '(* (sin x) (sec x)) '(* (sech x) (tanh x)) '(* (^ (cos x) 3) (^ (sin x) -2))
         '(^ (sech x) -1) '(* -1 (+ a b)) '(^ (* 2 x) 1/2))))
