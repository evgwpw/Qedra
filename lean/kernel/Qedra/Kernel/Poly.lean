/-
Ядро Qedra: полиномы над ℚ от атомов (этап 1, `Poly`).

Атом — любое выражение `AExpr`, которое нормализация не раскладывает (переменная,
`exp`, `log`, `sqrt`, …). Моном — список пар «атом × целый показатель» (отрицательные
показатели представляют деление), полином — список пар «коэффициент × моном».

Всё вычислимо: никаких `eval`/ℝ в операциях, поэтому `checkEq` сможет работать
через `decide`. Связь с семантикой даёт отдельная теорема (`Sound.lean`).

Определения записаны рекурсией по списку (а не свёртками с `Bool`-предикатами):
так по ним проходят индукционные доказательства, а работа ядра не меняется.
-/
import Qedra.Kernel.Basic

namespace Qedra.Kernel

/-- Моном: пары «атом × целый показатель». -/
abbrev Mono := List (AExpr × ℤ)

/-- Полином: пары «коэффициент × моном». -/
abbrev Poly := List (ℚ × Mono)

namespace Mono

/-- Добавить показатель `i` атому `a`: у совпавшего атома показатели складываются,
иначе атом встаёт на своё место в структурном порядке (моном остаётся отсортированным,
поэтому `x*y` и `y*x` дают один и тот же моном). -/
def insert (a : AExpr) (i : ℤ) : Mono → Mono
  | [] => [(a, i)]
  | (b, k) :: rest =>
      if a = b then (b, k + i) :: rest
      else if AExpr.lt a b then (a, i) :: (b, k) :: rest
      else (b, k) :: insert a i rest

/-- Убрать атомы с нулевым показателем. -/
def prune : Mono → Mono
  | [] => []
  | (a, k) :: rest => if k = 0 then prune rest else (a, k) :: prune rest

/-- Произведение мономов: показатели одинаковых атомов складываются. -/
def mul (m n : Mono) : Mono := prune (n.foldl (fun acc p => Mono.insert p.1 p.2 acc) m)

end Mono

namespace Poly

/-- Единичный полином (константа 1). -/
def one : Poly := [(1, [])]

/-- Убрать термы с нулевым коэффициентом. -/
def prune : Poly → Poly
  | [] => []
  | (c, m) :: rest => if c = 0 then prune rest else (c, m) :: prune rest

/-- Добавить терм `t` к полиному: терм с тем же мономом складывает коэффициенты. -/
def addTerm (t : ℚ × Mono) : Poly → Poly
  | [] => [t]
  | s :: rest => if s.2 = t.2 then (s.1 + t.1, s.2) :: rest else s :: addTerm t rest

/-- Сумма полиномов. -/
def add (p q : Poly) : Poly := prune (p.foldl (fun acc t => addTerm t acc) q)

/-- Умножить полином на коэффициент. -/
def scale (c : ℚ) : Poly → Poly
  | [] => []
  | (a, m) :: rest => if c * a = 0 then scale c rest else (c * a, m) :: scale c rest

/-- Умножить полином на один терм: мономы перемножаются, коэффициенты тоже. -/
def mulTerm (t : ℚ × Mono) (q : Poly) : Poly :=
  q.foldl (fun acc s => addTerm (t.1 * s.1, Mono.mul t.2 s.2) acc) []

/-- Произведение полиномов. -/
def mul (p q : Poly) : Poly := p.foldl (fun acc t => add (mulTerm t q) acc) []

/-- Возведение в натуральную степень (0 → 1). -/
def powNat (p : Poly) : ℕ → Poly
  | 0 => one
  | n + 1 => mul p (powNat p n)

/-- Разность полиномов. -/
def sub (p q : Poly) : Poly := add p (scale (-1) q)

/-- Полином нулевой (после приведения)? Замкнутая проверка для сертификата. -/
def isZero (p : Poly) : Bool := p.prune == []

/-- Канонический вид: атомы в мономах расставлены в порядке `AExpr.lt`.
Умножение на единицу вставляет их отсортированными и склеивает одинаковые показатели,
поэтому литералы из Lisp могут приходить в любом порядке. -/
def canon (p : Poly) : Poly := mul one p

/-! ### Свёртка экспоненты (шаги LEAN.EXPADD и LEAN.EXPMERGE)

`exp` — единственная голова, для которой `(exp u)^k = exp (k·u)` при любом целом `k`
(экспонента не равна нулю). Без этой свёртки `Poly.mul` склеивает `exp u · exp u` в моно́м
`(exp u, 2)`, а печать того же произведения даёт атом `exp (2u)`, и формы расходятся.
Свёртка применяется в конце проверок (`checkEq*`), чтобы обе стороны были в одной форме.
С LEAN.EXPMERGE разные exp-атомы одного моно́ма сливаются в один: `exp a · exp b = exp (a+b)`.
Аргумент слитого атома — структурная сумма `Σ kᵢ·uᵢ`; она не полиномиально канонизируется,
поэтому `exp(x+y)·exp(x+y)` и `exp(2x+2y)` пока остаются разными атомами. -/

/-- Разделить моном на exp-множители и остальные (нулевые показатели отбрасываются). -/
def splitExp : Mono → Mono × Mono
  | [] => ([], [])
  | (s, k) :: t =>
      let r := splitExp t
      if k = 0 then r
      else
        match s with
        | .exp _ => ((s, k) :: r.1, r.2)
        | _ => (r.1, (s, k) :: r.2)

/-- Сумма `Σ kᵢ·uᵢ` по exp-множителям монома. -/
def expSum : Mono → AExpr
  | [] => .lit 0
  | (s, k) :: t =>
      match s with
      | .exp u => AExpr.mkAdd (AExpr.mkMul (.lit (k : ℚ)) u) (expSum t)
      | _ => expSum t

/-- Свёртка монома: все `exp`-множители в один `exp (Σ kᵢ·uᵢ)` в первой степени.
`exp a · exp b = exp (a+b)` и `(exp u)^k = exp (k·u)` верны в ℝ при любых целых `k`,
поэтому значение не меняется; прочие атомы остаются как были. -/
def foldMono (m : Mono) : Mono :=
  match splitExp m with
  | ([], o) => o
  | (e, o) => (.exp (expSum e), 1) :: o

/-- Свёртка экспоненты по всем термам полинома. -/
def foldPoly (p : Poly) : Poly := p.map (fun t => (t.1, foldMono t.2))

/-! ### Редукция по связям `s² = P` (шаг LEAN.KERNEL.16)

Связь — пара «атом-корень `s`, полином `P`», у которой `s²` равно значению `P`. Редукция заменяет
в термах `s²` на `P`; это нужно для вложенных радикалов в ответах Rubi (`√(x²+5x+4)` и подобные)
и для константных корней (`√3·√3 = 3`). -/

/-- Связь «`s² = P`»: атом-корень и его радиканда в нормальной форме. -/
abbrev Rel2 := AExpr × Poly

/-- Убрать из монома атом `s` с показателем `k ≥ 2`; возвращает остаток и показатель `k`. -/
def delTwo (s : AExpr) : Mono → Option (Mono × ℤ)
  | [] => none
  | (b, k) :: t =>
      if b = s ∧ 2 ≤ k then some (t, k)
      else
        match delTwo s t with
        | some (t', k') => some ((b, k) :: t', k')
        | none => none

/-- Закрытая форма степени корня: `relPow p s n r` — это `P^n · s^r`, где `r` равно 0 или 1.
Заменяет `s^(2n+r)` за один проход (раньше `s^k → P·s^(k−2)` требовал `k/2` проходов,
и при `k > 2·fuel` проверка ложно давала `false`). -/
def relPow (p : Poly) (s : AExpr) : ℕ → ℤ → Poly
  | 0, r => [(1, [(s, r)])]
  | n + 1, r => mul p (relPow p s n r)

/-- Один терм после одного шага редукции: первый подходящий корень степени `k ≥ 2`
заменяется по `s² = P` на `P^(k/2)·s^(k % 2)`. -/
def reduceTerm (rels : List Rel2) (c : ℚ) (m : Mono) : Poly :=
  match rels with
  | [] => [(c, m)]
  | (s, p) :: rest =>
      match delTwo s m with
      | some (m', k) => mul [(c, m')] (relPow p s (k / 2).toNat (k % 2))
      | none => reduceTerm rest c m

/-- Один проход редукции по всем термам. -/
def reduceStep (rels : List Rel2) (p : Poly) : Poly :=
  p.foldr (fun t acc => add (reduceTerm rels t.1 t.2) acc) []

/-- Редукция с бюджетом шагов; при исчерпании бюджета проверка просто даёт `false`. -/
def reduce (fuel : ℕ) (rels : List Rel2) (p : Poly) : Poly :=
  match fuel with
  | 0 => p
  | n + 1 => reduce n rels (reduceStep rels p)

/-! ### Связи общего показателя `s^n = P` (шаг LEAN.RELN)

Ядро знало только `s² = P`: кубические и четвёртые корни (`u^(1/3)`, `u^(1/4)`) оставались
нередуцируемыми атомами, и ответы с ними давали `false`. Здесь показатель связи — параметр;
при `n = 2` формулы совпадают с прежними. -/

/-- Связь «`s^n = P`»: атом-корень, показатель и радиканда в нормальной форме. -/
abbrev RelN := AExpr × ℕ × Poly

/-- Убрать из монома атом `s` с показателем `k ≥ n`; возвращает остаток и показатель `k`. -/
def delN (s : AExpr) (n : ℕ) : Mono → Option (Mono × ℤ)
  | [] => none
  | (b, k) :: t =>
      if b = s ∧ (n : ℤ) ≤ k then some (t, k)
      else
        match delN s n t with
        | some (t', k') => some ((b, k) :: t', k')
        | none => none

/-- Закрытая форма: `P^q · s^r`; заменяет `s^(n·q+r)` за один проход. -/
def relPowN (p : Poly) (s : AExpr) : ℕ → ℤ → Poly
  | 0, r => [(1, [(s, r)])]
  | q + 1, r => mul p (relPowN p s q r)

/-- Один терм: первый корень степени `k ≥ n` заменяется по `s^n = P` на `P^(k/n)·s^(k % n)`. -/
def reduceTermN (rels : List RelN) (c : ℚ) (m : Mono) : Poly :=
  match rels with
  | [] => [(c, m)]
  | (s, n, p) :: rest =>
      match delN s n m with
      | some (m', k) => mul [(c, m')] (relPowN p s (k / (n : ℤ)).toNat (k % (n : ℤ)))
      | none => reduceTermN rest c m

/-- Один проход редукции по всем термам. -/
def reduceStepN (rels : List RelN) (p : Poly) : Poly :=
  p.foldr (fun t acc => add (reduceTermN rels t.1 t.2) acc) []

/-- Редукция с бюджетом шагов для связей общего показателя. -/
def reduceN (fuel : ℕ) (rels : List RelN) (p : Poly) : Poly :=
  match fuel with
  | 0 => p
  | n + 1 => reduceN n rels (reduceStepN rels p)

end Poly

end Qedra.Kernel
