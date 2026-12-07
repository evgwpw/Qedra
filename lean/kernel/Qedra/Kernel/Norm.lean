/-
Ядро Qedra: нормализация выражения в полином от атомов (этап 1, `Norm`).

`norm e` — вычислимая функция (без `eval`/ℝ): константы, суммы, произведения, степени,
деление на моном (через отрицательные показатели). Всё, что не раскладывается
(`var`, `sqrt`, `exp`, `log`), становится атомом. `checkEq` сравнивает нормальные формы
как мультимножества термов — без сортировки и без ℝ.

Связь с семантикой (`norm_sound`) даётся отдельной теоремой по условиям `NormConds`.
-/
import Qedra.Kernel.Deriv
import Qedra.Kernel.Poly

namespace Qedra.Kernel

namespace Poly

/-- Обратный моном: показатели меняют знак. -/
def monoInv (m : Mono) : Mono := m.map (fun p => (p.1, -p.2))

/-- Обратный полином — только если он из одного терма; иначе `none`. -/
def inv? (p : Poly) : Option Poly :=
  match p.prune with
  | [(c, m)] => if c = 0 then none else some [((1 : ℚ) / c, monoInv m)]
  | _ => none

/-- Значение монома в точке: произведение «атом в целой степени». -/
noncomputable def monoEval (ρ : ℕ → ℝ) (m : Mono) : ℝ :=
  m.foldr (fun p acc => (p.1.eval ρ) ^ p.2 * acc) 1

/-- Значение полинома в точке. -/
noncomputable def eval (ρ : ℕ → ℝ) (p : Poly) : ℝ :=
  p.foldr (fun t acc => (t.1 : ℝ) * monoEval ρ t.2 + acc) 0

/-- Все термы `a` встречены в `b` столько же раз. -/
def eqAux (a b : Poly) : Bool :=
  (a.map (fun t => List.count t b == List.count t a)).all (fun x => x)

/-- Равенство нормальных форм как мультимножеств термов. -/
def eq (a b : Poly) : Bool :=
  a.length == b.length && eqAux a b && eqAux b a

end Poly

/-- Рациональная нормальная форма: пара «числитель, знаменатель», оба — полиномы без
отрицательных показателей. В отличие от `norm`, деление не атомизируется: `a/b`
перемножает крест-накрест, поэтому дроби с разными знаменателями сравнимы. -/
def ratNorm : AExpr → Poly × Poly
  | .lit q => ([(q, [])], Poly.one)
  | .pi => ([(1, [(AExpr.pi, 1)])], Poly.one)
  | .var i => ([(1, [(AExpr.var i, 1)])], Poly.one)
  | .add a b =>
      let pa := ratNorm a
      let pb := ratNorm b
      (Poly.add (Poly.mul pa.1 pb.2) (Poly.mul pb.1 pa.2), Poly.mul pa.2 pb.2)
  | .sub a b =>
      let pa := ratNorm a
      let pb := ratNorm b
      (Poly.add (Poly.mul pa.1 pb.2) (Poly.scale (-1) (Poly.mul pb.1 pa.2)), Poly.mul pa.2 pb.2)
  | .mul a b =>
      let pa := ratNorm a
      let pb := ratNorm b
      (Poly.mul pa.1 pb.1, Poly.mul pa.2 pb.2)
  | .div a b =>
      let pa := ratNorm a
      let pb := ratNorm b
      (Poly.mul pa.1 pb.2, Poly.mul pa.2 pb.1)
  | .powNat a n =>
      let pa := ratNorm a
      (Poly.powNat pa.1 n, Poly.powNat pa.2 n)
  | .sqrt a => ([(1, [(AExpr.canon (.sqrt a), 1)])], Poly.one)
  | .exp a => ([(1, [(AExpr.canon (.exp a), 1)])], Poly.one)
  | .log a => ([(1, [(AExpr.canon (.log a), 1)])], Poly.one)
  | .sin a => ([(1, [(AExpr.canon (.sin a), 1)])], Poly.one)
  | .cos a => ([(1, [(AExpr.canon (.cos a), 1)])], Poly.one)
  | .atan a => ([(1, [(AExpr.canon (.atan a), 1)])], Poly.one)
  | .asin a => ([(1, [(AExpr.canon (.asin a), 1)])], Poly.one)
  | .acos a => ([(1, [(AExpr.canon (.acos a), 1)])], Poly.one)
  | .ellipticF a k => ([(1, [(AExpr.canon (.ellipticF a k), 1)])], Poly.one)
  | .erfi a => ([(1, [(AExpr.canon (.erfi a), 1)])], Poly.one)
  | .rpow a q => ([(1, [(AExpr.canon (.rpow a q), 1)])], Poly.one)

/-- Проверка равенства двух выражений как рациональных функций: `num₁·den₂ = num₂·den₁`
по `ratNorm` (без НОД и без деления). -/
def checkEq (a b : AExpr) : Bool :=
  Poly.eq (Poly.foldPoly (Poly.mul (ratNorm a).1 (ratNorm b).2))
    (Poly.foldPoly (Poly.mul (ratNorm b).1 (ratNorm a).2))

/-- Канонизация атома связи. `norm` кладёт в атомы `AExpr.canon`, поэтому связь с атомом
в другой печатной форме (`x²+1` против `1+x²`) не совпала бы ни с одним мономом и редукция
молча не сработала бы. Значение связи от этого не меняется (`eval_canon`). -/
def canonRel (r : Poly.Rel2) : Poly.Rel2 := (AExpr.canon r.1, r.2)

/-- Проверка равенства по модулю связей `s² = P`: кросс-умножение, затем редукция `s² → P`
и проверка, что остался нулевой полином. Нужна вложенным радикалам (`√(x²+5x+4)`, `√3`). -/
def checkEqRatRel (rels : List Poly.Rel2) (fuel : ℕ) (a b : AExpr) : Bool :=
  Poly.isZero (Poly.foldPoly (Poly.reduce fuel (rels.map canonRel)
    (Poly.sub (Poly.mul (ratNorm a).1 (ratNorm b).2) (Poly.mul (ratNorm b).1 (ratNorm a).2))))

/-- Проверка «`F` — первообразная `f` по переменной `i`» по модулю связей `s² = P`. -/
def checkIntegralRatRel (rels : List Poly.Rel2) (fuel i : ℕ) (F f : AExpr) : Bool :=
  checkEqRatRel rels fuel (AExpr.D i F) f

/-- Канонизация атома связи общего показателя (`s^n = P`). -/
def canonRelN (r : Poly.RelN) : Poly.RelN := (AExpr.canon r.1, r.2.1, r.2.2)

/-- Проверка равенства по модулю связей `s^n = P` (шаг LEAN.RELN): кубические и четвёртые
корни в ответах Rubi (`u^(1/3)`, `u^(1/4)`) редуцируются тем же кросс-умножением. -/
def checkEqRatRelN (rels : List Poly.RelN) (fuel : ℕ) (a b : AExpr) : Bool :=
  Poly.isZero (Poly.foldPoly (Poly.reduceN fuel (rels.map canonRelN)
    (Poly.sub (Poly.mul (ratNorm a).1 (ratNorm b).2) (Poly.mul (ratNorm b).1 (ratNorm a).2))))

/-- Проверка «`F` — первообразная `f`» по модулю связей общего показателя. -/
def checkIntegralRatRelN (rels : List Poly.RelN) (fuel i : ℕ) (F f : AExpr) : Bool :=
  checkEqRatRelN rels fuel (AExpr.D i F) f

/-- Условия, при которых нормализация сохраняет значение: все знаменатели ≠ 0. -/
def NormConds (ρ : ℕ → ℝ) : AExpr → Prop
  | .lit _ => True
  | .pi => True
  | .var _ => True
  | .add a b => NormConds ρ a ∧ NormConds ρ b
  | .sub a b => NormConds ρ a ∧ NormConds ρ b
  | .mul a b => NormConds ρ a ∧ NormConds ρ b
  | .div a b => NormConds ρ a ∧ NormConds ρ b ∧ b.eval ρ ≠ 0
  | .powNat a _ => NormConds ρ a
  | .sqrt a => NormConds ρ a
  | .exp a => NormConds ρ a
  | .log a => NormConds ρ a
  | .sin a => NormConds ρ a
  | .cos a => NormConds ρ a
  | .atan a => NormConds ρ a
  | .asin a => NormConds ρ a
  | .acos a => NormConds ρ a
  | .ellipticF a _ => NormConds ρ a
  | .erfi a => NormConds ρ a
  | .rpow a _ => NormConds ρ a

/-- Нормализация выражения в полином от атомов.
Атом — каноническая форма подвыражения (`AExpr.canon`): без неё `2x·1` и `2x` считались бы разными
атомами, хотя это одно и то же. -/
def norm : AExpr → Poly
  | .lit q => [(q, [])]
  | .pi => [(1, [(AExpr.pi, 1)])]
  | .var i => [(1, [(AExpr.var i, 1)])]
  | .add a b => Poly.add (norm a) (norm b)
  | .sub a b => Poly.add (norm a) (Poly.scale (-1) (norm b))
  | .mul a b => Poly.mul (norm a) (norm b)
  | .div a b =>
      match Poly.inv? (norm b) with
      | some ib => Poly.mul (norm a) ib
      | none => [(1, [(AExpr.canon (.div a b), 1)])]
  | .powNat a n => Poly.powNat (norm a) n
  | .sqrt a => [(1, [(AExpr.canon (.sqrt a), 1)])]
  | .exp a => [(1, [(AExpr.canon (.exp a), 1)])]
  | .log a => [(1, [(AExpr.canon (.log a), 1)])]
  | .sin a => [(1, [(AExpr.canon (.sin a), 1)])]
  | .cos a => [(1, [(AExpr.canon (.cos a), 1)])]
  | .atan a => [(1, [(AExpr.canon (.atan a), 1)])]
  | .asin a => [(1, [(AExpr.canon (.asin a), 1)])]
  | .acos a => [(1, [(AExpr.canon (.acos a), 1)])]
  | .ellipticF a k => [(1, [(AExpr.canon (.ellipticF a k), 1)])]
  | .erfi a => [(1, [(AExpr.canon (.erfi a), 1)])]
  | .rpow a q => [(1, [(AExpr.canon (.rpow a q), 1)])]

end Qedra.Kernel
