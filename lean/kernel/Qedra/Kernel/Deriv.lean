/-
Ядро Qedra: символическая производная и её саундность (этап 1).

`D i e` — производная выражения по переменной `i`, вычислимая функция над данными.
`D_hasDerivAt` — одна теорема: при условиях `Conds e ρ` функция `y ↦ eval (ρ с y вместо i) e`
имеет производную `eval ρ (D i e)` в точке `ρ i`. Все Mathlib-леммы собраны здесь.
-/
import Qedra.Kernel.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Qedra.Kernel

namespace AExpr

/-- Условия области: что должно быть верно в точке, чтобы формулы производной и
семантика были осмыслены. Предикат в `Prop` (нужен только в теореме, не в проверке). -/
def Conds (ρ : ℕ → ℝ) : AExpr → Prop
  | .lit _ => True
  | .pi => True
  | .var _ => True
  | .add a b => Conds ρ a ∧ Conds ρ b
  | .sub a b => Conds ρ a ∧ Conds ρ b
  | .mul a b => Conds ρ a ∧ Conds ρ b
  | .div a b => Conds ρ a ∧ Conds ρ b ∧ b.eval ρ ≠ 0
  | .powNat a _ => Conds ρ a
  | .sqrt a => Conds ρ a ∧ 0 < a.eval ρ
  | .exp a => Conds ρ a
  | .log a => Conds ρ a ∧ 0 < a.eval ρ
  | .sin a => Conds ρ a
  | .cos a => Conds ρ a
  | .atan a => Conds ρ a
  | .asin a => Conds ρ a ∧ a.eval ρ ≠ 1 ∧ a.eval ρ ≠ -1
  | .acos a => Conds ρ a ∧ a.eval ρ ≠ 1 ∧ a.eval ρ ≠ -1
  | .ellipticF a k => Conds ρ a ∧ (k : ℝ) ^ 2 < 1
  | .erfi a => Conds ρ a
  | .rpow a q => Conds ρ a ∧ a.eval ρ ≠ 0

/-- Производная по переменной `i`. -/
def D (i : ℕ) : AExpr → AExpr
  | .lit _ => .lit 0
  | .pi => .lit 0
  | .var j => if j = i then .lit 1 else .lit 0
  | .add a b => .add (D i a) (D i b)
  | .sub a b => .sub (D i a) (D i b)
  | .mul a b => .add (.mul (D i a) b) (.mul a (D i b))
  | .div a b => .div (.sub (.mul (D i a) b) (.mul a (D i b))) (.powNat b 2)
  | .powNat a n => .mul (.mul (.lit (n : ℚ)) (.powNat a (n - 1))) (D i a)
  | .sqrt a => .div (D i a) (.mul (.lit 2) (.sqrt a))
  | .exp a => .mul (.exp a) (D i a)
  | .log a => .div (D i a) a
  | .sin a => .mul (.cos a) (D i a)
  | .cos a => .mul (.lit (-1)) (.mul (.sin a) (D i a))
  | .atan a => .div (D i a) (.add (.lit 1) (.powNat a 2))
  | .asin a => .div (D i a) (.sqrt (.sub (.lit 1) (.powNat a 2)))
  | .acos a => .mul (.lit (-1)) (.div (D i a) (.sqrt (.sub (.lit 1) (.powNat a 2))))
  | .ellipticF a k =>
      .mul (.div (.lit 1) (.sqrt (.sub (.lit 1) (.mul (.lit (k ^ 2)) (.powNat (.sin a) 2)))))
        (D i a)
  | .erfi a =>
      .mul (.mul (.div (.lit 2) (.sqrt .pi)) (.exp (.powNat a 2))) (D i a)
  | .rpow a q => .mul (.mul (.lit q) (.div (.rpow a q) a)) (D i a)

/-- Функция одного аргумента: выражение при подстановке `y` вместо переменной `i`.
Так формулировки `HasDerivAt` совпадают с формами Mathlib-лемм без `Pi`-инстансов. -/
noncomputable def evalAt (e : AExpr) (i : ℕ) (ρ : ℕ → ℝ) : ℝ → ℝ :=
  fun y => e.eval (setVar ρ i y)

/-- Подстановка значения `ρ i` обратно вместо `y` возвращает исходное окружение. -/
theorem setVar_self (ρ : ℕ → ℝ) (i : ℕ) : setVar ρ i (ρ i) = ρ := by
  funext j; by_cases h : j = i <;> simp [setVar, h]

/-- Точка `ρ i` в `evalAt` даёт исходное значение выражения. -/
@[simp] theorem evalAt_self (e : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    e.evalAt i ρ (ρ i) = e.eval ρ := by
  simp [evalAt, setVar_self]

@[simp] theorem evalAt_lit (q : ℚ) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.lit q) i ρ = fun _ => (q : ℝ) := rfl

@[simp] theorem evalAt_pi (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.pi) i ρ = fun _ => Real.pi := rfl

@[simp] theorem evalAt_var_same (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.var i) i ρ = fun y => y := by
  funext y; simp [evalAt, AExpr.eval, setVar]

@[simp] theorem evalAt_var_other {j i : ℕ} (h : j ≠ i) (ρ : ℕ → ℝ) :
    evalAt (.var j) i ρ = fun _ => ρ j := by
  funext y; simp [evalAt, AExpr.eval, setVar, h]

@[simp] theorem evalAt_add (a b : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.add a b) i ρ = evalAt a i ρ + evalAt b i ρ := by
  funext y; rfl

@[simp] theorem evalAt_sub (a b : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.sub a b) i ρ = evalAt a i ρ - evalAt b i ρ := by
  funext y; rfl

@[simp] theorem evalAt_mul (a b : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.mul a b) i ρ = evalAt a i ρ * evalAt b i ρ := by
  funext y; rfl

@[simp] theorem evalAt_div (a b : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.div a b) i ρ = evalAt a i ρ / evalAt b i ρ := by
  funext y; rfl

@[simp] theorem evalAt_powNat (a : AExpr) (n : ℕ) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.powNat a n) i ρ = fun y => (evalAt a i ρ y) ^ n := by
  funext y; rfl

@[simp] theorem evalAt_sqrt (a : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.sqrt a) i ρ = fun y => Real.sqrt (evalAt a i ρ y) := by
  funext y; rfl

@[simp] theorem evalAt_exp (a : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.exp a) i ρ = fun y => Real.exp (evalAt a i ρ y) := by
  funext y; rfl

@[simp] theorem evalAt_log (a : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.log a) i ρ = fun y => Real.log (evalAt a i ρ y) := by
  funext y; rfl

@[simp] theorem evalAt_sin (a : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.sin a) i ρ = fun y => Real.sin (evalAt a i ρ y) := by
  funext y; rfl

@[simp] theorem evalAt_cos (a : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.cos a) i ρ = fun y => Real.cos (evalAt a i ρ y) := by
  funext y; rfl

@[simp] theorem evalAt_atan (a : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.atan a) i ρ = fun y => Real.arctan (evalAt a i ρ y) := by
  funext y; rfl

@[simp] theorem evalAt_asin (a : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.asin a) i ρ = fun y => Real.arcsin (evalAt a i ρ y) := by
  funext y; rfl

@[simp] theorem evalAt_acos (a : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.acos a) i ρ = fun y => Real.arccos (evalAt a i ρ y) := by
  funext y; rfl

@[simp] theorem evalAt_ellipticF (a : AExpr) (k : ℚ) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.ellipticF a k) i ρ = fun y => Qedra.Kernel.ellipticF (evalAt a i ρ y) (k : ℝ) := by
  funext y; rfl

@[simp] theorem evalAt_erfi (a : AExpr) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.erfi a) i ρ = fun y => Qedra.Kernel.erfi (evalAt a i ρ y) := by
  funext y; rfl

@[simp] theorem evalAt_rpow (a : AExpr) (q : ℚ) (i : ℕ) (ρ : ℕ → ℝ) :
    evalAt (.rpow a q) i ρ = fun y => (evalAt a i ρ y) ^ (q : ℝ) := by
  funext y; rfl

/-- Саундность производной: условия области — гипотеза, значения — семантика `eval`. -/
theorem D_hasDerivAt (e : AExpr) (i : ℕ) (ρ : ℕ → ℝ) (h : e.Conds ρ) :
    HasDerivAt (e.evalAt i ρ) ((D i e).eval ρ) (ρ i) := by
  induction e generalizing i ρ with
  | lit q =>
      convert (hasDerivAt_const (x := ρ i) (c := (q : ℝ))) using 1 <;>
        simp [AExpr.D, AExpr.eval]
  | pi =>
      convert (hasDerivAt_const (x := ρ i) (c := Real.pi)) using 1 <;>
        simp [AExpr.D, AExpr.eval]
  | var j =>
      by_cases hji : j = i
      · subst hji
        convert (hasDerivAt_id (x := ρ j)) using 1 <;> simp [AExpr.D, AExpr.eval] <;> rfl
      · have hval : ((D i (.var j)).eval ρ) = 0 := by simp [AExpr.D, AExpr.eval, hji]
        rw [hval]
        convert (hasDerivAt_const (x := ρ i) (c := ρ j)) using 1 <;>
          simp [AExpr.eval, setVar, hji]
  | add a b ha hb =>
      have h1 := ha i ρ h.1
      have h2 := hb i ρ h.2
      convert h1.add h2 using 1 <;> simp [AExpr.D, AExpr.eval]
  | sub a b ha hb =>
      have h1 := ha i ρ h.1
      have h2 := hb i ρ h.2
      convert h1.sub h2 using 1 <;> simp [AExpr.D, AExpr.eval]
  | mul a b ha hb =>
      have h1 := ha i ρ h.1
      have h2 := hb i ρ h.2
      convert h1.mul h2 using 1 <;> simp [AExpr.D, AExpr.eval]
  | div a b ha hb =>
      have h1 := ha i ρ h.1
      have h2 := hb i ρ h.2.1
      have hb0 : b.eval ρ ≠ 0 := h.2.2
      have hb0' : b.evalAt i ρ (ρ i) ≠ 0 := by simpa using hb0
      convert h1.div h2 hb0' using 1 <;> simp [AExpr.D, AExpr.eval]
  | powNat a n ha =>
      have h1 := ha i ρ h
      convert h1.pow n using 1 <;> simp [AExpr.D, AExpr.eval] <;> rfl
  | sqrt a ha =>
      have h1 := ha i ρ h.1
      have hne : a.eval ρ ≠ 0 := ne_of_gt h.2
      have hne' : a.evalAt i ρ (ρ i) ≠ 0 := by simpa using hne
      convert h1.sqrt hne' using 1 <;> simp [AExpr.D, AExpr.eval]
  | exp a ha =>
      have h1 := ha i ρ h
      convert h1.exp using 1 <;> simp [AExpr.D, AExpr.eval]
  | log a ha =>
      have h1 := ha i ρ h.1
      have hne : a.eval ρ ≠ 0 := ne_of_gt h.2
      have hne' : a.evalAt i ρ (ρ i) ≠ 0 := by simpa using hne
      convert h1.log hne' using 1 <;> simp [AExpr.D, AExpr.eval]
  | sin a ha =>
      have h1 := ha i ρ h
      convert h1.sin using 1 <;> simp [AExpr.D, AExpr.eval]
  | cos a ha =>
      have h1 := ha i ρ h
      convert h1.cos using 1 <;> simp [AExpr.D, AExpr.eval] <;> ring
  | atan a ha =>
      have h1 := ha i ρ h
      have h2 := (Real.hasDerivAt_arctan (a.evalAt i ρ (ρ i))).comp (ρ i) h1
      simpa [Function.comp_def, AExpr.D, AExpr.eval, div_eq_mul_inv, mul_comm] using h2
  | asin a ha =>
      have h1 := ha i ρ h.1
      have hne1 : a.eval ρ ≠ 1 := h.2.1
      have hne2 : a.eval ρ ≠ -1 := h.2.2
      have hne1' : a.evalAt i ρ (ρ i) ≠ 1 := by simpa using hne1
      have hne2' : a.evalAt i ρ (ρ i) ≠ -1 := by simpa using hne2
      have h2 := (Real.hasDerivAt_arcsin hne2' hne1').comp (ρ i) h1
      simpa [Function.comp_def, AExpr.D, AExpr.eval, div_eq_mul_inv, mul_comm] using h2
  | acos a ha =>
      have h1 := ha i ρ h.1
      have hne1 : a.eval ρ ≠ 1 := h.2.1
      have hne2 : a.eval ρ ≠ -1 := h.2.2
      have hne1' : a.evalAt i ρ (ρ i) ≠ 1 := by simpa using hne1
      have hne2' : a.evalAt i ρ (ρ i) ≠ -1 := by simpa using hne2
      have h2 := (Real.hasDerivAt_arccos hne2' hne1').comp (ρ i) h1
      simpa [Function.comp_def, AExpr.D, AExpr.eval, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2
  | ellipticF a k ha =>
      have h1 := ha i ρ h.1
      have hk : (k : ℝ) ^ 2 < 1 := h.2
      have h2 := (hasDerivAt_ellipticF hk (a.evalAt i ρ (ρ i))).comp (ρ i) h1
      simpa [Function.comp_def, AExpr.D, AExpr.eval, legendreDelta, div_eq_mul_inv, mul_comm]
        using h2
  | erfi a ha =>
      have h1 := ha i ρ h
      have h2 := (hasDerivAt_erfi (a.evalAt i ρ (ρ i))).comp (ρ i) h1
      simpa [Function.comp_def, AExpr.D, AExpr.eval, div_eq_mul_inv, mul_comm, mul_left_comm,
        mul_assoc] using h2
  | rpow a q ha =>
      have h1 := ha i ρ h.1
      have hne : a.eval ρ ≠ 0 := h.2
      have hne' : a.evalAt i ρ (ρ i) ≠ 0 := by simpa using hne
      have h2 := (Real.hasDerivAt_rpow_const (p := (q : ℝ)) (Or.inl hne')).comp (ρ i) h1
      -- `a^(q−1) = a^q / a` при `a ≠ 0` — форма производной с тем же атомом `a^q`
      have hrw : a.eval ρ ^ ((q : ℝ) - 1) = a.eval ρ ^ (q : ℝ) / a.eval ρ :=
        Real.rpow_sub_one hne (q : ℝ)
      simpa [Function.comp_def, AExpr.D, AExpr.eval, div_eq_mul_inv, mul_comm, mul_left_comm,
        mul_assoc, hrw] using h2

end AExpr

end Qedra.Kernel
