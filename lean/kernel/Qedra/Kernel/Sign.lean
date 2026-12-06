/-
Ядро Qedra: знак выражения по структуре (`Sign`) — этап 1, шаг LEAN.KERNEL.5.

`sign e` — вычислимая пара «(≥ 0?, > 0?)»: литералы, `exp`, произведения/частные/суммы
положительных, `sqrt` положительного, чётная степень `x²`. Нужен, чтобы условия «атом ≠ 0»
и «0 < u» в сертификате закрывались без внешних гипотез.

`sign_sound` — одна теорема: если компонент пары равен `true`, то соответствующее
неравенство верно при любом окружении `ρ`. `sign_ne_zero` — следствие для `NegNZ`.
-/
import Qedra.Kernel.Deriv

namespace Qedra.Kernel

namespace AExpr

/-- Знак по структуре: пара «(значение ≥ 0?, значение > 0?)». -/
def sign : AExpr → Bool × Bool
  | .lit q => (decide (0 ≤ q), decide (0 < q))
  | .pi => (true, true)
  | .var _ => (false, false)
  | .add a b =>
      ((sign a).1 && (sign b).1,
       ((sign a).2 && (sign b).1) || ((sign a).1 && (sign b).2))
  | .sub _ _ => (false, false)
  | .mul a b => ((sign a).1 && (sign b).1, (sign a).2 && (sign b).2)
  | .div a b => ((sign a).1 && (sign b).2, (sign a).2 && (sign b).2)
  | .powNat _ 0 => (true, false)
  | .powNat a 1 => sign a
  | .powNat _ 2 => (true, false)
  | .powNat a _ => ((sign a).1, (sign a).2)
  | .sqrt a => sign a
  | .exp _ => (true, true)
  | .log _ => (false, false)
  | .sin _ => (false, false)
  | .cos _ => (false, false)
  | .atan _ => (false, false)
  | .asin _ => (false, false)
  | .acos _ => (false, false)
  | .ellipticF _ _ => (false, false)
  | .erfi _ => (false, false)
  | .rpow _ _ => (false, false)

/-- Саундность знака: `true` в компоненте даёт соответствующее неравенство. -/
theorem sign_sound (e : AExpr) (ρ : ℕ → ℝ) :
    ((e.sign).1 = true → 0 ≤ e.eval ρ) ∧ ((e.sign).2 = true → 0 < e.eval ρ) := by
  induction e with
  | lit q =>
      constructor
      · intro h
        simp only [sign, decide_eq_true_eq] at h
        simpa [AExpr.eval] using h
      · intro h
        simp only [sign, decide_eq_true_eq] at h
        simpa [AExpr.eval] using h
  | var i =>
      exact ⟨fun h => by simp [sign] at h, fun h => by simp [sign] at h⟩
  | pi =>
      exact ⟨fun _ => le_of_lt Real.pi_pos, fun _ => Real.pi_pos⟩
  | add a b iha ihb =>
      constructor
      · intro h
        simp only [sign, Bool.and_eq_true] at h
        exact add_nonneg (iha.1 h.1) (ihb.1 h.2)
      · intro h
        simp only [sign, Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact add_pos_of_pos_of_nonneg (iha.2 h1) (ihb.1 h2)
        · exact add_pos_of_nonneg_of_pos (iha.1 h1) (ihb.2 h2)
  | sub a b _ _ =>
      exact ⟨fun h => by simp [sign] at h, fun h => by simp [sign] at h⟩
  | mul a b iha ihb =>
      constructor
      · intro h
        simp only [sign, Bool.and_eq_true] at h
        exact mul_nonneg (iha.1 h.1) (ihb.1 h.2)
      · intro h
        simp only [sign, Bool.and_eq_true] at h
        exact mul_pos (iha.2 h.1) (ihb.2 h.2)
  | div a b iha ihb =>
      constructor
      · intro h
        simp only [sign, Bool.and_eq_true] at h
        exact div_nonneg (iha.1 h.1) (le_of_lt (ihb.2 h.2))
      · intro h
        simp only [sign, Bool.and_eq_true] at h
        exact div_pos (iha.2 h.1) (ihb.2 h.2)
  | powNat a n iha =>
      cases n with
      | zero =>
          constructor
          · intro _; simp [AExpr.eval]
          · intro h; simp [sign] at h
      | succ n =>
          cases n with
          | zero =>
              constructor
              · intro h; simpa [sign, AExpr.eval] using iha.1 h
              · intro h; simpa [sign, AExpr.eval] using iha.2 h
          | succ n =>
              cases n with
              | zero =>
                  constructor
                  · intro _; simpa [AExpr.eval, pow_two] using sq_nonneg (a.eval ρ)
                  · intro h; simp [sign] at h
              | succ n =>
                  constructor
                  · intro h
                    simp only [sign] at h
                    simpa [AExpr.eval] using pow_nonneg (iha.1 h) (n + 1 + 1 + 1)
                  · intro h
                    simp only [sign] at h
                    simpa [AExpr.eval] using pow_pos (iha.2 h) (n + 1 + 1 + 1)
  | sqrt a iha =>
      constructor
      · intro h; simp only [sign] at h; exact Real.sqrt_nonneg _
      · intro h; simp only [sign] at h; exact Real.sqrt_pos.2 (iha.2 h)
  | exp a _ =>
      constructor
      · intro _; exact le_of_lt (Real.exp_pos _)
      · intro _; exact Real.exp_pos _
  | log a _ =>
      exact ⟨fun h => by simp [sign] at h, fun h => by simp [sign] at h⟩
  | sin a _ =>
      exact ⟨fun h => by simp [sign] at h, fun h => by simp [sign] at h⟩
  | cos a _ =>
      exact ⟨fun h => by simp [sign] at h, fun h => by simp [sign] at h⟩
  | atan a _ =>
      exact ⟨fun h => by simp [sign] at h, fun h => by simp [sign] at h⟩
  | asin a _ =>
      exact ⟨fun h => by simp [sign] at h, fun h => by simp [sign] at h⟩
  | acos a _ =>
      exact ⟨fun h => by simp [sign] at h, fun h => by simp [sign] at h⟩
  | ellipticF a k _ =>
      exact ⟨fun h => by simp [sign] at h, fun h => by simp [sign] at h⟩
  | erfi a _ =>
      exact ⟨fun h => by simp [sign] at h, fun h => by simp [sign] at h⟩
  | rpow a q _ =>
      exact ⟨fun h => by simp [sign] at h, fun h => by simp [sign] at h⟩

/-- Положительное по структуре выражение не равно нулю. -/
theorem sign_ne_zero {e : AExpr} {ρ : ℕ → ℝ} (h : (e.sign).2 = true) : e.eval ρ ≠ 0 :=
  ne_of_gt ((sign_sound e ρ).2 h)

/-! ### Знак с гипотезами области (шаг LEAN.KERNEL.6)

Гипотезы — список выражений, про которые сертификат утверждает `0 < значение`. Правила:
само выражение из списка положительно, и `sqrt u` положителен, если `u` в списке
(ровно это даёт `Conds` для `sqrt`: `0 < u`). Остальное считает структурный `sign`. -/

/-- Знак с гипотезами: `hyps` — выражения, положительные в точке. -/
def signH (hyps : List AExpr) (e : AExpr) : Bool × Bool :=
  if e ∈ hyps then (true, true)
  else
    match e with
    | .sqrt u => if u ∈ hyps then (true, true) else sign e
    | _ => sign e

/-- Саундность знака с гипотезами. -/
theorem signH_sound (hyps : List AExpr) (hH : ∀ h ∈ hyps, 0 < h.eval ρ) (e : AExpr) :
    ((e.signH hyps).1 = true → 0 ≤ e.eval ρ) ∧ ((e.signH hyps).2 = true → 0 < e.eval ρ) := by
  by_cases hmem : e ∈ hyps
  · have hp : (0 : ℝ) < e.eval ρ := hH e hmem
    simp only [signH, if_pos hmem]
    exact ⟨fun _ => le_of_lt hp, fun _ => hp⟩
  · cases e with
    | sqrt u =>
        by_cases hu : u ∈ hyps
        · have hp : (0 : ℝ) < u.eval ρ := hH u hu
          have hsp : (0 : ℝ) < (AExpr.sqrt u).eval ρ := Real.sqrt_pos.2 hp
          simp only [signH, if_neg hmem, hu, if_pos]
          exact ⟨fun _ => le_of_lt hsp, fun _ => hsp⟩
        · simp only [signH, if_neg hmem, hu, if_neg]
          exact sign_sound (.sqrt u) ρ
    | lit q =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.lit q) ρ
    | pi =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.pi) ρ
    | var i =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.var i) ρ
    | add a b =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.add a b) ρ
    | sub a b =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.sub a b) ρ
    | mul a b =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.mul a b) ρ
    | div a b =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.div a b) ρ
    | powNat a n =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.powNat a n) ρ
    | exp a =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.exp a) ρ
    | log a =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.log a) ρ
    | sin a =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.sin a) ρ
    | cos a =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.cos a) ρ
    | atan a =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.atan a) ρ
    | asin a =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.asin a) ρ
    | acos a =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.acos a) ρ
    | ellipticF a k =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.ellipticF a k) ρ
    | erfi a =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.erfi a) ρ
    | rpow a q =>
        simp only [signH, if_neg hmem]
        exact sign_sound (.rpow a q) ρ

/-- То же с гипотезами области. -/
theorem signH_ne_zero {hyps : List AExpr} {e : AExpr} {ρ : ℕ → ℝ}
    (hH : ∀ h ∈ hyps, 0 < h.eval ρ) (h : (e.signH hyps).2 = true) : e.eval ρ ≠ 0 :=
  ne_of_gt ((signH_sound hyps hH e).2 h)

end AExpr

end Qedra.Kernel
