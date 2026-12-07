/-
Эллиптические интегралы Лежандра для ядра Qedra (шаг LEAN.ELLIPTIC.WIRE).

Определения перенесены из снимка `research/lean/elliptic-checks.lean` (0 `sorry`):
`ellipticF φ k = ∫₀^φ dθ / Δ(θ, k)`, `Δ(θ, k) = √(1 − k² sin²θ)`.
Здесь — только то, что нужно ядру: определение и производная по амплитуде.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace Qedra.Kernel

/-- Дельта-функция Лежандра: `Δ(θ, k) = √(1 − k² sin²θ)`. -/
def legendreDelta (k θ : ℝ) : ℝ :=
  sqrt (1 - k ^ 2 * sin θ ^ 2)

/-- Неполный эллиптический интеграл первого рода `F(φ, k) = ∫₀^φ dθ / Δ(θ, k)`. -/
def ellipticF (φ k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, (1 / legendreDelta k θ)

lemma legendre_radicand_pos {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    0 < 1 - k ^ 2 * sin θ ^ 2 := by
  have h1 : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
  have h2 : 0 ≤ k ^ 2 := sq_nonneg k
  nlinarith

lemma legendreDelta_pos {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    0 < legendreDelta k θ :=
  sqrt_pos.mpr (legendre_radicand_pos hk θ)

lemma legendreDelta_ne_zero {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    legendreDelta k θ ≠ 0 :=
  (legendreDelta_pos hk θ).ne'

lemma continuous_legendreDelta (k : ℝ) :
    Continuous (fun θ => legendreDelta k θ) := by
  unfold legendreDelta
  fun_prop

lemma continuous_inv_legendreDelta {k : ℝ} (hk : k ^ 2 < 1) :
    Continuous (fun θ => 1 / legendreDelta k θ) :=
  continuous_const.div (continuous_legendreDelta k) (legendreDelta_ne_zero hk)

/-- Производная `F` по амплитуде: `d/dφ F(φ, k) = 1/Δ(φ, k)` при `k² < 1`. -/
theorem hasDerivAt_ellipticF {k : ℝ} (hk : k ^ 2 < 1) (φ : ℝ) :
    HasDerivAt (fun t => ellipticF t k) (1 / legendreDelta k φ) φ := by
  have h_cont := continuous_inv_legendreDelta hk
  exact integral_hasDerivAt_right
    (h_cont.intervalIntegrable 0 φ)
    (h_cont.stronglyMeasurableAtFilter volume (𝓝 φ))
    h_cont.continuousAt

end Qedra.Kernel

end
