/-
Мнимая функция ошибок для ядра Qedra (шаг LEAN.ERFI).

Определение перенесено из снимка `research/lean/specialintegrals-checks.lean`
(0 `sorry`): `erfi x = (2/√π)·∫₀^x exp(t²) dt`. Здесь — только то, что нужно
ядру: определение и производная.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace Qedra.Kernel

/-- Мнимая функция ошибок `erfi x = (2/√π)·∫₀^x exp(t²) dt`. -/
def erfi (x : ℝ) : ℝ :=
  (2 / sqrt π) * ∫ t in (0 : ℝ)..x, exp (t ^ 2)

/-- Производная `erfi'(x) = (2/√π)·exp(x²)`. -/
theorem hasDerivAt_erfi (x : ℝ) :
    HasDerivAt erfi ((2 / sqrt π) * exp (x ^ 2)) x := by
  have h_cont : Continuous (fun t : ℝ => exp (t ^ 2)) := by fun_prop
  have h_int := integral_hasDerivAt_right
    (h_cont.intervalIntegrable 0 x)
    (h_cont.stronglyMeasurableAtFilter volume (𝓝 x))
    h_cont.continuousAt
  exact h_int.const_mul (2 / sqrt π)

end Qedra.Kernel

end
