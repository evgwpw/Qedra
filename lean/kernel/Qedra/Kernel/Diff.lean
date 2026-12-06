/-
Ядро Qedra: проверка производной (LEAN.DIFF).

`checkDiff f g i` — вычислимая проверка «производная `f` по переменной `i` равна `g`».
По устройству это тот же счёт, что `checkIntegral F f i` (сравнение нормальных форм `D i f`
и `g`), но сертификат выдаётся в форме «`g` — производная `f`», как нужно для дифференцирования.

`diff_sound` — саундность: из `true` и условий области следует `HasDerivAt`.
-/
import Qedra.Kernel.Integral

namespace Qedra.Kernel

/-- Проверка «`g` — производная `f` по переменной `i`» (замкнутое вычисление). -/
def checkDiff (f g : AExpr) (i : ℕ) : Bool := checkEq (AExpr.D i f) g

/-- Саундность проверки производной: `checkDiff = true` даёт `HasDerivAt`. -/
theorem diff_sound (f g : AExpr) (i : ℕ) (h : checkDiff f g i = true)
    (ρ : ℕ → ℝ) (hf : f.Conds ρ)
    (hd : NormConds ρ (AExpr.D i f)) (hg : NormConds ρ g) :
    HasDerivAt (f.evalAt i ρ) (g.eval ρ) (ρ i) := by
  have hD := AExpr.D_hasDerivAt f i ρ hf
  have heq : (AExpr.D i f).eval ρ = g.eval ρ := checkEq_sound h ρ hd hg
  rwa [heq] at hD

end Qedra.Kernel
