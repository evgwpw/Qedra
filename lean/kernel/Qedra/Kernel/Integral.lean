/-
Ядро Qedra: проверка первообразной (этап 1, `Integral`).

`checkIntegral F f i` — вычислимая проверка «производная `F` по переменной `i` равна `f`»:
обе стороны приводятся к нормальной форме и сравниваются (`checkEq`).
`integral_sound` — саундность: из `true` и условий области следует `HasDerivAt`.

Это первый вид сертификата, который нужен каталогу: «F — первообразная f».
-/
import Qedra.Kernel.Deriv
import Qedra.Kernel.Sound

namespace Qedra.Kernel

/-- Проверка «`F` — первообразная `f` по переменной `i`» (замкнутое вычисление). -/
def checkIntegral (F f : AExpr) (i : ℕ) : Bool := checkEq (AExpr.D i F) f

/-- Саундность проверки первообразной: `checkIntegral = true` даёт `HasDerivAt`. -/
theorem integral_sound (F f : AExpr) (i : ℕ) (h : checkIntegral F f i = true)
    (ρ : ℕ → ℝ) (hF : F.Conds ρ)
    (hd : NormConds ρ (AExpr.D i F)) (hf : NormConds ρ f) :
    HasDerivAt (F.evalAt i ρ) (f.eval ρ) (ρ i) := by
  have hD := AExpr.D_hasDerivAt F i ρ hF
  have heq : (AExpr.D i F).eval ρ = f.eval ρ := checkEq_sound h ρ hd hf
  rwa [heq] at hD

end Qedra.Kernel
