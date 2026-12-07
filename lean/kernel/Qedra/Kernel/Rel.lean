/-
Ядро Qedra: связи атомов (`Rel`) — этап 1, шаг LEAN.KERNEL.3.

Связь — уравнение между выражениями, которое выполняется в точке: `sqrt u` со связью
`(sqrt u)² = u`, `exp (log u) = u` и т.п. Ядро связей не выводит: связи и коэффициенты
разложения (`cofactors`) приходят как данные (их ищет `lib/groebner.lisp`), а проверка
замкнутая —

    norm lhs − norm rhs − Σ cᵢ·(norm pᵢ − norm qᵢ) = 0

где `(pᵢ, qᵢ)` — связи, `cᵢ` — коэффициенты. `checkEqRel_sound` превращает `true` в равенство
значений при условиях области и при том, что каждая связь в точке верна (это гипотеза
сертификата, а не вычисление).

`checkIntegralRel` — тот же приём для первообразной: `D i F` сравнивается с `f` по модулю связей.
-/
import Qedra.Kernel.Integral
import Qedra.Kernel.Sound

namespace Qedra.Kernel

/-- Связь атомов: уравнение `lhs = rhs`, которое должно выполняться в точке. -/
structure Rel where
  lhs : AExpr
  rhs : AExpr
  deriving Repr

namespace Rel

/-- Разность сторон связи как полином: `norm lhs − norm rhs`. -/
def diff (r : Rel) : Poly := Poly.sub (norm r.lhs) (norm r.rhs)

end Rel

/-- Проверка равенства «по модулю связей»: разность `a − b` минус сумма `cᵢ·(lhsᵢ − rhsᵢ)`
должна быть нулевым полиномом. -/
def checkEqRel (ws : List (Rel × Poly)) (a b : AExpr) : Bool :=
  Poly.isZero (Poly.foldPoly (ws.foldl
    (fun acc wp => Poly.sub acc (Poly.mul (Poly.canon wp.2) (Rel.diff wp.1)))
    (Poly.sub (norm a) (norm b))))

/-- Свёртка вычитаний «коэффициент × разность связи» значения не меняет, если каждая связь
в точке верна. -/
theorem eval_fold_rel (ws : List (Rel × Poly)) (acc : Poly)
    (hcof : ∀ w ∈ ws, Poly.NegNZ ρ w.2)
    (hcond : ∀ w ∈ ws, NormConds ρ w.1.lhs ∧ NormConds ρ w.1.rhs)
    (hline : ∀ w ∈ ws, w.1.lhs.eval ρ = w.1.rhs.eval ρ) :
    Poly.eval ρ (ws.foldl (fun acc wp =>
        Poly.sub acc (Poly.mul (Poly.canon wp.2) (Rel.diff wp.1))) acc)
      = Poly.eval ρ acc := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w rest ih =>
      rw [List.foldl_cons]
      have hw : w ∈ w :: rest := List.mem_cons_self ..
      have hrest : ∀ v ∈ rest, Poly.NegNZ ρ v.2 :=
        fun v hv => hcof v (List.mem_cons_of_mem _ hv)
      have hrestCond : ∀ v ∈ rest, NormConds ρ v.1.lhs ∧ NormConds ρ v.1.rhs :=
        fun v hv => hcond v (List.mem_cons_of_mem _ hv)
      have hrestLine : ∀ v ∈ rest, v.1.lhs.eval ρ = v.1.rhs.eval ρ :=
        fun v hv => hline v (List.mem_cons_of_mem _ hv)
      rw [ih (Poly.sub acc (Poly.mul (Poly.canon w.2) (Rel.diff w.1)))
        hrest hrestCond hrestLine, Poly.eval_sub]
      -- значение вычитаемого «коэффициент × разность связи» равно нулю
      have hcofNZ : Poly.NegNZ ρ (Poly.canon w.2) := Poly.NegNZ_canon _ (hcof w hw)
      have hdiffNZ : Poly.NegNZ ρ (Rel.diff w.1) := by
        have h1 : Poly.NegNZ ρ (norm w.1.lhs) := (norm_sound w.1.lhs ρ (hcond w hw).1).1
        have h2 : Poly.NegNZ ρ (norm w.1.rhs) := (norm_sound w.1.rhs ρ (hcond w hw).2).1
        exact Poly.NegNZ_sub _ _ h1 h2
      have hzero : Poly.eval ρ (Poly.mul (Poly.canon w.2) (Rel.diff w.1)) = 0 := by
        rw [Poly.eval_mul _ _ hcofNZ hdiffNZ, Poly.eval_canon _ (hcof w hw), Rel.diff, Poly.eval_sub]
        have h1 : Poly.eval ρ (norm w.1.lhs) = w.1.lhs.eval ρ :=
          (norm_sound w.1.lhs ρ (hcond w hw).1).2
        have h2 : Poly.eval ρ (norm w.1.rhs) = w.1.rhs.eval ρ :=
          (norm_sound w.1.rhs ρ (hcond w hw).2).2
        rw [h1, h2, hline w hw, sub_self, mul_zero]
      rw [hzero, sub_zero]

/-- Саундность проверки «по модулю связей»: `true` даёт равенство значений, если все связи
в точке верны. -/
theorem checkEqRel_sound (ws : List (Rel × Poly)) (a b : AExpr) (h : checkEqRel ws a b = true)
    (ρ : ℕ → ℝ) (ha : NormConds ρ a) (hb : NormConds ρ b)
    (hcof : ∀ w ∈ ws, Poly.NegNZ ρ w.2)
    (hcond : ∀ w ∈ ws, NormConds ρ w.1.lhs ∧ NormConds ρ w.1.rhs)
    (hline : ∀ w ∈ ws, w.1.lhs.eval ρ = w.1.rhs.eval ρ) :
    a.eval ρ = b.eval ρ := by
  have hbase : Poly.eval ρ (Poly.sub (norm a) (norm b)) = 0 := by
    rw [← eval_fold_rel ws _ hcof hcond hline]
    have hz := Poly.eval_of_isZero (ρ := ρ) h
    rwa [eval_foldPoly] at hz
  rw [Poly.eval_sub] at hbase
  have ha' : Poly.eval ρ (norm a) = a.eval ρ := (norm_sound a ρ ha).2
  have hb' : Poly.eval ρ (norm b) = b.eval ρ := (norm_sound b ρ hb).2
  rw [ha', hb'] at hbase
  exact sub_eq_zero.1 hbase

/-- Проверка «`F` — первообразная `f` по переменной `i`» по модулю связей. -/
def checkIntegralRel (ws : List (Rel × Poly)) (F f : AExpr) (i : ℕ) : Bool :=
  checkEqRel ws (AExpr.D i F) f

/-- Саундность проверки первообразной по модулю связей. -/
theorem integralRel_sound (ws : List (Rel × Poly)) (F f : AExpr) (i : ℕ)
    (h : checkIntegralRel ws F f i = true) (ρ : ℕ → ℝ) (hF : F.Conds ρ)
    (hd : NormConds ρ (AExpr.D i F)) (hf : NormConds ρ f)
    (hcof : ∀ w ∈ ws, Poly.NegNZ ρ w.2)
    (hcond : ∀ w ∈ ws, NormConds ρ w.1.lhs ∧ NormConds ρ w.1.rhs)
    (hline : ∀ w ∈ ws, w.1.lhs.eval ρ = w.1.rhs.eval ρ) :
    HasDerivAt (F.evalAt i ρ) (f.eval ρ) (ρ i) := by
  have hD := AExpr.D_hasDerivAt F i ρ hF
  have heq : (AExpr.D i F).eval ρ = f.eval ρ :=
    checkEqRel_sound ws _ _ h ρ hd hf hcof hcond hline
  rwa [heq] at hD

/-- Проверка по модулю связей с общим множителем: чтобы коэффициенты разложения оставались
многочленами (без отрицательных показателей), тождество `a = b` проверяется как
`m·(a − b) − Σ cᵢ·(pᵢ − qᵢ) = 0`. Множитель `m ≠ 0` в точке — гипотеза саундности. -/
def checkEqRelScale (m : Poly) (ws : List (Rel × Poly)) (a b : AExpr) : Bool :=
  Poly.isZero (Poly.foldPoly (ws.foldl
    (fun acc wp => Poly.sub acc (Poly.mul (Poly.canon wp.2) (Rel.diff wp.1)))
    (Poly.mul (Poly.canon m) (Poly.sub (norm a) (norm b)))))

/-- Саундность проверки с множителем: `true` и `m ≠ 0` в точке дают равенство значений. -/
theorem checkEqRelScale_sound (m : Poly) (ws : List (Rel × Poly)) (a b : AExpr)
    (h : checkEqRelScale m ws a b = true) (ρ : ℕ → ℝ)
    (ha : NormConds ρ a) (hb : NormConds ρ b)
    (hm : Poly.NegNZ ρ m) (hm0 : Poly.eval ρ m ≠ 0)
    (hcof : ∀ w ∈ ws, Poly.NegNZ ρ w.2)
    (hcond : ∀ w ∈ ws, NormConds ρ w.1.lhs ∧ NormConds ρ w.1.rhs)
    (hline : ∀ w ∈ ws, w.1.lhs.eval ρ = w.1.rhs.eval ρ) :
    a.eval ρ = b.eval ρ := by
  have hmNZ' : Poly.NegNZ ρ (Poly.canon m) := Poly.NegNZ_canon m hm
  have hm0' : Poly.eval ρ (Poly.canon m) ≠ 0 := by
    rw [Poly.eval_canon m hm]; exact hm0
  have hbase : Poly.eval ρ (Poly.mul (Poly.canon m) (Poly.sub (norm a) (norm b))) = 0 := by
    rw [← eval_fold_rel ws _ hcof hcond hline]
    have hz := Poly.eval_of_isZero (ρ := ρ) h
    rwa [eval_foldPoly] at hz
  rw [Poly.eval_mul _ _ hmNZ' (Poly.NegNZ_sub _ _ ((norm_sound a ρ ha).1) ((norm_sound b ρ hb).1)),
    Poly.eval_sub] at hbase
  have ha' : Poly.eval ρ (norm a) = a.eval ρ := (norm_sound a ρ ha).2
  have hb' : Poly.eval ρ (norm b) = b.eval ρ := (norm_sound b ρ hb).2
  rw [ha', hb', Poly.eval_canon m hm] at hbase
  exact sub_eq_zero.1 (mul_eq_zero.1 hbase |>.resolve_left hm0)

/-- Проверка первообразной по модулю связей с множителем. -/
def checkIntegralRelScale (m : Poly) (ws : List (Rel × Poly)) (F f : AExpr) (i : ℕ) : Bool :=
  checkEqRelScale m ws (AExpr.D i F) f

/-- Саундность проверки первообразной по модулю связей с множителем. -/
theorem integralRelScale_sound (m : Poly) (ws : List (Rel × Poly)) (F f : AExpr) (i : ℕ)
    (h : checkIntegralRelScale m ws F f i = true) (ρ : ℕ → ℝ) (hF : F.Conds ρ)
    (hd : NormConds ρ (AExpr.D i F)) (hf : NormConds ρ f)
    (hm : Poly.NegNZ ρ m) (hm0 : Poly.eval ρ m ≠ 0)
    (hcof : ∀ w ∈ ws, Poly.NegNZ ρ w.2)
    (hcond : ∀ w ∈ ws, NormConds ρ w.1.lhs ∧ NormConds ρ w.1.rhs)
    (hline : ∀ w ∈ ws, w.1.lhs.eval ρ = w.1.rhs.eval ρ) :
    HasDerivAt (F.evalAt i ρ) (f.eval ρ) (ρ i) := by
  have hD := AExpr.D_hasDerivAt F i ρ hF
  have heq : (AExpr.D i F).eval ρ = f.eval ρ :=
    checkEqRelScale_sound m ws _ _ h ρ hd hf hm hm0 hcof hcond hline
  rwa [heq] at hD

end Qedra.Kernel
