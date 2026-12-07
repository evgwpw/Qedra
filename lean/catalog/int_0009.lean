import Mathlib
open Real

-- qedra: леммы о rpow со степенью 1/2 (одинаковы во всех сертификатах)
macro "qedra_discharge" : tactic =>
  `(tactic| first | positivity | assumption | (apply ne_of_gt; assumption) | (simp only [sub_eq_add_neg, add_comm] at *; assumption) | (ring_nf; assumption) | linarith)

-- field_simp спрашивает знаменатели в своей нормальной форме (горнеровской), а гипотезы
-- после ring_nf — в канонической: сверяем через ring_nf в discharger (ветка выше).
-- У rpow-ответов ring_nf на больших целях дорог — им оставлен discharger без него.
macro "qedra_discharge_cheap" : tactic =>
  `(tactic| first | positivity | assumption | (apply ne_of_gt; assumption) | (simp only [sub_eq_add_neg, add_comm] at *; assumption) | linarith)

private lemma qedra_rpow_half_mul (a : ℝ) (ha : 0 < a) : a ^ (1 / 2 : ℝ) * a ^ (-1 / 2 : ℝ) = 1 := by
  rw [← Real.rpow_add ha]
  norm_num

private lemma qedra_rpow_half_sq (a : ℝ) (ha : 0 ≤ a) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

private lemma qedra_rpow_half_cube (a : ℝ) (ha : 0 ≤ a) : (a ^ (1 / 2 : ℝ)) ^ 3 = a * a ^ (1 / 2 : ℝ) := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, qedra_rpow_half_sq a ha]

private lemma qedra_rpow_half_neg (a : ℝ) (ha : 0 < a) : a ^ (-1 / 2 : ℝ) = a ^ (1 / 2 : ℝ) / a := by
  rw [eq_div_iff (ne_of_gt ha)]
  calc a ^ (-1 / 2 : ℝ) * a = a ^ (-1 / 2 : ℝ) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = a ^ (-1 / 2 + 1 : ℝ) := by rw [Real.rpow_add ha]
    _ = a ^ (1 / 2 : ℝ) := by norm_num

-- одна и та же обратная степень приходит двумя формами: (a^(1/2))⁻¹ и a^(−1/2)
private lemma qedra_rpow_neg_half_inv (a : ℝ) (ha : 0 < a) : a ^ (-1 / 2 : ℝ) = (a ^ (1 / 2 : ℝ))⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (le_of_lt ha)]

private lemma qedra_rpow_mul_add (a : ℝ) (ha : 0 < a) (p q : ℝ) : a ^ p * a ^ q = a ^ (p + q) :=
  (Real.rpow_add ha p q).symm

private lemma qedra_rpow_inv (a : ℝ) (ha : 0 < a) (p : ℝ) : (a ^ p)⁻¹ = a ^ (-p) :=
  (Real.rpow_neg (le_of_lt ha) p).symm

private lemma qedra_rpow_pow (a : ℝ) (ha : 0 < a) (p : ℝ) (k : ℕ) : (a ^ p) ^ k = a ^ (p * (k : ℝ)) := by
  rw [← Real.rpow_natCast (a ^ p) k, ← Real.rpow_mul (le_of_lt ha) p (k : ℝ)]

-- qedra: обёртки HasDerivAt в лямбда-форме (для тела-цепочки по узлам).
-- Правила Mathlib дают point-free комбинации ((fun x => 1) * (f ∘ g)), а теорема печатает лямбду
-- ответа; сверка этих форм — whnf по всему терму. Обёртки над именованными функциями дают лямбду
-- сразу, и defeq раскрывает только Pi.instAdd/Pi.instMul.
private lemma qedra_add {a b : ℝ → ℝ} {a' b' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun y => a y + b y) (a' + b') x := ha.add hb
private lemma qedra_sub {a b : ℝ → ℝ} {a' b' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun y => a y - b y) (a' - b') x := ha.sub hb
private lemma qedra_mul {a b : ℝ → ℝ} {a' b' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun y => a y * b y) (a' * b x + a x * b') x := ha.mul hb
private lemma qedra_div {a b : ℝ → ℝ} {a' b' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) (hbx : b x ≠ 0) :
    HasDerivAt (fun y => a y / b y) ((a' * b x - a x * b') / b x ^ 2) x := ha.div hb hbx
private lemma qedra_pow {a : ℝ → ℝ} {a' x : ℝ} (ha : HasDerivAt a a' x) (n : ℕ) :
    HasDerivAt (fun y => a y ^ n) (↑n * a x ^ (n - 1) * a') x := ha.pow n

-- qedra: artanh и acosh через Real.log (производные — под форму CAS)
noncomputable def qedra_artanh (x : ℝ) : ℝ := (Real.log (1 + x) - Real.log (1 - x)) / 2

private lemma qedra_hasDerivAt_atanh (x : ℝ) (h1 : 1 + x ≠ 0) (h2 : 1 - x ≠ 0) :
    HasDerivAt qedra_artanh ((1 - x ^ 2)⁻¹) x := by
  have hA : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹) x := by
    have h := (Real.hasDerivAt_log h1).comp x ((hasDerivAt_id x).const_add (1 : ℝ))
    rw [show (Real.log ∘ (fun y : ℝ => 1 + y)) = (fun y : ℝ => Real.log (1 + y)) from rfl] at h
    rwa [mul_one] at h
  have hB : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - x)⁻¹) x := by
    have hd : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) x := (hasDerivAt_id x).const_sub 1
    have h := (Real.hasDerivAt_log h2).comp x hd
    rw [show (Real.log ∘ (fun y : ℝ => (1 : ℝ) - y)) = (fun y : ℝ => Real.log (1 - y)) from rfl] at h
    rwa [mul_neg, mul_one] at h
  have hx2 : (1 : ℝ) - x ^ 2 ≠ 0 := by
    rw [show (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) by ring]
    exact mul_ne_zero h2 h1
  have hs : HasDerivAt (fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / 2)
      (((1 + x)⁻¹ - (-(1 - x)⁻¹)) / 2) x := (hA.sub hB).div_const 2
  have hval : ((1 + x)⁻¹ - (-(1 - x)⁻¹)) / 2 = (1 - x ^ 2)⁻¹ := by
    field_simp
    ring
  rw [hval] at hs
  exact hs

noncomputable def qedra_acosh (x : ℝ) : ℝ := Real.log (x + Real.sqrt (x ^ 2 - 1))

private lemma qedra_hasDerivAt_acosh_raw (x : ℝ) (h : 1 < x) :
    HasDerivAt qedra_acosh ((Real.sqrt (x - 1) * Real.sqrt (x + 1))⁻¹) x := by
  have h1 : (0 : ℝ) < x - 1 := by linarith
  have h2 : (0 : ℝ) < x + 1 := by linarith
  have hsq : (0 : ℝ) < x ^ 2 - 1 := by nlinarith
  have hs : Real.sqrt (x ^ 2 - 1) = Real.sqrt (x - 1) * Real.sqrt (x + 1) := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, Real.sqrt_mul (le_of_lt h1)]
  have harg : x + Real.sqrt (x ^ 2 - 1) ≠ 0 := by
    have := Real.sqrt_nonneg (x ^ 2 - 1)
    linarith
  have hder : HasDerivAt (fun y : ℝ => y + Real.sqrt (y ^ 2 - 1))
      (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 1))) x := by
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hpoly : HasDerivAt (fun y : ℝ => y ^ 2 - 1) (2 * x) x := hp.sub_const 1
    exact (hasDerivAt_id x).add (hpoly.sqrt (ne_of_gt hsq))
  have hlog := hder.log harg
  have hval : (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 1))) / (x + Real.sqrt (x ^ 2 - 1))
      = (Real.sqrt (x - 1) * Real.sqrt (x + 1))⁻¹ := by
    rw [hs]
    have hs1 : Real.sqrt (x - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h1)
    have hs2 : Real.sqrt (x + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h2)
    have hsum : x + Real.sqrt (x - 1) * Real.sqrt (x + 1) ≠ 0 := by
      have h3 := Real.sqrt_nonneg (x - 1)
      have h4 := Real.sqrt_nonneg (x + 1)
      nlinarith
    field_simp
    try ring
  rw [hval] at hlog
  exact hlog

private lemma qedra_hasDerivAt_acosh (x : ℝ) (h : 1 < x) :
    HasDerivAt qedra_acosh
      (((((-1 : ℝ) + x) ^ ((1 : ℝ) / (2 : ℝ)))⁻¹) * ((((1 : ℝ) + x) ^ ((1 : ℝ) / (2 : ℝ)))⁻¹)) x := by
  have hc := qedra_hasDerivAt_acosh_raw x h
  convert hc using 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← mul_inv]
  ring

private lemma qedra_atanh_comp {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)
    (h1 : 1 + u x ≠ 0) (h2 : 1 - u x ≠ 0) :
    HasDerivAt (fun y => qedra_artanh (u y)) ((1 - u x ^ 2)⁻¹ * u') x := by
  have h := (qedra_hasDerivAt_atanh (u x) h1 h2).comp x hu
  rw [show (qedra_artanh ∘ u) = (fun y => qedra_artanh (u y)) from rfl] at h
  exact h

private lemma qedra_acosh_comp {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)
    (h : 1 < u x) :
    HasDerivAt (fun y => qedra_acosh (u y))
      ((Real.sqrt (u x - 1) * Real.sqrt (u x + 1))⁻¹ * u') x := by
  have h' := (qedra_hasDerivAt_acosh_raw (u x) h).comp x hu
  rw [show (qedra_acosh ∘ u) = (fun y => qedra_acosh (u y)) from rfl] at h'
  exact h'

-- qedra: пара условий atanh 1∓A/D ≠ 0 даёт (D−A)(D+A) = D²−A² ≠ 0 (nz-мост)
private lemma qedra_nz_pair {A D : ℝ} (hd : D ≠ 0) (h1 : 1 - A / D ≠ 0) (h2 : 1 + A / D ≠ 0) :
    D ^ 2 - A ^ 2 ≠ 0 := by
  rw [show D ^ 2 - A ^ 2 = (D - A) * (D + A) by ring]
  apply mul_ne_zero
  · intro h; apply h1; field_simp [hd]; linarith
  · intro h; apply h2; field_simp [hd]; linarith

-- qedra: integrate(1/(x^3 - x), x) -> -log(x) + 1/2*log(-1 + x) + 1/2*log(1 + x); conditions: []
theorem qedra_int_int_0009 (x : ℝ) (h1 : ((x ^ 3) - x) ≠ 0) (h2 : x ≠ 0) (h3 : ((-1 : ℝ) + x) ≠ 0) (h4 : ((1 : ℝ) + x) ≠ 0) :
    HasDerivAt (fun x : ℝ => (((-1 : ℝ) * Real.log (x)) + (((1 : ℝ) / (2 : ℝ)) * Real.log (((-1 : ℝ) + x))) + (((1 : ℝ) / (2 : ℝ)) * Real.log (((1 : ℝ) + x))))) (((1 : ℝ) / ((x ^ 3) - x))) x := by
  have hst1 : HasDerivAt (fun x : ℝ => Real.log (x)) ((1 / x)) x := by
    convert (Real.hasDerivAt_log (by simpa only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, id_eq, Function.comp_apply] using h2)) using 1
    all_goals first
      | (rfl)
      | (funext y; simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (ring)
      | (norm_num; ring)
  have hst2 : HasDerivAt (fun x : ℝ => Real.log (((-1 : ℝ) + x))) ((((0 : ℝ) + 1) / ((-1 : ℝ) + x))) x := by
    convert ((Real.hasDerivAt_log (by simpa only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, id_eq, Function.comp_apply] using h3))).comp x (((hasDerivAt_const (x := x) (c := (-1 : ℝ)))).add ((hasDerivAt_id x))) using 1
    all_goals first
      | (rfl)
      | (funext y; simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (ring)
      | (norm_num; ring)
  have hst3 : HasDerivAt (fun x : ℝ => (((1 : ℝ) / (2 : ℝ)) * Real.log (((-1 : ℝ) + x)))) ((((0 : ℝ) * Real.log (((-1 : ℝ) + x))) + (((1 : ℝ) / (2 : ℝ)) * (((0 : ℝ) + 1) / ((-1 : ℝ) + x))))) x := by
    convert ((hasDerivAt_const (x := x) (c := ((1 : ℝ) / (2 : ℝ))))).mul (hst2) using 1
    all_goals first
      | (rfl)
      | (funext y; simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (ring)
      | (norm_num; ring)
  have hst4 : HasDerivAt (fun x : ℝ => Real.log (((1 : ℝ) + x))) ((((0 : ℝ) + 1) / ((1 : ℝ) + x))) x := by
    convert ((Real.hasDerivAt_log (by simpa only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, id_eq, Function.comp_apply] using h4))).comp x (((hasDerivAt_const (x := x) (c := (1 : ℝ)))).add ((hasDerivAt_id x))) using 1
    all_goals first
      | (rfl)
      | (funext y; simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (ring)
      | (norm_num; ring)
  have hst5 : HasDerivAt (fun x : ℝ => (((1 : ℝ) / (2 : ℝ)) * Real.log (((1 : ℝ) + x)))) ((((0 : ℝ) * Real.log (((1 : ℝ) + x))) + (((1 : ℝ) / (2 : ℝ)) * (((0 : ℝ) + 1) / ((1 : ℝ) + x))))) x := by
    convert ((hasDerivAt_const (x := x) (c := ((1 : ℝ) / (2 : ℝ))))).mul (hst4) using 1
    all_goals first
      | (rfl)
      | (funext y; simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (ring)
      | (norm_num; ring)
  have hst6 : HasDerivAt (fun x : ℝ => (((-1 : ℝ) * Real.log (x)) + (((1 : ℝ) / (2 : ℝ)) * Real.log (((-1 : ℝ) + x))) + (((1 : ℝ) / (2 : ℝ)) * Real.log (((1 : ℝ) + x))))) ((((((0 : ℝ) * Real.log (x)) + ((-1 : ℝ) * (1 / x))) + (((0 : ℝ) * Real.log (((-1 : ℝ) + x))) + (((1 : ℝ) / (2 : ℝ)) * (((0 : ℝ) + 1) / ((-1 : ℝ) + x))))) + (((0 : ℝ) * Real.log (((1 : ℝ) + x))) + (((1 : ℝ) / (2 : ℝ)) * (((0 : ℝ) + 1) / ((1 : ℝ) + x)))))) x := by
    convert ((((hasDerivAt_const (x := x) (c := (-1 : ℝ)))).mul (hst1)).add (hst3)).add (hst5) using 1
    all_goals first
      | (rfl)
      | (funext y; simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply]; ring)
      | (ring)
      | (norm_num; ring)
  have h := hst6
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, id_eq, Function.comp_apply] at h
  change HasDerivAt (fun x : ℝ => (((-1 : ℝ) * Real.log (x)) + (((1 : ℝ) / (2 : ℝ)) * Real.log (((-1 : ℝ) + x))) + (((1 : ℝ) / (2 : ℝ)) * Real.log (((1 : ℝ) + x))))) _ x at h
  have hq_h1_h2 : (((-1 : ℝ) * (x ^ 2)) + (x ^ 4)) ≠ 0 := by
    rw [show (((-1 : ℝ) * (x ^ 2)) + (x ^ 4)) = (((x ^ 3) - x)) * (x) by ring]
    exact mul_ne_zero (by first | exact h1 | (intro hh; exact h1 (by linarith)))
      (by first | exact h2 | (intro hh; exact h2 (by linarith)))
  have hq_h1_h3 : (x + ((-1 : ℝ) * (x ^ 2)) + ((-1 : ℝ) * (x ^ 3)) + (x ^ 4)) ≠ 0 := by
    rw [show (x + ((-1 : ℝ) * (x ^ 2)) + ((-1 : ℝ) * (x ^ 3)) + (x ^ 4)) = (((x ^ 3) - x)) * (((-1 : ℝ) + x)) by ring]
    exact mul_ne_zero (by first | exact h1 | (intro hh; exact h1 (by linarith)))
      (by first | exact h3 | (intro hh; exact h3 (by linarith)))
  have hq_h1_h4 : (((-1 : ℝ) * x) + ((-1 : ℝ) * (x ^ 2)) + (x ^ 3) + (x ^ 4)) ≠ 0 := by
    rw [show (((-1 : ℝ) * x) + ((-1 : ℝ) * (x ^ 2)) + (x ^ 3) + (x ^ 4)) = (((x ^ 3) - x)) * (((1 : ℝ) + x)) by ring]
    exact mul_ne_zero (by first | exact h1 | (intro hh; exact h1 (by linarith)))
      (by first | exact h4 | (intro hh; exact h4 (by linarith)))
  have hq_h2_h3 : (((-1 : ℝ) * x) + (x ^ 2)) ≠ 0 := by
    rw [show (((-1 : ℝ) * x) + (x ^ 2)) = (x) * (((-1 : ℝ) + x)) by ring]
    exact mul_ne_zero (by first | exact h2 | (intro hh; exact h2 (by linarith)))
      (by first | exact h3 | (intro hh; exact h3 (by linarith)))
  have hq_h2_h4 : (x + (x ^ 2)) ≠ 0 := by
    rw [show (x + (x ^ 2)) = (x) * (((1 : ℝ) + x)) by ring]
    exact mul_ne_zero (by first | exact h2 | (intro hh; exact h2 (by linarith)))
      (by first | exact h4 | (intro hh; exact h4 (by linarith)))
  have hq_h3_h4 : ((-1 : ℝ) + (x ^ 2)) ≠ 0 := by
    rw [show ((-1 : ℝ) + (x ^ 2)) = (((-1 : ℝ) + x)) * (((1 : ℝ) + x)) by ring]
    exact mul_ne_zero (by first | exact h3 | (intro hh; exact h3 (by linarith)))
      (by first | exact h4 | (intro hh; exact h4 (by linarith)))
  have hp2_h1 : ((x ^ 2) + ((-2 : ℝ) * (x ^ 4)) + (x ^ 6)) ≠ 0 := by
    rw [show ((x ^ 2) + ((-2 : ℝ) * (x ^ 4)) + (x ^ 6)) = (((x ^ 3) - x)) ^ 2 by ring]
    exact pow_ne_zero 2 h1
  ring_nf at hp2_h1
  have hp2_h2 : (x ^ 2) ≠ 0 := by
    rw [show (x ^ 2) = (x) ^ 2 by ring]
    exact pow_ne_zero 2 h2
  ring_nf at hp2_h2
  have hp2_h3 : ((1 : ℝ) + ((-2 : ℝ) * x) + (x ^ 2)) ≠ 0 := by
    rw [show ((1 : ℝ) + ((-2 : ℝ) * x) + (x ^ 2)) = (((-1 : ℝ) + x)) ^ 2 by ring]
    exact pow_ne_zero 2 h3
  ring_nf at hp2_h3
  have hp2_h4 : ((1 : ℝ) + ((2 : ℝ) * x) + (x ^ 2)) ≠ 0 := by
    rw [show ((1 : ℝ) + ((2 : ℝ) * x) + (x ^ 2)) = (((1 : ℝ) + x)) ^ 2 by ring]
    exact pow_ne_zero 2 h4
  ring_nf at hp2_h4
  convert h using 1
  try simp only [id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.sub_apply, Pi.div_apply, Pi.inv_apply, Real.sqrt_eq_rpow]
  try ring_nf at *
  try have hs := Real.sin_sq_add_cos_sq x
  all_goals first
    | (ring; done)
    | (ring_nf; done)
    | (norm_num; done)
    | (field_simp (discharger := qedra_discharge); ring; done)
    | (field_simp (discharger := qedra_discharge); ring_nf; done)
    | (field_simp (discharger := qedra_discharge); done)
    | (field_simp (discharger := positivity); ring; done)
    | (field_simp [h1, h2, h3, h4]; ring_nf; done)
    | (field_simp; ring; done)
    | (field_simp; ring_nf; done)
    | (field_simp (discharger := nlinarith); ring; done)
-- vacuous-check: int_0009 (x = 2)
example : ∃ x : ℝ, (((x ^ 3) - x) ≠ 0) ∧ (x ≠ 0) ∧ (((-1 : ℝ) + x) ≠ 0) ∧ (((1 : ℝ) + x) ≠ 0) := by
  refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> first
    | (exact ne_of_gt (by positivity); done)
    | (exact ne_of_lt (by positivity); done)
    | (norm_num; done)
    | (positivity; done)
    | (norm_num; positivity; done)
    | (simp only [Real.log_neg_eq_log]; norm_num; positivity; done)
    | (exact Real.log_pos (by norm_num); done)
    | (exact Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num); done)
    | (constructor <;> norm_num; done)

