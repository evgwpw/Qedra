/-
Ядро Qedra: саундность нормализации (этап 1, `Sound`).

Модуль связывает вычислимые данные (`Poly`, `norm`, `checkEq`) с семантикой `AExpr.eval`:
`norm_sound` — нормальная форма имеет то же значение, `checkEq_sound` — «проверка вернула
`true`» влечёт равенство значений.

Значение монома — произведение «атом в целой степени» (`zpow`). Отрицательный показатель
означает деление, поэтому склейка показателей требует условия «у отрицательного показателя
атом ≠ 0» (`Mono.NegNZ`); для выражений без деления условие выполняется даром.
-/
import Qedra.Kernel.Norm

namespace Qedra.Kernel

namespace Mono

/-- Условие для отрицательных показателей: у каждого такого атома значение ≠ 0. -/
def NegNZ (ρ : ℕ → ℝ) (m : Mono) : Prop := ∀ p ∈ m, p.2 < 0 → p.1.eval ρ ≠ 0

end Mono

namespace Mono

variable {ρ : ℕ → ℝ}

/-- Значение пустого монома. -/
@[simp] theorem monoEval_nil : Poly.monoEval ρ ([] : Mono) = 1 := rfl

/-- Значение монома с головой. -/
@[simp] theorem monoEval_cons (p : AExpr × ℤ) (m : Mono) :
    Poly.monoEval ρ (p :: m) = (p.1.eval ρ) ^ p.2 * Poly.monoEval ρ m := rfl

/-- Склейка списка мономов: значение — произведение значений. -/
theorem monoEval_append (m n : Mono) :
    Poly.monoEval ρ (m ++ n) = Poly.monoEval ρ m * Poly.monoEval ρ n := by
  induction m with
  | nil => simp
  | cons p rest ih =>
      rw [List.cons_append, monoEval_cons, ih, monoEval_cons]
      ring

/-- Удаление нулевых показателей значения не меняет (`x ^ 0 = 1`). -/
theorem monoEval_prune (m : Mono) : Poly.monoEval ρ (Mono.prune m) = Poly.monoEval ρ m := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨a, k⟩ := p
      by_cases hk : k = 0
      · rw [Mono.prune, if_pos hk, hk, monoEval_cons, zpow_zero, one_mul]
        exact ih
      · rw [Mono.prune, if_neg hk, monoEval_cons, ih, monoEval_cons]

/-- Склейка показателей: если при отрицательном показателе атом ≠ 0, то `x ^ (m+n) = x^m * x^n`. -/
theorem zpow_add_of_neg {x : ℝ} {m n : ℤ} (hm : m < 0 → x ≠ 0) (hn : n < 0 → x ≠ 0) :
    x ^ (m + n) = x ^ m * x ^ n := by
  by_cases hx : x = 0
  · by_cases hmn : m + n = 0
    · have hm0 : m = 0 := by
        have h1 : 0 ≤ m := by
          by_contra h
          exact hm (by omega) hx
        have h2 : 0 ≤ n := by
          by_contra h
          exact hn (by omega) hx
        omega
      have hn0 : n = 0 := by omega
      exact zpow_add' (Or.inr (Or.inr ⟨hm0, hn0⟩))
    · exact zpow_add' (Or.inr (Or.inl hmn))
  · exact zpow_add' (Or.inl hx)

/-- Вставка показателя: значение умножается на «атом в степени». -/
theorem monoEval_insert (a : AExpr) (i : ℤ) : ∀ m : Mono,
    (∀ k, (a, k) ∈ m → k < 0 → a.eval ρ ≠ 0) → (i < 0 → a.eval ρ ≠ 0) →
    Poly.monoEval ρ (Mono.insert a i m) = Poly.monoEval ρ m * (a.eval ρ) ^ i := by
  intro m
  induction m with
  | nil => intro _ _; simp [Mono.insert]
  | cons p rest ih =>
      intro hm hi
      obtain ⟨b, k⟩ := p
      have hrest : ∀ k', (a, k') ∈ rest → k' < 0 → a.eval ρ ≠ 0 :=
        fun k' hk' => hm k' (List.mem_cons_of_mem _ hk')
      by_cases hab : a = b
      · have hba : b.eval ρ = a.eval ρ := by rw [← hab]
        have hk : k < 0 → a.eval ρ ≠ 0 := fun h => hm k (by rw [hab]; simp) h
        rw [Mono.insert, if_pos hab, monoEval_cons,
          zpow_add_of_neg (by rw [hba]; exact hk) (by rw [hba]; exact hi), monoEval_cons, hba]
        ring
      · by_cases hlt : AExpr.lt a b
        · rw [Mono.insert, if_neg hab, if_pos hlt, monoEval_cons, monoEval_cons]
          ring
        · rw [Mono.insert, if_neg hab, if_neg hlt, monoEval_cons, ih hrest hi, monoEval_cons]
          ring

/-- `NegNZ` сохраняется вставкой. -/
theorem NegNZ_insert {a : AExpr} {i : ℤ} : ∀ m : Mono, Mono.NegNZ ρ m →
    (i < 0 → a.eval ρ ≠ 0) → Mono.NegNZ ρ (Mono.insert a i m) := by
  intro m
  induction m with
  | nil =>
      intro _ hi p hp hneg
      have hp' : p = (a, i) := by simpa [Mono.insert] using hp
      subst hp'
      exact hi hneg
  | cons q rest ih =>
      intro hm hi p hp hneg
      obtain ⟨b, k⟩ := q
      rw [Mono.insert] at hp
      by_cases hab : a = b
      · have hba : b.eval ρ = a.eval ρ := by rw [← hab]
        rw [if_pos hab] at hp
        rcases List.mem_cons.1 hp with hp' | hp'
        · subst hp'
          by_cases hi0 : i < 0
          · simpa [hba] using hi hi0
          · push_neg at hi0
            have hk0 : k < 0 := by omega
            simpa [hba] using hm (b, k) (by simp) hk0
        · exact hm p (List.mem_cons_of_mem _ hp') hneg
      · by_cases hlt : AExpr.lt a b
        · rw [if_neg hab, if_pos hlt] at hp
          rcases List.mem_cons.1 hp with hp' | hp'
          · subst hp'
            exact hi hneg
          · exact hm p hp' hneg
        · rw [if_neg hab, if_neg hlt] at hp
          rcases List.mem_cons.1 hp with hp' | hp'
          · subst hp'
            exact hm (b, k) (by simp) hneg
          · exact ih (fun q hq => hm q (List.mem_cons_of_mem _ hq)) hi p hp' hneg

/-- `NegNZ` сохраняется свёрткой вставок. -/
theorem NegNZ_fold_insert : ∀ (n : Mono), Mono.NegNZ ρ n → ∀ acc : Mono, Mono.NegNZ ρ acc →
    Mono.NegNZ ρ (n.foldl (fun acc p => Mono.insert p.1 p.2 acc) acc) := by
  intro n
  induction n with
  | nil => intro _ acc hacc; exact hacc
  | cons p rest ih =>
      intro hn acc hacc
      obtain ⟨a, i⟩ := p
      have hn' : Mono.NegNZ ρ rest := fun q hq hneg => hn q (List.mem_cons_of_mem _ hq) hneg
      have hi : i < 0 → a.eval ρ ≠ 0 := fun hi => hn (a, i) (by simp) hi
      rw [List.foldl_cons]
      exact ih hn' _ (NegNZ_insert acc hacc hi)

/-- Свёртка вставок: значение — «накопитель × список». -/
theorem monoEval_fold_insert : ∀ (n : Mono), Mono.NegNZ ρ n → ∀ acc : Mono, Mono.NegNZ ρ acc →
    Poly.monoEval ρ (n.foldl (fun acc p => Mono.insert p.1 p.2 acc) acc)
      = Poly.monoEval ρ acc * Poly.monoEval ρ n := by
  intro n
  induction n with
  | nil => intro _ acc _; simp
  | cons p rest ih =>
      intro hn acc hacc
      obtain ⟨a, i⟩ := p
      have hn' : Mono.NegNZ ρ rest := fun q hq hneg => hn q (List.mem_cons_of_mem _ hq) hneg
      have hi : i < 0 → a.eval ρ ≠ 0 := fun hi => hn (a, i) (by simp) hi
      rw [List.foldl_cons,
        ih hn' (Mono.insert a i acc) (NegNZ_insert acc hacc hi), monoEval_insert a i acc
          (fun k hk => hacc (a, k) hk) hi,
        monoEval_cons]
      ring

/-- `NegNZ` сохраняется удалением нулевых показателей. -/
theorem NegNZ_prune : ∀ m : Mono, Mono.NegNZ ρ m → Mono.NegNZ ρ (Mono.prune m) := by
  intro m
  induction m with
  | nil =>
      intro _ p hp
      exact absurd hp (List.not_mem_nil (a := p))
  | cons s rest ih =>
      intro h p hp hneg
      obtain ⟨a, k⟩ := s
      by_cases hk : k = 0
      · rw [Mono.prune, if_pos hk] at hp
        exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) p hp hneg
      · rw [Mono.prune, if_neg hk] at hp
        rcases List.mem_cons.1 hp with hp' | hp'
        · subst hp'
          exact h (a, k) (by simp) hneg
        · exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) p hp' hneg

/-- Значение произведения мономов — произведение значений. -/
theorem monoEval_mul (m n : Mono) (hm : Mono.NegNZ ρ m) (hn : Mono.NegNZ ρ n) :
    Poly.monoEval ρ (Mono.mul m n) = Poly.monoEval ρ m * Poly.monoEval ρ n := by
  rw [Mono.mul, monoEval_prune, monoEval_fold_insert n hn m hm]

/-- `NegNZ` произведения мономов. -/
theorem NegNZ_mul (m n : Mono) (hm : Mono.NegNZ ρ m) (hn : Mono.NegNZ ρ n) :
    Mono.NegNZ ρ (Mono.mul m n) := by
  rw [Mono.mul]
  exact NegNZ_prune _ (NegNZ_fold_insert n hn m hm)

/-- Обратный моном: значение обратно значению монома. -/
theorem monoEval_monoInv (m : Mono) :
    Poly.monoEval ρ (Poly.monoInv m) = (Poly.monoEval ρ m)⁻¹ := by
  induction m with
  | nil => simp [Poly.monoInv]
  | cons p rest ih =>
      obtain ⟨a, k⟩ := p
      rw [show Poly.monoInv ((a, k) :: rest) = (a, -k) :: Poly.monoInv rest from rfl,
        monoEval_cons, ih, zpow_neg, monoEval_cons, mul_inv_rev]
      ring

/-- Обратный моном как список: пары с обратным показателем. -/
theorem mem_monoInv {a : AExpr} {j : ℤ} (m : Mono) :
    (a, j) ∈ Poly.monoInv m ↔ (a, -j) ∈ m := by
  constructor
  · intro h
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 h
    obtain ⟨b, k⟩ := p
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, hk⟩ := hpe
    have hjk : -j = k := by omega
    rw [hjk]
    exact hp
  · intro h
    exact List.mem_map.2 ⟨(a, -j), h, by simp⟩

/-- Если значение монома ≠ 0, то каждый атом с ненулевым показателем ≠ 0. -/
theorem atom_ne_zero_of_monoEval_ne_zero : ∀ m : Mono, Poly.monoEval ρ m ≠ 0 →
    ∀ {a : AExpr} {k : ℤ}, (a, k) ∈ m → k ≠ 0 → a.eval ρ ≠ 0 := by
  intro m
  induction m with
  | nil => intro _ a k hk; exact absurd hk (List.not_mem_nil (a := (a, k)))
  | cons p rest ih =>
      intro h a k hk hk0
      obtain ⟨b, j⟩ := p
      rw [monoEval_cons] at h
      have hbj : (b.eval ρ) ^ j * Poly.monoEval ρ rest ≠ 0 := h
      have hb : (b.eval ρ) ^ j ≠ 0 := (mul_ne_zero_iff.1 hbj).1
      have hrest : Poly.monoEval ρ rest ≠ 0 := (mul_ne_zero_iff.1 hbj).2
      rcases List.mem_cons.1 hk with hk | hk
      · obtain ⟨rfl, rfl⟩ := hk
        intro hb0
        exact hb (by rw [hb0, zero_zpow _ hk0])
      · exact ih hrest hk hk0

end Mono

namespace Poly

variable {ρ : ℕ → ℝ}

/-- Условие `NegNZ` на полиноме: все его мономы удовлетворяют `Mono.NegNZ`. -/
def NegNZ (ρ : ℕ → ℝ) (p : Poly) : Prop := ∀ t ∈ p, Mono.NegNZ ρ t.2

/-- Значение пустого полинома. -/
@[simp] theorem eval_nil : Poly.eval ρ ([] : Poly) = 0 := rfl

/-- Значение полинома с головой. -/
@[simp] theorem eval_cons (t : ℚ × Mono) (p : Poly) :
    Poly.eval ρ (t :: p) = (t.1 : ℝ) * Poly.monoEval ρ t.2 + Poly.eval ρ p := rfl

/-- Условие `NegNZ` пустого полинома. -/
theorem NegNZ_nil : Poly.NegNZ ρ ([] : Poly) := by
  intro t ht
  exact absurd ht (List.not_mem_nil (a := t))

/-- Склейка полиномов: значения складываются. -/
theorem eval_append (p q : Poly) : Poly.eval ρ (p ++ q) = Poly.eval ρ p + Poly.eval ρ q := by
  induction p with
  | nil => simp
  | cons t rest ih =>
      rw [List.cons_append, eval_cons, eval_cons, ih]
      ring

/-- Удаление нулевых коэффициентов значения не меняет. -/
theorem eval_prune : ∀ p : Poly, Poly.eval ρ (Poly.prune p) = Poly.eval ρ p := by
  intro p
  induction p with
  | nil => rfl
  | cons t rest ih =>
      obtain ⟨c, m⟩ := t
      by_cases hc : c = 0
      · rw [Poly.prune, if_pos hc, hc, eval_cons]
        simpa using ih
      · rw [Poly.prune, if_neg hc, eval_cons, ih, eval_cons]

/-- Добавление терма к полиному прибавляет его значение. -/
theorem eval_addTerm (t : ℚ × Mono) : ∀ acc : Poly,
    Poly.eval ρ (Poly.addTerm t acc) = (t.1 : ℝ) * Poly.monoEval ρ t.2 + Poly.eval ρ acc := by
  obtain ⟨q, mt⟩ := t
  intro acc
  induction acc with
  | nil =>
      simp [Poly.addTerm, eval_cons]
  | cons s rest ih =>
      obtain ⟨c, m⟩ := s
      by_cases h : m = mt
      · subst h
        rw [Poly.addTerm, if_pos rfl, eval_cons, eval_cons]
        push_cast
        ring
      · rw [Poly.addTerm, if_neg h, eval_cons, ih, eval_cons]
        ring

/-- Свёртка добавления термов: значение — сумма значений. -/
theorem eval_fold_addTerm : ∀ (p : Poly), ∀ acc : Poly,
    Poly.eval ρ (p.foldl (fun acc t => Poly.addTerm t acc) acc)
      = Poly.eval ρ p + Poly.eval ρ acc := by
  intro p
  induction p with
  | nil => intro acc; simp
  | cons t rest ih =>
      intro acc
      rw [List.foldl_cons, ih, eval_addTerm, eval_cons]
      ring

/-- Значение суммы полиномов — сумма значений. -/
theorem eval_add (p q : Poly) : Poly.eval ρ (Poly.add p q) = Poly.eval ρ p + Poly.eval ρ q := by
  rw [Poly.add, eval_prune, eval_fold_addTerm]

/-- Умножение на коэффициент умножает значение. -/
theorem eval_scale (c : ℚ) : ∀ p : Poly,
    Poly.eval ρ (Poly.scale c p) = (c : ℝ) * Poly.eval ρ p := by
  intro p
  induction p with
  | nil => simp [Poly.scale]
  | cons s rest ih =>
      obtain ⟨a, m⟩ := s
      by_cases h : c * a = 0
      · have hca : (c : ℝ) * (a : ℝ) = 0 := by
          have h0 : ((c * a : ℚ) : ℝ) = 0 := by rw [h]; norm_num
          simpa using h0
        rw [Poly.scale, if_pos h, ih, eval_cons,
          show (c : ℝ) * ((a : ℝ) * Poly.monoEval ρ m + Poly.eval ρ rest)
            = (c : ℝ) * Poly.eval ρ rest from by
            rw [mul_add, ← mul_assoc, hca, zero_mul, zero_add]]
      · rw [Poly.scale, if_neg h, eval_cons, ih, eval_cons]
        push_cast
        ring

/-- Значение единицы. -/
theorem eval_one : Poly.eval ρ Poly.one = 1 := by
  rw [Poly.one, eval_cons, eval_nil, Mono.monoEval_nil]
  simp

/-- Умножение полинома на терм: значение — «коэффициент × моном × значение». -/
theorem eval_fold_mulTerm (t : ℚ × Mono) (hmono : Mono.NegNZ ρ t.2) :
    ∀ (q : Poly), Poly.NegNZ ρ q → ∀ acc : Poly,
      Poly.eval ρ (q.foldl (fun acc s => Poly.addTerm (t.1 * s.1, Mono.mul t.2 s.2) acc) acc)
        = (t.1 : ℝ) * Poly.monoEval ρ t.2 * Poly.eval ρ q + Poly.eval ρ acc := by
  intro q
  induction q with
  | nil => intro _ acc; simp
  | cons s rest ih =>
      intro hq acc
      obtain ⟨c, m⟩ := s
      have hm : Mono.NegNZ ρ m := hq (c, m) (by simp)
      have hrest : Poly.NegNZ ρ rest := fun u hu => hq u (List.mem_cons_of_mem _ hu)
      rw [List.foldl_cons, ih hrest, eval_addTerm, Mono.monoEval_mul t.2 m hmono hm, eval_cons]
      push_cast
      ring

/-- Значение `mulTerm`. -/
theorem eval_mulTerm (t : ℚ × Mono) (q : Poly) (hmono : Mono.NegNZ ρ t.2)
    (hq : Poly.NegNZ ρ q) :
    Poly.eval ρ (Poly.mulTerm t q) = (t.1 : ℝ) * Poly.monoEval ρ t.2 * Poly.eval ρ q := by
  rw [Poly.mulTerm, eval_fold_mulTerm t hmono q hq [], eval_nil, add_zero]

/-- Свёртка произведения: значение — «значение p × значение q». -/
theorem eval_fold_mul : ∀ (p : Poly), Poly.NegNZ ρ p → ∀ (q : Poly), Poly.NegNZ ρ q →
    ∀ acc : Poly,
      Poly.eval ρ (p.foldl (fun acc t => Poly.add (Poly.mulTerm t q) acc) acc)
        = Poly.eval ρ p * Poly.eval ρ q + Poly.eval ρ acc := by
  intro p
  induction p with
  | nil => intro _ q _ acc; simp
  | cons t rest ih =>
      intro hp q hq acc
      have ht : Mono.NegNZ ρ t.2 := hp t (by simp)
      have hrest : Poly.NegNZ ρ rest := fun u hu => hp u (List.mem_cons_of_mem _ hu)
      rw [List.foldl_cons, ih hrest q hq, eval_add, eval_mulTerm t q ht hq, eval_cons]
      ring

/-- Значение произведения полиномов — произведение значений. -/
theorem eval_mul (p q : Poly) (hp : Poly.NegNZ ρ p) (hq : Poly.NegNZ ρ q) :
    Poly.eval ρ (Poly.mul p q) = Poly.eval ρ p * Poly.eval ρ q := by
  rw [Poly.mul, eval_fold_mul p hp q hq [], eval_nil, add_zero]

/-- `NegNZ` у результата добавления терма. -/
theorem NegNZ_addTerm {t : ℚ × Mono} (ht : Mono.NegNZ ρ t.2) :
    ∀ acc : Poly, Poly.NegNZ ρ acc → Poly.NegNZ ρ (Poly.addTerm t acc) := by
  intro acc
  induction acc with
  | nil =>
      intro _ p hp
      have hp' : p = t := by simpa [Poly.addTerm] using hp
      subst hp'
      exact ht
  | cons s rest ih =>
      intro ha p hp
      obtain ⟨c, m⟩ := s
      by_cases h : m = t.2
      · rw [Poly.addTerm, if_pos h] at hp
        rcases List.mem_cons.1 hp with hp' | hp'
        · subst hp'
          exact ha (c, m) (by simp)
        · exact ha p (List.mem_cons_of_mem _ hp')
      · rw [Poly.addTerm, if_neg h] at hp
        rcases List.mem_cons.1 hp with hp' | hp'
        · subst hp'
          exact ha (c, m) (by simp)
        · exact ih (fun u hu => ha u (List.mem_cons_of_mem _ hu)) p hp'

/-- `NegNZ` у свёртки добавления термов. -/
theorem NegNZ_fold_addTerm : ∀ (p : Poly), Poly.NegNZ ρ p → ∀ acc : Poly, Poly.NegNZ ρ acc →
    Poly.NegNZ ρ (p.foldl (fun acc t => Poly.addTerm t acc) acc) := by
  intro p
  induction p with
  | nil => intro _ acc hacc; exact hacc
  | cons t rest ih =>
      intro hp acc hacc
      have ht : Mono.NegNZ ρ t.2 := hp t (by simp)
      have hrest : Poly.NegNZ ρ rest := fun u hu => hp u (List.mem_cons_of_mem _ hu)
      rw [List.foldl_cons]
      exact ih hrest _ (NegNZ_addTerm ht acc hacc)

/-- `NegNZ` сохраняется удалением нулевых коэффициентов. -/
theorem NegNZ_prune : ∀ p : Poly, Poly.NegNZ ρ p → Poly.NegNZ ρ (Poly.prune p) := by
  intro p
  induction p with
  | nil =>
      intro _ t ht
      exact absurd ht (List.not_mem_nil (a := t))
  | cons s rest ih =>
      intro h t ht
      obtain ⟨c, m⟩ := s
      by_cases hc : c = 0
      · rw [Poly.prune, if_pos hc] at ht
        exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) t ht
      · rw [Poly.prune, if_neg hc] at ht
        rcases List.mem_cons.1 ht with ht' | ht'
        · subst ht'
          exact h (c, m) (by simp)
        · exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) t ht'

/-- `NegNZ` суммы полиномов. -/
theorem NegNZ_add (p q : Poly) (hp : Poly.NegNZ ρ p) (hq : Poly.NegNZ ρ q) :
    Poly.NegNZ ρ (Poly.add p q) := by
  rw [Poly.add]
  exact NegNZ_prune _ (NegNZ_fold_addTerm p hp q hq)

/-- `NegNZ` умножения на коэффициент. -/
theorem NegNZ_scale (c : ℚ) : ∀ p : Poly, Poly.NegNZ ρ p → Poly.NegNZ ρ (Poly.scale c p) := by
  intro p
  induction p with
  | nil =>
      intro _
      exact fun t ht => absurd ht (List.not_mem_nil (a := t))
  | cons s rest ih =>
      intro hp t ht
      obtain ⟨a, m⟩ := s
      by_cases h : c * a = 0
      · rw [Poly.scale, if_pos h] at ht
        exact ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)) t ht
      · rw [Poly.scale, if_neg h] at ht
        rcases List.mem_cons.1 ht with ht' | ht'
        · subst ht'
          exact hp (a, m) (by simp)
        · exact ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)) t ht'

/-- `NegNZ` у `mulTerm`. -/
theorem NegNZ_mulTerm (t : ℚ × Mono) (q : Poly) (ht : Mono.NegNZ ρ t.2)
    (hq : Poly.NegNZ ρ q) : Poly.NegNZ ρ (Poly.mulTerm t q) := by
  rw [Poly.mulTerm]
  suffices h : ∀ (q : Poly), Poly.NegNZ ρ q → ∀ acc : Poly, Poly.NegNZ ρ acc →
      Poly.NegNZ ρ (q.foldl (fun acc s => Poly.addTerm (t.1 * s.1, Mono.mul t.2 s.2) acc) acc) by
    exact h q hq [] NegNZ_nil
  intro q
  induction q with
  | nil => intro _ acc hacc; exact hacc
  | cons s rest ih =>
      intro hq' acc hacc
      obtain ⟨c, m⟩ := s
      have hm : Mono.NegNZ ρ m := hq' (c, m) (by simp)
      have hrest : Poly.NegNZ ρ rest := fun u hu => hq' u (List.mem_cons_of_mem _ hu)
      rw [List.foldl_cons]
      exact ih hrest _ (NegNZ_addTerm (Mono.NegNZ_mul t.2 m ht hm) acc hacc)

/-- `NegNZ` произведения полиномов. -/
theorem NegNZ_mul (p q : Poly) (hp : Poly.NegNZ ρ p) (hq : Poly.NegNZ ρ q) :
    Poly.NegNZ ρ (Poly.mul p q) := by
  rw [Poly.mul]
  suffices h : ∀ (p : Poly), Poly.NegNZ ρ p → ∀ acc : Poly, Poly.NegNZ ρ acc →
      Poly.NegNZ ρ (p.foldl (fun acc t => Poly.add (Poly.mulTerm t q) acc) acc) by
    exact h p hp [] NegNZ_nil
  intro p
  induction p with
  | nil => intro _ acc hacc; exact hacc
  | cons t rest ih =>
      intro hp' acc hacc
      have ht : Mono.NegNZ ρ t.2 := hp' t (by simp)
      have hrest : Poly.NegNZ ρ rest := fun u hu => hp' u (List.mem_cons_of_mem _ hu)
      rw [List.foldl_cons]
      exact ih hrest _ (NegNZ_add _ _ (NegNZ_mulTerm t q ht hq) hacc)

/-- `NegNZ` единицы. -/
theorem NegNZ_one : Poly.NegNZ ρ Poly.one := by
  intro t ht
  have ht' : t = (1, ([] : Mono)) := by simpa [Poly.one] using ht
  subst ht'
  intro p hp
  exact absurd (show p ∈ ([] : Mono) from hp) (List.not_mem_nil (a := p))

/-- `NegNZ` степени. -/
theorem NegNZ_powNat (p : Poly) (hp : Poly.NegNZ ρ p) :
    ∀ n : ℕ, Poly.NegNZ ρ (Poly.powNat p n) := by
  intro n
  induction n with
  | zero => rw [Poly.powNat]; exact NegNZ_one
  | succ k ih => rw [Poly.powNat]; exact NegNZ_mul p _ hp ih

/-- Значение степени. -/
theorem eval_powNat (p : Poly) (hp : Poly.NegNZ ρ p) :
    ∀ n : ℕ, Poly.eval ρ (Poly.powNat p n) = (Poly.eval ρ p) ^ n := by
  intro n
  induction n with
  | zero => rw [Poly.powNat, eval_one, pow_zero]
  | succ k ih =>
      rw [Poly.powNat, eval_mul p _ hp (NegNZ_powNat p hp k), ih, pow_succ']

/-! ### Сравнение нормальных форм: `eq` влечёт равенство значений -/

/-- `eqAux` означает: каждый терм полинома `a` встречен в `b` столько же раз. -/
theorem eqAux_spec (a b : Poly) (h : Poly.eqAux a b = true) :
    ∀ t ∈ a, List.count t a = List.count t b := by
  intro t ht
  have h' := List.all_eq_true.1 h
  have hm : (List.count t b == List.count t a) ∈
      a.map (fun t => List.count t b == List.count t a) :=
    List.mem_map.2 ⟨t, ht, rfl⟩
  have h2 := h' _ hm
  have h2' : List.count t b = List.count t a := by simpa using h2
  exact h2'.symm

/-- Равные нормальные формы имеют одинаковые счётчики термов. -/
theorem count_eq_of_eq {p q : Poly} (h : Poly.eq p q = true) :
    ∀ t, List.count t p = List.count t q := by
  have h2 : Poly.eqAux p q = true := by
    have h' := h
    rw [Poly.eq, Bool.and_eq_true, Bool.and_eq_true] at h'
    exact h'.1.2
  have h3 : Poly.eqAux q p = true := by
    have h' := h
    rw [Poly.eq, Bool.and_eq_true, Bool.and_eq_true] at h'
    exact h'.2
  intro t
  by_cases hp : t ∈ p
  · exact eqAux_spec p q h2 t hp
  · by_cases hq : t ∈ q
    · exact (eqAux_spec q p h3 t hq).symm
    · rw [List.count_eq_zero_of_not_mem hp, List.count_eq_zero_of_not_mem hq]

/-- Перестановка термов не меняет значение. -/
theorem eval_perm {p q : Poly} (h : List.Perm p q) : Poly.eval ρ p = Poly.eval ρ q := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [eval_cons, eval_cons, ih]
  | swap x y l => rw [eval_cons, eval_cons, eval_cons, eval_cons]; ring
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- `eq` влечёт равенство значений нормальных форм. -/
theorem eval_eq_of_eq {p q : Poly} (h : Poly.eq p q = true) :
    Poly.eval ρ p = Poly.eval ρ q := by
  apply eval_perm
  rw [List.perm_iff_count]
  exact count_eq_of_eq h

/-- Спецификация `inv?`: обратный полином — единственный терм с ненулевым коэффициентом. -/
theorem inv?_spec {p ib : Poly} (h : Poly.inv? p = some ib) :
    ∃ c m, p.prune = [(c, m)] ∧ c ≠ 0 ∧ ib = [((1 : ℚ) / c, Poly.monoInv m)] := by
  cases hpr : p.prune with
  | nil =>
      have h' : (none : Option Poly) = some ib := by simpa [Poly.inv?, hpr] using h
      exact absurd h' (by simp)
  | cons t rest =>
      obtain ⟨c, m⟩ := t
      cases rest with
      | nil =>
          have h' : (if c = 0 then (none : Option Poly)
              else some [((1 : ℚ) / c, Poly.monoInv m)]) = some ib := by
            simpa [Poly.inv?, hpr] using h
          by_cases hc : c = 0
          · rw [if_pos hc] at h'
            exact absurd h' (by simp)
          · rw [if_neg hc] at h'
            obtain rfl := Option.some.inj h'
            exact ⟨c, m, rfl, hc, rfl⟩
      | cons t2 rest2 =>
          have h' : (none : Option Poly) = some ib := by simpa [Poly.inv?, hpr] using h
          exact absurd h' (by simp)

/-- `NegNZ` разности полиномов. -/
theorem NegNZ_sub (p q : Poly) (hp : Poly.NegNZ ρ p) (hq : Poly.NegNZ ρ q) :
    Poly.NegNZ ρ (Poly.sub p q) := by
  rw [Poly.sub]
  exact NegNZ_add p _ hp (NegNZ_scale (-1) _ hq)

/-- Значение разности полиномов — разность значений. -/
theorem eval_sub (p q : Poly) : Poly.eval ρ (Poly.sub p q) = Poly.eval ρ p - Poly.eval ρ q := by
  rw [Poly.sub, eval_add, eval_scale]
  push_cast
  ring

/-- Нулевой полином имеет нулевое значение. -/
theorem eval_of_isZero {p : Poly} (h : Poly.isZero p = true) : Poly.eval ρ p = 0 := by
  rw [Poly.isZero] at h
  have h' : Poly.prune p = [] := by
    simpa using h
  rw [← Poly.eval_prune p, h']
  rfl

/-- Канонизация полинома не меняет значения. -/
theorem eval_canon (p : Poly) (hp : Poly.NegNZ ρ p) :
    Poly.eval ρ (Poly.canon p) = Poly.eval ρ p := by
  rw [Poly.canon, Poly.eval_mul _ _ NegNZ_one hp, Poly.eval_one, one_mul]

/-- `NegNZ` сохраняется канонизацией. -/
theorem NegNZ_canon (p : Poly) (hp : Poly.NegNZ ρ p) : Poly.NegNZ ρ (Poly.canon p) := by
  rw [Poly.canon]
  exact NegNZ_mul _ _ NegNZ_one hp

end Poly

namespace AExpr

/-- `mkAdd` сохраняет значение (перестановка слагаемых — по коммутативности). -/
@[simp] theorem eval_mkAdd (a b : AExpr) (ρ : ℕ → ℝ) :
    (mkAdd a b).eval ρ = a.eval ρ + b.eval ρ := by
  unfold mkAdd
  split
  · simp [AExpr.eval]
  · simp [AExpr.eval]
  · simp [AExpr.eval]
  · by_cases h : AExpr.lt b a
    · simp [h, AExpr.eval, add_comm]
    · simp [h, AExpr.eval]

/-- `mkSub` сохраняет значение. -/
@[simp] theorem eval_mkSub (a b : AExpr) (ρ : ℕ → ℝ) :
    (mkSub a b).eval ρ = a.eval ρ - b.eval ρ := by
  unfold mkSub
  split <;> simp [AExpr.eval]

/-- `mkMul` сохраняет значение (перестановка множителей — по коммутативности). -/
@[simp] theorem eval_mkMul (a b : AExpr) (ρ : ℕ → ℝ) :
    (mkMul a b).eval ρ = a.eval ρ * b.eval ρ := by
  unfold mkMul
  split
  · simp [AExpr.eval]
  · simp [AExpr.eval]
  · simp [AExpr.eval]
  · simp [AExpr.eval]
  · simp [AExpr.eval]
  · unfold mkDiv
    split
    · simp [AExpr.eval]
    · simp [AExpr.eval, div_eq_mul_inv]
  · unfold mkDiv
    split
    · simp [AExpr.eval]
    · simp [AExpr.eval, div_eq_mul_inv, mul_comm]
  · by_cases h : AExpr.lt b a
    · simp [h, AExpr.eval, mul_comm]
    · simp [h, AExpr.eval]

/-- `mkDiv` сохраняет значение. -/
@[simp] theorem eval_mkDiv (a b : AExpr) (ρ : ℕ → ℝ) :
    (mkDiv a b).eval ρ = a.eval ρ / b.eval ρ := by
  unfold mkDiv
  split <;> simp [AExpr.eval]

/-- `mkPow` сохраняет значение. -/
@[simp] theorem eval_mkPow (a : AExpr) (n : ℕ) (ρ : ℕ → ℝ) :
    (mkPow a n).eval ρ = (a.eval ρ) ^ n := by
  unfold mkPow
  by_cases h0 : n = 0
  · subst h0; simp [AExpr.eval]
  · by_cases h1 : n = 1
    · subst h1; simp [h0, AExpr.eval]
    · simp only [h0, h1, ↓reduceIte]
      split <;> simp [AExpr.eval, pow_mul]

/-- Канонизация выражения не меняет значения. -/
@[simp] theorem eval_canon (e : AExpr) (ρ : ℕ → ℝ) : (canon e).eval ρ = e.eval ρ := by
  induction e with
  | lit q => simp [canon]
  | pi => simp [canon]
  | var i => simp [canon]
  | add a b iha ihb => simp [canon, AExpr.eval, iha, ihb]
  | sub a b iha ihb => simp [canon, AExpr.eval, iha, ihb]
  | mul a b iha ihb => simp [canon, AExpr.eval, iha, ihb]
  | div a b iha ihb => simp [canon, AExpr.eval, iha, ihb]
  | powNat a n iha => simp [canon, AExpr.eval, iha]
  | sqrt a iha => simp [canon, AExpr.eval, iha]
  | exp a iha => simp [canon, AExpr.eval, iha]
  | log a iha => simp [canon, AExpr.eval, iha]
  | sin a iha => simp [canon, AExpr.eval, iha]
  | cos a iha => simp [canon, AExpr.eval, iha]
  | atan a iha => simp [canon, AExpr.eval, iha]
  | asin a iha => simp [canon, AExpr.eval, iha]
  | acos a iha => simp [canon, AExpr.eval, iha]
  | ellipticF a k iha => simp [canon, AExpr.eval, iha]
  | erfi a iha => simp [canon, AExpr.eval, iha]
  | rpow a q iha =>
      by_cases h : q * 2 = 1
      · have hq : (q : ℝ) = 1 / 2 := by
          have h2 : (q : ℝ) * 2 = 1 := by exact_mod_cast h
          linarith
        simp [canon, h, AExpr.eval, iha, hq, Real.sqrt_eq_rpow]
      · simp [canon, h, AExpr.eval, iha]

end AExpr

/-! ### Свёртка экспоненты (шаг LEAN.EXPADD)

`(exp u)^k = exp (k·u)` при любом целом `k`: экспонента не равна нулю, поэтому работает и `zpow`.
Без этой свёртки `Poly.mul` склеивает `exp u · exp u` в моно́м `(exp u, 2)`, а печать того же
произведения даёт атом `exp (2u)`, и формы расходятся. Свёртка применяется в конце проверок. -/

variable {ρ : ℕ → ℝ}

/-- `(exp u)^k = exp (k·u)` для целого `k`. -/
theorem exp_zpow (u : ℝ) (k : ℤ) : Real.exp u ^ k = Real.exp ((k : ℝ) * u) := by
  rcases k with n | n
  · rw [Int.ofNat_eq_coe, zpow_natCast, ← Real.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  · rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1 <;> push_cast <;> ring

/-- Значение суммы показателей: для монома из одних `exp`-атомов
`exp (Σ kᵢ·uᵢ) = ∏ (exp uᵢ)^kᵢ`. -/
theorem exp_eval_expSum (m : Mono) :
    ∀ (h : ∀ p ∈ m, ∃ u, p.1 = AExpr.exp u),
      Real.exp ((Poly.expSum m).eval ρ) = Poly.monoEval ρ m := by
  induction m with
  | nil =>
      intro _
      simp [Poly.expSum, Mono.monoEval_nil, AExpr.eval]
  | cons t ts ih =>
      intro h
      obtain ⟨s, k⟩ := t
      obtain ⟨u, hs⟩ := h (s, k) (List.mem_cons_self ..)
      subst hs
      have hts : ∀ p ∈ ts, ∃ u, p.1 = AExpr.exp u := fun p hp => h p (List.mem_cons_of_mem _ hp)
      show Real.exp ((Poly.expSum ((AExpr.exp u, k) :: ts)).eval ρ)
        = Poly.monoEval ρ ((AExpr.exp u, k) :: ts)
      rw [show Poly.expSum ((AExpr.exp u, k) :: ts)
          = AExpr.mkAdd (AExpr.mkMul (.lit (k : ℚ)) u) (Poly.expSum ts) from rfl]
      rw [Mono.monoEval_cons]
      simp only [AExpr.eval_mkAdd, AExpr.eval_mkMul, AExpr.eval]
      push_cast
      rw [Real.exp_add, exp_zpow, ih hts]

/-- Инвариант `splitExp`: первый компонент состоит только из `exp`-атомов,
второй — подмножество исходного монома. -/
theorem splitExp_spec (m : Mono) :
    (∀ p ∈ (Poly.splitExp m).1, ∃ u, p.1 = AExpr.exp u) ∧
      (∀ p ∈ (Poly.splitExp m).2, p ∈ m) := by
  induction m with
  | nil =>
      constructor <;> intro p hp <;> simp [Poly.splitExp] at hp
  | cons t ts ih =>
      obtain ⟨s, k⟩ := t
      simp only [Poly.splitExp]
      by_cases hk : k = 0
      · rw [if_pos hk]
        exact ⟨fun p hp => ih.1 p hp, fun p hp => List.mem_cons_of_mem _ (ih.2 p hp)⟩
      · rw [if_neg hk]
        cases s with
        | exp u =>
            constructor
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact ⟨u, rfl⟩
              · exact ih.1 p h
            · intro p hp
              exact List.mem_cons_of_mem _ (ih.2 p hp)
        | lit _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | pi =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | var _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | add _ _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | sub _ _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | mul _ _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | div _ _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | powNat _ _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | sqrt _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | log _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | sin _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | cos _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | atan _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | asin _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | acos _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | ellipticF _ _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | erfi _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)
        | rpow _ _ =>
            constructor
            · intro p hp
              exact ih.1 p hp
            · intro p hp
              rcases List.mem_cons.1 hp with h | h
              · rw [h]
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih.2 p h)

/-- Значение монома — произведение значений exp-части и остальных множителей. -/
theorem monoEval_splitExp (m : Mono) :
    Poly.monoEval ρ m
      = Poly.monoEval ρ (Poly.splitExp m).1 * Poly.monoEval ρ (Poly.splitExp m).2 := by
  induction m with
  | nil => simp [Poly.splitExp, Mono.monoEval_nil]
  | cons t ts ih =>
      obtain ⟨s, k⟩ := t
      simp only [Poly.splitExp]
      by_cases hk : k = 0
      · rw [if_pos hk, Mono.monoEval_cons, hk, zpow_zero, one_mul]
        exact ih
      · rw [if_neg hk]
        cases s <;> (simp only [Mono.monoEval_cons, ih]; ring)

/-- Свёртка монома не меняет его значения. -/
theorem monoEval_foldMono (m : Mono) :
    Poly.monoEval ρ (Poly.foldMono m) = Poly.monoEval ρ m := by
  unfold Poly.foldMono
  rcases hsp : Poly.splitExp m with ⟨e, o⟩
  have h1 : (Poly.splitExp m).1 = e := by rw [hsp]
  have h2 : (Poly.splitExp m).2 = o := by rw [hsp]
  have hsplit : Poly.monoEval ρ m = Poly.monoEval ρ e * Poly.monoEval ρ o := by
    have h := monoEval_splitExp (ρ := ρ) m
    rw [h1, h2] at h
    exact h
  cases e with
  | nil =>
      show Poly.monoEval ρ o = Poly.monoEval ρ m
      rw [hsplit, Mono.monoEval_nil, one_mul]
  | cons p ps =>
      have hall : ∀ q ∈ p :: ps, ∃ u, q.1 = AExpr.exp u := by
        intro q hq
        exact splitExp_spec m |>.1 q (by rw [h1]; exact hq)
      show Poly.monoEval ρ (((AExpr.exp (Poly.expSum (p :: ps)), (1 : ℤ)) : AExpr × ℤ) :: o)
        = Poly.monoEval ρ m
      rw [Mono.monoEval_cons, zpow_one]
      simp only [AExpr.eval]
      rw [exp_eval_expSum (p :: ps) hall, hsplit]

/-- Свёртка полинома не меняет его значения. -/
theorem eval_foldPoly (p : Poly) : Poly.eval ρ (Poly.foldPoly p) = Poly.eval ρ p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨c, m⟩ := t
      show Poly.eval ρ ((c, Poly.foldMono m) :: Poly.foldPoly ts) = Poly.eval ρ ((c, m) :: ts)
      rw [Poly.eval_cons, Poly.eval_cons, monoEval_foldMono, ih]

/-- Свёртка сохраняет `NegNZ`: у свёрнутого exp-атома показатель 1, остальные атомы — из исходного
монома с прежними показателями. -/
theorem NegNZ_foldMono (m : Mono) (hm : Mono.NegNZ ρ m) : Mono.NegNZ ρ (Poly.foldMono m) := by
  unfold Poly.foldMono
  rcases hsp : Poly.splitExp m with ⟨e, o⟩
  have h2 : (Poly.splitExp m).2 = o := by rw [hsp]
  have hmem : ∀ q ∈ o, q ∈ m := by
    intro q hq
    exact splitExp_spec m |>.2 q (by rw [h2]; exact hq)
  cases e with
  | nil =>
      intro q hq hneg
      exact hm q (hmem q hq) hneg
  | cons p ps =>
      intro q hq hneg
      rcases List.mem_cons.1 hq with hq' | hq'
      · rw [hq']
        exact fun h => Real.exp_ne_zero _ h
      · exact hm q (hmem q hq') hneg

/-- Свёртка полинома сохраняет `NegNZ`. -/
theorem NegNZ_foldPoly (p : Poly) (hp : Poly.NegNZ ρ p) : Poly.NegNZ ρ (Poly.foldPoly p) := by
  induction p with
  | nil =>
      intro q hq
      exact absurd hq (by simp [Poly.foldPoly])
  | cons t ts ih =>
      obtain ⟨c, m⟩ := t
      have hts : Poly.NegNZ ρ ts := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      have hm : Mono.NegNZ ρ m := hp (c, m) (List.mem_cons_self ..)
      show Poly.NegNZ ρ ((c, Poly.foldMono m) :: Poly.foldPoly ts)
      intro q hq
      rcases List.mem_cons.1 hq with hq' | hq'
      · rw [hq']; exact NegNZ_foldMono m hm
      · exact ih hts q hq'

/-- Саундность нормализации: нормальная форма имеет то же значение, а все её
отрицательные показатели стоят при ненулевых атомах. -/
theorem norm_sound (e : AExpr) :
    ∀ ρ : ℕ → ℝ, NormConds ρ e →
      Poly.NegNZ ρ (norm e) ∧ Poly.eval ρ (norm e) = e.eval ρ := by
  induction e with
  | lit q =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp
        have ht' : t = (q, ([] : Mono)) := by simpa [norm] using ht
        subst ht'
        exact absurd (show p ∈ ([] : Mono) from hp) (List.not_mem_nil (a := p))
      · change Poly.eval ρ [(q, ([] : Mono))] = (q : ℝ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_nil]
        ring
  | var i =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.var i, 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.var i, (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.var i, 1)])] = ρ i
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | pi =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.pi, 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.pi, (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.pi, 1)])] = Real.pi
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | add a b iha ihb =>
      intro ρ h
      obtain ⟨hca, hcb⟩ := h
      obtain ⟨hna, hea⟩ := iha ρ hca
      obtain ⟨hnb, heb⟩ := ihb ρ hcb
      refine ⟨?_, ?_⟩
      · rw [norm]; exact Poly.NegNZ_add _ _ hna hnb
      · change Poly.eval ρ (Poly.add (norm a) (norm b)) = a.eval ρ + b.eval ρ
        rw [Poly.eval_add, hea, heb]
  | sub a b iha ihb =>
      intro ρ h
      obtain ⟨hca, hcb⟩ := h
      obtain ⟨hna, hea⟩ := iha ρ hca
      obtain ⟨hnb, heb⟩ := ihb ρ hcb
      refine ⟨?_, ?_⟩
      · rw [norm]; exact Poly.NegNZ_add _ _ hna (Poly.NegNZ_scale (-1) _ hnb)
      · change Poly.eval ρ (Poly.add (norm a) (Poly.scale (-1) (norm b))) = a.eval ρ - b.eval ρ
        rw [Poly.eval_add, hea, Poly.eval_scale, heb]
        push_cast
        ring
  | mul a b iha ihb =>
      intro ρ h
      obtain ⟨hca, hcb⟩ := h
      obtain ⟨hna, hea⟩ := iha ρ hca
      obtain ⟨hnb, heb⟩ := ihb ρ hcb
      refine ⟨?_, ?_⟩
      · rw [norm]; exact Poly.NegNZ_mul _ _ hna hnb
      · change Poly.eval ρ (Poly.mul (norm a) (norm b)) = a.eval ρ * b.eval ρ
        rw [Poly.eval_mul _ _ hna hnb, hea, heb]
  | powNat a n iha =>
      intro ρ h
      obtain ⟨hna, hea⟩ := iha ρ h
      refine ⟨?_, ?_⟩
      · rw [norm]; exact Poly.NegNZ_powNat _ hna n
      · change Poly.eval ρ (Poly.powNat (norm a) n) = (a.eval ρ) ^ n
        rw [Poly.eval_powNat _ hna n, hea]
  | sqrt a _ =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.canon (.sqrt a), 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.canon (.sqrt a), (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.canon (.sqrt a), 1)])] = Real.sqrt (a.eval ρ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | exp a _ =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.canon (.exp a), 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.canon (.exp a), (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.canon (.exp a), 1)])] = Real.exp (a.eval ρ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | log a _ =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.canon (.log a), 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.canon (.log a), (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.canon (.log a), 1)])] = Real.log (a.eval ρ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | sin a _ =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.canon (.sin a), 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.canon (.sin a), (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.canon (.sin a), 1)])] = Real.sin (a.eval ρ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | cos a _ =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.canon (.cos a), 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.canon (.cos a), (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.canon (.cos a), 1)])] = Real.cos (a.eval ρ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | atan a _ =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.canon (.atan a), 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.canon (.atan a), (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.canon (.atan a), 1)])] = Real.arctan (a.eval ρ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | asin a _ =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.canon (.asin a), 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.canon (.asin a), (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.canon (.asin a), 1)])] = Real.arcsin (a.eval ρ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | acos a _ =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.canon (.acos a), 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.canon (.acos a), (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.canon (.acos a), 1)])] = Real.arccos (a.eval ρ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | ellipticF a k _ =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.canon (.ellipticF a k), 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.canon (.ellipticF a k), (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.canon (.ellipticF a k), 1)])] =
          Qedra.Kernel.ellipticF (a.eval ρ) (k : ℝ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | erfi a _ =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.canon (.erfi a), 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.canon (.erfi a), (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.canon (.erfi a), 1)])] =
          Qedra.Kernel.erfi (a.eval ρ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | rpow a q _ =>
      intro ρ _
      refine ⟨?_, ?_⟩
      · intro t ht p hp hneg
        have ht' : t = (1, [(AExpr.canon (.rpow a q), 1)]) := by simpa [norm] using ht
        subst ht'
        have hp' : p = (AExpr.canon (.rpow a q), (1 : ℤ)) := by simpa using hp
        subst hp'
        omega
      · change Poly.eval ρ [(1, [(AExpr.canon (.rpow a q), 1)])] =
          (a.eval ρ) ^ (q : ℝ)
        rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
        simp [AExpr.eval]
  | div a b iha ihb =>
      intro ρ h
      obtain ⟨hca, hcb, hbne⟩ := h
      obtain ⟨hna, hea⟩ := iha ρ hca
      obtain ⟨hnb, heb⟩ := ihb ρ hcb
      cases hinv : Poly.inv? (norm b) with
      | none =>
          refine ⟨?_, ?_⟩
          · intro t ht p hp hneg
            have ht' : t = (1, [(AExpr.canon (.div a b), 1)]) := by simpa [norm, hinv] using ht
            subst ht'
            have hp' : p = (AExpr.canon (.div a b), (1 : ℤ)) := by simpa using hp
            subst hp'
            omega
          · rw [norm, hinv]
            change Poly.eval ρ [(1, [(AExpr.canon (.div a b), 1)])] = a.eval ρ / b.eval ρ
            rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
            simp [AExpr.eval]
      | some ib =>
          obtain ⟨c, m, hpr, hc, rfl⟩ := Poly.inv?_spec hinv
          have hb1 : Poly.eval ρ (norm b) = (c : ℝ) * Poly.monoEval ρ m := by
            rw [← Poly.eval_prune (norm b), hpr, Poly.eval_cons, Poly.eval_nil]
            ring
          have hbne' : (c : ℝ) * Poly.monoEval ρ m ≠ 0 := by rw [← hb1, heb]; exact hbne
          have hme : Poly.monoEval ρ m ≠ 0 := (mul_ne_zero_iff.1 hbne').2
          have hibNZ : Mono.NegNZ ρ (Poly.monoInv m) := by
            intro q hq hneg
            obtain ⟨a', j⟩ := q
            rw [Mono.mem_monoInv] at hq
            have hj : -j ≠ 0 := by omega
            exact Mono.atom_ne_zero_of_monoEval_ne_zero m hme hq hj
          have hpolyNZ : Poly.NegNZ ρ [((1 : ℚ) / c, Poly.monoInv m)] := by
            intro t ht
            have ht' : t = ((1 : ℚ) / c, Poly.monoInv m) := by simpa using ht
            subst ht'
            exact hibNZ
          have hib : Poly.eval ρ [((1 : ℚ) / c, Poly.monoInv m)]
              = (Poly.eval ρ (norm b))⁻¹ := by
            rw [hb1, Poly.eval_cons, Poly.eval_nil, Mono.monoEval_monoInv]
            have hcR : (((1 : ℚ) / c : ℚ) : ℝ) = (c : ℝ)⁻¹ := by
              push_cast
              rw [one_div]
            rw [hcR, mul_inv_rev]
            ring
          refine ⟨?_, ?_⟩
          · rw [norm, hinv]
            exact Poly.NegNZ_mul (norm a) _ hna hpolyNZ
          · rw [norm, hinv]
            change Poly.eval ρ (Poly.mul (norm a) [((1 : ℚ) / c, Poly.monoInv m)])
              = a.eval ρ / b.eval ρ
            rw [Poly.eval_mul _ _ hna hpolyNZ, hib, hea, heb, div_eq_mul_inv]

/-! ### Рациональная нормальная форма (шаг LEAN.KERNEL.12)

`ratNorm e` даёт пару «числитель, знаменатель» (оба — полиномы без отрицательных показателей).
Инвариант индукции: у обоих нет отрицательных показателей, знаменатель ≠ 0, и
`eval числителя = eval e · eval знаменателя`. `checkEq` сравнивает `num₁·den₂` с `num₂·den₁`
по `ratNorm`, поэтому дроби с разными знаменателями сравнимы. -/

section RatNormSound

variable {ρ : ℕ → ℝ}

/-- Полином из одного атома первой степени: отрицательных показателей нет. -/
theorem NegNZ_atom1 (a : AExpr) : Poly.NegNZ ρ [(1, [(a, (1 : ℤ))])] := by
  intro t ht q hq hneg
  have ht' : t = (1, [(a, (1 : ℤ))]) := by simpa using ht
  subst ht'
  have hq' : q = (a, (1 : ℤ)) := by simpa using hq
  subst hq'
  omega

/-- У константы отрицательных показателей нет. -/
theorem NegNZ_const (c : ℚ) : Poly.NegNZ ρ [(c, [])] := by
  intro t ht q hq hneg
  have ht' : t = (c, ([] : Mono)) := by simpa using ht
  subst ht'
  exact absurd hq (List.not_mem_nil (a := q))

/-- Значение полинома из одного атома первой степени. -/
theorem eval_atom1 (a : AExpr) : Poly.eval ρ [(1, [(a, (1 : ℤ))])] = a.eval ρ := by
  rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_cons, Mono.monoEval_nil, zpow_one]
  ring

/-- Значение единичного полинома. -/
theorem eval_one : Poly.eval ρ Poly.one = 1 := by
  rw [Poly.one, Poly.eval_cons, Poly.eval_nil, Mono.monoEval_nil]
  ring

/-- У числителя и знаменателя `ratNorm` нет отрицательных показателей. -/
theorem ratNorm_negNZ (e : AExpr) : ∀ ρ, NormConds ρ e →
    Poly.NegNZ ρ (ratNorm e).1 ∧ Poly.NegNZ ρ (ratNorm e).2 := by
  induction e with
  | lit q => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_const q, Poly.NegNZ_one⟩
  | var i => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | pi => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | add a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      exact ⟨Poly.NegNZ_add _ _
          (Poly.NegNZ_mul _ _ (iha ρ h.1).1 (ihb ρ h.2).2)
          (Poly.NegNZ_mul _ _ (ihb ρ h.2).1 (iha ρ h.1).2),
        Poly.NegNZ_mul _ _ (iha ρ h.1).2 (ihb ρ h.2).2⟩
  | sub a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      exact ⟨Poly.NegNZ_add _ _
          (Poly.NegNZ_mul _ _ (iha ρ h.1).1 (ihb ρ h.2).2)
          (Poly.NegNZ_scale _ _ (Poly.NegNZ_mul _ _ (ihb ρ h.2).1 (iha ρ h.1).2)),
        Poly.NegNZ_mul _ _ (iha ρ h.1).2 (ihb ρ h.2).2⟩
  | mul a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      exact ⟨Poly.NegNZ_mul _ _ (iha ρ h.1).1 (ihb ρ h.2).1,
        Poly.NegNZ_mul _ _ (iha ρ h.1).2 (ihb ρ h.2).2⟩
  | div a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      exact ⟨Poly.NegNZ_mul _ _ (iha ρ h.1).1 (ihb ρ h.2.1).2,
        Poly.NegNZ_mul _ _ (iha ρ h.1).2 (ihb ρ h.2.1).1⟩
  | powNat a n iha =>
      intro ρ h
      dsimp only [ratNorm]
      exact ⟨Poly.NegNZ_powNat _ (iha ρ h).1 n, Poly.NegNZ_powNat _ (iha ρ h).2 n⟩
  | sqrt a _ => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | exp a _ => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | log a _ => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | sin a _ => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | cos a _ => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | atan a _ => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | asin a _ => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | acos a _ => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | ellipticF a k _ => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | erfi a _ => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩
  | rpow a q _ => intro ρ _; dsimp only [ratNorm]; exact ⟨NegNZ_atom1 _, Poly.NegNZ_one⟩

/-- Числитель `ratNorm` без отрицательных показателей. -/
theorem ratNorm_num_negNZ (e : AExpr) (ρ : ℕ → ℝ) (h : NormConds ρ e) :
    Poly.NegNZ ρ (ratNorm e).1 :=
  (ratNorm_negNZ e ρ h).1

/-- Знаменатель `ratNorm` без отрицательных показателей. -/
theorem ratNorm_den_negNZ (e : AExpr) (ρ : ℕ → ℝ) (h : NormConds ρ e) :
    Poly.NegNZ ρ (ratNorm e).2 :=
  (ratNorm_negNZ e ρ h).2

/-- Значение `ratNorm`: `eval числителя = eval e · eval знаменателя`. -/
theorem ratNorm_sound (e : AExpr) :
    ∀ ρ, NormConds ρ e →
      Poly.eval ρ (ratNorm e).1 = e.eval ρ * Poly.eval ρ (ratNorm e).2 := by
  induction e with
  | lit q =>
      intro ρ _
      dsimp only [ratNorm]
      rw [Poly.eval_cons, Poly.eval_nil, Mono.monoEval_nil, eval_one]
      simp [AExpr.eval]
  | var i =>
      intro ρ _
      dsimp only [ratNorm]
      rw [eval_atom1, eval_one]
      simp [AExpr.eval]
  | pi =>
      intro ρ _
      dsimp only [ratNorm]
      rw [eval_atom1, eval_one]
      simp [AExpr.eval]
  | add a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      rw [Poly.eval_add,
        Poly.eval_mul _ _ (ratNorm_num_negNZ a ρ h.1) (ratNorm_den_negNZ b ρ h.2),
        Poly.eval_mul _ _ (ratNorm_num_negNZ b ρ h.2) (ratNorm_den_negNZ a ρ h.1),
        iha ρ h.1, ihb ρ h.2,
        Poly.eval_mul _ _ (ratNorm_den_negNZ a ρ h.1) (ratNorm_den_negNZ b ρ h.2)]
      simp only [AExpr.eval]
      ring
  | sub a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      rw [Poly.eval_add, Poly.eval_scale,
        Poly.eval_mul _ _ (ratNorm_num_negNZ a ρ h.1) (ratNorm_den_negNZ b ρ h.2),
        Poly.eval_mul _ _ (ratNorm_num_negNZ b ρ h.2) (ratNorm_den_negNZ a ρ h.1),
        iha ρ h.1, ihb ρ h.2,
        Poly.eval_mul _ _ (ratNorm_den_negNZ a ρ h.1) (ratNorm_den_negNZ b ρ h.2)]
      simp only [AExpr.eval]
      ring
  | mul a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      rw [Poly.eval_mul _ _ (ratNorm_num_negNZ a ρ h.1) (ratNorm_num_negNZ b ρ h.2),
        iha ρ h.1, ihb ρ h.2,
        Poly.eval_mul _ _ (ratNorm_den_negNZ a ρ h.1) (ratNorm_den_negNZ b ρ h.2)]
      simp only [AExpr.eval]
      ring
  | div a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      rw [Poly.eval_mul _ _ (ratNorm_num_negNZ a ρ h.1) (ratNorm_den_negNZ b ρ h.2.1),
        Poly.eval_mul _ _ (ratNorm_den_negNZ a ρ h.1) (ratNorm_num_negNZ b ρ h.2.1),
        iha ρ h.1, ihb ρ h.2.1]
      simp only [AExpr.eval]
      field_simp
      rw [mul_div_cancel_right₀ (b := b.eval ρ) _ h.2.2]
  | powNat a n iha =>
      intro ρ h
      dsimp only [ratNorm]
      rw [Poly.eval_powNat _ (ratNorm_num_negNZ a ρ h) n,
        Poly.eval_powNat _ (ratNorm_den_negNZ a ρ h) n, iha ρ h]
      simp only [AExpr.eval]
      rw [mul_pow]
  | sqrt a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_atom1, eval_one]; simp [AExpr.eval]
  | exp a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_atom1, eval_one]; simp [AExpr.eval]
  | log a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_atom1, eval_one]; simp [AExpr.eval]
  | sin a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_atom1, eval_one]; simp [AExpr.eval]
  | cos a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_atom1, eval_one]; simp [AExpr.eval]
  | atan a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_atom1, eval_one]; simp [AExpr.eval]
  | asin a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_atom1, eval_one]; simp [AExpr.eval]
  | acos a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_atom1, eval_one]; simp [AExpr.eval]
  | ellipticF a k _ => intro ρ _; dsimp only [ratNorm]; rw [eval_atom1, eval_one]; simp [AExpr.eval]
  | erfi a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_atom1, eval_one]; simp [AExpr.eval]
  | rpow a q _ => intro ρ _; dsimp only [ratNorm]; rw [eval_atom1, eval_one]; simp [AExpr.eval]

/-- Знаменатель `ratNorm` не равен нулю при условиях на знаменатели выражения. -/
theorem ratNorm_den_ne_zero (e : AExpr) : ∀ ρ, NormConds ρ e → Poly.eval ρ (ratNorm e).2 ≠ 0 := by
  induction e with
  | lit q => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | var i => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | pi => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | add a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      rw [Poly.eval_mul _ _ (ratNorm_den_negNZ a ρ h.1) (ratNorm_den_negNZ b ρ h.2)]
      exact mul_ne_zero (iha ρ h.1) (ihb ρ h.2)
  | sub a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      rw [Poly.eval_mul _ _ (ratNorm_den_negNZ a ρ h.1) (ratNorm_den_negNZ b ρ h.2)]
      exact mul_ne_zero (iha ρ h.1) (ihb ρ h.2)
  | mul a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      rw [Poly.eval_mul _ _ (ratNorm_den_negNZ a ρ h.1) (ratNorm_den_negNZ b ρ h.2)]
      exact mul_ne_zero (iha ρ h.1) (ihb ρ h.2)
  | div a b iha ihb =>
      intro ρ h
      dsimp only [ratNorm]
      rw [Poly.eval_mul _ _ (ratNorm_den_negNZ a ρ h.1) (ratNorm_num_negNZ b ρ h.2.1)]
      refine mul_ne_zero (iha ρ h.1) ?_
      rw [ratNorm_sound b ρ h.2.1]
      exact mul_ne_zero h.2.2 (ihb ρ h.2.1)
  | powNat a n iha =>
      intro ρ h
      dsimp only [ratNorm]
      cases n with
      | zero =>
          rw [Poly.powNat]
          rw [eval_one]
          norm_num
      | succ n =>
          rw [Poly.eval_powNat _ (ratNorm_den_negNZ a ρ h) (n + 1)]
          exact pow_ne_zero (n + 1) (iha ρ h)
  | sqrt a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | exp a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | log a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | sin a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | cos a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | atan a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | asin a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | acos a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | ellipticF a k _ => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | erfi a _ => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num
  | rpow a q _ => intro ρ _; dsimp only [ratNorm]; rw [eval_one]; norm_num

end RatNormSound

/-- Саундность проверки: `checkEq a b = true` влечёт равенство значений
при условиях на знаменатели. -/
theorem checkEq_sound {a b : AExpr} (h : checkEq a b = true) (ρ : ℕ → ℝ)
    (ha : NormConds ρ a) (hb : NormConds ρ b) : a.eval ρ = b.eval ρ := by
  have hval := Poly.eval_eq_of_eq (ρ := ρ) h
  simp only [eval_foldPoly] at hval
  have hna := ratNorm_sound a ρ ha
  have hnb := ratNorm_sound b ρ hb
  have hda := ratNorm_den_ne_zero a ρ ha
  have hdb := ratNorm_den_ne_zero b ρ hb
  rw [Poly.eval_mul _ _ (ratNorm_num_negNZ a ρ ha) (ratNorm_den_negNZ b ρ hb),
    Poly.eval_mul _ _ (ratNorm_num_negNZ b ρ hb) (ratNorm_den_negNZ a ρ ha)] at hval
  rw [hna, hnb] at hval
  have hprod2 : a.eval ρ * Poly.eval ρ (ratNorm a).2 * Poly.eval ρ (ratNorm b).2
      = b.eval ρ * Poly.eval ρ (ratNorm a).2 * Poly.eval ρ (ratNorm b).2 := by
    rw [hval]; ring
  have hcA : a.eval ρ * Poly.eval ρ (ratNorm a).2 = b.eval ρ * Poly.eval ρ (ratNorm a).2 :=
    mul_right_cancel₀ hdb hprod2
  exact mul_right_cancel₀ hda hcA

/-! ### Редукция `s² → P`: саундность (шаг LEAN.KERNEL.16) -/

section ReduceSound

variable {ρ : ℕ → ℝ}

/-- Полином из одного терма: `NegNZ` следует из `NegNZ` монома. -/
theorem NegNZ_term (c : ℚ) {m : Mono} (h : Mono.NegNZ ρ m) : Poly.NegNZ ρ [(c, m)] := by
  intro t ht
  have ht' : t = (c, m) := by simpa using ht
  subst ht'
  exact h

/-- Моном из одного атома с неотрицательным показателем: отрицательных показателей нет. -/
theorem NegNZ_pos (s : AExpr) {k : ℤ} (hk : 0 ≤ k) : Mono.NegNZ ρ [(s, k)] := by
  intro q hq hneg
  have hq' : q = (s, k) := by simpa using hq
  subst hq'
  omega

/-- Значение полинома из одного терма. -/
theorem eval_term (c : ℚ) (m : Mono) :
    Poly.eval ρ [(c, m)] = (c : ℝ) * Poly.monoEval ρ m := by
  rw [Poly.eval_cons, Poly.eval_nil]
  ring

/-- Разбиение степени: при `k ≥ 2` будет `x^k = x^(k−2)·x²`. -/
theorem zpow_split {x : ℝ} {k : ℤ} (hk : 2 ≤ k) : x ^ k = x ^ (k - 2) * x ^ (2 : ℤ) := by
  have h1 : k - 2 + 2 = k := by omega
  have h := Mono.zpow_add_of_neg (x := x) (m := k - 2) (n := 2) (by omega) (by omega)
  rw [h1] at h
  exact h

/-- `delTwo` находит показатель `k ≥ 2`. -/
theorem delTwo_ge (s : AExpr) (m : Mono) :
    ∀ (m' : Mono) (k : ℤ), Poly.delTwo s m = some (m', k) → 2 ≤ k := by
  induction m with
  | nil => intro m' k h; simp [Poly.delTwo] at h
  | cons t ts ih =>
      intro m' k h
      obtain ⟨b, kk⟩ := t
      unfold Poly.delTwo at h
      by_cases hc : b = s ∧ 2 ≤ kk
      · rw [if_pos hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, hk⟩ := h
        omega
      · rw [if_neg hc] at h
        cases hd : Poly.delTwo s ts with
        | none => rw [hd] at h; exact absurd h (by simp)
        | some u =>
            obtain ⟨t', k'⟩ := u
            rw [hd] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, hk⟩ := h
            subst hk
            exact ih t' k' hd

/-- `delTwo` вынимает из монома множитель `s^k`. -/
theorem monoEval_delTwo (s : AExpr) (m : Mono) :
    ∀ (m' : Mono) (k : ℤ), Poly.delTwo s m = some (m', k) →
      Poly.monoEval ρ m = (s.eval ρ) ^ k * Poly.monoEval ρ m' := by
  induction m with
  | nil =>
      intro m' k h
      simp [Poly.delTwo] at h
  | cons t ts ih =>
      intro m' k h
      obtain ⟨b, kk⟩ := t
      unfold Poly.delTwo at h
      by_cases hc : b = s ∧ 2 ≤ kk
      · rw [if_pos hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hm', hk⟩ := h
        subst hm'
        subst hk
        obtain ⟨hb, -⟩ := hc
        subst hb
        rw [Mono.monoEval_cons]
      · rw [if_neg hc] at h
        cases hd : Poly.delTwo s ts with
        | none => rw [hd] at h; exact absurd h (by simp)
        | some u =>
            obtain ⟨t', k'⟩ := u
            rw [hd] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hm', hk⟩ := h
            subst hm'
            subst hk
            rw [Mono.monoEval_cons, ih t' k' hd, Mono.monoEval_cons]
            ac_rfl

/-- `delTwo` сохраняет `Mono.NegNZ`. -/
theorem NegNZ_delTwo (s : AExpr) (m : Mono) (hm : Mono.NegNZ ρ m) :
    ∀ (m' : Mono) (k : ℤ), Poly.delTwo s m = some (m', k) → Mono.NegNZ ρ m' := by
  induction m with
  | nil =>
      intro m' k h
      simp [Poly.delTwo] at h
  | cons t ts ih =>
      intro m' k h
      obtain ⟨b, kk⟩ := t
      unfold Poly.delTwo at h
      by_cases hc : b = s ∧ 2 ≤ kk
      · rw [if_pos hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hm', -⟩ := h
        subst hm'
        exact fun q hq => hm q (List.mem_cons_of_mem _ hq)
      · rw [if_neg hc] at h
        cases hd : Poly.delTwo s ts with
        | none => rw [hd] at h; exact absurd h (by simp)
        | some u =>
            obtain ⟨t', k'⟩ := u
            rw [hd] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hm', -⟩ := h
            subst hm'
            intro q hq
            rcases List.mem_cons.1 hq with hq' | hq'
            · subst hq'
              exact hm (b, kk) (List.mem_cons_self : ((b, kk) ∈ (b, kk) :: ts))
            · exact ih (fun r hr => hm r (List.mem_cons_of_mem _ hr)) t' k' hd q hq'

/-- `relPow` сохраняет `NegNZ` при неотрицательном остатке показателя. -/
theorem relPow_negNZ (p : Poly) (s : AExpr) (hnz : Poly.NegNZ ρ p) :
    ∀ (n : ℕ) (r : ℤ), 0 ≤ r → Poly.NegNZ ρ (Poly.relPow p s n r) := by
  intro n
  induction n with
  | zero =>
      intro r hr
      exact NegNZ_term 1 (NegNZ_pos s hr)
  | succ n ih =>
      intro r hr
      exact Poly.NegNZ_mul _ _ hnz (ih r hr)

/-- Значение закрытой формы: при `s² = P` будет `P^n·s^r = s^(2n+r)`. -/
theorem eval_relPow (p : Poly) (s : AExpr) (hnz : Poly.NegNZ ρ p)
    (hval : (s.eval ρ) ^ (2 : ℤ) = Poly.eval ρ p) :
    ∀ (n : ℕ) (r : ℤ), 0 ≤ r →
      Poly.eval ρ (Poly.relPow p s n r) = (s.eval ρ) ^ (2 * (n : ℤ) + r) := by
  intro n
  induction n with
  | zero =>
      intro r _
      simp [Poly.relPow, eval_term, Mono.monoEval_cons, Mono.monoEval_nil]
  | succ n ih =>
      intro r hr
      have hnz' : Poly.NegNZ ρ (Poly.relPow p s n r) := relPow_negNZ p s hnz n r hr
      rw [Poly.relPow, Poly.eval_mul _ _ hnz hnz', ih r hr, ← hval]
      rw [← Mono.zpow_add_of_neg (m := 2) (n := 2 * (n : ℤ) + r) (x := s.eval ρ)
        (by norm_num) (by omega)]
      congr 1
      push_cast
      ring

/-- Один терм редукции: сохраняет значение и `NegNZ`. -/
theorem reduceTerm_spec (rels : List Poly.Rel2)
    (hval : ∀ r ∈ rels, (r.1.eval ρ) ^ (2 : ℤ) = Poly.eval ρ r.2)
    (hnz : ∀ r ∈ rels, Poly.NegNZ ρ r.2) :
    ∀ (c : ℚ) (m : Mono), Mono.NegNZ ρ m →
      Poly.NegNZ ρ (Poly.reduceTerm rels c m) ∧
        Poly.eval ρ (Poly.reduceTerm rels c m) = (c : ℝ) * Poly.monoEval ρ m := by
  induction rels with
  | nil =>
      intro c m hm
      constructor
      · simpa [Poly.reduceTerm] using NegNZ_term c hm
      · simp [Poly.reduceTerm, eval_term]
  | cons r rest ih =>
      intro c m hm
      obtain ⟨s, p⟩ := r
      have hvalr : (s.eval ρ) ^ (2 : ℤ) = Poly.eval ρ p := hval (s, p) (by simp)
      have hnzr : Poly.NegNZ ρ p := hnz (s, p) (by simp)
      have ih' := ih (fun r hr => hval r (List.mem_cons_of_mem _ hr))
        (fun r hr => hnz r (List.mem_cons_of_mem _ hr)) c m hm
      unfold Poly.reduceTerm
      cases hd : Poly.delTwo s m with
      | none => exact ih'
      | some u =>
          obtain ⟨m', k⟩ := u
          have hm' : Mono.NegNZ ρ m' := NegNZ_delTwo s m hm m' k hd
          have hk : 2 ≤ k := delTwo_ge s m m' k hd
          have hk0 : 0 ≤ k := by omega
          have hdiv : 0 ≤ k / 2 := Int.ediv_nonneg hk0 (by norm_num)
          have hmod : 0 ≤ k % 2 := Int.emod_nonneg k (by norm_num)
          have hnzR : Poly.NegNZ ρ (Poly.relPow p s (k / 2).toNat (k % 2)) :=
            relPow_negNZ p s hnzr (k / 2).toNat (k % 2) hmod
          have hexp : 2 * (((k / 2).toNat : ℤ)) + k % 2 = k := by
            have hcast : ((k / 2).toNat : ℤ) = k / 2 := Int.toNat_of_nonneg hdiv
            rw [hcast]
            have := Int.emod_add_mul_ediv k 2
            omega
          constructor
          · exact Poly.NegNZ_mul _ _ (NegNZ_term c hm') hnzR
          · rw [Poly.eval_mul _ _ (NegNZ_term c hm') hnzR, eval_term,
              eval_relPow p s hnzr hvalr (k / 2).toNat (k % 2) hmod, hexp,
              monoEval_delTwo s m m' k hd]
            ring

/-- Один проход редукции: сохраняет значение и `NegNZ`. -/
theorem reduceStep_spec (rels : List Poly.Rel2)
    (hval : ∀ r ∈ rels, (r.1.eval ρ) ^ (2 : ℤ) = Poly.eval ρ r.2)
    (hnz : ∀ r ∈ rels, Poly.NegNZ ρ r.2) :
    ∀ (p : Poly), Poly.NegNZ ρ p →
      Poly.NegNZ ρ (Poly.reduceStep rels p) ∧
        Poly.eval ρ (Poly.reduceStep rels p) = Poly.eval ρ p := by
  intro p
  induction p with
  | nil =>
      intro _
      constructor
      · simpa [Poly.reduceStep] using (Poly.NegNZ_nil : Poly.NegNZ ρ ([] : Poly))
      · simp [Poly.reduceStep]
  | cons t ts ih =>
      intro hp
      obtain ⟨c, m⟩ := t
      have hpts : Poly.NegNZ ρ ts := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      have hm : Mono.NegNZ ρ m := hp (c, m) (List.mem_cons_self ..)
      obtain ⟨hnzT, hvalT⟩ := reduceTerm_spec rels hval hnz c m hm
      obtain ⟨hnzR, hvalR⟩ := ih hpts
      constructor
      · show Poly.NegNZ ρ (Poly.add (Poly.reduceTerm rels c m) (Poly.reduceStep rels ts))
        exact Poly.NegNZ_add _ _ hnzT hnzR
      · show Poly.eval ρ (Poly.add (Poly.reduceTerm rels c m) (Poly.reduceStep rels ts))
            = Poly.eval ρ ((c, m) :: ts)
        rw [Poly.eval_add, hvalT, hvalR, Poly.eval_cons]

/-- Редукция с бюджетом: сохраняет значение и `NegNZ`. -/
theorem reduce_spec (fuel : ℕ) (rels : List Poly.Rel2)
    (hval : ∀ r ∈ rels, (r.1.eval ρ) ^ (2 : ℤ) = Poly.eval ρ r.2)
    (hnz : ∀ r ∈ rels, Poly.NegNZ ρ r.2) :
    ∀ (p : Poly), Poly.NegNZ ρ p →
      Poly.NegNZ ρ (Poly.reduce fuel rels p) ∧
        Poly.eval ρ (Poly.reduce fuel rels p) = Poly.eval ρ p := by
  induction fuel with
  | zero => intro p hp; exact ⟨hp, rfl⟩
  | succ n ih =>
      intro p hp
      obtain ⟨hnz1, hval1⟩ := reduceStep_spec rels hval hnz p hp
      obtain ⟨hnz2, hval2⟩ := ih (Poly.reduceStep rels p) hnz1
      exact ⟨hnz2, hval2.trans hval1⟩

end ReduceSound

/-- Саундность проверки по модулю связей `s² = P`. -/
theorem checkEqRatRel_sound (rels : List Poly.Rel2) (fuel : ℕ) (a b : AExpr)
    (h : checkEqRatRel rels fuel a b = true) (ρ : ℕ → ℝ)
    (ha : NormConds ρ a) (hb : NormConds ρ b)
    (hval : ∀ r ∈ rels, (r.1.eval ρ) ^ (2 : ℤ) = Poly.eval ρ r.2)
    (hnz : ∀ r ∈ rels, Poly.NegNZ ρ r.2) :
    a.eval ρ = b.eval ρ := by
  have hna := ratNorm_sound a ρ ha
  have hnb := ratNorm_sound b ρ hb
  have hda := ratNorm_den_ne_zero a ρ ha
  have hdb := ratNorm_den_ne_zero b ρ hb
  have hnzA := ratNorm_negNZ a ρ ha
  have hnzB := ratNorm_negNZ b ρ hb
  have hay := Poly.NegNZ_mul (ratNorm a).1 (ratNorm b).2 hnzA.1 hnzB.2
  have hby := Poly.NegNZ_mul (ratNorm b).1 (ratNorm a).2 hnzB.1 hnzA.2
  have hcross : Poly.NegNZ ρ (Poly.sub (Poly.mul (ratNorm a).1 (ratNorm b).2)
      (Poly.mul (ratNorm b).1 (ratNorm a).2)) :=
    Poly.NegNZ_add _ _ hay (Poly.NegNZ_scale _ _ hby)
  -- связи канонизируются перед редукцией: атом `norm` уже в форме `AExpr.canon`
  have hval' : ∀ r ∈ rels.map canonRel, (r.1.eval ρ) ^ (2 : ℤ) = Poly.eval ρ r.2 := by
    intro r hr
    obtain ⟨r0, hr0, hEq⟩ := List.mem_map.mp hr
    rw [← hEq]
    obtain ⟨s0, p0⟩ := r0
    simpa [canonRel] using hval (s0, p0) hr0
  have hnz' : ∀ r ∈ rels.map canonRel, Poly.NegNZ ρ r.2 := by
    intro r hr
    obtain ⟨r0, hr0, hEq⟩ := List.mem_map.mp hr
    rw [← hEq]
    exact hnz r0 hr0
  have hzero : Poly.eval ρ (Poly.sub (Poly.mul (ratNorm a).1 (ratNorm b).2)
      (Poly.mul (ratNorm b).1 (ratNorm a).2)) = 0 := by
    have hz := Poly.eval_of_isZero (ρ := ρ) h
    rw [eval_foldPoly] at hz
    obtain ⟨-, hr⟩ := reduce_spec fuel (rels.map canonRel) hval' hnz' _ hcross
    rw [hr] at hz
    exact hz
  have hXY : Poly.eval ρ (Poly.mul (ratNorm a).1 (ratNorm b).2)
      = Poly.eval ρ (Poly.mul (ratNorm b).1 (ratNorm a).2) := by
    have hsub := hzero
    rw [Poly.eval_sub] at hsub
    exact sub_eq_zero.mp hsub
  rw [Poly.eval_mul _ _ hnzA.1 hnzB.2, Poly.eval_mul _ _ hnzB.1 hnzA.2, hna, hnb] at hXY
  have hprod : a.eval ρ * Poly.eval ρ (ratNorm a).2 * Poly.eval ρ (ratNorm b).2
      = b.eval ρ * Poly.eval ρ (ratNorm a).2 * Poly.eval ρ (ratNorm b).2 := by
    rw [hXY]; ring
  have hcA : a.eval ρ * Poly.eval ρ (ratNorm a).2 = b.eval ρ * Poly.eval ρ (ratNorm a).2 :=
    mul_right_cancel₀ hdb hprod
  exact mul_right_cancel₀ hda hcA

/-- Саундность «первообразная по модулю связей»: даёт `HasDerivAt`. -/
theorem integralRatRel_sound (rels : List Poly.Rel2) (fuel i : ℕ) (F f : AExpr)
    (h : checkIntegralRatRel rels fuel i F f = true) (ρ : ℕ → ℝ)
    (hF : F.Conds ρ) (hd : NormConds ρ (AExpr.D i F)) (hf : NormConds ρ f)
    (hval : ∀ r ∈ rels, (r.1.eval ρ) ^ (2 : ℤ) = Poly.eval ρ r.2)
    (hnz : ∀ r ∈ rels, Poly.NegNZ ρ r.2) :
    HasDerivAt (F.evalAt i ρ) (f.eval ρ) (ρ i) := by
  have hD := AExpr.D_hasDerivAt F i ρ hF
  have heq : (AExpr.D i F).eval ρ = f.eval ρ := checkEqRatRel_sound rels fuel _ _ h ρ hd hf hval hnz
  rwa [heq] at hD

/-! ### Саундность связей общего показателя `s^n = P` (шаг LEAN.RELN)

Повторяет схему `s² = P`, но показатель связи — параметр `n ≥ 1`: закрытая форма
`P^q·s^r` заменяет `s^(n·q+r)`, деление и остаток — по `n`. -/

section ReduceNSound

variable {ρ : ℕ → ℝ}

/-- `delN` находит показатель `k ≥ n`. -/
theorem delN_ge (s : AExpr) (n : ℕ) (m : Mono) :
    ∀ (m' : Mono) (k : ℤ), Poly.delN s n m = some (m', k) → (n : ℤ) ≤ k := by
  induction m with
  | nil => intro m' k h; simp [Poly.delN] at h
  | cons t ts ih =>
      intro m' k h
      obtain ⟨b, kk⟩ := t
      unfold Poly.delN at h
      by_cases hc : b = s ∧ (n : ℤ) ≤ kk
      · rw [if_pos hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, hk⟩ := h
        omega
      · rw [if_neg hc] at h
        cases hd : Poly.delN s n ts with
        | none => rw [hd] at h; exact absurd h (by simp)
        | some u =>
            obtain ⟨t', k'⟩ := u
            rw [hd] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, hk⟩ := h
            subst hk
            exact ih t' k' hd

/-- `delN` вынимает из монома множитель `s^k`. -/
theorem monoEval_delN (s : AExpr) (n : ℕ) (m : Mono) :
    ∀ (m' : Mono) (k : ℤ), Poly.delN s n m = some (m', k) →
      Poly.monoEval ρ m = (s.eval ρ) ^ k * Poly.monoEval ρ m' := by
  induction m with
  | nil =>
      intro m' k h
      simp [Poly.delN] at h
  | cons t ts ih =>
      intro m' k h
      obtain ⟨b, kk⟩ := t
      unfold Poly.delN at h
      by_cases hc : b = s ∧ (n : ℤ) ≤ kk
      · rw [if_pos hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hm', hk⟩ := h
        subst hm'
        subst hk
        obtain ⟨hb, -⟩ := hc
        subst hb
        rw [Mono.monoEval_cons]
      · rw [if_neg hc] at h
        cases hd : Poly.delN s n ts with
        | none => rw [hd] at h; exact absurd h (by simp)
        | some u =>
            obtain ⟨t', k'⟩ := u
            rw [hd] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hm', hk⟩ := h
            subst hm'
            subst hk
            rw [Mono.monoEval_cons, ih t' k' hd, Mono.monoEval_cons]
            ac_rfl

/-- `delN` сохраняет `Mono.NegNZ`. -/
theorem NegNZ_delN (s : AExpr) (n : ℕ) (m : Mono) (hm : Mono.NegNZ ρ m) :
    ∀ (m' : Mono) (k : ℤ), Poly.delN s n m = some (m', k) → Mono.NegNZ ρ m' := by
  induction m with
  | nil =>
      intro m' k h
      simp [Poly.delN] at h
  | cons t ts ih =>
      intro m' k h
      obtain ⟨b, kk⟩ := t
      unfold Poly.delN at h
      by_cases hc : b = s ∧ (n : ℤ) ≤ kk
      · rw [if_pos hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hm', -⟩ := h
        subst hm'
        exact fun q hq => hm q (List.mem_cons_of_mem _ hq)
      · rw [if_neg hc] at h
        cases hd : Poly.delN s n ts with
        | none => rw [hd] at h; exact absurd h (by simp)
        | some u =>
            obtain ⟨t', k'⟩ := u
            rw [hd] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hm', -⟩ := h
            subst hm'
            intro q hq
            rcases List.mem_cons.1 hq with hq' | hq'
            · subst hq'
              exact hm (b, kk) (List.mem_cons_self : ((b, kk) ∈ (b, kk) :: ts))
            · exact ih (fun r hr => hm r (List.mem_cons_of_mem _ hr)) t' k' hd q hq'

/-- `relPowN` сохраняет `NegNZ` при неотрицательном остатке показателя. -/
theorem relPowN_negNZ (p : Poly) (s : AExpr) (hnz : Poly.NegNZ ρ p) :
    ∀ (q : ℕ) (r : ℤ), 0 ≤ r → Poly.NegNZ ρ (Poly.relPowN p s q r) := by
  intro q
  induction q with
  | zero => intro r hr; exact NegNZ_term 1 (NegNZ_pos s hr)
  | succ q ih => intro r hr; exact Poly.NegNZ_mul _ _ hnz (ih r hr)

/-- Значение закрытой формы: при `s^n = P` будет `P^q·s^r = s^(n·q+r)`. -/
theorem eval_relPowN (p : Poly) (s : AExpr) (hnz : Poly.NegNZ ρ p) {n : ℕ} (hn : 1 ≤ n)
    (hval : (s.eval ρ) ^ (n : ℤ) = Poly.eval ρ p) :
    ∀ (q : ℕ) (r : ℤ), 0 ≤ r →
      Poly.eval ρ (Poly.relPowN p s q r) = (s.eval ρ) ^ ((n : ℤ) * q + r) := by
  intro q
  induction q with
  | zero =>
      intro r _
      simp [Poly.relPowN, eval_term, Mono.monoEval_cons, Mono.monoEval_nil]
  | succ q ih =>
      intro r hr
      have hnz' : Poly.NegNZ ρ (Poly.relPowN p s q r) := relPowN_negNZ p s hnz q r hr
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := by exact_mod_cast Nat.zero_le q
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
      have hprod : (0 : ℤ) ≤ (n : ℤ) * (q : ℤ) := mul_nonneg hn0 hq0
      rw [Poly.relPowN, Poly.eval_mul _ _ hnz hnz', ih r hr, ← hval]
      rw [← Mono.zpow_add_of_neg (m := (n : ℤ)) (n := (n : ℤ) * q + r) (x := s.eval ρ)
        (fun h => absurd h (by omega)) (fun h => absurd h (by omega))]
      congr 1
      push_cast
      ring

/-- Арифметика показателя: `n·(k/n) + k%n = k` при `n ≥ 1` и `k ≥ n`. -/
theorem relN_exp {k : ℤ} {n : ℕ} (hn : 1 ≤ n) (hk : (n : ℤ) ≤ k) :
    (n : ℤ) * (((k / (n : ℤ)).toNat : ℤ)) + k % (n : ℤ) = k := by
  have hnpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (show 0 < n by omega)
  have hk0 : 0 ≤ k := by omega
  have hdiv : 0 ≤ k / (n : ℤ) := Int.ediv_nonneg hk0 (le_of_lt hnpos)
  have hcast : ((k / (n : ℤ)).toNat : ℤ) = k / (n : ℤ) := Int.toNat_of_nonneg hdiv
  rw [hcast]
  have := Int.emod_add_mul_ediv k (n : ℤ)
  omega

/-- Один терм редукции общего вида: сохраняет значение и `NegNZ`. -/
theorem reduceTermN_spec (rels : List Poly.RelN)
    (hn1 : ∀ r ∈ rels, 1 ≤ r.2.1)
    (hval : ∀ r ∈ rels, (r.1.eval ρ) ^ (r.2.1 : ℤ) = Poly.eval ρ r.2.2)
    (hnz : ∀ r ∈ rels, Poly.NegNZ ρ r.2.2) :
    ∀ (c : ℚ) (m : Mono), Mono.NegNZ ρ m →
      Poly.NegNZ ρ (Poly.reduceTermN rels c m) ∧
        Poly.eval ρ (Poly.reduceTermN rels c m) = (c : ℝ) * Poly.monoEval ρ m := by
  induction rels with
  | nil =>
      intro c m hm
      constructor
      · simpa [Poly.reduceTermN] using NegNZ_term c hm
      · simp [Poly.reduceTermN, eval_term]
  | cons r rest ih =>
      intro c m hm
      obtain ⟨s, n, p⟩ := r
      have hn1r : 1 ≤ n := hn1 (s, n, p) (by simp)
      have hvalr : (s.eval ρ) ^ (n : ℤ) = Poly.eval ρ p := hval (s, n, p) (by simp)
      have hnzr : Poly.NegNZ ρ p := hnz (s, n, p) (by simp)
      have ih' := ih (fun r hr => hn1 r (List.mem_cons_of_mem _ hr))
        (fun r hr => hval r (List.mem_cons_of_mem _ hr))
        (fun r hr => hnz r (List.mem_cons_of_mem _ hr)) c m hm
      unfold Poly.reduceTermN
      cases hd : Poly.delN s n m with
      | none => exact ih'
      | some u =>
          obtain ⟨m', k⟩ := u
          have hm' : Mono.NegNZ ρ m' := NegNZ_delN s n m hm m' k hd
          have hk : (n : ℤ) ≤ k := delN_ge s n m m' k hd
          have hnpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (show 0 < n by omega)
          have hk0 : 0 ≤ k := by omega
          have hdiv : 0 ≤ k / (n : ℤ) := Int.ediv_nonneg hk0 (le_of_lt hnpos)
          have hmod : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hnpos)
          have hnzR : Poly.NegNZ ρ (Poly.relPowN p s (k / (n : ℤ)).toNat (k % (n : ℤ))) :=
            relPowN_negNZ p s hnzr (k / (n : ℤ)).toNat (k % (n : ℤ)) hmod
          constructor
          · exact Poly.NegNZ_mul _ _ (NegNZ_term c hm') hnzR
          · rw [Poly.eval_mul _ _ (NegNZ_term c hm') hnzR, eval_term,
              eval_relPowN p s hnzr hn1r hvalr (k / (n : ℤ)).toNat (k % (n : ℤ)) hmod,
              relN_exp hn1r hk, monoEval_delN s n m m' k hd]
            ring

/-- Один проход редукции общего вида: сохраняет значение и `NegNZ`. -/
theorem reduceStepN_spec (rels : List Poly.RelN)
    (hn1 : ∀ r ∈ rels, 1 ≤ r.2.1)
    (hval : ∀ r ∈ rels, (r.1.eval ρ) ^ (r.2.1 : ℤ) = Poly.eval ρ r.2.2)
    (hnz : ∀ r ∈ rels, Poly.NegNZ ρ r.2.2) :
    ∀ (p : Poly), Poly.NegNZ ρ p →
      Poly.NegNZ ρ (Poly.reduceStepN rels p) ∧
        Poly.eval ρ (Poly.reduceStepN rels p) = Poly.eval ρ p := by
  intro p
  induction p with
  | nil =>
      intro _
      constructor
      · simpa [Poly.reduceStepN] using (Poly.NegNZ_nil : Poly.NegNZ ρ ([] : Poly))
      · simp [Poly.reduceStepN]
  | cons t ts ih =>
      intro hp
      obtain ⟨c, m⟩ := t
      have hpts : Poly.NegNZ ρ ts := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      have hm : Mono.NegNZ ρ m := hp (c, m) (List.mem_cons_self ..)
      obtain ⟨hnzT, hvalT⟩ := reduceTermN_spec rels hn1 hval hnz c m hm
      obtain ⟨hnzR, hvalR⟩ := ih hpts
      constructor
      · show Poly.NegNZ ρ (Poly.add (Poly.reduceTermN rels c m) (Poly.reduceStepN rels ts))
        exact Poly.NegNZ_add _ _ hnzT hnzR
      · show Poly.eval ρ (Poly.add (Poly.reduceTermN rels c m) (Poly.reduceStepN rels ts))
            = Poly.eval ρ ((c, m) :: ts)
        rw [Poly.eval_add, hvalT, hvalR, Poly.eval_cons]

/-- Редукция общего вида с бюджетом: сохраняет значение и `NegNZ`. -/
theorem reduceN_spec (fuel : ℕ) (rels : List Poly.RelN)
    (hn1 : ∀ r ∈ rels, 1 ≤ r.2.1)
    (hval : ∀ r ∈ rels, (r.1.eval ρ) ^ (r.2.1 : ℤ) = Poly.eval ρ r.2.2)
    (hnz : ∀ r ∈ rels, Poly.NegNZ ρ r.2.2) :
    ∀ (p : Poly), Poly.NegNZ ρ p →
      Poly.NegNZ ρ (Poly.reduceN fuel rels p) ∧
        Poly.eval ρ (Poly.reduceN fuel rels p) = Poly.eval ρ p := by
  induction fuel with
  | zero => intro p hp; exact ⟨hp, rfl⟩
  | succ n ih =>
      intro p hp
      obtain ⟨hnz1, hval1⟩ := reduceStepN_spec rels hn1 hval hnz p hp
      obtain ⟨hnz2, hval2⟩ := ih (Poly.reduceStepN rels p) hnz1
      exact ⟨hnz2, hval2.trans hval1⟩

end ReduceNSound

/-- Саундность проверки по модулю связей `s^n = P`. -/
theorem checkEqRatRelN_sound (rels : List Poly.RelN) (fuel : ℕ) (a b : AExpr)
    (h : checkEqRatRelN rels fuel a b = true) (ρ : ℕ → ℝ)
    (ha : NormConds ρ a) (hb : NormConds ρ b)
    (hn1 : ∀ r ∈ rels, 1 ≤ r.2.1)
    (hval : ∀ r ∈ rels, (r.1.eval ρ) ^ (r.2.1 : ℤ) = Poly.eval ρ r.2.2)
    (hnz : ∀ r ∈ rels, Poly.NegNZ ρ r.2.2) :
    a.eval ρ = b.eval ρ := by
  have hna := ratNorm_sound a ρ ha
  have hnb := ratNorm_sound b ρ hb
  have hda := ratNorm_den_ne_zero a ρ ha
  have hdb := ratNorm_den_ne_zero b ρ hb
  have hnzA := ratNorm_negNZ a ρ ha
  have hnzB := ratNorm_negNZ b ρ hb
  have hay := Poly.NegNZ_mul (ratNorm a).1 (ratNorm b).2 hnzA.1 hnzB.2
  have hby := Poly.NegNZ_mul (ratNorm b).1 (ratNorm a).2 hnzB.1 hnzA.2
  have hcross : Poly.NegNZ ρ (Poly.sub (Poly.mul (ratNorm a).1 (ratNorm b).2)
      (Poly.mul (ratNorm b).1 (ratNorm a).2)) :=
    Poly.NegNZ_add _ _ hay (Poly.NegNZ_scale _ _ hby)
  have hn1' : ∀ r ∈ rels.map canonRelN, 1 ≤ r.2.1 := by
    intro r hr
    obtain ⟨r0, hr0, hEq⟩ := List.mem_map.mp hr
    rw [← hEq]
    exact hn1 r0 hr0
  have hval' : ∀ r ∈ rels.map canonRelN, (r.1.eval ρ) ^ (r.2.1 : ℤ) = Poly.eval ρ r.2.2 := by
    intro r hr
    obtain ⟨r0, hr0, hEq⟩ := List.mem_map.mp hr
    rw [← hEq]
    obtain ⟨s0, n0, p0⟩ := r0
    simpa [canonRelN] using hval (s0, n0, p0) hr0
  have hnz' : ∀ r ∈ rels.map canonRelN, Poly.NegNZ ρ r.2.2 := by
    intro r hr
    obtain ⟨r0, hr0, hEq⟩ := List.mem_map.mp hr
    rw [← hEq]
    exact hnz r0 hr0
  have hzero : Poly.eval ρ (Poly.sub (Poly.mul (ratNorm a).1 (ratNorm b).2)
      (Poly.mul (ratNorm b).1 (ratNorm a).2)) = 0 := by
    have hz := Poly.eval_of_isZero (ρ := ρ) h
    rw [eval_foldPoly] at hz
    obtain ⟨-, hr⟩ := reduceN_spec fuel (rels.map canonRelN) hn1' hval' hnz' _ hcross
    rw [hr] at hz
    exact hz
  have hXY : Poly.eval ρ (Poly.mul (ratNorm a).1 (ratNorm b).2)
      = Poly.eval ρ (Poly.mul (ratNorm b).1 (ratNorm a).2) := by
    have hsub := hzero
    rw [Poly.eval_sub] at hsub
    exact sub_eq_zero.mp hsub
  rw [Poly.eval_mul _ _ hnzA.1 hnzB.2, Poly.eval_mul _ _ hnzB.1 hnzA.2, hna, hnb] at hXY
  have hprod : a.eval ρ * Poly.eval ρ (ratNorm a).2 * Poly.eval ρ (ratNorm b).2
      = b.eval ρ * Poly.eval ρ (ratNorm a).2 * Poly.eval ρ (ratNorm b).2 := by
    rw [hXY]; ring
  have hcA : a.eval ρ * Poly.eval ρ (ratNorm a).2 = b.eval ρ * Poly.eval ρ (ratNorm a).2 :=
    mul_right_cancel₀ hdb hprod
  exact mul_right_cancel₀ hda hcA

/-- Саундность «первообразная по модулю связей `s^n = P`»: даёт `HasDerivAt`. -/
theorem integralRatRelN_sound (rels : List Poly.RelN) (fuel i : ℕ) (F f : AExpr)
    (h : checkIntegralRatRelN rels fuel i F f = true) (ρ : ℕ → ℝ)
    (hF : F.Conds ρ) (hd : NormConds ρ (AExpr.D i F)) (hf : NormConds ρ f)
    (hn1 : ∀ r ∈ rels, 1 ≤ r.2.1)
    (hval : ∀ r ∈ rels, (r.1.eval ρ) ^ (r.2.1 : ℤ) = Poly.eval ρ r.2.2)
    (hnz : ∀ r ∈ rels, Poly.NegNZ ρ r.2.2) :
    HasDerivAt (F.evalAt i ρ) (f.eval ρ) (ρ i) := by
  have hD := AExpr.D_hasDerivAt F i ρ hF
  have heq : (AExpr.D i F).eval ρ = f.eval ρ :=
    checkEqRatRelN_sound rels fuel _ _ h ρ hd hf hn1 hval hnz
  rwa [heq] at hD

end Qedra.Kernel
