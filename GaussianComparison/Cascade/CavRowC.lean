/-
Paper V, `app:cavity`: the averages over the rows, `(αp)⁻¹ Σ_{i≤n} Ψ₁(y_i(R¹))Ψ₂(y_i(R²))`, are close to a function of the
depth `J` of the two leaves, in mean, if the overlaps are. The function is the level average of the cascade of one row.

The proof applies `row_step` with the (truncated) deviation itself as the test function: by the symmetry of the rows and
`E[nF(n)] = N E[F(n+1)]`, the average of the product of the deviation and the row average is an average in the system with one
more row.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavRow

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-! ### Averages of two replicas -/

section Av2

variable {C : Type} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] {G : Measure C} [IsZeroOrProbabilityMeasure G]

lemma av1_int {f : C → ℝ} {A : ℝ} (hf : ∀ c, |f c| ≤ A) : Integrable f G :=
  (integrable_const A).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall hf)

lemma av2_abs {F : C → C → ℝ} {A : ℝ} (hA : 0 ≤ A) (hF : ∀ c c', |F c c'| ≤ A) : |av2 G F| ≤ A := avg_le hA fun c => avg_le hA (hF c)

lemma av2_lin {F F' : C → C → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hF : ∀ c c', |F c c'| ≤ A) (hF' : ∀ c c', |F' c c'| ≤ A') (a b : ℝ) :
    av2 G (fun c c' => a * F c c' + b * F' c c') = a * av2 G F + b * av2 G F' := by
  unfold av2
  have h : ∀ c, ∫ c', (a * F c c' + b * F' c c') ∂G = a * ∫ c', F c c' ∂G + b * ∫ c', F' c c' ∂G := fun c => by
    rw [integral_add ((av1_int (hF c)).const_mul a) ((av1_int (hF' c)).const_mul b), integral_const_mul, integral_const_mul]
  simp only [h]
  rw [integral_add ((av1_int fun c => avg_le hA (hF c)).const_mul a) ((av1_int fun c => avg_le hA' (hF' c)).const_mul b), integral_const_mul,
    integral_const_mul]

lemma av2_sum {ι : Type} (I : Finset ι) {F : ι → C → C → ℝ} {A : ℝ} (hA : 0 ≤ A) (hF : ∀ i c c', |F i c c'| ≤ A) (a : ℝ) :
    av2 G (fun c c' => a * ∑ i ∈ I, F i c c') = a * ∑ i ∈ I, av2 G (F i) := by
  unfold av2
  have h : ∀ c, ∫ c', a * ∑ i ∈ I, F i c c' ∂G = a * ∑ i ∈ I, ∫ c', F i c c' ∂G := fun c => by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => av1_int (hF i c)]
  simp only [h]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => av1_int fun c => avg_le hA (hF i c)]

lemma av2_le {F F' : C → C → ℝ} {A : ℝ} (hA : 0 ≤ A) (hF : ∀ c c', |F c c'| ≤ A) (hF' : ∀ c c', |F' c c'| ≤ A) (h : ∀ c c', F c c' ≤ F' c c') :
    av2 G F ≤ av2 G F' :=
  integral_mono (av1_int fun c => avg_le hA (hF c)) (av1_int fun c => avg_le hA (hF' c)) fun c => integral_mono (av1_int (hF c)) (av1_int (hF' c)) (h c)

lemma av2_const [IsProbabilityMeasure G] (a : ℝ) : av2 G (fun _ _ => a) = a := by unfold av2; simp

end Av2

/-- The law of the array and of the tree. -/
abbrev PY (k p : ℕ) {t : ℕ} (T : Fin t → DIdx) : Measure ((ℕ × ℕ → ℝ) × TX (CI k p T)) := (gInf (ℕ × ℕ)).prod (treeLaw (Pg (CI k p T)))

lemma PO_int [hB : Fact B.OK] {f : OX k p T → ℝ} (hf : Integrable f (PO B T p)) :
    ∫ ω, f ω ∂PO B T p = ∫ n, ∫ y, f ((n, y.1), y.2) ∂PY k p T ∂poissonMeasure (B.α * p).toNNReal := by
  have h := (measurePreserving_prodAssoc (poissonMeasure (B.α * p).toNNReal) (gInf (ℕ × ℕ)) (treeLaw (Pg (CI k p T)))).symm MeasurableEquiv.prodAssoc
  have i := (h.integrable_comp hf.aestronglyMeasurable).2 hf
  exact (mp_int h hf.aestronglyMeasurable).symm.trans (integral_prod _ i)

lemma en_perm (σ : Equiv.Perm ℕ) (n : ℕ) (hσ : ∀ i, i < n ↔ σ i < n) (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) (F : (Fin k → ℝ) → ℝ) :
    ∑ i ∈ range n, F (B.y s (fun q => g (σ q.1, q.2)) c i) = ∑ i ∈ range n, F (B.y s g c i) := by
  have : ∀ i, B.y s (fun q => g (σ q.1, q.2)) c i = B.y s g c (σ i) := fun i => by rw [y_yr, y_yr]
  simp only [this]
  exact Finset.sum_equiv σ (fun i => by simp only [Finset.mem_range]; exact hσ i) fun i _ => rfl

lemma Gs_perm (σ : Equiv.Perm ℕ) (n : ℕ) (hσ : ∀ i, i < n ↔ σ i < n) (g : ℕ × ℕ → ℝ) (x : TX (CI k p T)) :
    Gs B r T z s p ((n, fun q => g (σ q.1, q.2)), x) = Gs B r T z s p ((n, g), x) := by
  unfold Gs
  have : hBx (p := p) B r z s (n, fun q => g (σ q.1, q.2)) = hBx B r z s (n, g) := by
    funext c; unfold hBx CavB.en; dsimp only; rw [en_perm σ n hσ g c B.u]
  rw [this]

lemma perm_mp (σ : Equiv.Perm ℕ) : MeasurePreserving (fun y : (ℕ × ℕ → ℝ) × TX (CI k p T) => ((fun q : ℕ × ℕ => y.1 (σ q.1, q.2)), y.2)) (PY k p T) (PY k p T) :=
  (gInf_inj (f := fun q : ℕ × ℕ => (σ q.1, q.2)) (by rintro ⟨a, b⟩ ⟨a', b'⟩ h; simpa using h)).prod (MeasurePreserving.id _)

/-- The row average. -/
def Xr (B : CavB k m) (s : ℝ) (Ψ₁ Ψ₂ : (Fin k → ℝ) → ℝ) (x : ℕ × (ℕ × ℕ → ℝ)) (c c' : Fin p → Fin m) : ℝ :=
  (B.α * p)⁻¹ * ∑ i ∈ range x.1, Ψ₁ (B.y s x.2 c i) * Ψ₂ (B.y s x.2 c' i)

section

variable {Ψ₁ Ψ₂ : (Fin k → ℝ) → ℝ} (h₁ : ∀ h, |Ψ₁ h| ≤ 1) (h₂ : ∀ h, |Ψ₂ h| ≤ 1)

include h₁ h₂ in
lemma ΨΨ_abs (y y' : Fin k → ℝ) : |Ψ₁ y * Ψ₂ y'| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (h₁ _) (abs_nonneg _) (h₂ _)

include h₁ h₂ in
lemma Xr_abs (hN : 0 < B.α * p) (x : ℕ × (ℕ × ℕ → ℝ)) (c c' : Fin p → Fin m) : |Xr B s Ψ₁ Ψ₂ x c c'| ≤ x.1 / (B.α * p) := by
  unfold Xr
  rw [abs_mul, abs_of_pos (inv_pos.2 hN), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (inv_pos.2 hN).le
  calc _ ≤ ∑ _i ∈ range x.1, (1 : ℝ) := Finset.sum_le_sum fun i _ => ΨΨ_abs h₁ h₂ _ _
    _ = _ := by simp

lemma Xr_ins (n : ℕ) (g : ℕ × ℕ → ℝ) (c c' : Fin p → Fin m) : Xr B s Ψ₁ Ψ₂ (n, fun q => g (insR n q)) c c' = Xr B s Ψ₁ Ψ₂ (n, g) c c' := by
  unfold Xr
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [y_yr, insR, if_pos (Finset.mem_range.1 hi)]

lemma Xr_perm (σ : Equiv.Perm ℕ) (n : ℕ) (hσ : ∀ i, i < n ↔ σ i < n) (g : ℕ × ℕ → ℝ) (c c' : Fin p → Fin m) :
    Xr B s Ψ₁ Ψ₂ (n, fun q => g (σ q.1, q.2)) c c' = Xr B s Ψ₁ Ψ₂ (n, g) c c' := by
  unfold Xr
  congr 1
  have : ∀ (c : Fin p → Fin m) i, B.y s (fun q => g (σ q.1, q.2)) c i = B.y s g c (σ i) := fun c i => by rw [y_yr, y_yr]
  simp only [this]
  exact Finset.sum_equiv σ (fun i => by simp only [Finset.mem_range]; exact hσ i) fun i _ => rfl

lemma Xr_succ (hN : 0 < B.α * p) (h₁ : ∀ h, |Ψ₁ h| ≤ 1) (h₂ : ∀ h, |Ψ₂ h| ≤ 1) (n : ℕ) (g : ℕ × ℕ → ℝ) (c c' : Fin p → Fin m) :
    |Xr B s Ψ₁ Ψ₂ (n + 1, g) c c' - Xr B s Ψ₁ Ψ₂ (n, g) c c'| ≤ (B.α * p)⁻¹ := by
  unfold Xr
  dsimp only
  rw [Finset.sum_range_succ, mul_add, add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.2 hN)]
  exact mul_le_of_le_one_right (inv_pos.2 hN).le (ΨΨ_abs h₁ h₂ _ _)

lemma meas_Xr (hΨ₁ : Continuous Ψ₁) (hΨ₂ : Continuous Ψ₂) (c c' : Fin p → Fin m) : Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => Xr B s Ψ₁ Ψ₂ x c c' := by
  refine measurable_from_prod_countable_right fun n => ?_
  have h : ∀ i, Measurable fun g : ℕ × ℕ → ℝ => Ψ₁ (B.y s g c i) * Ψ₂ (B.y s g c' i) := fun i =>
    (hΨ₁.measurable.comp (measurable_y B s c i)).mul (hΨ₂.measurable.comp (measurable_y B s c' i))
  have h' : Measurable fun g : ℕ × ℕ → ℝ => ∑ i ∈ range n, Ψ₁ (B.y s g c i) * Ψ₂ (B.y s g c' i) := Finset.measurable_fun_sum _ fun i _ => h i
  exact h'.const_mul _

/-- The truncated deviation. -/
def Adev (B : CavB k m) (s : ℝ) (Ψ₁ Ψ₂ : (Fin k → ℝ) → ℝ) (F : ℕ → ℝ) (x : ℕ × (ℕ × ℕ → ℝ)) (l : ℕ) (c c' : Fin p → Fin m) : ℝ :=
  if (x.1 : ℝ) ≤ 3 * (B.α * p) then (Xr B s Ψ₁ Ψ₂ x c c' - F l) / 4 else 0

include h₁ h₂ in
lemma Adev_abs (hN : 0 < B.α * p) {F : ℕ → ℝ} (hF : ∀ l, |F l| ≤ 1) (x : ℕ × (ℕ × ℕ → ℝ)) (l : ℕ) (c c' : Fin p → Fin m) :
    |Adev B s Ψ₁ Ψ₂ F x l c c'| ≤ 1 := by
  unfold Adev
  split_ifs with h
  · have h3 : (x.1 : ℝ) / (B.α * p) ≤ 3 := (div_le_iff₀ hN).2 h
    have := Xr_abs (s := s) h₁ h₂ hN x c c'
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num)]
    exact (abs_sub _ _).trans (by have := hF l; linarith)
  · simp

/-- The change of the deviation when a row is added. -/
lemma Adev_succ (hN : 1 ≤ B.α * p) (h₁ : ∀ h, |Ψ₁ h| ≤ 1) (h₂ : ∀ h, |Ψ₂ h| ≤ 1) {F : ℕ → ℝ} (hF : ∀ l, |F l| ≤ 1) (n : ℕ) (g : ℕ × ℕ → ℝ) (l : ℕ) (c c' : Fin p → Fin m) :
    |Adev B s Ψ₁ Ψ₂ F (n + 1, g) l c c' - Adev B s Ψ₁ Ψ₂ F (n, g) l c c'| ≤ (B.α * p)⁻¹ + 2 * (|(n : ℝ) - B.α * p| / (B.α * p)) := by
  have hN0 : 0 < B.α * p := by linarith
  have hd : 0 ≤ |(n : ℝ) - B.α * p| / (B.α * p) := by positivity
  by_cases h : ((n + 1 : ℕ) : ℝ) ≤ 3 * (B.α * p)
  · have h' : (n : ℝ) ≤ 3 * (B.α * p) := by push_cast at h; linarith
    unfold Adev
    rw [if_pos h, if_pos h', ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := Xr_succ (s := s) hN0 h₁ h₂ n g c c'
    have h3 := abs_nonneg (Xr B s Ψ₁ Ψ₂ (n + 1, g) c c' - Xr B s Ψ₁ Ψ₂ (n, g) c c')
    linarith
  · have a := Adev_abs (s := s) h₁ h₂ hN0 hF (n + 1, g) l c c'
    have b := Adev_abs (s := s) h₁ h₂ hN0 hF (n, g) l c c'
    have h1 : 1 ≤ |(n : ℝ) - B.α * p| / (B.α * p) := by
      rw [le_div_iff₀ hN0, one_mul]
      push_cast at h
      exact le_trans (by linarith) (le_abs_self _)
    have := (inv_pos.2 hN0).le
    exact (abs_sub _ _).trans (by linarith)

lemma dev_rec {N x : ℝ} {n : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) (hX : |x| ≤ 1 + n / N) :
    |x| ≤ η + (if (n : ℝ) ≤ 3 * N then x / 4 else 0) * x / η + 2 * (|(n : ℝ) - N| / N) := by
  have hd : 0 ≤ |(n : ℝ) - N| / N := by positivity
  split_ifs with h
  · have h1 : |x| * η ≤ η * η + x / 4 * x := by nlinarith [sq_nonneg (|x| / 2 - η), sq_abs x]
    have h2 : |x| ≤ η + x / 4 * x / η := by rw [← sub_le_iff_le_add', le_div_iff₀ hη]; linarith
    linarith
  · have h1 : 1 + (n : ℝ) / N ≤ 2 * (|(n : ℝ) - N| / N) := by
      rw [← mul_div_assoc, one_add_div hN.ne']
      refine div_le_div_of_nonneg_right ?_ hN.le
      have := le_abs_self ((n : ℝ) - N); linarith
    simp only [zero_mul, zero_div]; linarith

/-- **The row averages in the system with one more row.** -/
lemma row_shift [hB : Fact B.OK] (hN : 0 < B.α * p) (hΨ₁ : Continuous Ψ₁) (hΨ₂ : Continuous Ψ₂) (h₁ : ∀ h, |Ψ₁ h| ≤ 1) (h₂ : ∀ h, |Ψ₂ h| ≤ 1) {F : ℕ → ℝ} (hF : ∀ l, |F l| ≤ 1) :
    ∫ ω : OX k p T, av2 (Gs B r T z s p ω) (fun c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2) ∂PO B T p =
      ∫ ω : OX k p T, av2 (Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) (fun c c' => Adev B s Ψ₁ Ψ₂ F (ω.1.1 + 1, ω.1.2) (meet c.1 c'.1) c.2 c'.2 *
        (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1))) ∂PO B T p := by
  have mA : ∀ l (c c' : Fin p → Fin m), Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => Adev B s Ψ₁ Ψ₂ F x l c c' := fun l c c' =>
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (((meas_Xr hΨ₁ hΨ₂ c c').sub_const _).div_const _) measurable_const
  have mG := meas_Gs (B := B) (r := r) (T := T) (z := z) (p := p) (s := s)
  have mGn : ∀ n : ℕ, Measurable fun y : (ℕ × ℕ → ℝ) × TX (CI k p T) => Gs B r T z s p ((n, y.1), y.2) := fun n => mG.comp (by fun_prop)
  have mψ : ∀ (c c' : Fin p → Fin m) (i : ℕ), Measurable fun g : ℕ × ℕ → ℝ => Ψ₁ (B.y s g c i) * Ψ₂ (B.y s g c' i) := fun c c' i =>
    (hΨ₁.measurable.comp (measurable_y B s c i)).mul (hΨ₂.measurable.comp (measurable_y B s c' i))
  set ψ : ℕ → (ℕ × ℕ → ℝ) → (Fin p → Fin m) → (Fin p → Fin m) → ℝ := fun i g c c' => Ψ₁ (B.y s g c i) * Ψ₂ (B.y s g c' i) with hψ
  -- the averages with one row
  set a : ℕ → ℕ → ℝ := fun n i => ∫ y, av2 (Gs B r T z s p ((n, y.1), y.2)) (fun c c' => Adev B s Ψ₁ Ψ₂ F (n, y.1) (meet c.1 c'.1) c.2 c'.2 * ψ i y.1 c.2 c'.2) ∂PY k p T with ha
  have bAψ : ∀ (x : ℕ × (ℕ × ℕ → ℝ)) l c c' i, |Adev B s Ψ₁ Ψ₂ F x l c c' * ψ i x.2 c c'| ≤ 1 := fun x l c c' i => by
    rw [abs_mul]; exact mul_le_one₀ (Adev_abs h₁ h₂ hN hF _ _ _ _) (abs_nonneg _) (ΨΨ_abs h₁ h₂ _ _)
  have mAψ : ∀ n i, Measurable fun y : (ℕ × ℕ → ℝ) × TX (CI k p T) => av2 (Gs B r T z s p ((n, y.1), y.2))
      (fun c c' => Adev B s Ψ₁ Ψ₂ F (n, y.1) (meet c.1 c'.1) c.2 c'.2 * ψ i y.1 c.2 c'.2) := fun n i =>
    meas_av2 (mGn n) fun c c' => ((mA _ _ _).comp (f := fun y : (ℕ × ℕ → ℝ) × TX (CI k p T) => (n, y.1)) (by fun_prop)).mul ((mψ _ _ _).comp measurable_fst)
  have iAψ : ∀ n i, Integrable (fun y : (ℕ × ℕ → ℝ) × TX (CI k p T) => av2 (Gs B r T z s p ((n, y.1), y.2))
      (fun c c' => Adev B s Ψ₁ Ψ₂ F (n, y.1) (meet c.1 c'.1) c.2 c'.2 * ψ i y.1 c.2 c'.2)) (PY k p T) := fun n i =>
    (integrable_const (1 : ℝ)).mono' (mAψ n i).aestronglyMeasurable (Eventually.of_forall fun y => av2_abs zero_le_one fun c c' => bAψ (n, y.1) _ _ _ _)
  -- the rows are exchangeable
  have hex : ∀ n i, i < n → a n i = a n (n - 1) := fun n i hi => by
    set σ := Equiv.swap i (n - 1) with hσd
    have hσ : ∀ j, j < n ↔ σ j < n := fun j => by
      rw [hσd, Equiv.swap_apply_def]; split_ifs <;> omega
    have h1 := mp_int (perm_mp (k := k) (p := p) (T := T) σ) (mAψ n (n - 1)).aestronglyMeasurable
    rw [ha]
    dsimp only
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Gs_perm σ n hσ]
    congr 1
    funext c c'
    have e1 : ∀ c : Fin p → Fin m, B.y s (fun q => y.1 (σ q.1, q.2)) c (n - 1) = B.y s y.1 c i := fun c => by
      rw [y_yr, y_yr]; simp only [hσd, Equiv.swap_apply_right]
    simp only [hψ, e1]
    unfold Adev
    dsimp only
    rw [Xr_perm σ n hσ]
  -- the left side
  have bL : ∀ (x : ℕ × (ℕ × ℕ → ℝ)) l c c', |Adev B s Ψ₁ Ψ₂ F x l c c' * Xr B s Ψ₁ Ψ₂ x c c'| ≤ 3 := fun x l c c' => by
    by_cases h : (x.1 : ℝ) ≤ 3 * (B.α * p)
    · have h3 : (x.1 : ℝ) / (B.α * p) ≤ 3 := (div_le_iff₀ hN).2 h
      rw [abs_mul]
      calc _ ≤ 1 * (3 : ℝ) := mul_le_mul (Adev_abs h₁ h₂ hN hF _ _ _ _) ((Xr_abs h₁ h₂ hN _ _ _).trans h3) (abs_nonneg _) zero_le_one
        _ = 3 := one_mul _
    · unfold Adev; rw [if_neg h]; simp
  have iL : Integrable (fun ω : OX k p T => av2 (Gs B r T z s p ω) (fun c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2)) (PO B T p) :=
    (integrable_const (3 : ℝ)).mono' (meas_av2 mG fun c c' => ((mA _ _ _).comp measurable_fst).mul ((meas_Xr hΨ₁ hΨ₂ _ _).comp measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun ω => av2_abs (by norm_num) fun c c' => bL _ _ _ _)
  have m1 : Measurable fun ω : OX k p T => (((ω.1.1 + 1, ω.1.2), ω.2) : OX k p T) := by fun_prop
  have iR : Integrable (fun ω : OX k p T => av2 (Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) (fun c c' => Adev B s Ψ₁ Ψ₂ F (ω.1.1 + 1, ω.1.2) (meet c.1 c'.1) c.2 c'.2 *
        ψ ω.1.1 ω.1.2 c.2 c'.2)) (PO B T p) := by
    refine (integrable_const (1 : ℝ)).mono' (meas_av2 (G := fun ω : OX k p T => Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) (mG.comp m1)
      fun c c' => ?_).aestronglyMeasurable (Eventually.of_forall fun ω => av2_abs zero_le_one fun c c' => bAψ (ω.1.1 + 1, ω.1.2) _ _ _ _)
    have a2 : Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => ψ x.1 x.2 c.2 c'.2 := measurable_from_prod_countable_right fun n => mψ _ _ n
    exact ((mA _ _ _).comp (measurable_fst.comp m1)).mul (a2.comp measurable_fst)
  rw [PO_int iL, PO_int iR]
  have e1 : ∀ n : ℕ, ∫ y, av2 (Gs B r T z s p ((n, y.1), y.2)) (fun c c' => Adev B s Ψ₁ Ψ₂ F (n, y.1) (meet c.1 c'.1) c.2 c'.2 * Xr B s Ψ₁ Ψ₂ (n, y.1) c.2 c'.2) ∂PY k p T =
      (n : ℝ) * ((B.α * p)⁻¹ * a n (n - 1)) := fun n => by
    have e2 : ∀ y : (ℕ × ℕ → ℝ) × TX (CI k p T), av2 (Gs B r T z s p ((n, y.1), y.2)) (fun c c' => Adev B s Ψ₁ Ψ₂ F (n, y.1) (meet c.1 c'.1) c.2 c'.2 * Xr B s Ψ₁ Ψ₂ (n, y.1) c.2 c'.2) =
        (B.α * p)⁻¹ * ∑ i ∈ range n, av2 (Gs B r T z s p ((n, y.1), y.2)) (fun c c' => Adev B s Ψ₁ Ψ₂ F (n, y.1) (meet c.1 c'.1) c.2 c'.2 * ψ i y.1 c.2 c'.2) := fun y => by
      rw [← av2_sum (range n) zero_le_one fun i c c' => bAψ (n, y.1) _ _ _ i]
      congr 1; funext c c'
      unfold Xr; dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [hψ]; ring
    simp only [e2]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => iAψ n i]
    have e3 : ∑ i ∈ range n, a n i = n * a n (n - 1) := by
      rw [Finset.sum_congr rfl fun i hi => hex n i (Finset.mem_range.1 hi)]; simp
    rw [show ∑ i ∈ range n, ∫ y, av2 (Gs B r T z s p ((n, y.1), y.2)) (fun c c' => Adev B s Ψ₁ Ψ₂ F (n, y.1) (meet c.1 c'.1) c.2 c'.2 * ψ i y.1 c.2 c'.2) ∂PY k p T =
      ∑ i ∈ range n, a n i from rfl, e3]; ring
  dsimp only
  simp only [e1]
  rw [pois_shift fun n => (B.α * p)⁻¹ * a n (n - 1), N_eq hB.out, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [mul_inv_cancel_left₀ hN.ne', Nat.add_sub_cancel]

lemma int_comb {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f₁ f₂ f₃ : Ω → ℝ} (i₁ : Integrable f₁ P) (i₂ : Integrable f₂ P)
    (i₃ : Integrable f₃ P) (a c d : ℝ) : Integrable (fun ω => a + c * (f₁ ω - f₂ ω) + d * f₃ ω) P ∧
    ∫ ω, (a + c * (f₁ ω - f₂ ω) + d * f₃ ω) ∂P = a + c * (∫ ω, f₁ ω ∂P - ∫ ω, f₂ ω ∂P) + d * ∫ ω, f₃ ω ∂P := by
  have j1 : Integrable (fun ω => f₁ ω - f₂ ω) P := i₁.sub i₂
  have j2 : Integrable (fun ω => a + c * (f₁ ω - f₂ ω)) P := (integrable_const a).add (j1.const_mul c)
  refine ⟨j2.add (i₃.const_mul d), ?_⟩
  rw [integral_add j2 (i₃.const_mul d), integral_add (integrable_const a) (j1.const_mul c), integral_const_mul, integral_const_mul, integral_sub i₁ i₂]
  simp

/-- `E|n − N|/N ≤ 1/√N`. -/
lemma pois_rel [hB : Fact B.OK] (hN : 0 < B.α * p) : Integrable (fun ω : OX k p T => |(ω.1.1 : ℝ) - B.α * p| / (B.α * p)) (PO B T p) ∧
    ∫ ω : OX k p T, |(ω.1.1 : ℝ) - B.α * p| / (B.α * p) ∂PO B T p ≤ (√(B.α * p))⁻¹ := by
  obtain ⟨i, h⟩ := pois_dev (N := (B.α * p).toNNReal)
  rw [N_eq hB.out] at h
  simp only [N_eq hB.out] at i h
  have hm : MeasurePreserving (fun ω : OX k p T => ω.1.1) (PO B T p) (poissonMeasure (B.α * p).toNNReal) :=
    (measurePreserving_fst (μ := poissonMeasure (B.α * p).toNNReal) (ν := gInf (ℕ × ℕ))).comp
      (measurePreserving_fst (μ := B.Q p) (ν := treeLaw (Pg (CI k p T))))
  have i' := i.div_const (B.α * p)
  refine ⟨(hm.integrable_comp i'.aestronglyMeasurable).2 i', ?_⟩
  rw [mp_int hm i'.aestronglyMeasurable, integral_div, div_le_iff₀ hN]
  refine h.trans (le_of_eq ?_)
  rw [inv_mul_eq_div, Real.div_sqrt]

/-- **The row averages follow the tree.** -/
theorem row_conc (B : CavB k m) [hB : Fact B.OK] {Ψ₁ Ψ₂ : (Fin k → ℝ) → ℝ} (hΨ₁ : Continuous Ψ₁) (hΨ₂ : Continuous Ψ₂) (h₁ : ∀ h, |Ψ₁ h| ≤ 1)
    (h₂ : ∀ h, |Ψ₂ h| ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ P₀ : ℕ, ∀ {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (z : ZPar k m t) {p : ℕ} {s : ℝ}
    (hz : Z3 z) (hp : 0 < p) (hP : P₀ ≤ p) (hs : SOK s p) {ρ : ℕ → KM k} {Qd : KM k} (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) {Dt : ℝ}
    (hD : epsO B r T z s p ρ Qd + 2 * k ^ 2 * (1 - s ^ 2 * p) ≤ Dt),
    Integrable (fun ω : OX k p T => av2 (Gs B r T z s p ω) fun c c' => |Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2 - FLr B r ρ Qd Ψ₁ Ψ₂ (meet c.1 c'.1)|) (PO B T p) ∧
    ∫ ω : OX k p T, av2 (Gs B r T z s p ω) (fun c c' => |Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2 - FLr B r ρ Qd Ψ₁ Ψ₂ (meet c.1 c'.1)|) ∂PO B T p ≤ ε + K₀ * Dt := by
  obtain ⟨K₁, hK₁, step⟩ := row_step B hΨ₁ hΨ₂ h₁ h₂ (show 0 < ε ^ 2 / 16 by positivity)
  -- the size
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → 1 ≤ B.α * p ∧ 4 / ε * ((B.α * p)⁻¹ + 2 * (√(B.α * p))⁻¹) + 2 * (√(B.α * p))⁻¹ ≤ ε / 2 := by
    have t1 : Tendsto (fun p : ℕ => B.α * (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hB.out.hα
    have t2 := t1.inv_tendsto_atTop
    have t3 := (Real.tendsto_sqrt_atTop.comp t1).inv_tendsto_atTop
    have t4 := ((t2.add (t3.const_mul 2)).const_mul (4 / ε)).add (t3.const_mul 2)
    simp only [mul_zero, add_zero] at t4
    have := (t1.eventually_ge_atTop 1).and (t4.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
    obtain ⟨P, hP⟩ := eventually_atTop.1 this
    exact ⟨P, fun p hp => by simpa using hP p hp⟩
  refine ⟨4 / ε * K₁, by positivity, P₀, ?_⟩
  intro t r hr T z p s hz hp hP hs ρ Qd hL Dt hD
  obtain ⟨hN1, hsm⟩ := hP₀ p hP
  have hN : 0 < B.α * p := by linarith
  set N := B.α * p with hNd
  set F : ℕ → ℝ := fun l => if l ≤ r then FLr B r ρ Qd Ψ₁ Ψ₂ l else 0 with hFd
  have hF : ∀ l, |F l| ≤ 1 := fun l => by
    simp only [hFd]
    split_ifs with h
    · exact FL_abs (rowVOK (B := B)) hr _ _ _ (fun _ => hΨ₁) (fun _ => hΨ₂) (fun _ => h₁) (fun _ => h₂) h
    · simp
  have hFm : ∀ c c' : Cf r p m, FLr B r ρ Qd Ψ₁ Ψ₂ (meet c.1 c'.1) = F (meet c.1 c'.1) := fun c c' => by simp only [hFd]; rw [if_pos (meet_le _ _)]
  simp only [hFm]
  have mG := meas_Gs (B := B) (r := r) (T := T) (z := z) (p := p) (s := s)
  have mA : ∀ l (c c' : Fin p → Fin m), Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => Adev B s Ψ₁ Ψ₂ F x l c c' := fun l c c' =>
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (((meas_Xr hΨ₁ hΨ₂ c c').sub_const _).div_const _) measurable_const
  have mX := fun c c' : Fin p → Fin m => meas_Xr (B := B) (s := s) hΨ₁ hΨ₂ c c'
  have mψ : ∀ (c c' : Fin p → Fin m), Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => Ψ₁ (B.y s x.2 c x.1) * Ψ₂ (B.y s x.2 c' x.1) := fun c c' =>
    measurable_from_prod_countable_right fun n => (hΨ₁.measurable.comp (measurable_y B s c n)).mul (hΨ₂.measurable.comp (measurable_y B s c' n))
  obtain ⟨iδ, bδ⟩ := pois_rel (B := B) (T := T) hN
  have sh := row_shift (B := B) (r := r) (T := T) (z := z) (s := s) hN hΨ₁ hΨ₂ h₁ h₂ hF
  obtain ⟨-, -, st⟩ := step hr T z hz hp hs hL hD
  have st1 := st (Adev B s Ψ₁ Ψ₂ F) mA (Adev_abs h₁ h₂ hN hF) (fun n g => by
    funext l c c'; unfold Adev; dsimp only; rw [Xr_ins])
  simp only [hFm] at st1
  have bA := Adev_abs (B := B) (p := p) (s := s) h₁ h₂ hN hF
  have bψ : ∀ (x : ℕ × (ℕ × ℕ → ℝ)) (c c' : Fin p → Fin m), |Ψ₁ (B.y s x.2 c x.1) * Ψ₂ (B.y s x.2 c' x.1)| ≤ 1 := fun x c c' => ΨΨ_abs h₁ h₂ _ _
  have m1 : Measurable fun ω : OX k p T => (((ω.1.1 + 1, ω.1.2), ω.2) : OX k p T) := by fun_prop
  -- the two test functions
  have ii : ∀ {f : OX k p T → Cf r p m → Cf r p m → ℝ}, (∀ c c', Measurable fun ω => f ω c c') → (∀ ω c c', |f ω c c'| ≤ 1) →
      Integrable (fun ω : OX k p T => av2 (Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) (f ω)) (PO B T p) := fun {f} hf hb =>
    (integrable_const (1 : ℝ)).mono' (meas_av2 (G := fun ω : OX k p T => Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) (mG.comp m1) hf).aestronglyMeasurable
      (Eventually.of_forall fun ω => av2_abs zero_le_one (hb ω))
  have ii0 : ∀ {f : OX k p T → Cf r p m → Cf r p m → ℝ} {A : ℝ}, 0 ≤ A → (∀ c c', Measurable fun ω => f ω c c') → (∀ ω c c', |f ω c c'| ≤ A) →
      Integrable (fun ω : OX k p T => av2 (Gs B r T z s p ω) (f ω)) (PO B T p) := fun {f A} hA hf hb =>
    (integrable_const A).mono' (meas_av2 mG hf).aestronglyMeasurable (Eventually.of_forall fun ω => av2_abs hA (hb ω))
  have pr1 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun ha hb => by rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
  have d1 : ∫ ω : OX k p T, av2 (Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) (fun c c' => Adev B s Ψ₁ Ψ₂ F (ω.1.1 + 1, ω.1.2) (meet c.1 c'.1) c.2 c'.2 *
        (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1))) ∂PO B T p -
      ∫ ω : OX k p T, av2 (Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) (fun c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 *
        (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1))) ∂PO B T p ≤ N⁻¹ + 2 * (√N)⁻¹ := by
    have j1 := ii (f := fun ω c c' => Adev B s Ψ₁ Ψ₂ F (ω.1.1 + 1, ω.1.2) (meet c.1 c'.1) c.2 c'.2 * (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1)))
      (fun c c' => ((mA _ _ _).comp (measurable_fst.comp m1)).mul ((mψ _ _).comp measurable_fst)) fun ω c c' => pr1 (bA _ _ _ _) (bψ ω.1 _ _)
    have j2 := ii (f := fun ω c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1)))
      (fun c c' => ((mA _ _ _).comp measurable_fst).mul ((mψ _ _).comp measurable_fst)) fun ω c c' => pr1 (bA _ _ _ _) (bψ ω.1 _ _)
    rw [← integral_sub j1 j2]
    refine (integral_mono (j1.sub j2) ((integrable_const N⁻¹).add (iδ.const_mul 2)) fun ω => ?_).trans ?_
    · simp only [Pi.sub_apply, Pi.add_apply]
      have hl := av2_lin (G := Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) zero_le_one zero_le_one
        (F := fun c c' => Adev B s Ψ₁ Ψ₂ F (ω.1.1 + 1, ω.1.2) (meet c.1 c'.1) c.2 c'.2 * (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1)))
        (F' := fun c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1)))
        (fun c c' => pr1 (bA _ _ _ _) (bψ ω.1 _ _)) (fun c c' => pr1 (bA _ _ _ _) (bψ ω.1 _ _)) 1 (-1)
      have hA0 : 0 ≤ N⁻¹ + 2 * (|(ω.1.1 : ℝ) - N| / N) := by positivity
      have hb := av2_abs (G := Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) hA0 (F := fun c c' =>
        1 * (Adev B s Ψ₁ Ψ₂ F (ω.1.1 + 1, ω.1.2) (meet c.1 c'.1) c.2 c'.2 * (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1))) +
        (-1) * (Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1)))) fun c c' => by
          rw [show ∀ a b ψ : ℝ, 1 * (a * ψ) + (-1) * (b * ψ) = (a - b) * ψ from fun a b ψ => by ring, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (bψ ω.1 _ _)).trans (Adev_succ hN1 h₁ h₂ hF _ _ _ _ _)
      rw [hl] at hb
      have := (abs_le.1 hb).2; linarith
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) (iδ.const_mul 2), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]; linarith
  -- the square of the truncated deviation
  have bAX : ∀ (x : ℕ × (ℕ × ℕ → ℝ)) l (c c' : Fin p → Fin m), |Adev B s Ψ₁ Ψ₂ F x l c c' * Xr B s Ψ₁ Ψ₂ x c c'| ≤ 3 := fun x l c c' => by
    by_cases h : (x.1 : ℝ) ≤ 3 * (B.α * p)
    · have h3 : (x.1 : ℝ) / (B.α * p) ≤ 3 := (div_le_iff₀ hN).2 h
      rw [abs_mul]
      calc _ ≤ 1 * (3 : ℝ) := mul_le_mul (bA _ _ _ _) ((Xr_abs h₁ h₂ hN _ _ _).trans h3) (abs_nonneg _) zero_le_one
        _ = 3 := one_mul _
    · unfold Adev; rw [if_neg h]; simp
  have j3 := ii0 (f := fun ω c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2) (A := 3) (by norm_num)
    (fun c c' => ((mA _ _ _).comp measurable_fst).mul ((mX _ _).comp measurable_fst)) fun ω c c' => bAX _ _ _ _
  have j4 := ii0 (f := fun ω c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * F (meet c.1 c'.1)) (A := 1) (by norm_num)
    (fun c c' => ((mA _ _ _).comp measurable_fst).mul_const _) fun ω c c' => pr1 (bA _ _ _ _) (hF _)
  have mdev : ∀ c c' : Cf r p m, Measurable fun ω : OX k p T => |Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2 - F (meet c.1 c'.1)| := fun c c' =>
    (((mX _ _).comp measurable_fst).sub_const _).abs
  have bdev : ∀ (ω : OX k p T) (c c' : Cf r p m), |Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2 - F (meet c.1 c'.1)| ≤ 1 + ω.1.1 / N := fun ω c c' =>
    (abs_sub _ _).trans (by have := Xr_abs (s := s) h₁ h₂ hN ω.1 c.2 c'.2; have := hF (meet c.1 c'.1); linarith)
  have hdom : ∀ᵐ ω ∂PO B T p, av2 (Gs B r T z s p ω) (fun c c' => |Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2 - F (meet c.1 c'.1)|) ≤
      ε / 4 + 4 / ε * (av2 (Gs B r T z s p ω) (fun c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2) -
        av2 (Gs B r T z s p ω) (fun c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * F (meet c.1 c'.1))) + 2 * (|(ω.1.1 : ℝ) - N| / N) := by
    filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
    have hB0 : (0 : ℝ) ≤ 1 + ω.1.1 / N := by positivity
    have hAF : ∀ c c' : Cf r p m, |Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2 - Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * F (meet c.1 c'.1)| ≤ 4 := fun c c' =>
      (abs_sub _ _).trans (by have := bAX ω.1 (meet c.1 c'.1) c.2 c'.2; have := pr1 (bA ω.1 (meet c.1 c'.1) c.2 c'.2) (hF (meet c.1 c'.1)); linarith)
    have hl := av2_lin (G := Gs B r T z s p ω) (by norm_num : (0 : ℝ) ≤ 3) zero_le_one
      (F := fun c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2)
      (F' := fun c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * F (meet c.1 c'.1)) (fun c c' => bAX _ _ _ _) (fun c c' => pr1 (bA _ _ _ _) (hF _)) (4 / ε) (-(4 / ε))
    have hl2 := av2_lin (G := Gs B r T z s p ω) (by positivity : (0 : ℝ) ≤ 4 / ε * 3 + 4 / ε * 1) zero_le_one
      (F := fun c c' => (4 / ε) * (Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2) + (-(4 / ε)) * (Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * F (meet c.1 c'.1)))
      (F' := fun _ _ => 1) (fun c c' => (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_pos (by positivity : 0 < 4 / ε)]; exact mul_le_mul_of_nonneg_left (bAX _ _ _ _) (by positivity))
        (by rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 / ε)]; exact mul_le_mul_of_nonneg_left (pr1 (bA _ _ _ _) (hF _)) (by positivity))))
      (fun _ _ => by simp) 1 (ε / 4 + 2 * (|(ω.1.1 : ℝ) - N| / N))
    have key : av2 (Gs B r T z s p ω) (fun c c' => |Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2 - F (meet c.1 c'.1)|) ≤
        av2 (Gs B r T z s p ω) (fun c c' => 1 * ((4 / ε) * (Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2) + (-(4 / ε)) * (Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * F (meet c.1 c'.1))) +
          (ε / 4 + 2 * (|(ω.1.1 : ℝ) - N| / N)) * 1) := by
      refine av2_le (A := max (1 + ω.1.1 / N) (1 * (4 / ε * 3 + 4 / ε * 1) + (ε / 4 + 2 * (|(ω.1.1 : ℝ) - N| / N)) * 1)) (hB0.trans (le_max_left _ _))
        (fun c c' => by rw [abs_abs]; exact (bdev ω c c').trans (le_max_left _ _)) (fun c c' => ?_) fun c c' => ?_
      · refine le_trans ?_ (le_max_right _ _)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [one_mul, one_mul]
          exact (abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul, abs_of_pos (by positivity : 0 < 4 / ε)]; exact mul_le_mul_of_nonneg_left (bAX _ _ _ _) (by positivity))
            (by rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 / ε)]; exact mul_le_mul_of_nonneg_left (pr1 (bA _ _ _ _) (hF _)) (by positivity)))
        · rw [abs_of_nonneg (by positivity)]
      · have h := dev_rec (N := N) hN (η := ε / 4) (by positivity) (bdev ω c c')
        refine h.trans (le_of_eq ?_)
        have e : (if (ω.1.1 : ℝ) ≤ 3 * N then (Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2 - F (meet c.1 c'.1)) / 4 else 0) = Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 := rfl
        rw [e]; field_simp; ring
    refine key.trans (le_of_eq ?_)
    rw [hl2, hl, av2_const]; ring
  obtain ⟨iR, eR⟩ := int_comb j3 j4 iδ (ε / 4) (4 / ε) 2
  have mL : Measurable fun ω : OX k p T => av2 (Gs B r T z s p ω) fun c c' => |Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2 - F (meet c.1 c'.1)| := meas_av2 mG mdev
  have nn : ∀ ω : OX k p T, 0 ≤ av2 (Gs B r T z s p ω) fun c c' => |Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2 - F (meet c.1 c'.1)| := fun ω => by unfold av2; positivity
  have iL : Integrable (fun ω : OX k p T => av2 (Gs B r T z s p ω) fun c c' => |Xr B s Ψ₁ Ψ₂ ω.1 c.2 c'.2 - F (meet c.1 c'.1)|) (PO B T p) :=
    iR.mono' mL.aestronglyMeasurable (hdom.mono fun ω h => by
      rw [Real.norm_eq_abs, abs_of_nonneg (nn ω)]; exact h)
  refine ⟨iL, (integral_mono_ae iL iR (hdom.mono fun ω h => h)).trans ?_⟩
  rw [eR, sh]
  have hst := (abs_le.1 st1).2
  have h5 : ∫ ω : OX k p T, av2 (Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) (fun c c' => Adev B s Ψ₁ Ψ₂ F (ω.1.1 + 1, ω.1.2) (meet c.1 c'.1) c.2 c'.2 *
        (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1))) ∂PO B T p -
      ∫ ω : OX k p T, av2 (Gs B r T z s p ω) (fun c c' => Adev B s Ψ₁ Ψ₂ F ω.1 (meet c.1 c'.1) c.2 c'.2 * F (meet c.1 c'.1)) ∂PO B T p ≤
      ε ^ 2 / 16 + K₁ * Dt + (N⁻¹ + 2 * (√N)⁻¹) := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4 / ε by positivity)
  have h7 : 4 / ε * (ε ^ 2 / 16 + K₁ * Dt + (N⁻¹ + 2 * (√N)⁻¹)) = ε / 4 + 4 / ε * K₁ * Dt + 4 / ε * (N⁻¹ + 2 * (√N)⁻¹) := by field_simp; ring
  linarith

end

end GaussianComparison.Cascade.Cav
