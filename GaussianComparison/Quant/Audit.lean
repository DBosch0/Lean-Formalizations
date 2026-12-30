import Mathlib

/-! Product tests for independent windows. -/
namespace GaussianComparison.Quant.Audit
open MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Markov's inequality with strict rejection, including a zero mean. -/
private theorem reject {f : Ω → ℝ} (hf : Integrable f P) (hf0 : 0 ≤ f)
    {d : ℝ} (hd : 0 < d) :
    P.real {x | (∫ ω, f ω ∂P) < d * f x} ≤ d := by
  rcases (integral_nonneg hf0 : 0 ≤ ∫ ω, f ω ∂P).eq_or_lt with h | h
  · have hz := (integral_eq_zero_iff_of_nonneg hf0 hf).mp h.symm
    have hs : ∀ᵐ x ∂P, ¬ (∫ ω, f ω ∂P) < d * f x := by
      filter_upwards [hz] with x hx
      simp [← h, hx]
    have null := ae_iff.mp hs
    simp only [not_not] at null
    rw [measureReal_def, null, ENNReal.toReal_zero]
    exact hd.le
  let b := (∫ ω, f ω ∂P) / d
  have hb : 0 < b := div_pos h hd
  refine (measureReal_mono (μ := P) (s₂ := {x | b ≤ f x})
    (fun x hx => ((div_lt_iff₀' hd).mpr hx).le)).trans ?_
  apply le_of_mul_le_mul_left _ hb
  rw [show b*d = ∫ ω, f ω ∂P from div_mul_cancel₀ _ hd.ne']
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf0) hf b

theorem product_test (m : ℕ) {f : Ω → ℝ} (hf : Integrable f P) (hf0 : 0 ≤ f)
    {d : ℝ} (hd : 0 < d) :
    (Measure.pi (fun _ : Fin m => P)).real
      {x | (∫ ω, f ω ∂P)^m < d * ∏ i, f (x i)} ≤ d := by
  have h := reject (P := Measure.pi (fun _ : Fin m => P))
    (f := fun x => ∏ i, f (x i))
    (Integrable.fintype_prod (f := fun _ => f) fun _ => hf)
    (fun x => Finset.prod_nonneg fun i _ => hf0 (x i)) hd
  simpa only [integral_fintype_prod_eq_pow, Fintype.card_fin] using h


variable {J : Type*} [Fintype J] [Nonempty J]

omit [IsProbabilityMeasure P] in
theorem simultaneous (bad : J → Set Ω) {δ : ℝ}
    (h : ∀ j, P.real (bad j) ≤ δ / Fintype.card J) :
    P.real (⋃ j, bad j) ≤ δ := by
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
    (fun j _ => h j)).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀ _ (by positivity)]

def limit {m : ℕ} (d c : ℝ) (z : Fin m → ℝ) :=
  c - (d * ∏ i, (c - z i)) ^ ((m : ℝ)⁻¹)

/-- Arbitrary dependence across rivals within each window is allowed. -/
theorem fresh_windows {m : ℕ} (hm : m ≠ 0) (Z : J → Ω → ℝ) (c : J → ℝ)
    (hZ : ∀ j, Integrable (Z j) P) (cap : ∀ j x, Z j x ≤ c j) {δ : ℝ} (hd : 0 < δ) :
    (Measure.pi (fun _ : Fin m => P)).real
      (⋃ j, {x | limit (δ / Fintype.card J) (c j) (fun i => Z j (x i)) <
        ∫ ω, Z j ω ∂P}) ≤ δ := by
  apply simultaneous
  intro j
  have h : 0 < δ / Fintype.card J := by positivity
  have hi : Integrable (fun x => c j - Z j x) P := (integrable_const _).sub (hZ j)
  have h0 : 0 ≤ fun x => c j - Z j x := fun x => sub_nonneg.mpr (cap j x)
  refine le_trans (measureReal_mono ?_) (product_test m hi h0 h)
  intro x hx
  have h' := integral_nonneg (μ := P) h0
  simp only [Set.mem_ofPred_eq, limit] at hx
  have hp : 0 ≤ δ / Fintype.card J * ∏ i, (c j - Z j (x i)) :=
    mul_nonneg h.le (Finset.prod_nonneg fun i _ => h0 _)
  refine lt_of_lt_of_eq (pow_lt_pow_left₀ ?_ h' hm) (Real.rpow_inv_natCast_pow hp hm)
  rw [integral_sub (integrable_const _) (hZ j), integral_const, probReal_univ, one_smul]
  exact sub_lt_comm.mp hx

/-- Taking the positive part accounts for the selected candidate itself. -/
theorem excess (selected : ℝ) (rival U : J → ℝ)
    (h : ∀ j, selected - rival j ≤ U j) :
    selected - min selected (Finset.univ.inf' Finset.univ_nonempty rival) ≤
      max 0 (Finset.univ.sup' Finset.univ_nonempty U) := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty rival
  have h₁ := (h j).trans (Finset.le_sup' U hj)
  rw [he]
  grind

open ProbabilityTheory

/-- Even validity only for laws on the two values z and c forces this lower
bound on the output at a constant sample. -/
theorem sharp {m : ℕ} (hm : m ≠ 0) {δ z c : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
    (hz : z ≤ c) (U : (Fin m → ℝ) → ℝ)
    (valid : ∀ p : unitInterval,
      let Q := bernoulliMeasure true false p
      let Z := fun b : Bool => if b then z else c
      (Measure.pi (fun _ : Fin m => Q)).real
        {x | U (fun i => Z (x i)) < ∫ b, Z b ∂Q} ≤ δ) :
    limit δ c (fun _ : Fin m => z) ≤ U (fun _ => z) := by
  let t := δ ^ ((m : ℝ)⁻¹)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := Real.rpow_lt_one hd.le hd1 (by positivity)
  have hlim : limit δ c (fun _ : Fin m => z) = c - t*(c-z) := by
    simp only [limit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Real.mul_rpow hd.le (by exact pow_nonneg (sub_nonneg.mpr hz) _),
      Real.pow_rpow_inv_natCast (sub_nonneg.mpr hz) hm]
  rw [hlim]
  by_contra! h
  let u := U (fun _ => z)
  have hδ : 0 < c-t*(c-z)-u := sub_pos.mpr h
  have hden : 0 < c-z+1 := by linarith
  obtain ⟨e, he, he'⟩ := exists_between (lt_min (sub_pos.mpr ht1) (div_pos hδ hden))
  have he₁ := (lt_min_iff.mp he').1
  have he₂ := (lt_div_iff₀ hden).mp (lt_min_iff.mp he').2
  let p : unitInterval := ⟨t+e, by constructor <;> linarith⟩
  let Q := bernoulliMeasure true false p
  let S : Set Bool := {true}
  have prob : Q.real S = t+e :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by decide)
  have all : (Measure.pi (fun _ : Fin m => Q)).real (Set.pi Set.univ (fun _ => S)) =
      (t+e)^m := by
    rw [measureReal_def, Measure.pi_pi]
    simp [← measureReal_def, prob]
  have gt : δ < (t+e)^m := by
    exact (Real.rpow_inv_natCast_pow hd.le hm).symm.trans_lt
      (pow_lt_pow_left₀ (by exact lt_add_of_pos_right t he) ht.le hm)
  apply gt.not_ge
  rw [← all]
  refine le_trans (measureReal_mono ?_) (valid p)
  intro x hx
  have hx' : ∀ i, x i = true := fun i => hx i (Set.mem_univ i)
  simp only [Set.mem_ofPred_eq, hx', Bool.false_eq_true, ↓reduceIte, integral_bernoulliMeasure, smul_eq_mul, p]
  change u < _
  nlinarith

end
end GaussianComparison.Quant.Audit
