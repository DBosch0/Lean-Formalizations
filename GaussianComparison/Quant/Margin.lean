import Mathlib

/-! A residual certificate for a damped feedback pass. -/
namespace GaussianComparison.Quant
open scoped RealInnerProductSpace
open Finset
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Damped Gram operator for the remaining columns, including the current one. -/
def suffixGram (l : ℝ) (x : ℕ → E) (N j : ℕ) : E →ₗ[ℝ] E :=
  l • LinearMap.id + ∑ i ∈ Ico j N, (innerₛₗ ℝ (x i)).smulRight (x i)

private theorem suffix_step (l : ℝ) (x : ℕ → E) {N j : ℕ} (hj : j < N) (z : E) :
    suffixGram l x N j z = suffixGram l x N (j+1) z + ⟪x j, z⟫ • x j := by
  unfold suffixGram
  rw [← insert_Ico_add_one_left_eq_Ico hj, sum_insert (by simp)]
  simp [add_comm, add_left_comm]

/-- Direct energy estimate. The term from the current column controls the
target error even when the remaining columns do not span the space. -/
theorem margin_bound {l : ℝ} (hl : 0 < l) (x : ℕ → E) {N j : ℕ} (hj : j < N) (e : E) :
    |⟪x j, e⟫| ≤ ‖suffixGram l x N j e‖ / (2 * Real.sqrt l) := by
  have energy : l * ‖e‖ ^ 2 + ⟪x j, e⟫ ^ 2 ≤ ⟪e, suffixGram l x N j e⟫ := by
    rw [suffix_step l x hj, inner_add_right, real_inner_smul_right, real_inner_comm e (x j)]
    simp only [suffixGram, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.sum_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, inner_sum]
    have h : 0 ≤ ∑ i ∈ Ico (j+1) N, ⟪x i, e⟫ * ⟪e, x i⟫ :=
      sum_nonneg fun i _ => by rw [real_inner_comm e]; exact mul_self_nonneg _
    linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt l)]
  by_cases he : e = 0
  · simp [he]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  have h := energy.trans (real_inner_le_norm e _)
  have sq := sq_nonneg (Real.sqrt l * ‖e‖ - |⟪x j, e⟫|)
  rw [sub_sq, mul_pow, Real.sq_sqrt hl.le, sq_abs] at sq
  linarith

/-- Equality for a single real column and a unit state error. -/
theorem margin_sharp {l : ℝ} (hl : 0 < l) :
    let x : ℕ → ℝ := fun _ => Real.sqrt l
    0 < ‖suffixGram l x 1 0 1‖ ∧
    |⟪x 0, (1 : ℝ)⟫| = ‖suffixGram l x 1 0 1‖ / (2 * Real.sqrt l) := by
  intro x
  have h : suffixGram l x 1 0 1 = l + l := by
    simp [suffixGram, x, Real.mul_self_sqrt hl.le]
  rw [h, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < l + l)]
  refine ⟨by positivity, ?_⟩
  simp [x, abs_of_nonneg (Real.sqrt_nonneg l)]
  rw [eq_div_iff (by positivity : 2 * Real.sqrt l ≠ 0)]
  nlinarith [Real.sq_sqrt hl.le]

/-- If the computed target lies in an open interval of constant decisions whose
radius exceeds the error allowance, every decision agrees with the exact pass.
The rounding map includes the tie rule. The equation for v is the suffix solve. -/
theorem margin {l : ℝ} (hl : 0 < l) (x v z approx : ℕ → E) (N : ℕ)
    (w target radius : ℕ → ℝ) (Q : ℝ → ℝ)
    (hv : ∀ j < N, suffixGram l x N (j+1) (v j) = x j)
    (hz : z 0 = 0)
    (step : ∀ j < N, z (j+1) = z j +
      (Q (w j - ⟪x j, z j⟫) - (w j - ⟪x j, z j⟫)) • v j)
    (cell : ∀ j < N, ∀ b : ℝ, |target j - b| < radius j → Q b = Q (target j))
    (gap : ∀ j < N, |target j - (w j - ⟪x j, approx j⟫)| +
      ‖suffixGram l x N j (approx j) -
        ∑ i ∈ range j, (Q (target i) - w i) • x i‖ / (2 * Real.sqrt l) < radius j) :
    ∀ j < N, Q (w j - ⟪x j, z j⟫) = Q (target j) := by
  let c := fun j => ∑ i ∈ range j, (Q (target i) - w i) • x i
  have agree (j : ℕ) (hj : j < N) (inv : suffixGram l x N j (z j) = c j) :
      Q (w j - ⟪x j, z j⟫) = Q (target j) := by
    apply cell j hj
    have h := margin_bound hl x hj (approx j - z j)
    rw [map_sub, inv, inner_sub_right] at h
    refine lt_of_le_of_lt ?_ (gap j hj)
    rw [show target j - (w j - ⟪x j, z j⟫) =
      target j - (w j - ⟪x j, approx j⟫) - (⟪x j, approx j⟫ - ⟪x j, z j⟫) by ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl h)
  have invariant (j : ℕ) (hj : j ≤ N) : suffixGram l x N j (z j) = c j := by
    induction j with
    | zero => simp [hz, c]
    | succ j ih =>
      have h : j < N := hj
      have prev := ih h.le
      rw [step j h, agree j h prev, map_add, map_smul, hv j h]
      rw [suffix_step l x h] at prev
      rw [show c (j+1) = c j + (Q (target j) - w j) • x j from sum_range_succ _ _, ← prev]
      rw [show Q (target j) - (w j - ⟪x j, z j⟫) =
        ⟪x j, z j⟫ + (Q (target j) - w j) by ring, add_smul, add_assoc]
  exact fun j hj => agree j hj (invariant j hj.le)

end
end GaussianComparison.Quant
