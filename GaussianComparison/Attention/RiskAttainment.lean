import GaussianComparison.Attention.LimitThm
import GaussianComparison.Attention.LowerBoundK

/-! The infima in the empirical bounds are minima on closed feasible sets.
The positive ridge coefficient bounds every entry on a sublevel set. -/
open Matrix Finset Real
namespace GaussianComparison.Attention
open Explore

private lemma attain {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f) {S : Set E} (hs : IsClosed S) (hne : S.Nonempty)
    {c : ℝ} (hc : 0 < c) (hr : ∀ x, c * ‖x‖ ^ 2 ≤ f x) :
    ∃ x ∈ S, IsMinOn f S x ∧ sInf (f '' S) = f x := by
  obtain ⟨z,hz⟩ := hne
  let R := √(f z / c)
  have sub (y : E) (hy : f y ≤ f z) : y ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_sqrt_of_sq_le ((le_div_iff₀ hc).mpr (by rw [mul_comm]; exact (hr y).trans hy))
  obtain ⟨x,hx,h⟩ := ((isCompact_closedBall (0 : E) R).inter_right hs).exists_isMinOn
    ⟨z,sub z le_rfl,hz⟩ hf.continuousOn
  have hm : IsMinOn f S x := by
    intro y hy
    by_cases he : f y ≤ f z
    · exact h ⟨sub y he,hy⟩
    · exact (h (show z ∈ _ from ⟨sub z le_rfl,hz⟩)).trans (le_of_not_ge he)
  exact ⟨x,hx.2,hm,IsLeast.csInf_eq ⟨⟨x,hx.2,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hm hy⟩⟩

theorem minRisk_attained (P : Params) {n d : ℕ} (hn : 0 < n) (u Qs : Fin d → ℝ)
    (x : Data n d) {S : Set (Fin d → ℝ)} (hs : IsClosed S) (hne : S.Nonempty) :
    ∃ Q ∈ S, IsMinOn (risk P u Qs x) S Q ∧ minRisk P u Qs x S = risk P u Qs x Q := by
  have hSm (i k : Fin 2) : Continuous fun h : Fin 2 → ℝ => Sm h i k := by
    have a1 : Continuous s1 := continuous_logit.comp (by fun_prop)
    have a2 : Continuous s2 := continuous_logit.comp (by fun_prop)
    fin_cases i <;> fin_cases k
    · exact a1
    · exact continuous_const.sub a1
    · exact continuous_const.sub a2
    · exact a2
  have hf (μ : Fin n) : Continuous fun Q => Sm (fields u Q (x μ)) :=
    continuous_matrix fun i j => (hSm i j).comp (by unfold fields mOv; fun_prop)
  have hc : Continuous (risk P u Qs x) := by
    unfold risk fro2
    fun_prop
  have hp := P.hlam
  refine attain hc hs hne (c := (n : ℝ)⁻¹ * (P.lam/2)) (by positivity) ?_
  intro Q
  have h0 : 0 ≤ Q ⬝ᵥ Q := sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : ‖Q‖ ≤ √(Q ⬝ᵥ Q) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs,sq_abs,pow_two]
    exact single_le_sum (f := fun j => Q j * Q j) (fun j _ => mul_self_nonneg _) (mem_univ i)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [sq_sqrt h0] at h2
  unfold risk
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le
    (sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)

open scoped Matrix.Norms.Elementwise in
theorem minRiskK_attained (M : GenModel) {n d : ℕ} (hn : 0 < n)
    (E : Matrix (Fin d) (Fin M.s) ℝ) (x : DataK M n d)
    {S : Set (Matrix (Fin d) (Fin M.k) ℝ)} (hs : IsClosed S) (hne : S.Nonempty) :
    ∃ W ∈ S, IsMinOn (riskK M E x) S W ∧ minRiskK M E x S = riskK M E x W := by
  have hp := M.hlam
  refine attain (KLin.continuous_riskK_W M E x) hs hne
    (c := (n : ℝ)⁻¹ * (M.lam/2)) (by positivity) ?_
  intro W
  have h0 : 0 ≤ fro2 W := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ‖W‖ ≤ √(fro2 W) := by
    refine (Matrix.norm_le_iff (sqrt_nonneg _)).mpr fun i j => le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs,sq_abs]
    refine le_trans (single_le_sum (f := fun k => W i k ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)) ?_
    exact single_le_sum (f := fun a => ∑ k, W a k ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [sq_sqrt h0] at h2
  unfold riskK
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le
    (sum_nonneg fun _ _ => (M.gbd _ _).1)
    (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
end GaussianComparison.Attention
