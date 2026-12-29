import GaussianComparison.Attention.ShortcutDelayMatrix
namespace GaussianComparison.Attention.Shortcut
open Module Metric ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (P : Submodule ℝ E) (w : E)

def enlarge := P ⊔ Submodule.span ℝ ({w} : Set E)
def freshAxis := ‖Pᗮ.starProjection w‖⁻¹ • Pᗮ.starProjection w

theorem enlarge_rank : finrank ℝ (enlarge P w) ≤ finrank ℝ P+1 := by
  have hi := finrank_span_le_card (R := ℝ) ({w} : Set E)
  simp at hi
  have he := P.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ ({w} : Set E))
  unfold enlarge
  omega

omit [FiniteDimensional ℝ E] in
theorem enlarge_self : w ∈ enlarge P w :=
  (show Submodule.span ℝ ({w} : Set E) ≤ enlarge P w from le_sup_right) (Submodule.subset_span (Set.mem_singleton w))

theorem axis_outside : freshAxis P w ∈ Pᗮ :=
  Pᗮ.smul_mem _ (Pᗮ.starProjection_apply_mem w)

theorem fresh_enlarged : freshAxis P w ∈ enlarge P w := by
  unfold freshAxis
  rw [Submodule.starProjection_orthogonal,sub_apply,id_apply]
  exact (enlarge P w).smul_mem _ ((enlarge P w).sub_mem (enlarge_self P w)
    ((show P ≤ enlarge P w from le_sup_left) (P.starProjection_apply_mem w)) )

theorem fresh_norm : freshAxis P w = 0 ∨ ‖freshAxis P w‖ = 1 := by
  by_cases he : Pᗮ.starProjection w = 0
  · left; simp [freshAxis,he]
  · right
    rw [freshAxis,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]

theorem fresh_component :
    ‖Pᗮ.starProjection w‖ • freshAxis P w = Pᗮ.starProjection w := by
  by_cases he : Pᗮ.starProjection w = 0
  · simp [he]
  rw [freshAxis,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr he),one_smul]

theorem unseen_zero {x : E} (hx : x ∈ P) : Pᗮ.starProjection x = 0 := by
  rw [Submodule.starProjection_orthogonal,sub_apply,id_apply,
    Submodule.starProjection_eq_self_iff.mpr hx,sub_self]

theorem outside_inner {z : E} (hz : z ∈ Pᗮ) (x : E) :
    ⟪z,Pᗮ.starProjection x⟫_ℝ = ⟪z,x⟫_ℝ := by
  rw [← Pᗮ.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hz]

theorem unseen_enlarge (x : E) :
    (enlarge P w)ᗮ.starProjection x = Pᗮ.starProjection x-⟪freshAxis P w,x⟫_ℝ • freshAxis P w := by
  let z := Pᗮ.starProjection x-⟪freshAxis P w,x⟫_ℝ • freshAxis P w
  have hz : z ∈ Pᗮ := Pᗮ.sub_mem (Pᗮ.starProjection_apply_mem x)
    (Pᗮ.smul_mem _ (axis_outside P w))
  have he : ⟪freshAxis P w,z⟫_ℝ = 0 := by
    unfold z
    rw [inner_sub_right,outside_inner P (axis_outside P w),
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    rcases fresh_norm P w with h|h <;> simp [h]
  have hw : ⟪w,z⟫_ℝ = 0 := by
    rw [real_inner_comm,← outside_inner P hz w,← fresh_component,real_inner_smul_right,
      real_inner_comm,he,mul_zero]
  have hi : z ∈ (enlarge P w)ᗮ := by
    apply ((enlarge P w).mem_orthogonal z).mpr
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [inner_add_left,real_inner_smul_left,hw,(P.mem_orthogonal z).mp hz a ha]
    ring
  have hu : x-z ∈ enlarge P w := by
    unfold z
    rw [Submodule.starProjection_orthogonal,sub_apply,id_apply,show x-(x-P.starProjection x-⟪freshAxis P w,x⟫_ℝ • freshAxis P w) =
      P.starProjection x+⟪freshAxis P w,x⟫_ℝ • freshAxis P w by abel]
    exact (enlarge P w).add_mem ((show P ≤ enlarge P w from le_sup_left) (P.starProjection_apply_mem x))
      ((enlarge P w).smul_mem _ (fresh_enlarged P w))
  have ht := unseen_zero _ hu
  rw [map_sub,Submodule.starProjection_eq_self_iff.mpr hi] at ht
  exact sub_eq_zero.mp ht


theorem unseen_distance : ‖Pᗮ.starProjection w‖ = infDist w (P : Set E) := by
  apply le_antisymm
  · apply (le_infDist ⟨0,P.zero_mem⟩).mpr
    intro x hx
    have hi := Pᗮ.norm_orthogonalProjectionOnto_apply_le (w-x)
    change ‖Pᗮ.starProjection (w-x)‖ ≤ _ at hi
    rw [map_sub,unseen_zero P hx,sub_zero] at hi
    rwa [dist_eq_norm]
  · rw [Submodule.starProjection_orthogonal,sub_apply,id_apply,← dist_eq_norm]
    exact infDist_le_dist_of_mem (P.starProjection_apply_mem _)

theorem fresh_dot : ⟪freshAxis P w,w⟫_ℝ = ‖Pᗮ.starProjection w‖ := by
  rw [← outside_inner P (axis_outside P w) w]
  by_cases hz : Pᗮ.starProjection w = 0
  · simp [hz]
  rw [freshAxis,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]

end
end GaussianComparison.Attention.Shortcut
