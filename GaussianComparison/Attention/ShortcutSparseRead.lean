import GaussianComparison.Attention.ShortcutGaussianRough
import GaussianComparison.Static.MGordon
namespace GaussianComparison.Attention.Shortcut
open Real Finset ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {n : ℕ} {s : Finset (Fin n)}

theorem lift_adjoint {A : E →L[ℝ] G} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c*‖x‖ ≤ ‖adjoint A x‖) (y : G) :
    ∃ z, A z = y ∧ c*‖z‖ ≤ ‖y‖ := by
  let B := A.comp (adjoint A)
  have hi (x : G) : ‖adjoint A x‖^2 = ⟪x,B x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,adjoint_inner_left]; rfl
  have hb (x : G) (hx : B x = 0) : x = 0 := by
    have he := hi x
    rw [hx,inner_zero_right] at he
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right
      ((h x).trans (by nlinarith)) hc) (norm_nonneg _))
  have hj : Function.Injective B.toLinearMap := fun x z hx =>
    sub_eq_zero.mp (hb _ (by rw [map_sub]; exact sub_eq_zero.mpr hx))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hj y
  change B x = y at hx
  refine ⟨adjoint A x,hx,?_⟩
  by_cases he : x = 0
  · simp [he]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr he)
  have hh := hi x
  rw [hx] at hh
  linarith only [hh,real_inner_le_norm x y,
    mul_le_mul_of_nonneg_right (h x) (norm_nonneg (adjoint A x))]

abbrev SparseVec (s : Finset (Fin n)) := EuclideanSpace ℝ (↥s × Fin 2)

def readMap (X : Fin n → Example E) (s : Finset (Fin n)) (u : E) : E →L[ℝ] SparseVec s :=
  LinearMap.toContinuousLinearMap {
    toFun := selectedFields X s u
    map_add' := by
      intro a b
      ext ⟨i,j⟩
      fin_cases j <;> simp [selectedFields,inner_add_right]
    map_smul' := by
      intro a b
      ext ⟨i,j⟩
      fin_cases j <;> simp [selectedFields,real_inner_smul_right] }

theorem readMap_sq (X : Fin n → Example E) (s : Finset (Fin n)) (u w : E) :
    ‖readMap X s u w‖^2 = ∑ i ∈ s, pairFieldsSq (X i) u w := by
  exact selected_sq_eq X s u w

theorem readMap_norm {X : Fin n → Example E} (s : Finset (Fin n)) {u : E}
    (h : ∀ w, ∑ i, pairFieldsSq (X i) u w ≤ 10*n*‖w‖^2) :
    ‖readMap X s u‖ ≤ 4*√(n:ℝ) := by
  apply opNorm_le_bound _ (by positivity)
  intro w
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),readMap_sq,mul_pow,mul_pow,sq_sqrt (by positivity)]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by
    unfold pairFieldsSq; positivity)).trans ((h w).trans (by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖w‖)]))

theorem readMap_shift (X : Fin n → Example E) (s : Finset (Fin n)) {u : E} (hu : ‖u‖ ≤ 1) :
    ‖readMap X s u-readMap X s 0‖ ≤ √(2*(s.card:ℝ)) := by
  apply opNorm_le_bound _ (by positivity)
  intro w
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,sq_sqrt (by positivity)]
  change ‖selectedFields X s u w-selectedFields X s 0 w‖^2 ≤ _
  rw [EuclideanSpace.norm_eq,sq_sqrt (by positivity),Fintype.sum_prod_type]
  simp only [PiLp.sub_apply,selectedFields,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Real.norm_eq_abs,sq_abs,inner_add_left,inner_sub_left,
    add_zero,sub_zero,add_sub_cancel_left,sub_sub_cancel_left,neg_sq,Finset.sum_const,
    card_univ,Fintype.card_coe,nsmul_eq_mul]
  have hh := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm u w).trans
    (mul_le_of_le_one_left (norm_nonneg _) hu)) 2
  rw [sq_abs] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) s.card)]

end
end GaussianComparison.Attention.Shortcut
