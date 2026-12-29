import GaussianComparison.Attention.Explore
import GaussianComparison.Limit.Transport

/-! A triangular realization of each state covariance, with a triangular
inverse for whitening the adapted row functions. -/
open Matrix Finset GaussianComparison.Limit GaussianComparison.Attention.Explore
noncomputable section
namespace GaussianComparison.AMP

abbrev Sq (K : ℕ) := Matrix (Fin K) (Fin K) ℝ
variable {K : ℕ}

structure Factor (C : Sq K) where
  L : Sq K
  gram : L * Lᵀ = C
  lower : ∀ i j, i < j → L i j = 0
  unit : IsUnit L.det

private lemma expanded (x : Fin K → Fin K → ℝ) (i : Fin K) :
    x i = ∑ j, (x i ⬝ᵥ gs x j) • gs x j := by
  conv_lhs => rw [gs_expand x i]
  rw [← dot_gs_self, ← sum_ite_eq' univ i (fun j => (x i ⬝ᵥ gs x j) • gs x j)
    |>.trans (ite_eq_left (mem_univ i)), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with e|e|e
  · simp [e,e.ne]
  · subst i; simp
  · simp [e.not_gt,e.ne',dot_gs_of_lt x e]

theorem factor_exists {C : Sq K} (hC : C.PosDef) : Nonempty (Factor C) := by
  let X := psdFactor hC.posSemidef
  let L : Sq K := Matrix.of fun i j => X i ⬝ᵥ gs X j
  have hg : L * Lᵀ = C := by
    have e : X * Xᵀ = C := psdFactor_mul_transpose hC.posSemidef
    rw [← e]
    ext i j
    change (∑ l, (X i ⬝ᵥ gs X l) * (X j ⬝ᵥ gs X l)) = X i ⬝ᵥ X j
    conv_rhs => lhs; rw [expanded X i]
    rw [sum_dotProduct]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (gs X l)]
  have hu := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  rw [← hg, det_mul] at hu
  exact ⟨L,hg,fun i j hij => dot_gs_of_lt X hij,isUnit_of_mul_isUnit_left hu⟩

namespace Factor
variable {C : Sq K} (T : Factor C)

theorem inv_lower (i j : Fin K) (hij : i < j) : T.L⁻¹ i j = 0 := by
  have : Invertible T.L := ((Matrix.isUnit_iff_isUnit_det _).mpr T.unit).invertible
  have h : T.L.BlockTriangular (fun i => OrderDual.toDual i) := fun i j hij => T.lower i j hij
  exact blockTriangular_inv_of_blockTriangular h hij

theorem whiten : T.L⁻¹ * C * T.L⁻¹ᵀ = 1 := by
  have hg := T.gram
  calc
    _ = T.L⁻¹ * (T.L * T.Lᵀ) * T.L⁻¹ᵀ := by rw [hg]
    _ = _ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ T.unit, Matrix.one_mul,
        ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ T.unit, transpose_one]

end Factor
end GaussianComparison.AMP
