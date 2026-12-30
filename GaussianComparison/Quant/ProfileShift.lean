import GaussianComparison.Quant.ProfileSpace

/-! Moduli independent of the matrix size for the initial data. -/
namespace GaussianComparison.Quant.ProfileShift
open Profile BlockData Finset
noncomputable section
variable {a h v : ℝ} (A : Data a h v) {z y t : ℝ}

theorem trace (hz : 0 ≤ z) (hy : 0 ≤ y) :
    |J A.l A.T z - J A.l A.T y| ≤ h/a^2*|z-y| := by
  have hd : (0:ℝ) < Fintype.card A.P := by positivity
  unfold J avg
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g:=fun _ => h/a^2*|z-y|) ?_).trans_eq (by simp [mul_comm])
  intro i _
  have hp := A.pos.trans_le (A.low i)
  have he : A.T i i/(A.l i+z) - A.T i i/(A.l i+y) =
      A.T i i/((A.l i+z)*(A.l i+y))*(y-z) := by field_simp; ring
  obtain ⟨hl,ht⟩ := diag A i
  have := A.pos
  rw [he,abs_mul,abs_of_nonneg (by positivity),abs_sub_comm y z]
  refine mul_le_mul_of_nonneg_right (div_le_div₀ (positive A).le ht (by positivity) ?_)
    (abs_nonneg _)
  rw [sq]
  exact mul_le_mul ((A.low i).trans (by linarith)) ((A.low i).trans (by linarith))
    A.pos.le (by positivity)

theorem fit (hz : 0 ≤ z) (hy : 0 ≤ y) :
    |L A.l A.w z - L A.l A.w y| ≤ |z-y| := by
  have hd : (0:ℝ) < Fintype.card A.P := by positivity
  unfold L avg
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hd,div_le_iff₀ hd,
    mul_comm,← energy A,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  have hp := A.pos.trans_le (A.low i)
  have he : z*A.l i/(A.l i+z)-y*A.l i/(A.l i+y) =
      A.l i^2/((A.l i+z)*(A.l i+y))*(z-y) := by field_simp; ring
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),he,abs_mul,abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ?_) (sq_nonneg _)
  rw [div_le_one (by positivity),sq]
  gcongr <;> linarith

def difference (z y : ℝ) (i : A.P) :=
  (a*A.l i/((A.l i+z)*(A.l i+y)))*A.w i

theorem change (hz : 0 ≤ z) (hy : 0 ≤ y) :
    err A.l A.w z - err A.l A.w y = ((z-y)/a) • difference A z y ∧
    ∑ i, difference A z y i ^ 2 ≤ (Fintype.card A.P:ℝ) := by
  have ha := A.pos
  constructor
  · ext i
    have hp := ha.trans_le (A.low i)
    simp only [err,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,difference]
    field_simp
    ring
  rw [← energy A]
  refine sum_le_sum fun i _ => ?_
  have hp := ha.trans_le (A.low i)
  rw [difference,mul_pow]
  refine mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) ?_)
  rw [div_le_one (by positivity)]
  exact mul_le_mul ((A.low i).trans (by linarith)) (by linarith) hp.le (by positivity)

theorem kernel (hz : 0 ≤ z) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    |K A.l A.T A.w z t - K A.l A.T A.w y t| ≤ (h/a)*|z-y| := by
  have hd : (0:ℝ) < Fintype.card A.P := by positivity
  obtain ⟨he,hdiff⟩ := change A hz hy
  have hh : |bil A.T (difference A z y) (err A.l A.w t)| ≤ h * Fintype.card A.P := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add hdiff (err_bound A ht)) (positive A).le
    linarith [bil_bound A (difference A z y) (err A.l A.w t)]
  unfold K bil
  rw [← sub_div,← sub_dotProduct,he,smul_dotProduct,smul_eq_mul,abs_div,
    abs_mul,abs_div,abs_of_pos A.pos,abs_of_pos hd,div_le_iff₀ hd]
  exact (mul_le_mul_of_nonneg_left hh (div_nonneg (abs_nonneg _) A.pos.le)).trans_eq (by ring)

theorem sym (z t : ℝ) : K A.l A.T A.w z t = K A.l A.T A.w t z := by
  unfold K bil
  rw [← Matrix.dotProduct_transpose_mulVec,A.sym]
end
end GaussianComparison.Quant.ProfileShift
