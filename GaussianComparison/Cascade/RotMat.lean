/-
Left and right multiplication of a flattened `p × k` array by a matrix, as matrices on the flattened index
(tools for the rotation invariance of the Gaussian marks; no claim of the paper).
-/
import GaussianComparison.Cascade.Setting

open Matrix MeasureTheory Finset Real
open GaussianComparison.Static GaussianComparison.Limit

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k : ℕ}

/-- Left multiplication by `O`, as a matrix acting on flattened `p × k` arrays. -/
def lmulT (O : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p × Fin k) (Fin p × Fin k) ℝ :=
  Matrix.of fun e e' => O e.1 e'.1 * if e.2 = e'.2 then 1 else 0

lemma Xof_lmulT (O : Matrix (Fin p) (Fin p) ℝ) (x : Fin p × Fin k → ℝ) : Xof (lmulT O *ᵥ x) = O * Xof x := by
  ext i a
  simp only [Xof, lmulT, Matrix.of_apply, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_ite, ite_mul]

lemma lmulT_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : O * Oᵀ = 1) : lmulT (k := k) O * (lmulT O)ᵀ = 1 := by
  ext ⟨i, a⟩ ⟨i', a'⟩
  have h := congrFun (congrFun hO i) i'
  simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at h
  simp only [lmulT, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases ha : a = a'
  · subst ha
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, and_true]
    first | done | simpa using h
  · simp [ha, mul_ite, ite_mul]

/-- Right multiplication by `O`, as a matrix acting on flattened `p × k` arrays. -/
def rmulT (O : KM k) : Matrix (Fin p × Fin k) (Fin p × Fin k) ℝ :=
  Matrix.of fun e e' => (if e.1 = e'.1 then 1 else 0) * O e'.2 e.2

lemma Xof_rmulT (O : KM k) (y : Fin p × Fin k → ℝ) : Xof (rmulT (p := p) O *ᵥ y) = Xof y * O := by
  ext i a
  simp only [Xof, rmulT, Matrix.of_apply, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [ite_mul, mul_comm]

lemma rmulT_orth {O : KM k} (hO : Oᵀ * O = 1) : rmulT (p := p) O * (rmulT O)ᵀ = 1 := by
  ext ⟨i, a⟩ ⟨i', a'⟩
  have h := congrFun (congrFun hO a) a'
  simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at h
  simp only [rmulT, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hi : i = i'
  · subst hi
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, true_and]
    simp [Finset.sum_ite_eq, h]
  · simp [hi, ite_mul]

end GaussianComparison.Cascade
