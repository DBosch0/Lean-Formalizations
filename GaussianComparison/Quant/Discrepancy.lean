import Mathlib

/-! Regression and innovation contributions to the realised loss. -/
namespace GaussianComparison.Quant
open Matrix
variable {ι ο : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ο]

private theorem centred_trace (B C : Matrix ι ι ℝ) (hs : Cᵀ = C) (a₀ : ℝ) :
    let p : ℝ := Fintype.card ι
    let R := B.trace / p
    let a := C.trace / p
    (B * C).trace / p = a₀ * R + (a - a₀) * R +
      (∑ i, (B i i - R) * (C i i - a)) / p +
      (∑ i, ∑ j ∈ Finset.univ.erase i, B i j * C i j) / p := by
  intro p R a
  have hp : p ≠ 0 := by unfold p; positivity
  have split : (B * C).trace = (∑ i, B i i * C i i) +
      ∑ i, ∑ j ∈ Finset.univ.erase i, B i j * C i j := by
    rw [trace, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have symmC (j : ι) : C j i = C i j := congrArg (fun D => D i j) hs
    simp only [diag_apply, Matrix.mul_apply, symmC]
    exact (Finset.add_sum_erase _ (fun j => B i j * C i j) (Finset.mem_univ i)).symm
  rw [split]
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  unfold a R p
  simp only [trace, diag_apply]
  unfold p at hp
  field_simp
  ring

/-- Paper VI, discrepancy identity. The scalar s is the squared Frobenius norm
of the reference weights. No distributional assumption on innovations is needed. -/
theorem discrepancy (M T : Matrix ι ι ℝ) (η : Matrix ι ο ℝ) (s a₀ : ℝ) :
    let p : ℝ := Fintype.card ι
    let E := M * η
    let B := Mᵀ * T * M
    let C := (p / s) • (η * ηᵀ)
    let R := B.trace / p
    let a := C.trace / p
    (Eᵀ * T * E).trace / s = a₀ * R + (a - a₀) * R +
      (∑ i, (B i i - R) * (C i i - a)) / p +
      (∑ i, ∑ j ∈ Finset.univ.erase i, B i j * C i j) / p := by
  intro p E B C R a
  have hs : Cᵀ = C := by simp [C, transpose_mul]
  refine Eq.trans ?_ (centred_trace B C hs a₀)
  have hp : p ≠ 0 := by unfold p; positivity
  change _ = (B * C).trace / p
  unfold C E B
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, transpose_mul,
    Matrix.mul_assoc ηᵀ, Matrix.mul_assoc ηᵀ, trace_mul_comm ηᵀ]
  simp only [Matrix.mul_assoc]
  rw [div_eq_mul_inv p, mul_assoc p, mul_div_cancel_left₀ _ hp, div_eq_mul_inv, mul_comm]

end GaussianComparison.Quant
