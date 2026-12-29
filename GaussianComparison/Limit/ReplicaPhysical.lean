/- The left statistic is the normalized inner product of the Gaussian fields. -/
import GaussianComparison.Limit.ReplicaLeft
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode
variable {n : ℕ}

def innerField (hn : 0 < n) (B r : ℝ) (y : Fin n → ℝ) (i : Fin n) :=
  √B * rootVec hn r i + √(1-B) * y i

private theorem pn_zero (hn : 0 < n) {y : Fin n → ℝ} (h : pn2 hn y = 0)
    {i : Fin n} (hi : i ≠ ⟨0,hn⟩) : y i = 0 := by
  rw [pn2_eq] at h
  have hh := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (mem_univ i)
  rw [ite_eq_right hi] at hh
  exact sq_eq_zero_iff.mp hh

private theorem pieces (hn : 0 < n) (B r : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    innerField hn B r y i = √n * ((if i = ⟨0,hn⟩ then along B r (stR hn y) else 0)
      + across B (stR hn y)*ed hn y i) := by
  by_cases hi : i = ⟨0,hn⟩
  · subst i
    simp [innerField,rootVec,ed,along,stR]
    field_simp
  simp only [innerField,rootVec,ite_eq_right hi,mul_zero,zero_add,across,stR,ed]
  rcases (pn2_nonneg hn y).eq_or_lt with h|h
  · simp [pn_zero hn h.symm hi]
  field_simp

private theorem dot_field (hn : 0 < n) (B r : ℝ) (y z : Fin n → ℝ) :
    (∑ i, innerField hn B r y i * innerField hn B r z i) =
      n * (along B r (stR hn y)*along B r (stR hn z) +
        across B (stR hn y)*across B (stR hn z)*transverseDot hn (y,z)) := by
  have he (i) : innerField hn B r y i * innerField hn B r z i =
      n * ((if i = ⟨0,hn⟩ then along B r (stR hn y)*along B r (stR hn z) else 0) +
        across B (stR hn y)*across B (stR hn z)*(ed hn y i * ed hn z i)) := by
    rw [pieces,pieces,mul_mul_mul_comm (√(n:ℝ)),Real.mul_self_sqrt (Nat.cast_nonneg _)]
    by_cases h : i = ⟨0,hn⟩
    · simp [h,ed]
    simp only [ite_eq_right h,zero_add]
    ring
  simp only [he,← mul_sum,sum_add_distrib,sum_ite_eq',Finset.mem_univ,ite_true,transverseDot]

private theorem norm_field (hn : 0 < n) (B r : ℝ) (y : Fin n → ℝ) :
    √(hsq B (rootVec hn r) y) = √n * hyp (along B r (stR hn y)) (across B (stR hn y)) := by
  have he : across B (stR hn y)*across B (stR hn y)*transverseDot hn (y,y)
      = across B (stR hn y)^2 := by
    rcases (pn2_nonneg hn y).eq_or_lt with h|h
    · simp [across,stR,← h]
    simp only [transverseDot,← pow_two,ed_sq hn h,mul_one]
  rw [show hsq B (rootVec hn r) y = ∑ i, innerField hn B r y i * innerField hn B r y i by
    simp only [hsq,innerField,pow_two],dot_field,he,← pow_two,sqrt_mul (Nat.cast_nonneg n)]
  rfl

theorem physical_left (hn : 0 < n) (B r : ℝ) (y z : Fin n → ℝ) :
    leftPair hn B r (y,z) =
    (∑ i, innerField hn B r y i * innerField hn B r z i) /
      (√(hsq B (rootVec hn r) y)*√(hsq B (rootVec hn r) z)) := by
  rw [dot_field,norm_field,norm_field,mul_mul_mul_comm (√(n:ℝ)),
    Real.mul_self_sqrt (Nat.cast_nonneg _),mul_div_mul_left _ _ (by positivity : (n:ℝ) ≠ 0)]
  rfl
end GaussianComparison.Limit.Replica
