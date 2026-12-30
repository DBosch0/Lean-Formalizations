import Mathlib

/-! Finite comparisons for energy-weighted pilot selection in Paper VI. -/
namespace GaussianComparison.Quant

/-- The columns can use the same random rotation. This bound is pathwise. -/
theorem pooled_error {ι : Type*} [Fintype ι] (w x y : ι → ℝ) (hw : ∀ j, 0 ≤ w j) :
    |(∑ j, w j * x j) - ∑ j, w j * y j| ≤ ∑ j, w j * |x j - y j| := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hw j)]

/-- The pilot denominator is common to all settings. -/
theorem segment_identity {ι : Type*} [Fintype ι] (w x : ι → ℝ) (z : ℝ)
    (hw : 0 < ∑ j, w j) :
    (∑ j, w j) * ((∑ j, w j * x j) / (∑ j, w j) - z) =
      ∑ j, w j * (x j - z) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [mul_div_cancel₀ _ hw.ne']

/-- A bound without inverse powers of the realised segment energy. -/
theorem segment_deviation {D x z A B : ℝ} (h : D * (x - z) = A)
    (hb : |x - z| ≤ B) : |x - z| ≤ |A| + B * |1 - D| := by
  calc
    |x - z| = |A + (x - z) * (1 - D)| := by rw [← h]; ring_nf
    _ ≤ |A| + |(x - z) * (1 - D)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul]; gcongr

/-- Variance of a difference of disjoint segment means. The three moment
hypotheses use the without-replacement covariance of distinct draws. -/
theorem disjoint_variance {N m n v a b c : ℝ}
    (hN : 1 < N) (hm : 0 < m) (hn : 0 < n)
    (ha : a = (N - m) / (m * (N - 1)) * v)
    (hb : b = (N - n) / (n * (N - 1)) * v)
    (hc : c = -v / (N - 1)) :
    a + b - 2 * c = N / (N - 1) * (1 / m + 1 / n) * v := by
  rw [ha, hb, hc]
  have : 0 < N - 1 := by linarith
  field_simp
  ring

/-- A common additive shift to the scores cancels when comparing settings.
P and T are the observed pilot and evaluation energies. -/
theorem paired_regret {ι : Type*} [Fintype ι] (pilot test score diff : ι → ℝ)
    (i j : ι) {P T e shift : ℝ} (hp : 0 ≤ P) (ht : 0 < T)
    (h : ∀ k, T * test k - P * pilot k = diff k + shift)
    (he : ∀ k, |score k - pilot k| ≤ e) (pick : score i ≤ score j) :
    test i - test j ≤ (2 * P * e + Real.sqrt (2 * ∑ k, diff k ^ 2)) / T := by
  classical
  have hd : diff i - diff j ≤ Real.sqrt (2 * ∑ k, diff k ^ 2) := by
    by_cases hij : i = j
    · rw [hij, sub_self]; exact Real.sqrt_nonneg _
    have sub : diff i ^ 2 + diff j ^ 2 ≤ ∑ k, diff k ^ 2 := by
      have aux := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({i,j} : Finset ι)) (f := fun k => diff k ^ 2)
        (fun k _ _ => sq_nonneg _)
      simpa [hij] using aux
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (diff i + diff j)])
  have hs : pilot i - pilot j ≤ 2 * e := by
    linarith [(abs_le.mp (he i)).1, (abs_le.mp (he j)).2]
  rw [le_div_iff₀ ht]
  linarith [h i, h j, mul_le_mul_of_nonneg_left hs hp]

end GaussianComparison.Quant
