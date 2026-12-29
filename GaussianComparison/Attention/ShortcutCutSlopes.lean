import GaussianComparison.Attention.ShortcutModeRate
namespace GaussianComparison.Attention.Shortcut
open Real Module MeasureTheory Finset
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

theorem clipped_step (v : E) (d r : ℝ) (k : ℕ) (X : TrainingPairs E n) :
    0.4*clippedTrace v d r k X ≤ clippedTrace v d r (k+1) X ∧
    clippedTrace v d r (k+1) X ≤ 1.071*clippedTrace v d r k X := by
  unfold clippedTrace cutSum
  rw [← mul_div_assoc,← mul_div_assoc,mul_sum,mul_sum]
  constructor
  · refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
    unfold cutPower
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (le_min (by norm_num) (le_max_left _ _)) (cut_range k _).1
  · refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
    unfold cutPower
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (cut_range k _).1

variable [MeasurableSpace E] [BorelSpace E]

/-- The edge estimate here is the trivial one with denominator one.
Only the ratio bounds are needed for interpolation. -/
theorem expected_law (v : E) (d r : ℝ) (n : ℕ) (hd : 0 < finrank ℝ E) :
    TraceLaw (expectedCut v d r n) 1.071 1 := by
  let μ := sampleLaw (tokenLaw E) n
  have hi (k : ℕ) : Integrable (clippedTrace v d r k) μ :=
    Integrable.of_bound (clipped_cont _ _ _ _).measurable.aestronglyMeasurable (1.071^k)
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact clipped_range _ _ _ _ _)
  have h₀ : expectedCut v d r n 0 = 1 := by
    have hn : (finrank ℝ E:ℝ) ≠ 0 := by positivity
    simp [expectedCut,clippedTrace,cutSum,cutPower,hn]
  have hlo (k : ℕ) : 0.4*expectedCut v d r n k ≤ expectedCut v d r n (k+1) := by
    unfold expectedCut
    rw [← integral_const_mul]
    exact integral_mono ((hi k).const_mul _) (hi _) fun X => (clipped_step _ _ _ _ X).1
  have hhi (k : ℕ) : expectedCut v d r n (k+1) ≤ 1.071*expectedCut v d r n k := by
    unfold expectedCut
    rw [← integral_const_mul]
    exact integral_mono (hi _) ((hi k).const_mul _) fun X => (clipped_step _ _ _ _ X).2
  refine ⟨h₀,?_,hlo,hhi,?_⟩
  · intro k
    induction k with
    | zero => exact h₀.symm ▸ zero_lt_one
    | succ k ih => exact (mul_pos (by norm_num) ih).trans_le (hlo k)
  · intro k
    have hu : expectedCut v d r n k ≤ 1.071^k := by
      induction k with
      | zero => simp [h₀]
      | succ k ih =>
        rw [pow_succ']
        exact (hhi k).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
    rw [div_one]
    exact hu.trans (le_add_of_nonneg_right (by positivity))

end
end GaussianComparison.Attention.Shortcut
