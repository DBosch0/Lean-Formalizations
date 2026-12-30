import Mathlib

namespace GaussianComparison.Quant.OrderMean
open MeasureTheory Set Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem plus (hf : Integrable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ =
      ∫⁻ t in Ioi (0:ℝ), μ {x | t < f x} := by
  have h := lintegral_eq_lintegral_meas_lt μ
    (ae_of_all μ (fun x => le_max_right (f x) 0))
    (hf.aemeasurable.max aemeasurable_const)
  simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le] at h
  refine h.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [lt_max_iff,not_lt.mpr (le_of_lt (show 0 < t from ht))]

omit [IsProbabilityMeasure μ] in
private theorem minus (hf : Integrable f μ) :
    ∫⁻ x, ENNReal.ofReal (-f x) ∂μ =
      ∫⁻ t in Ioi (0:ℝ), μ {x | -t < f x}ᶜ := by
  have h := lintegral_eq_lintegral_meas_le μ
    (ae_of_all μ (fun x => le_max_right (-f x) 0))
    (hf.aemeasurable.neg.max aemeasurable_const)
  simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le] at h
  refine h.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  congr 1
  ext x
  simp [le_max_iff,not_le.mpr (show 0 < t from ht),le_neg]

theorem expectation (mf : Measurable f) (mg : Measurable g) (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ t, μ.real {x | t < f x} ≤ μ.real {x | t < g x}) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  have he (t : ℝ) : μ {x | t < f x} ≤ μ {x | t < g x} :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (h t)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  refine sub_le_sub (ENNReal.toReal_mono hg.lintegral_lt_top.ne ?_)
    (ENNReal.toReal_mono hf.neg.lintegral_lt_top.ne ?_)
  · rw [plus hf,plus hg]
    exact lintegral_mono he
  · rw [minus hf,minus hg]
    refine lintegral_mono fun t => ?_
    rw [measure_compl (measurableSet_lt measurable_const mg) (measure_ne_top _ _),
      measure_compl (measurableSet_lt measurable_const mf) (measure_ne_top _ _)]
    exact tsub_le_tsub_left (he _) _

end GaussianComparison.Quant.OrderMean
