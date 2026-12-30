import GaussianComparison.Quant.GridFlow
import GaussianComparison.Quant.ScalarMeans
import GaussianComparison.Quant.DiagonalDrift

namespace GaussianComparison.Quant.PositiveVariance
open MeasureTheory ProbabilityTheory Real Set Filter Topology DriftFields DiagonalDrift
open scoped NNReal
noncomputable section
variable {a H B c d T : ℝ} {f : ℝ → ℝ}

theorem moments (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hc : ∀ x, c ≤ f x^2)
    (v : ℝ≥0) :
    c ≤ CutoffMoments.A f v ∧ |CutoffMoments.slope f v| * (v:ℝ) ≤ B*√(v:ℝ) := by
  let μ := gaussianReal 0 v
  have hl : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hx : MemLp (fun x => x) 2 μ := by simpa [μ,id_def] using! memLp_id_gaussianReal (μ:=0) (v:=v) 2
  refine ⟨by simpa [CutoffMoments.A,μ] using
    (integral_mono (integrable_const c) hl.integrable_sq hc),?_⟩
  have hp := (abs_nonneg _).trans (hb 0)
  by_cases hv : (v:ℝ) = 0
  · simp [hv]
  have he : (∫ x, x^2 ∂μ) = (v:ℝ) := by
    have hh := variance_fun_id_gaussianReal (μ:=0) (v:=v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hh
    simpa only [integral_id_gaussianReal,sub_zero] using hh
  have h1 := MSR.integral_indicator_le_sqrt μ MeasurableSet.univ
    (fun x => abs_nonneg x) hx.abs
  simp only [sq_abs,he,indicator_univ,probReal_univ,sqrt_one,one_mul] at h1
  rw [CutoffMoments.slope,abs_div,abs_of_nonneg v.coe_nonneg,div_mul_cancel₀ _ hv]
  refine abs_integral_le_integral_abs.trans ?_
  have hi := (hx.integrable one_le_two).abs
  refine (integral_mono (hx.integrable_mul hl).abs (hi.const_mul B) ?_).trans ?_
  · intro x
    change |x*f x| ≤ B*|x|
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h1 hp

theorem algebra (X : State) (s : ℂ) (v A b : ℝ) (hv : variance X s = v) :
    (change X s A b).re = (2-2*b)*(v+(D X 0*deriv (G X s) 0).re) +
      ((deriv (D X) 0).re-1)*(A+(1-2*b)*v) := by
  rw [change,hv]
  simp [Complex.mul_re,Complex.mul_im]

theorem small (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hc : 0 < c)
    (hl : ∀ x, c ≤ f x^2) (ha : 0 < a) (hh : 0 < H) (hd : 0 < d) :
    ∃ η > 0, ∀ (X : State) (s : ℂ) (v : ℝ≥0), variance X s = (v:ℝ) →
    1/H ≤ (X.R 0).re → d ≤ (deriv (D X) 0).re-1 →
    ‖deriv (G X s) 0‖ ≤ (v:ℝ)/a → (v:ℝ) ≤ η →
    0 < (change X s (CutoffMoments.A f v) (CutoffMoments.slope f v)).re := by
  have hp := (abs_nonneg _).trans (hb 0)
  obtain ⟨η,hη,h⟩ := Barrier.drift hc hd hp (by positivity : 0 ≤ 1+H/a)
  refine ⟨η,hη,?_⟩
  intro X s v hv hr hd' hg he
  obtain ⟨h1,h2⟩ := moments hf hb hl v
  rw [algebra X s _ _ _ hv]
  apply h v ⟨v.coe_nonneg,he⟩ _ _ _ _ h2 h1 hd'
  have hu : ‖D X 0‖ ≤ H := by
    rw [D,norm_inv,inv_le_comm₀ (by
      have := hr.trans (Complex.re_le_norm (X.R 0))
      exact (one_div_pos.mpr hh).trans_le this) hh]
    simpa only [one_div] using hr.trans (Complex.re_le_norm (X.R 0))
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg v.coe_nonneg]
  exact (add_le_add le_rfl ((Complex.abs_re_le_norm _).trans
    ((norm_mul_le _ _).trans (mul_le_mul hu hg (norm_nonneg _) hh.le)))).trans_eq (by ring)


theorem avoid {v : ℝ → ℝ} (h : ContinuousOn v (Icc 0 T)) (hi : 0 < v 0)
    {η : ℝ} (he : 0 < η)
    (hd : ∀ t ∈ Ioc 0 T, (∀ u ∈ Icc 0 t, 0 < v u) → v t ≤ η →
      ∃ d > 0, HasDerivWithinAt v d (Icc 0 t) t) :
    ∀ t ∈ Icc 0 T, min (v 0) η / 2 < v t := by
  let k := min (v 0) η / 2
  have hk : 0 < k := half_pos (lt_min hi he)
  have h0 : k < v 0 := (half_lt_self (lt_min hi he)).trans_le (min_le_left ..)
  have h1 : k ≤ η := (half_le_self (le_min hi.le he.le)).trans (min_le_right ..)
  let S := Icc (0:ℝ) T ∩ v ⁻¹' {k}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hit (t) (ht : t ∈ Icc (0:ℝ) T) (ht' : v t ≤ k) : ∃ u ∈ S, u ≤ t := by
    obtain ⟨u,hu,hv⟩ := intermediate_value_Icc' ht.1
      (h.mono (Icc_subset_Icc_right ht.2)) (show k ∈ Icc (v t) (v 0) from ⟨ht',h0.le⟩)
    exact ⟨u,⟨⟨hu.1,hu.2.trans ht.2⟩,hv⟩,hu.2⟩
  intro t ht
  by_contra! ht'
  obtain ⟨w,hw,_⟩ := hit t ht ht'
  obtain ⟨u,hu,hmin⟩ := hS.exists_isMinOn ⟨w,hw⟩ continuousOn_id
  have hv : v u = k := hu.2
  have hu0 : 0 < u := hu.1.1.lt_of_ne (by rintro rfl; exact h0.ne hv.symm)
  have hh (s) (hs : s ∈ Icc 0 u) : k ≤ v s := by
    rcases hs.2.eq_or_lt with rfl|hlt
    · exact hv.ge
    by_contra! hs'
    obtain ⟨l,hl,hle⟩ := hit s ⟨hs.1,hs.2.trans hu.1.2⟩ hs'.le
    exact hlt.not_ge (le_trans (show u ≤ l from hmin hl) hle)
  obtain ⟨d,hp,hder⟩ := hd u ⟨hu0,hu.1.2⟩ (fun s hs => hk.trans_le (hh s hs)) (hv.le.trans h1)
  exact hp.not_ge (Barrier.no_hit hu0 hv (fun s hs => hh _ ⟨hs.1,hs.2.le⟩) hder)

end
end GaussianComparison.Quant.PositiveVariance
