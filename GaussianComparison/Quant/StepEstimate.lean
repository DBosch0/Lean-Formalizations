import GaussianComparison.Quant.SlopeError

namespace GaussianComparison.Quant.StepEstimate
open MeasureTheory Filter Replacement Real
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {a b e f C D B v : ℝ}

structure Estimate (μ : Measure Ω) (X : Ω → ℝ) (a e C : ℝ) : Prop where
  lp : MemLp X 2 μ
  bias : |(∫ ω, X ω ∂μ)-a| ≤ e
  second : (∫ ω, X ω ^ 2 ∂μ) ≤ C

omit [IsProbabilityMeasure μ] in
theorem Estimate.mono (h : Estimate μ X a e C) (he : e ≤ f) (hc : C ≤ D) :
    Estimate μ X a f D := ⟨h.lp,h.bias.trans he,h.second.trans hc⟩

omit [IsProbabilityMeasure μ] in
theorem Estimate.adjust (h : Estimate μ X a e C) (he : |a-b| ≤ f) :
    Estimate μ X b (e+f) C := ⟨h.lp,(abs_sub_le _ a _).trans (add_le_add h.bias he),h.second⟩

theorem Estimate.add (h : Estimate μ X a e C) (k : Estimate μ Y b f D) :
    Estimate μ (fun ω => X ω+Y ω) (a+b) (e+f) (2*(C+D)) := by
  refine ⟨h.lp.add k.lp,?_,?_⟩
  · rw [integral_add (h.lp.integrable one_le_two) (k.lp.integrable one_le_two),
      add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h.bias k.bias)
  have hh : Integrable (fun ω => X ω^2 + Y ω^2) μ :=
    h.lp.integrable_sq.add k.lp.integrable_sq
  refine (integral_mono (h.lp.add k.lp).integrable_sq (hh.const_mul 2) ?_).trans ?_
  · intro ω
    change (X ω+Y ω)^2 ≤ 2*(X ω^2+Y ω^2)
    nlinarith [sq_nonneg (X ω-Y ω)]
  rw [integral_const_mul,integral_add h.lp.integrable_sq k.lp.integrable_sq]
  exact mul_le_mul_of_nonneg_left (add_le_add h.second k.second) (by norm_num)

omit [IsProbabilityMeasure μ] in
theorem Estimate.scale (h : Estimate μ X a e C) (r : ℝ) :
    Estimate μ (fun ω => r*X ω) (r*a) (|r| *e) (r^2*C) := by
  refine ⟨h.lp.const_mul _,?_,?_⟩
  · rw [integral_const_mul,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left h.bias (abs_nonneg _)
  simp_rw [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.second (sq_nonneg _)

theorem constant (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) :
    Estimate μ (fun _ => a) a 0 (a^2) := ⟨memLp_const _,by simp,by simp⟩

theorem Estimate.center (h : Estimate μ X a e C) :
    Estimate μ (fun ω => X ω-a) 0 e (2*(C+a^2)) := by
  simpa only [sub_eq_add_neg,add_neg_cancel,add_zero,neg_sq] using h.add (constant μ (-a))

theorem Estimate.weight (h : Estimate μ X a e C) (k : Control μ Y b B v) :
    Estimate μ (fun ω => Y ω*X ω) (b*a) (√v*√C+B*e) (B^2*C) := by
  have hm : AEStronglyMeasurable (fun ω => Y ω*X ω) μ := k.meas.mul h.lp.aestronglyMeasurable
  have hi : Integrable (fun ω => (Y ω*X ω)^2) μ := by
    refine Integrable.mono' (h.lp.integrable_sq.const_mul (B^2)) (by simp only [sq]; exact hm.mul hm) ?_
    filter_upwards [k.bounded] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,← sq_abs (Y ω)]
    gcongr
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hi,?_,k.second h.lp h.second⟩
  refine (abs_sub_le _ (b*(∫ ω, X ω ∂μ)) _).trans
    (add_le_add (k.replace h.lp h.second) ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul k.target h.bias (abs_nonneg _) ((abs_nonneg _).trans k.target)

theorem Estimate.target (h : Estimate μ X a e C) : |a| ≤ 1+C+e := by
  have hi := h.lp.integrable one_le_two
  have ht : |∫ ω, X ω ∂μ| ≤ 1+C := by
    refine abs_integral_le_integral_abs.trans ?_
    have hv : Integrable (fun ω => 1+X ω^2) μ := (integrable_const _).add h.lp.integrable_sq
    refine (integral_mono hi.abs hv ?_).trans ?_
    · intro ω
      change |X ω| ≤ 1+X ω^2
      nlinarith [sq_abs (X ω),sq_nonneg (|X ω|-1)]
    rw [integral_add (integrable_const _) h.lp.integrable_sq,integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl h.second
  linarith [abs_sub_abs_le_abs_sub a (∫ ω, X ω ∂μ),abs_sub_comm a (∫ ω, X ω ∂μ),h.bias]

end
end GaussianComparison.Quant.StepEstimate
