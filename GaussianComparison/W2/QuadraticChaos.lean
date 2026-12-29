import GaussianComparison.W2.ChaosGen

open MeasureTheory Filter Topology Finset
namespace GaussianComparison.W2

/-- Apply to the tuple law, taking the weights to be squared coordinate norms.
Each marginal moment is the corresponding empirical mean by Bridge.exch_avg. -/
theorem chaos_quadratic {S ι : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [Fintype ι] {ν : ℕ → ProbabilityMeasure S} {μ : ProbabilityMeasure S}
    (hw : Tendsto ν atTop (𝓝 μ)) (w : ι → S → ℝ)
    (hc : ∀ i, Continuous (w i)) (hp : ∀ i x, 0 ≤ w i x)
    (hi : ∀ i, Integrable (w i) μ.val) (hj : ∀ n i, Integrable (w i) (ν n).val)
    (hm : ∀ i, Tendsto (fun n => ∫ x, w i x ∂(ν n).val) atTop (𝓝 (∫ x, w i x ∂μ.val)))
    {f : S → ℝ} (hf : Measurable f) (ha : ∀ᵐ x ∂μ.val, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ∑ i, w i x)) :
    Tendsto (fun n => ∫ x, f x ∂(ν n).val) atTop (𝓝 (∫ x, f x ∂μ.val)) := by
  have : IsProbabilityMeasure μ.val := μ.2
  have : ∀ n, IsProbabilityMeasure (ν n).val := fun n => (ν n).2
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hw
  refine tendsto_of_convP_const (P := fun _ => (μ : Measure S)) (fun _ => inferInstance) ?_
  refine convP_quad_ae (fun n _ => (ν n).2) (fun g M h hM => convP_const ?_)
    (w := fun x => 1 + ∑ i, w i x) (continuous_const.add (continuous_finsetSum _ fun i _ => hc i))
    (fun x => add_nonneg zero_le_one (sum_nonneg fun i _ => hp i x))
    ((integrable_const _).add (integrable_finsetSum _ fun i _ => hi i))
    (fun n _ => (integrable_const _).add (integrable_finsetSum _ fun i _ => hj n i))
    (convP_const ?_) hf ha hC hb
  · exact hw (BoundedContinuousFunction.ofNormedAddCommGroup g h M
      fun x => by rw [Real.norm_eq_abs]; exact hM x)
  · have eq (ρ : ProbabilityMeasure S) (h : ∀ i, Integrable (w i) ρ.val) :
        (∫ x, 1 + ∑ i, w i x ∂ρ.val) = 1 + ∑ i, ∫ x, w i x ∂ρ.val := by
      have : IsProbabilityMeasure ρ.val := ρ.2
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => h i),
        integral_finsetSum _ fun i _ => h i]
      simp
    simp_rw [eq μ hi, fun n => eq (ν n) (hj n)]
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => hm i)
end GaussianComparison.W2
