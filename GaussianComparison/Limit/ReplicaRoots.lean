/- Passing from deterministic radii to Gaussian roots. -/
import GaussianComparison.Limit.ReplicaTypical
import GaussianComparison.Limit.ReplicaOptimal
import GaussianComparison.Limit.ReplicaPhysical
import GaussianComparison.Limit.ReplicaConditioned
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode
variable {n : ℕ}

def radiusRatio (x : Fin n → ℝ) := nrm x / √n

theorem root_dev (ε : ℝ) (he : 0 < ε) :
    ProbTo0 gaussPi (fun n => {x | ¬ |radiusRatio (n := n) x - 1| < ε}) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le measureReal_nonneg,fun a ha => ?_⟩
  filter_upwards [nrm_dev (show 0 < ε*a/2 by positivity)] with j hj
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => abs_nonneg _) hj.1 ε
  simp only [not_lt,radiusRatio]
  exact lt_of_mul_lt_mul_left (h.trans_lt (hj.2.trans_lt (by nlinarith : ε*a/2 < ε*a))) he.le

theorem gaussian_average (f : ℕ → ℝ → ℝ)
    (hm : ∀ n, 0 < n → Measurable (f n))
    (hu : ∀ n, 0 < n → ∀ r, f n r ∈ Icc (0:ℝ) 1)
    (ht : ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 1) → Tendsto (fun n => f n (s n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n (radiusRatio x) ∂gaussPi n) atTop (𝓝 0) := by
  classical
  obtain ⟨K,G,hK,hg,hbad,hev⟩ := diagonal_sets gaussPi
    (fun k _ x => |radiusRatio x - 1| < 1/((k:ℝ)+1)) (fun k => root_dev _ (by positivity))
  let H := fun n => if (G n).Nonempty then G n else Set.univ
  let F := fun n (x : Fin n → ℝ) => if 0 < n then f n (radiusRatio x) else 0
  have hne (j) : (H j).Nonempty := by
    unfold H; split
    · assumption
    exact Set.univ_nonempty
  have hme (j) : MeasurableSet (H j) := by unfold H; split; exact hg j; exact MeasurableSet.univ
  have hb : ProbTo0 gaussPi (fun j => (H j)ᶜ) := by
    unfold ProbTo0 at *
    exact hbad.congr' (by filter_upwards [hev] with j hj; simp [H,hj.1])
  have hm' (j) : Measurable (F j) := by
    by_cases hj : 0 < j
    · simpa only [F,hj,ite_true,Function.comp_def,radiusRatio] using (hm j hj).comp (measurable_nrm.div_const (√(j:ℝ)))
    simp [F,hj]
  have hu' (j x) : |F j x| ≤ 1 := by
    unfold F; split
    · rename_i h; rw [abs_of_nonneg (hu j h _).1]; exact (hu j h _).2
    simp
  have h : Tendsto (fun j => ∫ x, F j x ∂gaussPi j) atTop (𝓝 0) := by
    apply average_good gaussPi H hne hme hb F hm' hu'
    intro x hx
    have hr : Tendsto (fun j => radiusRatio (x j)) atTop (𝓝 1) := by
      refine Metric.tendsto_nhds.mpr fun ε he => ?_
      filter_upwards [hev,(tendsto_one_div_add_atTop_nhds_zero_nat.comp hK).eventually
        (gt_mem_nhds he)] with j hj hj'
      rw [Real.dist_eq]
      exact (hj.2 _ (by simpa [H,hj.1] using hx j)).trans hj'
    apply (ht _ hr).congr'
    filter_upwards [eventually_gt_atTop 0] with j hj
    simp [F,hj]
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  simp [F,hj]

theorem small_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hu : ∀ x, f x ∈ Icc (0:ℝ) 1) {δ : ℝ} (hd : 0 < δ)
    (h : μ.real {x | δ < f x} ≤ δ) : ∫ x, f x ∂μ ≤ δ + δ := by
  let S := toMeasurable μ {x | δ < f x}
  have hm : MeasurableSet S := measurableSet_toMeasurable ..
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hm
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => (hu x).1)
    ((integrable_const δ).add hi) ?_).trans ?_
  · filter_upwards with x
    simp only [Pi.add_apply,Set.indicator]
    split
    · linarith [(hu x).2]
    · rename_i hx
      rw [add_zero]
      exact le_of_not_gt fun h' => hx (subset_toMeasurable μ {x | δ < f x} h')
  · rw [integral_add' (integrable_const _) hi,integral_indicator_const _ hm,integral_const]
    simpa [S,measureReal_def,measure_toMeasurable] using add_le_add_right h δ
end GaussianComparison.Limit.Replica
