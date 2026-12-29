import GaussianComparison.AMP.Coupling
import GaussianComparison.Cascade.AmpOpNorm

/-! The two sample sizes and a summable bound for the operator norm. -/
open MeasureTheory ProbabilityTheory Matrix Finset Real Filter Topology
open GaussianComparison.Attention.Explore GaussianComparison.Limit GaussianComparison.Cascade.AmpCube
noncomputable section
namespace GaussianComparison.AMP
variable {K : ℕ} {n p : ℕ → ℕ} {α : ℝ}

lemma scale_sq (p : ℕ) : scale p ^ 2 = (p : ℝ)⁻¹ := by
  rw [scale, inv_pow, Real.sq_sqrt (by positivity)]

lemma sampleY (ha : 0 < α) (hs : Sizes α n p) (hp : StrictMono p) :
    Sample (fun i => law K (n i) (p i)) n (fun i => scale (p i)) α (fun _ x => zY x.2.1) := by
  refine ⟨fun i => (hs.pos i).1, inv_sq_summable hp ha hs.ratio, fun i => lawY, hs.ratio.congr fun i => ?_⟩
  rw [scale_sq, div_eq_inv_mul]

lemma sampleU (hs : Sizes α n p) (hp : StrictMono p) :
    Sample (fun i => law K (n i) (p i)) p (fun i => scale (p i)) 1 (fun _ x => zU x.1 x.2.2.1) := by
  have he (i) : (p i : ℝ) ≠ 0 := by exact_mod_cast (hs.pos i).2.ne'
  refine ⟨fun i => (hs.pos i).2, inv_sq_summable hp one_pos (tendsto_const_nhds.congr fun i => (div_self (he i)).symm),
    fun _ => lawZ, tendsto_const_nhds.congr fun i => ?_⟩
  rw [scale_sq, inv_mul_cancel₀ (he i)]

lemma op_complete {A : ℕ → Type} [∀ i, MeasurableSpace (A i)]
    {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)]
    (ha : 0 < α) (hs : Sizes α n p) (hp : StrictMono p)
    {M : ∀ i, A i → Matrix (Fin (n i)) (Fin (p i)) ℝ}
    (hm : ∀ i, MeasurePreserving (M i) (μ i) (Xlaw (n i) (p i))) :
    BoundedOp (complete μ) (fun x => M x.1 x.2) := by
  obtain ⟨c, hc, I0, hI⟩ := Xlaw_bad_le ha one_pos hp hs.ratio
  let L := √α + 1 + 1
  have hg : Summable fun i : ℕ => (if i < I0 then (1 : ℝ) else 0) + 3 * rexp (-c * i) := by
    refine (summable_of_ne_finset_zero (s := range I0) fun i hi => ?_).add ?_
    · simp only [Finset.mem_range] at hi; simp [hi]
    · have := (Real.summable_exp_nat_mul_iff.2 (neg_neg_iff_pos.2 hc)).mul_left 3
      refine this.congr fun i => ?_
      ring_nf
  have he : ∀ᶠ x in complete μ, M x.1 x.2 ∉ badE (n x.1) (p x.1) L := by
    change Summable fun i => (μ i).real {w | ¬ M i w ∉ badE (n i) (p i) L}
    refine Summable.of_nonneg_of_le (fun i => measureReal_nonneg) (fun i => ?_) hg
    by_cases h : i < I0
    · simp only [h, ite_true]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
    simp only [h, ite_false, zero_add, not_not]
    have e := map_measureReal_apply (hm i).measurable (measurableSet_badE (n i) (p i) L) (μ := μ i)
    rw [(hm i).map_eq] at e
    refine e.ge.trans ((hI i (not_lt.1 h)).trans ?_)
    have hid : (i : ℝ) ≤ p i := by exact_mod_cast hp.id_le i
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by norm_num)
  refine ⟨L^2, ?_⟩
  filter_upwards [he] with x hx v
  have h := (norm_mulVec_le_opn (M x.1 x.2) v).trans
    (mul_le_mul_of_nonneg_right (opn_le_of_not_bad (by unfold L; positivity) hx) (sqrt_nonneg _))
  have h2 := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt (dot_self_nonneg _), mul_pow, Real.sq_sqrt (dot_self_nonneg _)] at h2

end GaussianComparison.AMP
