import GaussianComparison.Cascade.CubeLim
import GaussianComparison.Limit.CorSpectral
import GaussianComparison.Gaussian.OpNormExp
import GaussianComparison.Limit.PairAngle

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

namespace AmpCube

/-! ### The operator norm, almost surely -/

section OpNorm

open GaussianComparison.Gauss

/-- The bad event `‖X‖ > C`. -/
def badE (n p : ℕ) (C : ℝ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | ∃ v : Fin p → ℝ, enrm v = 1 ∧ C < enrm (X *ᵥ v)}

/-- A sequence `nseq` on all sizes that agrees with `n` along the strictly increasing `p`. -/
def nsq (α : ℝ) (n p : ℕ → ℕ) (q : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, p i = q then n (Nat.find h) else ⌈α * q⌉₊

lemma nsq_p {α : ℝ} {n p : ℕ → ℕ} (hp : StrictMono p) (i : ℕ) : nsq α n p (p i) = n i := by
  classical
  have h : ∃ j, p j = p i := ⟨i, rfl⟩
  simp only [nsq, h, dite_true]
  congr 1
  exact hp.injective (Nat.find_spec h)

lemma nsq_ratio {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hp : StrictMono p)
    (hr : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α)) :
    Tendsto (fun q : ℕ => (nsq α n p q : ℝ) / q) atTop (𝓝 α) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨I, hI⟩ := Metric.tendsto_atTop.1 hr ε hε
  have hc : Tendsto (fun q : ℕ => (⌈α * q⌉₊ : ℝ) / q) atTop (𝓝 α) := by
    have h1 : Tendsto (fun q : ℕ => α + 1 / (q : ℝ)) atTop (𝓝 α) := by
      simpa using (tendsto_const_nhds (x := α)).add
        (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun q : ℕ => 1 / (q : ℝ)) atTop (𝓝 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with q hq
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      rw [le_div_iff₀ hq']; exact Nat.le_ceil _
    · filter_upwards [eventually_gt_atTop 0] with q hq
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      rw [div_le_iff₀ hq', add_mul, one_div, inv_mul_cancel₀ hq'.ne']
      exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨Q1, hQ1⟩ := Metric.tendsto_atTop.1 hc ε hε
  refine ⟨max Q1 (p I + 1), fun q hq => ?_⟩
  by_cases h : ∃ i, p i = q
  · simp only [nsq, h, dite_true]
    have hs := Nat.find_spec h
    have hi : I ≤ Nat.find h := by
      by_contra hlt
      have := hp (not_le.1 hlt)
      rw [hs] at this
      have := le_of_max_le_right hq
      omega
    have := hI _ hi
    rwa [hs] at this
  · simp only [nsq, h, dite_false]
    exact hQ1 q (le_of_max_le_left hq)

lemma Xlaw_bad_le {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {n p : ℕ → ℕ} (hp : StrictMono p)
    (hr : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α)) :
    ∃ c : ℝ, 0 < c ∧ ∃ I0 : ℕ, ∀ i ≥ I0,
      (Xlaw (n i) (p i)).real (badE (n i) (p i) (√α + 1 + ε)) ≤ 3 * rexp (-c * p i) := by
  obtain ⟨c, hc, hev⟩ := opnorm_tail_exp (nsq α n p) hα (nsq_ratio hα hp hr) hε
  obtain ⟨Q0, hQ0⟩ := eventually_atTop.1 hev
  refine ⟨c, hc, Q0 + 1, fun i hi => ?_⟩
  have hid : i ≤ p i := hp.id_le i
  have hpi : Q0 ≤ p i := by omega
  have hpos : 0 < p i := by omega
  have h := hQ0 (p i) hpi
  rw [nsq_p hp i] at h
  have hpR : (0 : ℝ) < √(p i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hpos)
  unfold badE
  rw [Xlaw_real_eq hpos (isOpen_badUp _ _ _).measurableSet]
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, enrm_Xc_Tg, Sph]
  refine exists_congr fun v => and_congr Iff.rfl ?_
  rw [lt_inv_mul_iff₀ hpR, mul_comm]

lemma map_X {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ} {n p : ℕ → ℕ}
    {X : ∀ i, Ω → Matrix (Fin (n i)) (Fin (p i)) ℝ} {u0 : ∀ i, Ω → Fin (p i) → ℝ} (hX : AmpArr P α n p X u0) (i : ℕ) :
    P.map (X i) = Xlaw (n i) (p i) := by
  have h := congrArg (Measure.map Prod.fst) (hX.law i)
  rw [Measure.map_map measurable_fst ((hX.measX i).prodMk (hX.measu i)), Measure.map_fst_prod] at h
  simpa [Function.comp_def] using h

lemma measurableSet_badE (n p : ℕ) (C : ℝ) : MeasurableSet (badE n p C) := (isOpen_badUp n p C).measurableSet

/-- **The operator norm, almost surely**: `‖X‖ ≤ √α + 1 + ε` eventually. -/
lemma opn_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ} {n p : ℕ → ℕ}
    {X : ∀ i, Ω → Matrix (Fin (n i)) (Fin (p i)) ℝ} {u0 : ∀ i, Ω → Fin (p i) → ℝ} (hX : AmpArr P α n p X u0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, Limit.opn (X i ω) ≤ √α + 1 + ε := by
  have := hX.prob
  obtain ⟨c, hc, I0, hI⟩ := Xlaw_bad_le hX.hα hε hX.mono hX.sizes.ratio
  set s : ℕ → Set Ω := fun i => X i ⁻¹' badE (n i) (p i) (√α + 1 + ε)
  have hs : ∀ i, P.real (s i) = (Xlaw (n i) (p i)).real (badE (n i) (p i) (√α + 1 + ε)) := fun i => by
    rw [← map_X hX i, map_measureReal_apply (hX.measX i) (measurableSet_badE _ _ _)]
  have hg : Summable fun i : ℕ => (if i < I0 then (1 : ℝ) else 0) + 3 * rexp (-c * i) := by
    refine (summable_of_ne_finset_zero (s := range I0) fun i hi => ?_).add ?_
    · simp only [Finset.mem_range] at hi; simp [hi]
    · have := (Real.summable_exp_nat_mul_iff.2 (neg_neg_iff_pos.2 hc)).mul_left 3
      refine this.congr fun i => ?_
      ring_nf
  have hsum : Summable fun i => P.real (s i) := by
    refine Summable.of_nonneg_of_le (fun i => measureReal_nonneg) (fun i => ?_) hg
    by_cases h : i < I0
    · simp only [h, if_true]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
    · simp only [h, if_false, zero_add]
      rw [hs]
      refine (hI i (not_lt.1 h)).trans ?_
      have hid : (i : ℝ) ≤ p i := by exact_mod_cast hX.mono.id_le i
      have : -c * (p i : ℝ) ≤ -c * i := by nlinarith
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 this) (by norm_num)
  have htop : (∑' i, P (s i)) ≠ ∞ := by
    have e : ∀ i, P (s i) = ENNReal.ofReal (P.real (s i)) := fun i => (ofReal_measureReal (measure_ne_top _ _)).symm
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => measureReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htop] with ω hω
  filter_upwards [hω] with i hi
  exact opn_le_of_not_bad (by positivity) hi

end OpNorm

end AmpCube
end GaussianComparison.Cascade
