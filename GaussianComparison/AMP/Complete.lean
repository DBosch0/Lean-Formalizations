import GaussianComparison.Frozen.Sum4
import GaussianComparison.Cascade.CubeLim

/-! Complete convergence for triangular arrays. This filter makes deterministic
limit arguments usable under an auxiliary coupling. Summable error probabilities
then give almost sure limits on every coupling with the same marginal laws. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace GaussianComparison.AMP

variable {A : ℕ → Type} [∀ i, MeasurableSpace (A i)]
  (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]

def complete : Filter (Σ i, A i) where
  sets := {s | Summable fun i => (μ i).real {a | (⟨i,a⟩ : Σ i, A i) ∉ s}}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun i => measureReal_mono (s₂ := {a | (⟨i,a⟩ : Σ i, A i) ∉ s}) (fun _ ht hs => ht (hst hs))) hs
  inter_sets := by
    intro s t hs ht
    change Summable (fun i => (μ i).real {a | (⟨i,a⟩ : Σ i, A i) ∉ s}) at hs
    change Summable (fun i => (μ i).real {a | (⟨i,a⟩ : Σ i, A i) ∉ t}) at ht
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun i => ?_) (hs.add ht)
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro a ha
    exact not_and_or.mp ha

theorem index_tendsto : Tendsto Sigma.fst (complete μ) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  change Summable (fun i => (μ i).real {a | ¬ n ≤ i})
  exact summable_of_ne_finset_zero (s := range n) fun i hi => by
    simp [not_lt.mp (mt mem_range.mpr hi)]

variable {μ}

/-- Transfer through the common law of the inputs at each size. -/
theorem transfer {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℕ → Type} [∀ i, MeasurableSpace (B i)] {x : ∀ i, Ω → B i} {y : ∀ i, A i → B i}
    (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (hlaw : ∀ i, P.map (x i) = (μ i).map (y i))
    {E : Type} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    (f : ∀ i, B i → E) (hf : ∀ i U, IsOpen U → MeasurableSet (f i ⁻¹' U)) {c : E}
    (ht : Tendsto (fun s : Σ i, A i => f s.1 (y s.1 s.2)) (complete μ) (𝓝 c)) :
    ∀ᵐ ω ∂P, Tendsto (fun i => f i (x i ω)) atTop (𝓝 c) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  have he : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ i in atTop, dist (f i (x i ω)) c < ε := by
    intro ε hε
    let bad := fun i => (f i ⁻¹' Metric.ball c ε)ᶜ
    have hm : ∀ i, MeasurableSet (bad i) := fun i => (hf _ _ Metric.isOpen_ball).compl
    have hs : Summable (fun i => (μ i).real (y i ⁻¹' bad i)) :=
      ht (Metric.ball_mem_nhds c hε)
    have hP : Summable (fun i => P.real (x i ⁻¹' bad i)) := by
      refine hs.congr fun i => ?_
      rw [← map_measureReal_apply (hx i) (hm i), hlaw, map_measureReal_apply (hy i) (hm i)]
    have hn : (∑' i, P (x i ⁻¹' bad i)) ≠ ∞ := by
      simp_rw [← ofReal_measureReal (measure_ne_top P (x _ ⁻¹' bad _))]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hP]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hn] with ω hw
    exact hw.mono fun _ h => not_not.mp h
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => he (1 / (k + 1)) (by positivity))] with ω hw
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  exact (hw k).mono fun _ h => h.trans hk

/-- Summability on either side of a rectangular array. -/
theorem inv_sq_summable {n p : ℕ → ℕ} (hp : StrictMono p)
    {α : ℝ} (ha : 0 < α) (hr : Tendsto (fun i => (n i : ℝ) / p i) atTop (𝓝 α)) :
    Summable (fun i => 1 / (n i : ℝ)^2) := by
  obtain ⟨I,hI⟩ := eventually_atTop.mp (hr.eventually (lt_mem_nhds (half_lt_self ha)))
  have hs := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective hp.injective).mul_left ((α/2)^2)⁻¹
  have hfin : Summable fun i => if i < I then 1 / (n i : ℝ)^2 else 0 :=
    summable_of_ne_finset_zero (s := range I) fun i hi => by simp [not_lt.mp (mt mem_range.mpr hi)]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) (hfin.add hs)
  by_cases hi : i < I
  · simp only [hi, ↓reduceIte, Function.comp_apply]; exact le_add_of_nonneg_right (by positivity)
  simp only [hi, ↓reduceIte, zero_add, Function.comp_apply]
  have hr' := hI i (not_lt.mp hi)
  have hpi : (0 : ℝ) < p i := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _), div_zero] at hr'; linarith
  rw [lt_div_iff₀ hpi] at hr'
  rw [← one_div, div_mul_div_comm, one_mul, ← mul_pow]
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- Complete convergence of i.i.d. row averages, without assumptions between sizes. -/
theorem rows {n : ℕ → ℕ} (hn : ∀ i, 0 < n i) (hs : Summable (fun i => 1 / (n i : ℝ)^2))
    {E : Type} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    (z : ∀ i, A i → Fin (n i) → E)
    (hz : ∀ i, MeasurePreserving (z i) (μ i) (Measure.pi fun _ => ν))
    {f : E → ℝ} (hf : Measurable f) (h4 : MemLp f 4 ν) :
    Tendsto (fun s : Σ i, A i => (n s.1 : ℝ)⁻¹ * ∑ a, f (z s.1 s.2 a))
      (complete μ) (𝓝 (∫ x, f x ∂ν)) := by
  let c := ∫ x, f x ∂ν
  let M := 3 * ∫ x, (f x - c)^4 ∂ν
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  change Summable fun i => (μ i).real {w | ¬ dist ((n i : ℝ)⁻¹ * ∑ a, f (z i w a)) c < ε}
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun i => ?_) (hs.mul_left (M/ε^4))
  have : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
  let ρ := Measure.pi fun _ : Fin (n i) => ν
  let g := fun x : Fin (n i) → E => (n i : ℝ)⁻¹ * ∑ a, f (x a) - c
  have hg : Measurable g := by unfold g; fun_prop
  have hgl : MemLp g 4 ρ := by
    have ha : ∀ a : Fin (n i), MemLp (fun x : Fin (n i) → E => f (x a)) 4 ρ :=
      fun a => h4.comp_measurePreserving (measurePreserving_eval _ a)
    exact ((memLp_finsetSum univ (fun a _ => ha a)).const_mul _).sub (memLp_const c)
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all ρ fun x => by positivity)
    (Frozen.integrable_pow4 hgl) (ε^4)
  have hd : (∫ x, (g x)^4 ∂ρ) ≤ M / (n i : ℝ)^2 := by
    simpa only [Fintype.card_fin] using Frozen.dev_four_le (τ := Fin (n i)) ν hf h4
  let S := {x | ε^4 ≤ (g x)^4}
  have hS : MeasurableSet S := measurableSet_le measurable_const (hg.pow_const _)
  refine (measureReal_mono (s₂ := z i ⁻¹' S) ?_).trans ?_
  · intro w hw
    rw [Set.mem_ofPred_eq, Real.dist_eq, not_lt] at hw
    change ε^4 ≤ (g (z i w))^4
    rw [← (show Even (4:ℕ) by decide).pow_abs (g (z i w))]
    exact pow_le_pow_left₀ hε.le hw 4
  rw [(hz i).measureReal_preimage hS.nullMeasurableSet]
  exact ((le_div_iff₀' (by positivity : 0 < ε^4)).mpr (hm.trans hd)).trans_eq (by ring)
end GaussianComparison.AMP
