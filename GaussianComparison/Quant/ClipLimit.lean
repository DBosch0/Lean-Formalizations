import GaussianComparison.Quant.ClipField

/-! Uniform convergence of the clipped isotropic recursion and calibration loss. -/
namespace GaussianComparison.Quant.ClipLimit
open MeasureTheory Real ClipDrift ClipODE Innovation ClipProcess ClipField Set Filter Topology
noncomputable section
variable {rd : ℝ → ℝ} {B α : ℝ}

theorem integral_sum {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p : ℕ in atTop,
      |(∫ t in (0:ℝ)..1, f t) - (∑ i ∈ Finset.range p, f (i/(p:ℝ)))/p| ≤ δ := by
  let g := fun t => f (max 0 (min 1 t))
  have hg : Continuous g := hf.comp_continuous (by fun_prop)
    (fun x => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  let r := fun u => ∫ x in (0:ℝ)..u, g x
  have hr : Continuous r := (intervalIntegral.differentiable_integral_of_continuous hg).continuous
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : g x = f x := by
    unfold g
    rw [min_eq_right hx.2,max_eq_right hx.1]
  have hder : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt r (f t) t := by
    intro t ht
    rw [← he t (Ioo_subset_Icc_self ht)]
    exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  filter_upwards [ScalarPath.riemann hr.continuousOn hf (by simp [r]) hder hd,
    eventually_gt_atTop (0:ℕ)] with p hh hp
  have h := hh p le_rfl
  have h1 : r 1 = ∫ t in (0:ℝ)..1, f t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => he x hx
  rwa [div_self (by positivity : (p:ℝ) ≠ 0),h1] at h

def calibration (rd : ℝ → ℝ) (α : ℝ) (r : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..1, rate rd false (r t) (α-1+t) α

theorem deterministic (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B) (ha : 1 < α)
    {r : ℝ → ℝ} (hs : solution rd α r) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ p : ℕ in atTop, ∀ n x,
      (∀ test, approx rd test n p α δ (bound B α) x) →
      (∀ t ∈ Icc (0:ℝ) 1, |state rd ⌊p*t⌋₊ x/p - r t| ≤ ε) ∧
      |total rd false n p x / p - calibration rd α r| ≤ ε := by
  let L := bound B α
  have hl : 0 ≤ L := div_nonneg (by positivity) (by linarith)
  let δ := ε/(4+3*exp L+L*(3*exp L))
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ*(4+3*exp L+L*(3*exp L)) = ε := div_mul_cancel₀ _ (by positivity)
  have hc : ContinuousOn r (Icc 0 1) := fun t ht => (hs.2 t ht).continuousWithinAt
  have hg (test : Bool) : ContinuousOn (fun t => rate rd test (r t) (α-1+t) α)
      (Icc 0 1) := by
    have h := (global hr hb test).continuous.comp_continuousOn
      (hc.div (continuousOn_const (c:=α-1) |>.add continuousOn_id)
        (fun t ht => by change α-1+t ≠ 0; linarith [ht.1]))
    refine ContinuousOn.mul ?_ h
    cases test
    · exact (continuousOn_const.add continuousOn_id).div_const _
    exact continuousOn_const
  have hder : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt r (rate rd true (r t) (α-1+t) α) t := by
    intro t ht
    simp only [rate,ite_true,one_mul]
    exact (hs.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨δ,hd,?_⟩
  filter_upwards [ScalarPath.riemann hc (hg true) hs.1 hder hd,integral_sum (hg false) hd,
    ScalarPath.interpolate hc hd,eventually_gt_atTop (0:ℕ)] with p ht hf hi hp n x hx
  let g := fun test (i : ℕ) y => rate rd test y (α-1+(i:ℝ)/p) α
  let s := fun i => state rd i x/p
  let q := fun i : ℕ => r (i/(p:ℝ))
  have hu := ScalarPath.compare hp (field rd true n p x) (g true) s q hd.le hl
    (fun j hj => by simpa only [total_true,s] using (hx true).1 j hj)
    ht (fun i h => (hx true).2 i h (q i))
  have hv := ScalarPath.second hp (field rd false n p x) (g false) s q hl
    ((hx false).1 p le_rfl) (z:=calibration rd α r) hf hu
    (fun i h => (hx false).2 i h (q i))
  constructor
  · intro t h
    exact (hi s _ hu t h).trans (by linarith [show 0 ≤ δ*L*exp L by positivity])
  exact hv.trans (by linarith [show 0 ≤ δ*exp L by positivity])

/-- Joint convergence in probability. No independence between pivots is needed. -/
theorem convergence (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B) (ha : 1 < α)
    {d : ℕ → ℕ} {μ : ℕ → Measure Past} [∀ p, IsProbabilityMeasure (μ p)]
    (h : Sample d μ) (hd : Tendsto (fun p => ((d p:ℝ)+p)/p) atTop (𝓝 α)) :
    ∃ r, solution rd α r ∧ (∀ q, solution rd α q → EqOn r q (Icc 0 1)) ∧
      ∀ ε > 0, Tendsto (fun p => (μ p).real {x |
        (∃ t ∈ Icc (0:ℝ) 1, ε < |state rd ⌊p*t⌋₊ x/p - r t|) ∨
          ε < |total rd false (d p+p) p x / p - calibration rd α r|}) atTop (𝓝 0) := by
  obtain ⟨r,hs,hu⟩ := solve hr hb ha
  refine ⟨r,hs,hu,fun ε he => ?_⟩
  obtain ⟨δ,hδ,ht⟩ := deterministic hr hb ha hs he
  obtain ⟨l,η,hη,hg⟩ := estimates hr hb ha hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (probability hr hb ha h hd l hη hδ) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [ht,Metric.tendsto_nhds.mp hd _ hη,eventually_gt_atTop (0:ℕ)] with p hp hn hp'
  rw [Real.dist_eq] at hn
  have hn' : |((d p+p:ℕ):ℝ)/p-α| ≤ η := by push_cast; exact hn.le
  refine measureReal_mono ?_
  intro x hx hgood
  have H := hp (d p+p) x (hg _ _ hp' hn' x hgood)
  rcases hx with ⟨t,ht,he⟩ | he
  · exact he.not_ge (H.1 t ht)
  exact he.not_ge H.2

end
end GaussianComparison.Quant.ClipLimit
