import GaussianComparison.AMP.Complete
import GaussianComparison.W2.Asymp
import GaussianComparison.W2.ConvP
import GaussianComparison.Attention.ExploreLim

/-! Complete convergence to a fixed row law, simultaneously for continuous
tests of at most quadratic growth, via weak convergence and second moments. -/
open MeasureTheory Filter Topology Finset Matrix
open scoped BoundedContinuousFunction NNReal ENNReal
open GaussianComparison.Bridge GaussianComparison.Attention.Explore
noncomputable section
namespace GaussianComparison.AMP

variable {d : ℕ}
private abbrev V (d : ℕ) := Fin d → ℝ
private def weight (x : V d) := 1 + ∑ j, x j ^ 2
private def emp {n : ℕ} (hn : 0 < n) (x : Fin n → V d) : ProbabilityMeasure (V d) :=
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  ⟨empM x,empM_prob _⟩

private lemma cont_emp {n : ℕ} (hn : 0 < n) :
    Continuous (emp (d := d) hn) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  change Continuous (fun x : Fin n → V d => ∫ y, f y ∂empM x)
  simp_rw [integral_empM]
  fun_prop

-- Use the deterministic (one-point sample space) instance of the quadratic
-- truncation theorem already used for Paper I.
private lemma trivial_conv (ν : ℕ → Measure (V d)) (γ : Measure (V d)) (f : V d → ℝ) :
    W2.ConvP (fun _ => Measure.dirac ()) (fun i _ => ν i) γ f ↔
      Tendsto (fun i => ∫ x, f x ∂ν i) atTop (𝓝 (∫ x, f x ∂γ)) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    filter_upwards [(h ε hε).eventually (gt_mem_nhds (by exact zero_lt_one : (0 : ℝ≥0∞) < 1))] with i hi
    rw [Real.dist_eq]
    by_contra! hh
    simp [hh] at hi
  · intro h ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h ε hε] with i hi
    rw [Real.dist_eq] at hi
    simp [hi.not_ge]

private lemma tests {n : ℕ → ℕ} (hn : ∀ i, 0 < n i) {γ : Measure (V d)}
    [IsProbabilityMeasure γ] (hγ : Integrable weight γ)
    (x : ∀ i, Fin (n i) → V d)
    (hw : Tendsto (fun i => emp (hn i) (x i)) atTop (𝓝 (⟨γ,inferInstance⟩ : ProbabilityMeasure _)))
    (hm : Tendsto (fun i => ∫ y, weight y ∂empM (x i)) atTop (𝓝 (∫ y, weight y ∂γ))) :
    Cascade.W2Conv n x γ := by
  intro f hf hC
  obtain ⟨C,hC⟩ := hC
  have hn' : ∀ i, Nonempty (Fin (n i)) := fun i => ⟨⟨0,hn i⟩⟩
  have hc : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have h := (trivial_conv (fun i => empM (x i)) γ f).mp
    (W2.convP_quad (fun i _ => empM_prob (x i)) (fun g M hg hb => ?_)
      (show Continuous weight by unfold weight; fun_prop) (fun y => by unfold weight; positivity)
      hγ (fun i _ => integrable_empM _ _) ((trivial_conv _ _ _).mpr hm) hf hc hC)
  · simpa only [integral_empM, Fintype.card_fin] using h
  · refine (trivial_conv _ _ _).mpr ?_
    let F : V d →ᵇ ℝ := ⟨⟨g,hg⟩, 2*M, fun a b => by
      change dist (g a) (g b) ≤ _
      rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hb a,hb b])⟩
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw F

variable {A : ℕ → Type} [∀ i, MeasurableSpace (A i)] {μ : ∀ i, Measure (A i)}
  [∀ i, IsProbabilityMeasure (μ i)] {n : ℕ → ℕ} {γ : Measure (V d)} [IsProbabilityMeasure γ]

private lemma weak (hn : ∀ i, 0 < n i) (x : ∀ i, A i → Fin (n i) → V d)
    (ht : ∀ (f : V d → ℝ) (K : ℝ≥0) (M : ℝ), LipschitzWith K f → (∀ y, |f y| ≤ M) →
      Tendsto (fun s : Σ i, A i => ∫ y, f y ∂empM (x s.1 s.2)) (complete μ) (𝓝 (∫ y, f y ∂γ))) :
    Tendsto (fun s : Σ i, A i => emp (hn s.1) (x s.1 s.2)) (complete μ)
      (𝓝 (⟨γ,inferInstance⟩ : ProbabilityMeasure _)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun s : Σ i, A i => ∫ y, f y ∂empM (x s.1 s.2)) _ (𝓝 (∫ y, f y ∂γ))
  have hb : ∀ y, |f y| ≤ ‖f‖ := fun y => f.norm_coe_le_norm y
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h3 : 0 < ε/3 := by linarith
  obtain ⟨K,g,u,hg,hu,bg,bu,hgf,hfu,he⟩ := W2.approx_bdd (μ := γ) f.continuous.measurable hb
    (ae_of_all _ fun _ => f.continuous.continuousAt) h3
  filter_upwards [Metric.tendsto_nhds.mp (ht g K _ hg bg) _ h3,
    Metric.tendsto_nhds.mp (ht u K _ hu bu) _ h3] with s h1 h2
  have : Nonempty (Fin (n s.1)) := ⟨⟨0,hn _⟩⟩
  have := empM_prob (x s.1 s.2)
  have h := W2.portmanteau_bound (ν := empM (x s.1 s.2)) f.continuous.measurable hb
    hg.continuous hu.continuous bg bu hgf hfu he
  rw [Real.dist_eq] at h1 h2 ⊢
  linarith

/-- Almost sure simultaneous convergence on any coupling of the row arrays. -/
theorem transfer_rows {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hn : ∀ i, 0 < n i) (hγ : Integrable (fun y => 1 + ∑ j, y j ^ 2) γ)
    {x : ∀ i, Ω → Fin (n i) → Fin d → ℝ} {y : ∀ i, A i → Fin (n i) → Fin d → ℝ}
    (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (hlaw : ∀ i, P.map (x i) = (μ i).map (y i))
    (ht : ∀ (f : (Fin d → ℝ) → ℝ) (K : ℝ≥0) (M : ℝ), LipschitzWith K f → (∀ z, |f z| ≤ M) →
      Tendsto (fun s : Σ i, A i => (n s.1 : ℝ)⁻¹ * ∑ a, f (y s.1 s.2 a))
        (complete μ) (𝓝 (∫ z, f z ∂γ)))
    (hm : ∀ j, Tendsto (fun s : Σ i, A i => (n s.1 : ℝ)⁻¹ * ∑ a, (y s.1 s.2 a j)^2)
      (complete μ) (𝓝 (∫ z, (z j)^2 ∂γ))) :
    ∀ᵐ ω ∂P, Cascade.W2Conv n (fun i => x i ω) γ := by
  have hw := weak (μ := μ) (γ := γ) hn y (fun f K M hf hb => by
    simpa only [integral_empM, Fintype.card_fin] using ht f K M hf hb)
  have hw' := transfer hx hy hlaw (fun i => emp (hn i)) (fun i _ ho =>
    (ho.preimage (cont_emp _)).measurableSet) hw
  have hi : ∀ j, Integrable (fun z => z j ^ 2) γ := fun j =>
    hγ.mono' ((show Continuous (fun z : V d => z j ^ 2) by fun_prop).aestronglyMeasurable) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (single_le_sum (f := fun i => z i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
        (le_add_of_nonneg_left zero_le_one))
  have hc : Continuous (@weight d) := by unfold weight; fun_prop
  have he : ∀ i (z : Fin (n i) → V d), (∫ v, weight v ∂empM z) =
      1 + ∑ j, (n i : ℝ)⁻¹ * ∑ a, (z a j)^2 := by
    intro i z
    have hni : (n i : ℝ) ≠ 0 := by exact_mod_cast (hn i).ne'
    rw [integral_empM]
    simp only [weight, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      mul_add, inv_mul_cancel₀ hni, ← Finset.mul_sum]
    rw [sum_comm]
  have hw2 : Tendsto (fun s : Σ i, A i => ∫ v, weight v ∂empM (y s.1 s.2))
      (complete μ) (𝓝 (∫ v, weight v ∂γ)) := by
    simp_rw [he]
    unfold weight
    rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => hi j)),
      integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun j _ => hi j)]
    exact (tendsto_finsetSum _ (fun j _ => hm j)).const_add _
  have hw2' := transfer hx hy hlaw (fun _ z => ∫ v, weight v ∂empM z)
    (fun i _ ho => by
      apply IsOpen.measurableSet
      apply IsOpen.preimage _ ho
      simp_rw [integral_empM]
      fun_prop) hw2
  filter_upwards [hw',hw2'] with ω ho h2
  exact tests hn hγ _ ho h2

end GaussianComparison.AMP
