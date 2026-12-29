import GaussianComparison.Attention.ShortcutExpanding
/-! Paper VII, Section 10. Null sets for analytic maps on finite-dimensional spaces. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set Module MeasureTheory
open scoped Pointwise InnerProductSpace
noncomputable section

theorem analytic_line_null {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) (h : f 0 ≠ 0) :
    ∀ᵐ t ∂volume, f t ≠ 0 := by
  have he : {t | f t = 0}ᶜ ∈ codiscreteWithin (univ : Set ℝ) :=
    hf.preimage_zero_mem_codiscreteWithin h (mem_univ _) isConnected_univ
  have hc := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin he)
  rw [inter_univ] at hc
  rw [ae_iff]
  simpa only [not_not] using hc.measure_zero (volume : Measure ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem analytic_null_origin (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiff ℝ ⊤ f) (h : f 0 ≠ 0) :
    μ {x | f x = 0} = 0 := by
  have hm : MeasurableSet {p : E × ℝ | f (p.2 • p.1) ≠ 0} :=
    (isOpen_ne_fun (hf.continuous.comp (continuous_snd.smul continuous_fst))
      continuous_const).measurableSet
  have he : ∀ᵐ x ∂μ, ∀ᵐ t : ℝ ∂volume, f (t • x) ≠ 0 := by
    refine Eventually.of_forall fun x => analytic_line_null ?_ (by simpa using h)
    exact (hf.comp (show ContDiff ℝ ⊤ (fun t : ℝ => t • x) by fun_prop)).analyticOnNhd
  have hh := (Measure.ae_ae_comm (p := fun x t => f (t • x) ≠ 0) hm).mp he
  obtain ⟨t,ht,hz⟩ := (hh.and (show ∀ᵐ t : ℝ ∂volume, t ≠ 0 from
    by simp [ae_iff])).exists
  rw [ae_iff] at ht
  simp only [not_not] at ht
  have hx : {x | f x = 0} ⊆ t • {x | f (t • x) = 0} := by
    intro x hxx
    exact ⟨t⁻¹ • x,by simpa [smul_inv_smul₀ hz] using hxx,smul_inv_smul₀ hz x⟩
  exact measure_mono_null hx (by rw [Measure.addHaar_smul,ht,mul_zero])

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [MeasurableSpace E] [BorelSpace E] in
theorem analytic_det {A : V → E →L[ℝ] E} (ha : ContDiff ℝ ⊤ A) :
    ContDiff ℝ ⊤ (fun v => (A v).det) := by
  classical
  let b := Module.finBasis ℝ E
  have he (i j : Fin (finrank ℝ E)) : ContDiff ℝ ⊤
      (fun v => LinearMap.toMatrix b b (A v).toLinearMap i j) := by
    simp only [LinearMap.toMatrix_apply]
    let c := (b.coord i).toContinuousLinearMap
    exact c.contDiff.comp (ha.clm_apply (g := fun _ => b j) contDiff_const)
  change ContDiff ℝ ⊤ (fun v => LinearMap.det (A v).toLinearMap)
  simp only [← LinearMap.det_toMatrix b,Matrix.det_apply]
  fun_prop

def PullsNull (μ : Measure E) (D : E → E) := ∀ s : Set E, μ s = 0 → μ (D ⁻¹' s) = 0

theorem local_preimage_null (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : E → E} (hd : ContDiff ℝ 1 D) {x : E} (he : (fderiv ℝ D x).det ≠ 0)
    {s : Set E} (hs : μ s = 0) : ∃ U ∈ 𝓝 x, μ (U ∩ D ⁻¹' s) = 0 := by
  let e := (fderiv ℝ D x).toContinuousLinearEquivOfDetNeZero he
  have h : HasFDerivAt D (e : E →L[ℝ] E) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hd.differentiable one_ne_zero x).hasFDerivAt
  have hh : ContDiffAt ℝ 1 D x := hd.contDiffAt
  let g := hh.localInverse h one_ne_zero
  have hg : ContDiffAt ℝ 1 g (D x) := hh.to_localInverse h one_ne_zero
  have hi : ∀ᶠ y in 𝓝 x, g (D y) = y :=
    (hh.hasStrictFDerivAt h one_ne_zero).eventually_left_inverse
  let T := {y | ContDiffAt ℝ 1 g y}
  have ht : T ∈ 𝓝 (D x) := hg.eventually (by simp)
  refine ⟨{y | g (D y) = y} ∩ D ⁻¹' T,inter_mem hi (hd.continuous.continuousAt ht),?_⟩
  have hg' : DifferentiableOn ℝ g (T ∩ s) :=
    fun y hy => (ContDiffAt.differentiableAt hy.1 one_ne_zero).differentiableWithinAt
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hg'
    (measure_mono_null inter_subset_right hs))
  exact fun y hy => ⟨D y,⟨hy.1.2,hy.2⟩,hy.1.1⟩

theorem regular_preimage_null (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : E → E} (hd : ContDiff ℝ 1 D) (he : μ {x | (fderiv ℝ D x).det = 0} = 0) :
    PullsNull μ D := by
  intro s hs
  let R := {x | (fderiv ℝ D x).det ≠ 0}
  have hu (x : E) : ∃ U ∈ 𝓝 x, x ∈ R → μ (U ∩ D ⁻¹' s) = 0 := by
    by_cases hx : x ∈ R
    · obtain ⟨U,hU,h⟩ := local_preimage_null μ hd hx hs
      exact ⟨U,hU,fun _ => h⟩
    · exact ⟨univ,univ_mem,fun h => (hx h).elim⟩
  choose U hU h using hu
  obtain ⟨t,ht,htR,hcov⟩ := (HereditarilyLindelofSpace.isLindelof R).elim_nhds_subcover
    U (fun x _ => hU x)
  have hnull : μ (⋃ x ∈ t, U x ∩ D ⁻¹' s) = 0 := by
    rw [biUnion_eq_iUnion]
    let := ht.to_subtype
    exact measure_iUnion_null fun x => h x.val (htR _ x.property)
  apply measure_mono_null _ (measure_union_null he hnull)
  intro x hx
  by_cases hr : (fderiv ℝ D x).det = 0
  · exact Or.inl hr
  obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hcov hr)
  exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,hy,hx⟩)

theorem analytic_preimage_null (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : E → E} (hd : ContDiff ℝ ⊤ D) (he : (fderiv ℝ D 0).det ≠ 0) :
    PullsNull μ D :=
  regular_preimage_null μ (hd.of_le le_top)
    (analytic_null_origin μ (analytic_det (hd.fderiv_right le_top)) he)

section Gate
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {ι : Type*} [Fintype ι]

theorem analytic_gate (X : ι → Example G) (ρ : ℝ) (u : G) :
    ContDiff ℝ ⊤ (update X ρ u) := by
  unfold update empGrad Example.grad rowGrad score residual logit
  simp only [← innerSL_apply_apply,Real.sigmoid_def]
  fun_prop (disch := intros; positivity)

theorem gate_preimage_null [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] {X : ι → Example G} {ρ : ℝ} {u : G}
    (he : (fderiv ℝ (update X ρ u) 0).det ≠ 0) : PullsNull μ (update X ρ u) :=
  analytic_preimage_null μ (analytic_gate X ρ u) he

end Gate

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem pull_iterate {μ : Measure E} {D : E → E} (h : PullsNull μ D) (n : ℕ) :
    PullsNull μ (D^[n]) := by
  induction n with
  | zero => exact fun _ hs => hs
  | succ n ih =>
    rw [Function.iterate_succ]
    exact fun s hs => h _ (ih s hs)

def gatePrefix (D : Bool → E → E) (l : List Bool) (x : E) : E :=
  l.foldl (fun y b => D b y) x

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem pull_prefix {μ : Measure E} {D : Bool → E → E} (h : ∀ b, PullsNull μ (D b))
    (l : List Bool) : PullsNull μ (gatePrefix D l) := by
  induction l with
  | nil => exact fun _ hs => hs
  | cons b l ih => exact fun s hs => h b _ (ih s hs)

section Orbits
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type*} [Fintype ι]

def VanishingSteps (w : ℕ → G) := Tendsto (fun n => ‖w (n+1)-w n‖) atTop (𝓝 0)

theorem escape_unstable_ae (μ : Measure G) [μ.IsAddHaarMeasure] [μ.InnerRegular]
    {D : G → G} (hd : ContDiff ℝ 1 D) (hn : PullsNull μ D)
    {z : G} (hs : (fderiv ℝ D z).toLinearMap.IsSymmetric) (ha : 1 < ‖fderiv ℝ D z‖) :
    ∀ᵐ x ∂μ, ¬ Tendsto (fun n : ℕ => D^[n] x) atTop (𝓝 z) := by
  obtain ⟨r,hr,hh⟩ := unstable_survivors_null μ hd hs ha
  have h (m : ℕ) : ∀ᵐ x ∂μ, D^[m] x ∉ survivors D z r := by
    rw [ae_iff]
    simp only [not_not]
    exact pull_iterate hn m _ hh
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro hl
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hl.eventually (closedBall_mem_nhds z hr))
  apply hx m
  intro n
  rw [← Function.iterate_add_apply]
  exact hm (n+m) (by omega)

theorem gate_ae_capture (μ : Measure G) [μ.IsAddHaarMeasure] [μ.InnerRegular]
    {X : ι → Example G} {ρ : ℝ} {u : G}
    (hx : ∀ i, teacherPair (X i)) (hr : 0 < ρ) (h : RegularGate X ρ u)
    (he : (fderiv ℝ (update X ρ u) 0).det ≠ 0) :
    ∀ᵐ x ∂μ, let w := fun n : ℕ => (update X ρ u)^[n] x; entersTrap (update X ρ u) w ↔ VanishingSteps w := by
  let D := update X ρ u
  have hf := regular_gate_finite hx hr h
  have hd := smooth_gate X ρ u
  have hn := gate_preimage_null μ he
  have hl : ∀ᵐ x ∂μ, ∀ z ∈ {y | D y = y},
      Tendsto (fun n : ℕ => D^[n] x) atTop (𝓝 z) → ‖fderiv ℝ D z‖ < 1 := by
    rw [ae_ball_iff hf.countable]
    intro z hz
    have hg := symmetric_norm_gap _ (gate_symmetric X ρ u z)
      (gate_no_plus h z hz) (gate_no_minus h z hz)
    rcases lt_or_gt_of_ne hg with hg|hg
    · exact Eventually.of_forall fun _ _ => hg
    · filter_upwards [escape_unstable_ae μ hd hn (gate_symmetric X ρ u z) hg] with x hxx
      exact fun h' => (hxx h').elim
  filter_upwards [hl] with x hxx
  let w := fun n : ℕ => D^[n] x
  have hw (n : ℕ) : w (n+1) = D (w n) := Function.iterate_succ_apply' D n x
  change entersTrap D w ↔ VanishingSteps w
  rw [regular_gate_capture h hw]
  constructor
  · rintro ⟨z,_,ht⟩
    unfold VanishingSteps
    simpa only [Function.comp_def,sub_self,norm_zero] using
      ((ht.comp (tendsto_add_atTop_nat 1)).sub ht).norm
  · intro hv
    obtain ⟨z,hz,ht⟩ := empirical_fixed_limit hx hr hf hw hv
    exact ⟨z,contraction_stable hd hz (hxx z hz ht),ht⟩


theorem simultaneous_gate_capture (μ : Measure G) [μ.IsAddHaarMeasure] [μ.InnerRegular]
    {X : ι → Example G} {ρ : ℝ} {u : Bool → G}
    (hx : ∀ i, teacherPair (X i)) (hr : 0 < ρ) (h : ∀ b, RegularGate X ρ (u b))
    (he : ∀ b, (fderiv ℝ (update X ρ (u b)) 0).det ≠ 0) :
    ∀ᵐ x ∂μ, ∀ (l : List Bool) (b : Bool),
      let y := gatePrefix (fun a => update X ρ (u a)) l x
      let w := fun n : ℕ => (update X ρ (u b))^[n] y
      entersTrap (update X ρ (u b)) w ↔ VanishingSteps w := by
  apply ae_all_iff.mpr
  intro l
  apply ae_all_iff.mpr
  intro b
  have ht := gate_ae_capture μ hx hr (h b) (he b)
  rw [ae_iff] at ht ⊢
  exact pull_prefix (fun a => gate_preimage_null μ (he a)) l _ ht

end Orbits
end
end GaussianComparison.Attention.Shortcut
