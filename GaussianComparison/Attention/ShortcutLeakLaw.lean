import GaussianComparison.Attention.ShortcutLeakEnergy

/-! Conditional law of the off-plane response given both planar fields, Paper VII §6. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E} {n : ℕ}

def planePerp (u v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u - (innerSL ℝ v).smulRight v

theorem planePerp_apply (u v x : E) :
    planePerp u v x = x - ⟪u,x⟫_ℝ • u - ⟪v,x⟫_ℝ • v := rfl

theorem planePerp_kernel (u v x : E) : planePerp u v x = 0 ↔ OnPlane u v x := by
  rw [planePerp_apply,sub_sub,sub_eq_zero,OnPlane]

theorem planePerp_axes (ha : Axes u v) :
    planePerp u v u = 0 ∧ planePerp u v v = 0 := by
  have hv : ⟪v,u⟫_ℝ = 0 := (real_inner_comm _ _).trans ha.orth
  simp [planePerp_apply,ha.unitU,ha.unitV,hv,ha.orth]

theorem planePerp_idem (ha : Axes u v) (x : E) :
    planePerp u v (planePerp u v x) = planePerp u v x := by
  conv_lhs => rhs; rw [planePerp_apply]
  simp only [map_sub,map_smul,(planePerp_axes ha).1,(planePerp_axes ha).2,smul_zero,sub_zero]

theorem planePerp_sq (ha : Axes u v) (x : E) :
    ‖planePerp u v x‖^2 = ‖x‖^2-⟪u,x⟫_ℝ^2-⟪v,x⟫_ℝ^2 := by
  have he : ⟪v,transversePart u x⟫_ℝ = ⟪v,x⟫_ℝ := by
    simp [transversePart,inner_sub_right,real_inner_smul_right,show ⟪v,u⟫_ℝ = 0 from (real_inner_comm _ _).trans ha.orth]
  have hh : planePerp u v x = transversePart v (transversePart u x) := by
    rw [transversePart,he]
    rfl
  rw [hh,transverse_norm_sq ha.unitV,he,transverse_norm_sq ha.unitU]

theorem planePerp_norm (ha : Axes u v) : ‖planePerp u v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact le_of_sq_le_sq (by rw [planePerp_sq ha]; linarith [sq_nonneg ⟪u,x⟫_ℝ,sq_nonneg ⟪v,x⟫_ℝ])
    (norm_nonneg _)

def injectPlane (u v : E) (z : Quad) (x : E × E) :=
  injectPair u z.1 (injectPair v z.2 x)

theorem injected_fields (ha : Axes u v) (z : Quad) (x : E × E) :
    twoFields u v (injectPlane u v z x) = z := by
  rw [twoFields,injectPlane,read_injected ha.unitU,read_injected_orthogonal ha.orth,
    read_injected ha.unitV]

theorem planePerp_inject (ha : Axes u v) (z : Quad) (x : E × E) :
    planePerp u v (injectPlane u v z x).1 = planePerp u v x.1 ∧
    planePerp u v (injectPlane u v z x).2 = planePerp u v x.2 := by
  simp [injectPlane,injectPair,injectField,transversePart,(planePerp_axes ha).1,(planePerp_axes ha).2]

def leakVector (u v : E) (p : Quad) (X : TrainingPairs E n) :=
  planePerp u v (weightedSum (leakageWeights p ∘ twoFields u v ∘ X) X)

theorem injected_leak (ha : Axes u v) (p : Quad) (Z : Fin n → Quad) (X : TrainingPairs E n) :
    leakVector u v p (fun i => injectPlane u v (Z i) (X i)) =
      planePerp u v (weightedSum (leakageWeights p ∘ Z) X) := by
  simp only [leakVector,weightedSum,Function.comp_apply,injected_fields ha,map_smul,map_sum,map_add,
    (planePerp_inject ha _ _).1,(planePerp_inject ha _ _).2]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem injectPlane_law (ha : Axes u v) :
    MeasurePreserving (fun x => injectPlane u v x.1 x.2)
      (fourLaw.prod (tokenLaw E)) (tokenLaw E) :=
  (injectPair_law ha.unitU).comp (((MeasurePreserving.id (pairLaw (1/4))).prod
    (injectPair_law ha.unitV)).comp (measurePreserving_prodAssoc _ _ _))

theorem injectPlane_design (ha : Axes u v) (m : ℕ) :
    MeasurePreserving (fun x => fun i => injectPlane u v (x.1 i) (x.2 i))
      ((sampleLaw fourLaw m).prod (sampleLaw (tokenLaw E) m)) (sampleLaw (tokenLaw E) m) :=
  (measurePreserving_pi (fun _ : Fin m => fourLaw.prod (tokenLaw E))
    (fun _ => tokenLaw E) (fun _ => injectPlane_law ha)).comp (zip_samples _ _ _)


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem leak_cont (u v : E) (p : Quad) :
    Continuous (leakVector (n := n) u v p) := by
  have hw : Continuous (leakageWeights p) := by
    unfold leakageWeights planeSlope planeX planeY score residual teacherField deviationAt teacherLogit
    fun_prop
  have hf : Continuous (twoFields u v) := by unfold twoFields readPair; fun_prop
  unfold leakVector weightedSum
  fun_prop

theorem leak_scale (p : Quad) (Z : Fin n → Quad) :
    weightedScale (leakageWeights p ∘ Z)^2 = average (leakEnergy p) Z / (4*n) := by
  rw [weightedScale,mul_pow,sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  simp only [average,leakEnergy,Function.comp_apply]
  ring

theorem leak_joint_law (ha : Axes u v) (p : Quad) {S : Set ((Fin n → Quad) × E)}
    (hs : MeasurableSet S) :
    sampleLaw (tokenLaw E) n {X | (twoFields u v ∘ X,leakVector u v p X) ∈ S} =
    ((sampleLaw fourLaw n).prod (stdGaussian E))
      {q | (q.1,weightedScale (leakageWeights p ∘ q.1) • planePerp u v q.2) ∈ S} := by
  have hf : Continuous (twoFields u v) := by unfold twoFields readPair; fun_prop
  have hw : Continuous (leakageWeights p) := by
    unfold leakageWeights planeSlope planeX planeY score residual teacherField deviationAt teacherLogit
    fun_prop
  have ht : Continuous (fun X : TrainingPairs E n => (twoFields u v ∘ X,leakVector u v p X)) :=
    (continuous_pi fun i => hf.comp (continuous_apply i)).prodMk (leak_cont u v p)
  have he := (injectPlane_design ha n).measure_preimage (hs.preimage ht.measurable).nullMeasurableSet
  have hz (Z : Fin n → Quad) (X : TrainingPairs E n) :
      twoFields u v ∘ (fun i => injectPlane u v (Z i) (X i)) = Z :=
    funext fun _ => injected_fields ha _ _
  simp only [Set.preimage,Set.mem_ofPred_eq,hz,injected_leak ha] at he
  have hl : Continuous (fun q : (Fin n → Quad) × TrainingPairs E n =>
      (q.1,planePerp u v (weightedSum (leakageWeights p ∘ q.1) q.2))) := by
    unfold weightedSum
    fun_prop
  have hr : Continuous (fun q : (Fin n → Quad) × E =>
      (q.1,weightedScale (leakageWeights p ∘ q.1) • planePerp u v q.2)) := by
    unfold weightedScale
    fun_prop
  rw [← he]
  erw [Measure.prod_apply (hs.preimage hl.measurable),
    Measure.prod_apply (hs.preimage hr.measurable)]
  apply lintegral_congr
  intro Z
  have hm : Measurable (fun x : E => (Z,planePerp u v x)) := by fun_prop
  have hh := (weightedSum_law (E := E) (leakageWeights p ∘ Z)).measure_preimage
    (hs.preimage hm).nullMeasurableSet
  rw [Measure.map_apply (by fun_prop) (hs.preimage hm)] at hh
  simp only [Set.preimage,Set.mem_ofPred_eq,map_smul] at hh
  exact hh

theorem leak_norm_law (ha : Axes u v) (p : Quad) {S : Set ℝ} (hs : MeasurableSet S) :
    (sampleLaw (tokenLaw E) n).real {X | ‖leakVector u v p X‖^2 ∈ S} =
    ((sampleLaw fourLaw n).prod (stdGaussian E)).real
      {q | average (leakEnergy p) q.1 / (4*n) * ‖planePerp u v q.2‖^2 ∈ S} := by
  have h := leak_joint_law ha p (n := n)
    (hs.preimage (show Measurable (fun x : (Fin n → Quad) × E => ‖x.2‖^2) by fun_prop))
  simp only [Set.preimage,Set.mem_ofPred_eq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,leak_scale] at h
  exact congrArg ENNReal.toReal h


variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {u v : ∀ d, F d} {N : ℕ → ℕ}

theorem plane_radius_limit (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, Axes (u d) (v d)) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    Tendsto (fun d => (stdGaussian (F d)).real
      {x | 3*ε ≤ |‖planePerp (u d) (v d) x‖^2/d-1|}) atTop (𝓝 0) := by
  have hs : Tendsto (fun d : ℕ => ε*(d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop he
  have hg := (projected_radius_limit hd (hv.mono fun _ h => h.unitU) he hu).add
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hs)
  rw [add_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hv,eventually_gt_atTop 0] with d ha hd'
  have hp : 0 < (d:ℝ) := by positivity
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (gaussian_axis_tail ha.unitV (t := ε*d) (by positivity))))
  intro x hx
  simp only [Set.mem_union,Set.mem_ofPred_eq,planePerp_sq ha,transverse_norm_sq ha.unitU] at hx ⊢
  by_contra! h
  have ht := (div_lt_iff₀ hp).mpr h.2
  have hn : 0 ≤ ⟪v d,x⟫_ℝ^2/d := by positivity
  rw [sub_div] at hx
  rcases le_abs.mp hx with hx|hx <;> linarith [abs_lt.mp h.1]

theorem leak_pointwise (q : Quad) {α : ℝ} (ha : 0 < α)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (u d) (v d))
    (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {p | ε ≤ |‖leakVector (u d) (v d) q p‖^2-leakMean q/(4*α)|})
      atTop (𝓝 0) := by
  let f := fun x : ℝ × ℝ × ℝ => x.1 * x.2.1 / (4*x.2.2)
  have hf : ContinuousAt f (leakMean q,1,α) := by
    unfold f
    fun_prop (disch := positivity)
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hf ε he
  let η := min (δ/4) 1
  have hη : 0 < η := by unfold η; positivity
  have hn := positive_sample_limit ha hr
  have ht : Tendsto (fun d => (N d:ℝ)*η^2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const (by positivity)
  have hE : Tendsto (fun d => (sampleLaw fourLaw (N d)).real
      {Z | η < |average (leakEnergy q) Z-leakMean q|}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := Var[leakEnergy q;fourLaw])).div_atTop ht)
      (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with d hp
    simpa using average_tail (ι := Unit) (F := fun _ => leakEnergy q)
      (fun _ => (leak_regular q).lp 2 (by norm_num)) hp hη
      (A := {Z | η < |average (leakEnergy q) Z-leakMean q|})
      (fun _ h hc => (not_lt_of_ge (hc ())) h)
  have hg := hE.add
    (plane_radius_limit hd hv hη (min_le_right _ _))
  rw [add_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hv,eventually_gt_atTop 0,Metric.tendsto_nhds.mp hr δ hδ] with d ha' hd' hdδ
  let S := {x : ℝ | ε ≤ |x-leakMean q/(4*α)|}
  have hs : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  refine (leak_norm_law ha' q (n := N d) hs).le.trans ?_
  let μ := sampleLaw fourLaw (N d)
  let ν := stdGaussian (F d)
  let U := {z : Fin (N d) → Quad | η < |average (leakEnergy q) z-leakMean q|}
  let V := {x : F d | 3*η ≤ |‖planePerp (u d) (v d) x‖^2/d-1|}
  refine (measureReal_mono (μ := μ.prod ν) (s₂ := (Prod.fst ⁻¹' U) ∪ (Prod.snd ⁻¹' V)) ?_).trans
    ((measureReal_union_le _ _).trans ?_)
  · intro p hp
    simp only [Set.mem_union,Set.mem_preimage,U,V,Set.mem_ofPred_eq]
    by_contra! hx
    have hq := hh (x := (average (leakEnergy q) p.1,‖planePerp (u d) (v d) p.2‖^2/d,(N d:ℝ)/d))
      (by
        simp only [Prod.dist_eq,max_lt_iff]
        exact ⟨by rw [Real.dist_eq]; linarith [hx.1,show η ≤ δ/4 from min_le_left _ _],
          by rw [Real.dist_eq]; linarith [hx.2,show η ≤ δ/4 from min_le_left _ _],hdδ⟩)
    simp only [f,Real.dist_eq,mul_one] at hq
    have heq (a x : ℝ) : a*(x/d)/(4*((N d:ℝ)/d)) = a/(4*N d)*x := by
      rw [← mul_div_assoc,← mul_div_assoc,div_div_div_cancel_right₀ (by positivity : (d:ℝ) ≠ 0)]
      ring
    rw [heq] at hq
    exact (not_le_of_gt hq) hp
  · exact add_le_add (ENNReal.toReal_mono (measure_ne_top μ U)
      ((measurePreserving_fst (μ := μ) (ν := ν)).measure_preimage_le U))
      (ENNReal.toReal_mono (measure_ne_top ν V)
      ((measurePreserving_snd (μ := μ) (ν := ν)).measure_preimage_le V))



end
end GaussianComparison.Attention.Shortcut
