import GaussianComparison.Attention.ShortcutResidualLaw

/-! Paper VII, Section 6. Concentration of the teacher residual norm. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology GaussianComparison.Gauss
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n d : ℕ}

theorem gaussian_radius_tail (b : OrthonormalBasis (Fin d) ℝ E)
    {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    (stdGaussian E).real {x | ε*d < |‖x‖^2-(d:ℝ)|} ≤ 2*exp (-(d:ℝ)*ε^2/16) := by
  have hp : MeasurePreserving (fun x : Fin d → ℝ => ∑ i, x i • b i) (gaussPi d)
      (stdGaussian E) := ⟨by fun_prop,(stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  have hs : MeasurableSet {x : E | ε*d < |‖x‖^2-(d:ℝ)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [Measure.real,← hp.measure_preimage hs.nullMeasurableSet]
  have hn (x : Fin d → ℝ) : ‖∑ j, x j • b j‖^2 = ∑ j, x j^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    simp [inner_sum,real_inner_smul_left,real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal,sq]
  simp only [Set.preimage,Set.mem_ofPred_eq,hn]
  exact chisq_two_sided_tail d he hu

theorem gaussian_axis_tail {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) :
    (stdGaussian E).real {x | t ≤ ⟪v,x⟫_ℝ^2} ≤ 1/t := by
  have h := field_law v
  have he : fieldVar v = 1/4 := by
    ext
    rw [fieldVar_coe,hv]
    norm_num
  rw [he] at h
  have hi : Integrable (fun x : ℝ => x^2) teacherLaw :=
    (IsGaussian.memLp_id _ 2 (by norm_num)).integrable_sq
  have hx : (∫ x, x^2 ∂teacherLaw) = (1/4 : ℝ) := by
    have hh := variance_eq_integral (μ := gaussianReal 0 (1/4)) (X := fun x => x)
      measurable_id.aemeasurable
    rw [variance_fun_id_gaussianReal,integral_id_gaussianReal] at hh
    simpa [teacherLaw] using hh.symm
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => sq_nonneg x)) hi (t/4)
  rw [hx] at hm
  have hs : MeasurableSet {x : ℝ | t/4 ≤ x^2} := measurableSet_le measurable_const (by fun_prop)
  have hpre : field v ⁻¹' {x : ℝ | t/4 ≤ x^2} = {x | t ≤ ⟪v,x⟫_ℝ^2} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,field,innerSL_apply_apply,real_inner_smul_left]
    constructor <;> intro ha <;> linarith
  rw [← hpre,Measure.real,h.measure_preimage hs.nullMeasurableSet,le_div_iff₀ ht]
  change (teacherLaw.real {x : ℝ | t/4 ≤ x^2})*t ≤ 1
  linarith

theorem projected_radius_tail (b : OrthonormalBasis (Fin d) ℝ E) {v : E} (hv : ‖v‖ = 1)
    (hd : 0 < d) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    (stdGaussian E).real {x | 2*ε ≤ |‖transversePart v x‖^2/d-1|} ≤
      2*exp (-(d:ℝ)*ε^2/16)+1/(ε*d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (gaussian_radius_tail b he hu) (gaussian_axis_tail hv (by positivity))))
  intro x hx
  simp only [Set.mem_union,Set.mem_ofPred_eq,transverse_norm_sq hv] at hx ⊢
  by_contra! hh
  rcases le_abs.mp hx with hx | hx
  · have := (le_div_iff₀ hd').mp (show 2*ε+1 ≤ (‖x‖^2-⟪v,x⟫_ℝ^2)/d by linarith)
    linarith [abs_le.mp hh.1,sq_nonneg ⟪v,x⟫_ℝ]
  · have := (div_le_iff₀ hd').mp (show (‖x‖^2-⟪v,x⟫_ℝ^2)/d ≤ 1-2*ε by linarith)
    linarith [abs_le.mp hh.1]


theorem block_energy_moments : Moments (pairLaw (1/4)) blockEnergy := by
  have hx : Moments (pairLaw (1/4)) (fun z => z.1) :=
    ⟨continuous_fst,fun p hp =>
      (IsGaussian.memLp_id teacherLaw p hp).comp_measurePreserving measurePreserving_fst⟩
  have hy : Moments (pairLaw (1/4)) (fun z => z.2) :=
    ⟨continuous_snd,fun p hp =>
      (IsGaussian.memLp_id teacherLaw p hp).comp_measurePreserving measurePreserving_snd⟩
  have ht : Moments (pairLaw (1/4)) teacherField := by
    have hc : Continuous teacherField := by unfold teacherField deviationAt teacherLogit; fun_prop
    refine ⟨hc,fun p _ => (memLp_const (1/2:ℝ)).mono' hc.aestronglyMeasurable ?_⟩
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact deviation_bound _
  have hu : Moments (pairLaw (1/4)) (fun z => teacherField z.swap) :=
    ⟨ht.cont.comp continuous_swap,fun p hp =>
      (ht.lp p hp).comp_measurePreserving Measure.measurePreserving_swap⟩
  have ha := (((constantMom _ 2).times ht).times hx).minus ((ht.plus hu).times hy)
  have hb := (((constantMom _ 2).times hu).times hy).minus ((ht.plus hu).times hx)
  unfold blockEnergy blockMul
  simp only [div_eq_mul_inv]
  exact ((ha.times (constantMom _ (4:ℝ)⁻¹)).powers 2).plus
    ((hb.times (constantMom _ (4:ℝ)⁻¹)).powers 2)

def energyMean := ∫ z, blockEnergy z ∂pairLaw (1/4)

theorem energy_tail (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    (sampleLaw (pairLaw (1/4)) n).real {z | ε < |average blockEnergy z - energyMean|} ≤
      Var[blockEnergy;pairLaw (1/4)] / ((n:ℝ)*ε^2) := by
  have h := average_tail (ι := Unit) (F := fun _ => blockEnergy)
    (fun _ => block_energy_moments.lp 2 (by norm_num)) hn he
    (A := {z | ε < |average blockEnergy z - energyMean|})
    (fun _ hy hc => (not_lt_of_ge (hc ())) hy)
  simpa using h

variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {v : ∀ d, F d} {N : ℕ → ℕ}

theorem projected_radius_limit (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, ‖v d‖ = 1) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    Tendsto (fun d => (stdGaussian (F d)).real
      {x | 2*ε ≤ |‖transversePart (v d) x‖^2/d-1|}) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => ε^2/16*(d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hr := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul (2:ℝ)
  have hs : Tendsto (fun d : ℕ => ε*(d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop he
  have hg := hr.add (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hs)
  rw [mul_zero,add_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hd,hv,eventually_gt_atTop 0] with d hf h₁ h₂
  simpa only [Function.comp_apply,show -(d:ℝ)*ε^2/16 = -(ε^2/16*d) by ring] using
    projected_radius_tail ((stdOrthonormalBasis ℝ (F d)).reindex (finCongr hf)) h₁ h₂ he hu


theorem energy_limit (hn : Tendsto N atTop atTop) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (sampleLaw (pairLaw (1/4)) (N d)).real
      {z | ε < |average blockEnergy z-energyMean|}) atTop (𝓝 0) := by
  have ht : Tendsto (fun d => (N d:ℝ)*ε^2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const (by positivity)
  have hg := tendsto_const_nhds (x := Var[blockEnergy;pairLaw (1/4)]) |>.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with d hd using energy_tail hd he

theorem residual_norm_limit {α : ℝ} (ha : 0 < α)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hn : Tendsto N atTop atTop) (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (splitLaw (F d) (N d)).real
      {p | ε ≤ |‖transversePart (v d) (residualSum p.1 p.2)‖^2-energyMean/(4*α)|})
      atTop (𝓝 0) := by
  let f := fun x : ℝ × ℝ × ℝ => x.1 * x.2.1 / (4*x.2.2)
  have hf : ContinuousAt f (energyMean,1,α) := by
    unfold f
    fun_prop (disch := positivity)
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hf ε he
  let η := min (δ/2) 1
  have hη : 0 < η := by unfold η; positivity
  have hg := (energy_limit hn hη).add (projected_radius_limit hd hv hη (min_le_right _ _))
  rw [add_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp hr δ hδ] with d hd' hdδ
  let S := {x : ℝ | ε ≤ |x-energyMean/(4*α)|}
  have hs : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  refine (residual_norm_probability (v d) (N d) hs).le.trans ?_
  let μ := sampleLaw (pairLaw (1/4)) (N d)
  let ν := stdGaussian (F d)
  let U := {z : Fin (N d) → ℝ × ℝ | η < |average blockEnergy z-energyMean|}
  let V := {x : F d | 2*η ≤ |‖transversePart (v d) x‖^2/d-1|}
  refine (measureReal_mono (μ := μ.prod ν) (s₂ := (Prod.fst ⁻¹' U) ∪ (Prod.snd ⁻¹' V)) ?_).trans
    ((measureReal_union_le _ _).trans ?_)
  · intro p hp
    simp only [Set.mem_union,Set.mem_preimage,U,V,Set.mem_ofPred_eq]
    by_contra! hx
    have hq := hh (x := (average blockEnergy p.1,‖transversePart (v d) p.2‖^2/d,(N d:ℝ)/d))
      (by
        simp only [Prod.dist_eq,max_lt_iff]
        exact ⟨by rw [Real.dist_eq]; linarith [hx.1,show η ≤ δ/2 from min_le_left _ _],
          by rw [Real.dist_eq]; linarith [hx.2,show η ≤ δ/2 from min_le_left _ _],hdδ⟩)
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


theorem energy_nonneg : 0 ≤ energyMean := by
  exact integral_nonneg fun _ => by unfold blockEnergy; positivity

theorem half_of_quadratic {α r B j : ℝ} {ρ : ℕ → ℝ} (ha : 0 < α)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hn : Tendsto N atTop atTop) (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hg : Tendsto (fun d => 1-2*ρ d) atTop (𝓝 r))
    (hq : ∀ ε : ℝ, 0 < ε → Tendsto (fun d => (splitLaw (F d) (N d)).real
      {p | ε ≤ |(residualStats (v d) (ρ d) p.1 p.2).2-(B*(energyMean/(4*α))+j)|})
        atTop (𝓝 0)) :
    HalfLimits v N ρ B (r+beta teacherLaw) (√(energyMean/(4*α))) j := by
  refine half_of_contractions hv hn hg ?_
  intro ε he
  rw [sq_sqrt (div_nonneg energy_nonneg (by positivity))]
  have ht := (residual_norm_limit ha hd hv hn hr he).add (hq ε he)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hv] with d h
  let s := energyMean/(4*α)
  let S := {x : ℝ × ℝ | ε ≤ dist x (s,B*s+j)}
  have hs : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  refine (split_probability h d (ρ d) (N d) hs).le.trans
    ((measureReal_mono ?_).trans (measureReal_union_le _ _))
  intro p hp
  simp only [S,Set.mem_ofPred_eq,Prod.dist_eq,Real.dist_eq,le_max_iff] at hp
  exact hp

end
end GaussianComparison.Attention.Shortcut
