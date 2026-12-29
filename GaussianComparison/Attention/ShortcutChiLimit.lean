import GaussianComparison.Attention.ShortcutExposureCoords
import GaussianComparison.Attention.ShortcutResidualNorm

/-! Paper VII, Theorem 6.2. Scaling of the fresh transpose coordinate. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology GaussianComparison.Gauss
noncomputable section

variable {K N : ℕ → ℕ} {α : ℝ}

theorem halfChi_tail {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) :
    (halfChi k).real {x | δ < |(2*x)^2/k - 1|} ≤ 2*exp (-(k:ℝ)*δ^2/16) := by
  have hm : Measurable (fun z : Fin k → ℝ => (√(∑ i, z i^2))/2) := by fun_prop
  have hs : MeasurableSet {x : ℝ | δ < |(2*x)^2/k - 1|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [halfChi,Measure.real,Measure.map_apply hm hs]
  refine le_trans (measureReal_mono ?_) (chisq_two_sided_tail k hδ hu)
  intro z hz
  change δ < |(2*(√(∑ i, z i^2)/2))^2/k-1| at hz
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sq_sqrt (by positivity),
    div_sub_one hp.ne',abs_div,abs_of_pos hp,lt_div_iff₀ hp] at hz
  exact hz

theorem halfChi_limit (hk : Tendsto K atTop atTop)
    (hr : Tendsto (fun d => (N d:ℝ)/K d) atTop (𝓝 α)) (ha : 0 < α)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (halfChi (K d)).real
      {x | ε ≤ |x/√(N d:ℝ) - 1/2/√α|}) atTop (𝓝 0) := by
  let f := fun x : ℝ × ℝ => √x.1/2/√x.2
  have hf : ContinuousAt f (1,α) := by
    unfold f
    fun_prop (disch := positivity)
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hf ε he
  let η := min (δ/2) 1
  have hη : 0 < η := by unfold η; positivity
  have ht : Tendsto (fun d => η^2/16*(K d:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).const_mul_atTop (by positivity)
  have hg := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul (2:ℝ)
  rw [mul_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0),Metric.tendsto_nhds.mp hr δ hδ]
    with d hd hdδ
  have hp : 0 < (K d:ℝ) := by exact_mod_cast hd
  have hn : ∀ᵐ x ∂halfChi (K d), 0 ≤ x := by
    unfold halfChi
    apply (ae_map_iff (Measurable.aemeasurable (by fun_prop)) measurableSet_Ici).2
    exact ae_of_all _ fun x => by exact div_nonneg (sqrt_nonneg _) (by norm_num)
  refine le_trans (ENNReal.toReal_mono (by unfold halfChi; exact measure_ne_top _ _) (measure_mono_ae ?_)) ((halfChi_tail hd hη (min_le_right _ _)).trans ?_)
  · filter_upwards [hn] with x hx
    intro hbad
    by_contra! h
    have hclose := hh (x := ((2*x)^2/(K d:ℝ),(N d:ℝ)/K d))
      (by
        rw [Prod.dist_eq,max_lt_iff]
        exact ⟨by rw [Real.dist_eq]; exact h.trans_lt ((min_le_left _ _).trans_lt (by linarith)),hdδ⟩)
    have heq : f ((2*x)^2/(K d:ℝ),(N d:ℝ)/K d) = x/√(N d:ℝ) := by
      simp only [f,sqrt_div (sq_nonneg _),sqrt_sq (by positivity : 0 ≤ 2*x),
        sqrt_div (Nat.cast_nonneg _)]
      have hs := sqrt_pos.mpr hp
      field_simp
    rw [heq,Real.dist_eq] at hclose
    exact hbad.not_gt (by simpa [f] using hclose)
  · simp only [Function.comp_apply,show -(K d:ℝ)*η^2/16 = -(η^2/16*K d) by ring,le_refl]


theorem halfChi_exposed (j : ℕ)
    (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ha : 0 < α)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (halfChi (d-j)).real
      {x | ε ≤ |x/√(N d:ℝ) - 1/2/√α|}) atTop (𝓝 0) := by
  have hk : Tendsto (fun d : ℕ => d-j) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n+j)] with d hd
    omega
  refine halfChi_limit hk ?_ ha he
  have hl : Tendsto (fun d : ℕ => 1 - (j:ℝ)/d) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (j:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have ht := hr.div hl one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop j] with d hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  simp only [Pi.div_apply,Nat.cast_sub hd.le]
  rw [one_sub_div hp.ne',div_div_div_cancel_right₀ hp.ne']

end
end GaussianComparison.Attention.Shortcut
