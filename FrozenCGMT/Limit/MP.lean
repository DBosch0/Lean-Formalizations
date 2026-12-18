/-
Paper III: the Marchenko–Pastur law and the radial rates (`lem:mp`, `eq:Iq`, `lem:mpinv`, `lem:rootrep`,
`thm:twophase`).

**Status: proved, no `sorry`.** All four claims (`lem_mp`, `lem_mpinv`, `lem_rootrep`, `thm_twophase`) are proved.

* `mpLaw' α` is the law `μ'` of `sec:spectral`: the limiting spectral law of `W' = XᵀX/α`, with support
  `[w'₋, w'₊]`, `w'_± = (1 ± α^{-1/2})²`, mean `1`, given by its density (`α > 1`, so there is no atom).
* `mpLaw α` is the law `μ` of `lem:mp`, the limiting spectral law of `W = XᵀX`, i.e. `μ'` scaled by `α`.
* `Irate α r = (α/2)(r − 1 − log r)` is the annealed radial rate `I`, and `Iq α r` the quenched rate `I_q` of `eq:Iq`.
* `sgam α γ` is `s_γ` (`I(s_γ) = γ`, `s_γ ∈ (0,1)`), and `sq α γ` is `s_q` (`I_q(s_q) = γ`, `s_q ∈ (w'₋, 1)`),
  both defined as infima of sublevel sets (the rates are non-increasing on the relevant intervals).
-/
import FrozenCGMT.Limit.Setting
import FrozenCGMT.Ridge.MPDensity

open Real MeasureTheory Set Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Limit

/-- `w'₋ = (1 − α^{-1/2})²`. -/
def wm (α : ℝ) : ℝ := (1 - α ^ (-(1 / 2 : ℝ))) ^ 2

/-- `w'₊ = (1 + α^{-1/2})²`. -/
def wp (α : ℝ) : ℝ := (1 + α ^ (-(1 / 2 : ℝ))) ^ 2

/-- The density of `μ'`: `α √((w'₊ − w)(w − w'₋)) / (2πw)` on `(w'₋, w'₊)`. -/
def mpDens (α w : ℝ) : ℝ :=
  if wm α < w ∧ w < wp α then α * √((wp α - w) * (w - wm α)) / (2 * π * w) else 0

/-- The Marchenko–Pastur law `μ'` of `W' = XᵀX/α` (mean `1`). -/
def mpLaw' (α : ℝ) : Measure ℝ := volume.withDensity fun w => ENNReal.ofReal (mpDens α w)

/-- The law `μ` of `lem:mp`: the limiting spectral law of `W = XᵀX`, support `[(√α − 1)², (√α + 1)²]`. -/
def mpLaw (α : ℝ) : Measure ℝ := (mpLaw' α).map fun w => α * w

/-- The annealed radial rate `I(r) = (α/2)(r − 1 − log r)`. -/
def Irate (α r : ℝ) : ℝ := α / 2 * (r - 1 - log r)

/-- `C(c) = −½ log(1 − c²)`: the rate of a uniform cosine. -/
def Ccos (c : ℝ) : ℝ := -(1 / 2) * log (1 - c ^ 2)

/-- The window `W = (1 − α^{-1/2}, 1 + α^{-1/2})` of `sec:remclass`. -/
def window (α : ℝ) : Set ℝ := Ioo (1 - α ^ (-(1 / 2 : ℝ))) (1 + α ^ (-(1 / 2 : ℝ)))

/-- The parameter set `T(r)` of `eq:Iq`. -/
def Tset (α r : ℝ) : Set ℝ :=
  if r ≤ 1 then Ico 0 (1 / (2 * (r - wm α))) else Ioc (-(1 / (2 * (wp α - r)))) 0

/-- The quenched radial rate `I_q(r) = sup_{t ∈ T(r)} ½ ∫ log(1 + 2t(w − r)) dμ'(w)` (`eq:Iq`), for
`r ∈ (w'₋, w'₊)`. -/
def Iq (α r : ℝ) : ℝ := sSup ((fun t => (1 / 2) * ∫ w, log (1 + 2 * t * (w - r)) ∂(mpLaw' α)) '' Tset α r)

/-- `s_γ ∈ (0,1)` with `I(s_γ) = γ`. -/
def sgam (α γ : ℝ) : ℝ := sInf {s ∈ Ioo (0 : ℝ) 1 | Irate α s ≤ γ}

/-- `c_γ = 1 − e^{−2γ}`. -/
def cgam (γ : ℝ) : ℝ := 1 - exp (-2 * γ)

/-- `a_eff = α(1 − √s_γ)²/c_γ`. -/
def aeff (α γ : ℝ) : ℝ := α * (1 - √(sgam α γ)) ^ 2 / cgam γ

/-- `s_q ∈ (w'₋, 1)` with `I_q(s_q) = γ`. -/
def sq (α γ : ℝ) : ℝ := sInf {s ∈ Ioo (wm α) 1 | Iq α s ≤ γ}

/-! ### Basic properties of `wm`, `wp`, `mpDens`, `mpLaw'`, `mpLaw` -/

private lemma rpow_neg_half {α : ℝ} (hα : 0 < α) : α ^ (-(1 / 2 : ℝ)) = (√α)⁻¹ := by
  rw [rpow_neg hα.le, ← sqrt_eq_rpow]

private lemma wm_eq {α : ℝ} (hα : 0 < α) : wm α = Ridge.lamMinus α / α := by
  have hsα : 0 < √α := sqrt_pos.2 hα
  have hsq : √α ^ 2 = α := sq_sqrt hα.le
  rw [wm, rpow_neg_half hα, Ridge.lamMinus]
  field_simp [hsα.ne']
  rw [hsq]; ring

private lemma wp_eq {α : ℝ} (hα : 0 < α) : wp α = Ridge.lamPlus α / α := by
  have hsα : 0 < √α := sqrt_pos.2 hα
  have hsq : √α ^ 2 = α := sq_sqrt hα.le
  rw [wp, rpow_neg_half hα, Ridge.lamPlus]
  field_simp [hsα.ne']
  rw [hsq]

private lemma wm_pos {α : ℝ} (hα : 1 < α) : 0 < wm α := by
  rw [wm_eq (by linarith)]
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  exact div_pos (sq_pos_of_pos (by linarith)) (by linarith)

private lemma wm_lt_one {α : ℝ} (hα : 1 < α) : wm α < 1 := by
  rw [wm, rpow_neg_half (by linarith)]
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hinv_pos : 0 < (√α)⁻¹ := inv_pos.2 (by linarith)
  have hinv_lt : (√α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsα
  nlinarith

private lemma one_lt_wp {α : ℝ} (hα : 1 < α) : 1 < wp α := by
  rw [wp, rpow_neg_half (by linarith)]
  have hsα : 0 < √α := sqrt_pos.2 (by linarith)
  have hinv_pos : 0 < (√α)⁻¹ := inv_pos.2 hsα
  nlinarith

private lemma mpDens_eq_mul_mpDensity {α : ℝ} (hα : 0 < α) (w : ℝ) :
    mpDens α w = α * Ridge.mpDensity α (α * w) := by
  unfold mpDens Ridge.mpDensity
  have hiff : (wm α < w ∧ w < wp α) ↔ α * w ∈ Ioo (Ridge.lamMinus α) (Ridge.lamPlus α) := by
    rw [wm_eq hα, wp_eq hα, mem_Ioo, div_lt_iff₀ hα, lt_div_iff₀ hα]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  split_ifs with h1 h2 h2
  · have hrad : (wp α - w) * (w - wm α) =
        (Ridge.lamPlus α - α * w) * (α * w - Ridge.lamMinus α) / α ^ 2 := by
      rw [wm_eq hα, wp_eq hα]; field_simp [hα.ne']
    rw [hrad, sqrt_div (by
      exact mul_nonneg (sub_nonneg.2 h2.2.le) (sub_nonneg.2 h2.1.le)), sqrt_sq hα.le]
    field_simp [hα.ne', pi_pos.ne']
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rw [mul_zero]

private lemma mpDens_nonneg {α : ℝ} (hα : 0 < α) (w : ℝ) : 0 ≤ mpDens α w := by
  rw [mpDens_eq_mul_mpDensity hα]
  exact mul_nonneg hα.le (Ridge.mpDensity_nonneg α (α * w))

private lemma measurable_mpDens {α : ℝ} (hα : 0 < α) : Measurable (mpDens α) := by
  have h : mpDens α = fun w => α * Ridge.mpDensity α (α * w) := funext (mpDens_eq_mul_mpDensity hα)
  rw [h]
  exact measurable_const.mul ((Ridge.measurable_mpDensity α).comp (measurable_const.mul measurable_id))

private lemma integral_mpLaw'_eq {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    ∫ w, f w ∂(mpLaw' α) = ∫ t, Ridge.mpDensity α t * f (t / α) := by
  rw [mpLaw', integral_withDensity_eq_integral_toReal_smul (measurable_mpDens hα).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∀ w, (ENNReal.ofReal (mpDens α w)).toReal • f w =
      α * (Ridge.mpDensity α (α * w) * f (α * w / α)) := fun w => by
    rw [ENNReal.toReal_ofReal (mpDens_nonneg hα w), smul_eq_mul, mpDens_eq_mul_mpDensity hα,
      mul_div_cancel_left₀ w hα.ne', mul_assoc]
  simp_rw [h1]
  rw [MeasureTheory.integral_const_mul,
    Measure.integral_comp_mul_left (fun t => Ridge.mpDensity α t * f (t / α)) α]
  simp only [abs_of_pos (inv_pos.2 hα), smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]

private lemma mpLaw_eq_mpBulkReal {α : ℝ} (hα : 0 < α) : mpLaw α = Ridge.mpBulkReal α := by
  ext s hs
  have hmul_meas : Measurable (fun w : ℝ => α * w) := measurable_const.mul measurable_id
  rw [mpLaw, Measure.map_apply hmul_meas hs, mpLaw',
    withDensity_apply _ (hmul_meas hs), Ridge.mpBulkReal, withDensity_apply _ hs,
    ← lintegral_indicator (hmul_meas hs), ← lintegral_indicator hs]
  have hi_s : Integrable (s.indicator (Ridge.mpDensity α)) volume :=
    (Ridge.integral_mpDensity hα).1.indicator hs
  have hnn_s : ∀ t, 0 ≤ s.indicator (Ridge.mpDensity α) t := fun t =>
    Set.indicator_nonneg (fun t _ => Ridge.mpDensity_nonneg α t) t
  have hi_pre : Integrable (((fun w => α * w) ⁻¹' s).indicator (mpDens α)) volume := by
    have heq : ((fun w => α * w) ⁻¹' s).indicator (mpDens α) =
        fun w => α * s.indicator (Ridge.mpDensity α) (α * w) := funext fun w => by
      by_cases hw : α * w ∈ s
      · simp [Set.indicator_of_mem, hw, mpDens_eq_mul_mpDensity hα]
      · simp [Set.indicator_of_notMem, hw]
    rw [heq]
    exact (hi_s.comp_mul_left' hα.ne').const_mul α
  have hnn_pre : ∀ w, 0 ≤ ((fun w => α * w) ⁻¹' s).indicator (mpDens α) w := fun w =>
    Set.indicator_nonneg (fun w _ => mpDens_nonneg hα w) w
  have hl1 : ∫⁻ w, ((fun w => α * w) ⁻¹' s).indicator (fun w => ENNReal.ofReal (mpDens α w)) w =
      ENNReal.ofReal (∫ w, ((fun w => α * w) ⁻¹' s).indicator (mpDens α) w) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi_pre (Eventually.of_forall hnn_pre)]
    refine lintegral_congr fun w => ?_
    by_cases hw : α * w ∈ s <;> simp [hw]
  have hl2 : ∫⁻ t, s.indicator (fun t => ENNReal.ofReal (Ridge.mpDensity α t)) t =
      ENNReal.ofReal (∫ t, s.indicator (Ridge.mpDensity α) t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi_s (Eventually.of_forall hnn_s)]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hl1, hl2]
  congr 1
  have heq : ∀ w, ((fun w => α * w) ⁻¹' s).indicator (mpDens α) w =
      α * s.indicator (Ridge.mpDensity α) (α * w) := fun w => by
    by_cases hw : α * w ∈ s
    · simp [Set.indicator_of_mem, hw, mpDens_eq_mul_mpDensity hα]
    · simp [Set.indicator_of_notMem, hw]
  simp_rw [heq]
  rw [MeasureTheory.integral_const_mul, Measure.integral_comp_mul_left (s.indicator (Ridge.mpDensity α)) α]
  simp only [abs_of_pos (inv_pos.2 hα), smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]

private lemma integral_mpLaw_eq {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    ∫ t, f t ∂(mpLaw α) = ∫ t, Ridge.mpDensity α t * f t := by
  rw [mpLaw_eq_mpBulkReal hα, Ridge.mpBulkReal,
    integral_withDensity_eq_integral_toReal_smul (Ridge.measurable_mpDensity α).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Ridge.mpDensity_nonneg α t), smul_eq_mul]

private lemma isProbabilityMeasure_mpLaw' {α : ℝ} (hα : 1 < α) : IsProbabilityMeasure (mpLaw' α) := by
  constructor
  have hα0 : 0 < α := by linarith
  have hmul_meas : Measurable (fun w : ℝ => α * w) := measurable_const.mul measurable_id
  have hmap : (mpLaw α) Set.univ = (mpLaw' α) Set.univ := by
    rw [mpLaw, Measure.map_apply hmul_meas MeasurableSet.univ, preimage_univ]
  rw [← hmap, mpLaw_eq_mpBulkReal hα0, Ridge.mpBulkReal, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  obtain ⟨hi, hint⟩ := Ridge.integral_mpDensity hα0
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (Ridge.mpDensity_nonneg α)),
    hint, min_eq_left hα.le, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_mpLaw {α : ℝ} (hα : 1 < α) : IsProbabilityMeasure (mpLaw α) := by
  constructor
  have hα0 : 0 < α := by linarith
  rw [mpLaw_eq_mpBulkReal hα0, Ridge.mpBulkReal, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  obtain ⟨hi, hint⟩ := Ridge.integral_mpDensity hα0
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (Ridge.mpDensity_nonneg α)),
    hint, min_eq_left hα.le, ENNReal.ofReal_one]

private lemma ae_mem_Ioo_mpLaw' {α : ℝ} (hα : 0 < α) :
    ∀ᵐ w ∂(mpLaw' α), w ∈ Ioo (wm α) (wp α) := by
  rw [ae_iff, mpLaw']
  change (volume.withDensity fun w => ENNReal.ofReal (mpDens α w)) (Ioo (wm α) (wp α))ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ioo.compl]
  refine (lintegral_eq_zero_iff (measurable_mpDens hα).ennreal_ofReal).2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with w hw
  have hnot : ¬ (wm α < w ∧ w < wp α) := hw
  simp [mpDens, hnot]

private lemma ae_mem_Ioo_mpLaw {α : ℝ} (hα : 0 < α) :
    ∀ᵐ t ∂(mpLaw α), t ∈ Ioo (Ridge.lamMinus α) (Ridge.lamPlus α) := by
  rw [ae_iff, mpLaw_eq_mpBulkReal hα, Ridge.mpBulkReal]
  change (volume.withDensity fun t => ENNReal.ofReal (Ridge.mpDensity α t))
    (Ioo (Ridge.lamMinus α) (Ridge.lamPlus α))ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ioo.compl]
  refine (lintegral_eq_zero_iff (Ridge.measurable_mpDensity α).ennreal_ofReal).2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with t ht
  have hnot : t ∉ Ioo (Ridge.lamMinus α) (Ridge.lamPlus α) := ht
  simp [Ridge.mpDensity, hnot]

private lemma integrable_mpLaw_of_continuousOn {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (Ridge.lamMinus α) (Ridge.lamPlus α))) :
    Integrable f (mpLaw α) := by
  rw [mpLaw_eq_mpBulkReal hα, Ridge.mpBulkReal,
    integrable_withDensity_iff (Ridge.measurable_mpDensity α).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun t => f t * (ENNReal.ofReal (Ridge.mpDensity α t)).toReal) =
      fun t => Ridge.mpDensity α t * f t := funext fun t => by
    rw [ENNReal.toReal_ofReal (Ridge.mpDensity_nonneg α t), mul_comm]
  rw [heq]
  exact (Ridge.integral_mpDensity_mul hα hf).1

private lemma integrable_mpLaw'_of_continuousOn {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (wm α) (wp α))) :
    Integrable f (mpLaw' α) := by
  have hg : ContinuousOn (fun t => f (t / α)) (Icc (Ridge.lamMinus α) (Ridge.lamPlus α)) :=
    hf.comp (continuous_id.div_const α).continuousOn fun t ht => by
      rw [wm_eq hα, wp_eq hα]; exact ⟨div_le_div_of_nonneg_right ht.1 hα.le, div_le_div_of_nonneg_right ht.2 hα.le⟩
  have hi := (Ridge.integral_mpDensity_mul hα hg).1
  rw [mpLaw', integrable_withDensity_iff (measurable_mpDens hα).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun w => f w * (ENNReal.ofReal (mpDens α w)).toReal) =
      fun w => α * (Ridge.mpDensity α (α * w) * f (α * w / α)) := funext fun w => by
    rw [ENNReal.toReal_ofReal (mpDens_nonneg hα w), mpDens_eq_mul_mpDensity hα,
      mul_div_cancel_left₀ w hα.ne']; ring
  rw [heq]
  exact (hi.comp_mul_left' hα.ne').const_mul α

/-! ### Explicit Stieltjes transform of `mpLaw α` outside `[λ₋, λ₊]` -/

/-- For `z < λ₋` (`z ≠ 0`), `∫ (t - z)⁻¹ dμ(t) = 2 / (√((α + 1 - z)² - 4α) + α - 1 - z)`. -/
private lemma integral_inv_sub_mpLaw_lt_ne {α z : ℝ} (hα : 1 < α) (hz : z < Ridge.lamMinus α) (hz0 : z ≠ 0) :
    ∫ t, (t - z)⁻¹ ∂(mpLaw α) = 2 / (√((α + 1 - z) ^ 2 - 4 * α) + α - 1 - z) := by
  have hα0 : 0 < α := by linarith
  have hsα : 0 < √α := sqrt_pos.2 hα0
  have hsqα : √α ^ 2 = α := sq_sqrt hα0.le
  have hcont : ContinuousOn (fun t : ℝ => (t - z)⁻¹) (Icc (Ridge.lamMinus α) (Ridge.lamPlus α)) :=
    ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun t ht => (sub_pos.2 (hz.trans_le ht.1)).ne'
  rw [integral_mpLaw_eq hα0, (Ridge.integral_mpDensity_mul hα0 hcont).2]
  have hAB : |-2 * √α| ≤ α + 1 := by
    rw [abs_of_neg (by linarith : -2 * √α < 0)]; nlinarith [sq_nonneg (√α - 1), hsqα]
  have hABz : |-2 * √α| < α + 1 - z := by
    rw [abs_of_neg (by linarith : -2 * √α < 0)]
    have : z < (√α - 1) ^ 2 := hz
    nlinarith [hsqα]
  have hB : (-2 * √α) ≠ 0 := by linarith
  have hpf : ∀ θ ∈ Ioo (0 : ℝ) π,
      (sin θ ^ 2 / ((α + 1) + (-2 * √α) * cos θ)) * (((α + 1) + (-2 * √α) * cos θ) - z)⁻¹ =
        (-z)⁻¹ * (sin θ ^ 2 / ((α + 1) + (-2 * √α) * cos θ) -
          sin θ ^ 2 / ((α + 1 - z) + (-2 * √α) * cos θ)) := fun θ hθ => by
    have hcos_lt : cos θ < 1 := by
      simpa using strictAntiOn_cos (left_mem_Icc.2 pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    have hp0 : (α + 1) + (-2 * √α) * cos θ ≠ 0 := by
      have : 0 < (α + 1) + (-2 * √α) * cos θ := by nlinarith [sq_nonneg (√α - 1), hsqα, hsα]
      exact this.ne'
    have hpz : (α + 1 - z) + (-2 * √α) * cos θ ≠ 0 := (Ridge.add_mul_cos_pos hABz θ).ne'
    set u := (α + 1) + (-2 * √α) * cos θ
    have huz : u - z = (α + 1 - z) + (-2 * √α) * cos θ := by simp only [u]; ring
    rw [← huz]
    have huz0 : u - z ≠ 0 := by rw [huz]; exact hpz
    rw [div_sub_div _ _ hp0 huz0]
    field_simp [hz0, hp0, huz0]; ring
  have hi_a : IntervalIntegrable (fun θ => sin θ ^ 2 / ((α + 1) + (-2 * √α) * cos θ)) volume 0 π := by
    have hAB' : |-2 * √α| < α + 1 := by
      rw [abs_of_neg (by linarith : -2 * √α < 0)]
      have : 0 < (√α - 1) ^ 2 := sq_pos_of_pos (by rw [← sqrt_one]; linarith [sqrt_lt_sqrt zero_le_one hα])
      nlinarith [hsqα]
    exact (Continuous.div (continuous_sin.pow 2)
      (continuous_const.add (continuous_const.mul continuous_cos))
      fun θ => (Ridge.add_mul_cos_pos hAB' θ).ne').intervalIntegrable 0 π
  have hi_b : IntervalIntegrable (fun θ => sin θ ^ 2 / ((α + 1 - z) + (-2 * √α) * cos θ)) volume 0 π :=
    (Continuous.div (continuous_sin.pow 2)
      (continuous_const.add (continuous_const.mul continuous_cos))
      fun θ => (Ridge.add_mul_cos_pos hABz θ).ne').intervalIntegrable 0 π
  have hcongr : ∫ θ in (0 : ℝ)..π,
      (sin θ ^ 2 / ((α + 1) + (-2 * √α) * cos θ)) * (((α + 1) + (-2 * √α) * cos θ) - z)⁻¹ =
      ∫ θ in (0 : ℝ)..π, (-z)⁻¹ * (sin θ ^ 2 / ((α + 1) + (-2 * √α) * cos θ) -
        sin θ ^ 2 / ((α + 1 - z) + (-2 * √α) * cos θ)) := by
    rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hpf
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi_a hi_b,
    Ridge.integral_sin_sq_div_add_mul_cos hAB hB, Ridge.integral_sin_sq_div_add_mul_cos hABz.le hB]
  have hB2 : (-2 * √α) ^ 2 = 4 * α := by nlinarith [hsqα]
  have hsq1 : (α + 1) ^ 2 - (-2 * √α) ^ 2 = (α - 1) ^ 2 := by nlinarith [hsqα]
  rw [hsq1, hB2, sqrt_sq (by linarith : 0 ≤ α - 1)]
  set D := √((α + 1 - z) ^ 2 - 4 * α)
  have hDpos : 0 < D := sqrt_pos.2 (by
    have : 2 * √α < α + 1 - z := by linarith [abs_of_neg (by linarith : -2 * √α < 0)]
    nlinarith [hsqα])
  have hDsq : D ^ 2 = (α + 1 - z) ^ 2 - 4 * α := sq_sqrt (by
    have : 2 * √α < α + 1 - z := by linarith [abs_of_neg (by linarith : -2 * √α < 0)]
    nlinarith [hsqα])
  have hden : D + α - 1 - z ≠ 0 := by
    have : z < α - 1 := by
      have h1 : (√α - 1) ^ 2 < α - 1 := by
        have : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
        nlinarith [hsqα]
      exact hz.trans h1
    linarith
  field_simp [pi_pos.ne', hα0.ne', hz0, hden]
  nlinarith [hDsq]

/-- For all `z < λ₋` (including `z = 0`), `∫ (t - z)⁻¹ dμ(t) = 2 / (√((α + 1 - z)² - 4α) + α - 1 - z)`. -/
private lemma integral_inv_sub_mpLaw_lt {α z : ℝ} (hα : 1 < α) (hz : z < Ridge.lamMinus α) :
    ∫ t, (t - z)⁻¹ ∂(mpLaw α) = 2 / (√((α + 1 - z) ^ 2 - 4 * α) + α - 1 - z) := by
  by_cases hz0 : z ≠ 0
  · exact integral_inv_sub_mpLaw_lt_ne hα hz hz0
  · push Not at hz0; subst hz0
    have hα0 : 0 < α := by linarith
    have hlm_pos : 0 < Ridge.lamMinus α := by
      rw [Ridge.lamMinus]
      have : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
      exact sq_pos_of_pos (by linarith)
    set s : ℕ → ℝ := fun k => -(Ridge.lamMinus α / (2 * (k + 1)))
    have hs_neg : ∀ k, s k < 0 := fun k => by simp only [s]; linarith [div_pos hlm_pos (by positivity : (0 : ℝ) < 2 * (k + 1))]
    have hs_lt : ∀ k, s k < Ridge.lamMinus α := fun k => (hs_neg k).trans hlm_pos
    have hs_tend : Tendsto s atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => Ridge.lamMinus α / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two
        exact tendsto_const_nhds.div_atTop h2
      simpa [s] using h1.neg
    have hLHS : Tendsto (fun k => ∫ t, (t - s k)⁻¹ ∂(mpLaw α)) atTop (𝓝 (∫ t, (t - 0)⁻¹ ∂(mpLaw α))) := by
      have : IsProbabilityMeasure (mpLaw α) := isProbabilityMeasure_mpLaw hα
      refine tendsto_integral_of_dominated_convergence (fun _ => (Ridge.lamMinus α)⁻¹) ?_
        (integrable_const _) ?_ ?_
      · intro k
        exact (integrable_mpLaw_of_continuousOn hα0
          (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun t ht =>
            (sub_pos.2 ((hs_lt k).trans_le ht.1)).ne')).aestronglyMeasurable
      · intro k
        filter_upwards [ae_mem_Ioo_mpLaw hα0] with t ht
        have hpos : Ridge.lamMinus α < t - s k := by linarith [ht.1, hs_neg k]
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hlm_pos.trans hpos))]
        exact inv_anti₀ hlm_pos hpos.le
      · filter_upwards [ae_mem_Ioo_mpLaw hα0] with t ht
        have ht0 : t - 0 ≠ 0 := by linarith [ht.1, hlm_pos]
        exact ((continuousAt_const.sub continuousAt_id).inv₀ ht0).tendsto.comp hs_tend
    have hRHS : Tendsto (fun k => 2 / (√((α + 1 - s k) ^ 2 - 4 * α) + α - 1 - s k)) atTop
        (𝓝 (2 / (√((α + 1 - 0) ^ 2 - 4 * α) + α - 1 - 0))) := by
      have hden0 : √((α + 1 - 0) ^ 2 - 4 * α) + α - 1 - 0 ≠ 0 := by
        have : √((α + 1 - 0) ^ 2 - 4 * α) = α - 1 := by
          rw [sub_zero, show (α + 1) ^ 2 - 4 * α = (α - 1) ^ 2 by ring, sqrt_sq (by linarith)]
        linarith
      have hc : ContinuousAt (fun x : ℝ => 2 / (√((α + 1 - x) ^ 2 - 4 * α) + α - 1 - x)) 0 :=
        continuousAt_const.div
          (((continuous_sqrt.comp (((continuous_const.sub continuous_id).pow 2).sub continuous_const)).add
            continuous_const |>.sub continuous_const |>.sub continuous_id).continuousAt) hden0
      exact hc.tendsto.comp hs_tend
    have heq : (fun k => ∫ t, (t - s k)⁻¹ ∂(mpLaw α)) =
        fun k => 2 / (√((α + 1 - s k) ^ 2 - 4 * α) + α - 1 - s k) :=
      funext fun k => integral_inv_sub_mpLaw_lt_ne hα (hs_lt k) (hs_neg k).ne
    rw [heq] at hLHS
    exact tendsto_nhds_unique hLHS hRHS

/-- For `z > λ₊`, `∫ (t - z)⁻¹ dμ(t) = -2 / (√((z - α - 1)² - 4α) + z + 1 - α)`. -/
private lemma integral_inv_sub_mpLaw_gt {α z : ℝ} (hα : 1 < α) (hz : Ridge.lamPlus α < z) :
    ∫ t, (t - z)⁻¹ ∂(mpLaw α) = -2 / (√((z - α - 1) ^ 2 - 4 * α) + z + 1 - α) := by
  have hα0 : 0 < α := by linarith
  have hsα : 0 < √α := sqrt_pos.2 hα0
  have hsqα : √α ^ 2 = α := sq_sqrt hα0.le
  have hz_pos : 0 < z := lt_of_le_of_lt (sq_nonneg _) hz
  have hcont : ContinuousOn (fun t : ℝ => (t - z)⁻¹) (Icc (Ridge.lamMinus α) (Ridge.lamPlus α)) :=
    ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun t ht => (sub_neg.2 (ht.2.trans_lt hz)).ne
  rw [integral_mpLaw_eq hα0, (Ridge.integral_mpDensity_mul hα0 hcont).2]
  have hAB : |-2 * √α| ≤ α + 1 := by
    rw [abs_of_neg (by linarith : -2 * √α < 0)]; nlinarith [sq_nonneg (√α - 1), hsqα]
  have hABz : |2 * √α| < z - (α + 1) := by
    rw [abs_of_pos (by positivity : 0 < 2 * √α)]
    have : (√α + 1) ^ 2 < z := hz
    nlinarith [hsqα]
  have hB : (-2 * √α) ≠ 0 := by linarith
  have hBz : (2 * √α) ≠ 0 := by linarith
  have hpf : ∀ θ ∈ Ioo (0 : ℝ) π,
      (sin θ ^ 2 / ((α + 1) + (-2 * √α) * cos θ)) * (((α + 1) + (-2 * √α) * cos θ) - z)⁻¹ =
        (-z)⁻¹ * (sin θ ^ 2 / ((α + 1) + (-2 * √α) * cos θ) +
          sin θ ^ 2 / ((z - (α + 1)) + (2 * √α) * cos θ)) := fun θ hθ => by
    have hcos_lt : cos θ < 1 := by
      simpa using strictAntiOn_cos (left_mem_Icc.2 pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    have hp0 : (α + 1) + (-2 * √α) * cos θ ≠ 0 := by
      have : 0 < (α + 1) + (-2 * √α) * cos θ := by nlinarith [sq_nonneg (√α - 1), hsqα, hsα]
      exact this.ne'
    have hpz : (z - (α + 1)) + (2 * √α) * cos θ ≠ 0 := (Ridge.add_mul_cos_pos hABz θ).ne'
    set u := (α + 1) + (-2 * √α) * cos θ
    have huz : u - z = -((z - (α + 1)) + (2 * √α) * cos θ) := by simp only [u]; ring
    rw [huz]
    field_simp [hz_pos.ne', hp0, hpz]; ring
  have hi_a : IntervalIntegrable (fun θ => sin θ ^ 2 / ((α + 1) + (-2 * √α) * cos θ)) volume 0 π := by
    have hAB' : |-2 * √α| < α + 1 := by
      rw [abs_of_neg (by linarith : -2 * √α < 0)]
      have : 0 < (√α - 1) ^ 2 := sq_pos_of_pos (by rw [← sqrt_one]; linarith [sqrt_lt_sqrt zero_le_one hα])
      nlinarith [hsqα]
    exact (Continuous.div (continuous_sin.pow 2)
      (continuous_const.add (continuous_const.mul continuous_cos))
      fun θ => (Ridge.add_mul_cos_pos hAB' θ).ne').intervalIntegrable 0 π
  have hi_b : IntervalIntegrable (fun θ => sin θ ^ 2 / ((z - (α + 1)) + (2 * √α) * cos θ)) volume 0 π :=
    (Continuous.div (continuous_sin.pow 2)
      (continuous_const.add (continuous_const.mul continuous_cos))
      fun θ => (Ridge.add_mul_cos_pos hABz θ).ne').intervalIntegrable 0 π
  have hcongr : ∫ θ in (0 : ℝ)..π,
      (sin θ ^ 2 / ((α + 1) + (-2 * √α) * cos θ)) * (((α + 1) + (-2 * √α) * cos θ) - z)⁻¹ =
      ∫ θ in (0 : ℝ)..π, (-z)⁻¹ * (sin θ ^ 2 / ((α + 1) + (-2 * √α) * cos θ) +
        sin θ ^ 2 / ((z - (α + 1)) + (2 * √α) * cos θ)) := by
    rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hpf
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_a hi_b,
    Ridge.integral_sin_sq_div_add_mul_cos hAB hB, Ridge.integral_sin_sq_div_add_mul_cos hABz.le hBz]
  have hB2 : (-2 * √α) ^ 2 = 4 * α := by nlinarith [hsqα]
  have hBz2 : (2 * √α) ^ 2 = 4 * α := by nlinarith [hsqα]
  have hsq1 : (α + 1) ^ 2 - (-2 * √α) ^ 2 = (α - 1) ^ 2 := by nlinarith [hsqα]
  have hsq2 : (z - (α + 1)) ^ 2 - (2 * √α) ^ 2 = (z - α - 1) ^ 2 - 4 * α := by nlinarith [hsqα]
  rw [hsq1, hsq2, hB2, hBz2, sqrt_sq (by linarith : 0 ≤ α - 1)]
  set D := √((z - α - 1) ^ 2 - 4 * α)
  have hDpos : 0 < D := sqrt_pos.2 (by
    have : 2 * √α < z - (α + 1) := by linarith [abs_of_pos (by positivity : 0 < 2 * √α)]
    nlinarith [hsqα])
  have hDsq : D ^ 2 = (z - α - 1) ^ 2 - 4 * α := sq_sqrt (by
    have : 2 * √α < z - (α + 1) := by linarith [abs_of_pos (by positivity : 0 < 2 * √α)]
    nlinarith [hsqα])
  have hden : D + z + 1 - α ≠ 0 := by
    have : α + 1 < z := by
      have : (√α + 1) ^ 2 < z := hz
      nlinarith [hsqα, hsα]
    linarith
  field_simp [pi_pos.ne', hα0.ne', hz_pos.ne', hden]
  nlinarith [hDsq]

/-! ### `lem:mpinv` and `lem:rootrep` (`sec:condensation`) -/

/-- `z(u) = 1/(1 + u) − 1/(αu)`. -/
def zu (α u : ℝ) : ℝ := 1 / (1 + u) - 1 / (α * u)

/-- `𝖠(u) = α log(1 + u) − αu/(1 + u) − log(αu)`. -/
def Au (α u : ℝ) : ℝ := α * log (1 + u) - α * u / (1 + u) - log (α * u)

/-- `u_e = 1/(√α − 1)`. -/
def ue (α : ℝ) : ℝ := 1 / (√α - 1)

/-- `𝖫(z) = ∫ log(w − z) dμ'(w)`, for `z < w'₋`. -/
def mpL (α z : ℝ) : ℝ := ∫ w, log (w - z) ∂(mpLaw' α)

/-- `𝖦(z) = ∫ dμ'(w)/(w − z)`, for `z < w'₋`. -/
def mpG (α z : ℝ) : ℝ := ∫ w, 1 / (w - z) ∂(mpLaw' α)

private lemma ue_pos {α : ℝ} (hα : 1 < α) : 0 < ue α := by
  have : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  exact div_pos one_pos (by linarith)

private lemma zu_ue {α : ℝ} (hα : 1 < α) : zu α (ue α) = wm α := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsq : √α ^ 2 = α := sq_sqrt hα0.le
  rw [zu, ue, wm_eq hα0, Ridge.lamMinus]
  have h1 : √α - 1 ≠ 0 := by linarith
  have h2 : 1 + 1 / (√α - 1) = √α / (√α - 1) := by field_simp [h1]; ring
  rw [h2]
  field_simp [h1, hα0.ne', (by linarith : √α ≠ 0)]
  nlinarith [hsq]

private lemma hasDerivAt_zu {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    HasDerivAt (zu α) (1 / (α * u ^ 2) - 1 / (1 + u) ^ 2) u := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / (1 + t)) (-(1 / (1 + u) ^ 2)) u := by
    have hd := ((hasDerivAt_id u).const_add (1 : ℝ)).inv (show 1 + u ≠ 0 by linarith)
    have hfun : (fun t : ℝ => 1 / (1 + t)) = (fun x => 1 + id x)⁻¹ := funext fun t => by simp [one_div]
    rw [hfun, show -(1 / (1 + u) ^ 2) = -1 / (1 + id u) ^ 2 by simp [one_div]; ring]
    exact hd
  have h2 : HasDerivAt (fun t : ℝ => 1 / (α * t)) (-(1 / (α * u ^ 2))) u := by
    have hd := ((hasDerivAt_id u).const_mul α).inv (show α * u ≠ 0 by positivity)
    have hfun : (fun t : ℝ => 1 / (α * t)) = (fun x => α * id x)⁻¹ := funext fun t => by simp [one_div]
    rw [hfun, show -(1 / (α * u ^ 2)) = -(α * 1) / (α * id u) ^ 2 by simp only [id_eq]; field_simp [hα.ne', hu.ne']]
    exact hd
  have hsub := h1.fun_sub h2
  rw [show zu α = fun t => 1 / (1 + t) - 1 / (α * t) from rfl,
    show 1 / (α * u ^ 2) - 1 / (1 + u) ^ 2 = -(1 / (1 + u) ^ 2) - -(1 / (α * u ^ 2)) by ring]
  exact hsub

private lemma hasDerivAt_Au {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    HasDerivAt (Au α) (-α * u * (1 / (α * u ^ 2) - 1 / (1 + u) ^ 2)) u := by
  have h1 : HasDerivAt (fun t : ℝ => α * log (1 + t)) (α / (1 + u)) u := by
    have hd := (((hasDerivAt_id u).const_add (1 : ℝ)).log (show 1 + u ≠ 0 by linarith)).const_mul α
    rw [show α / (1 + u) = α * (1 / (1 + id u)) by simp only [id_eq]; ring]
    exact hd
  have h2 : HasDerivAt (fun t : ℝ => α * t / (1 + t)) (α / (1 + u) ^ 2) u := by
    have hd := ((hasDerivAt_id u).const_mul α).fun_div ((hasDerivAt_id u).const_add (1 : ℝ))
      (show 1 + u ≠ 0 by linarith)
    rw [show α / (1 + u) ^ 2 = (α * 1 * (1 + id u) - α * id u * 1) / (1 + id u) ^ 2 by simp only [id_eq]; ring]
    exact hd
  have h3 : HasDerivAt (fun t : ℝ => log (α * t)) (1 / u) u := by
    have hd := ((hasDerivAt_id u).const_mul α).log (show α * u ≠ 0 by positivity)
    rw [show 1 / u = α * 1 / (α * id u) by simp only [id_eq]; field_simp [hα.ne', hu.ne']]
    exact hd
  have hsub := (h1.fun_sub h2).fun_sub h3
  rw [show Au α = fun t => α * log (1 + t) - α * t / (1 + t) - log (α * t) from rfl,
    show -α * u * (1 / (α * u ^ 2) - 1 / (1 + u) ^ 2) = α / (1 + u) - α / (1 + u) ^ 2 - 1 / u by
      field_simp [hα.ne', hu.ne', (by linarith : 1 + u ≠ 0)]; ring]
  exact hsub

private lemma zu_lt_wm_of_mem_Ioo {α u : ℝ} (hα : 1 < α) (hu : u ∈ Ioo 0 (ue α)) :
    zu α u < wm α := by
  have hα0 : 0 < α := by linarith
  have hu0 : 0 < u := hu.1
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsq : √α ^ 2 = α := sq_sqrt hα0.le
  have hlt : √α * u < 1 + u := by
    have : u < 1 / (√α - 1) := hu.2
    rw [lt_div_iff₀ (by linarith)] at this; linarith
  rw [zu, wm_eq hα0, Ridge.lamMinus,
    div_sub_div _ _ (by linarith : 1 + u ≠ 0) (by positivity : α * u ≠ 0),
    div_lt_div_iff₀ (by positivity) hα0]
  have hid : (√α - 1) ^ 2 * ((1 + u) * (α * u)) - (1 * (α * u) - (1 + u) * 1) * α =
      α * (1 + u - √α * u) ^ 2 := by ring_nf; rw [hsq]; ring
  have hpos : 0 < α * (1 + u - √α * u) ^ 2 := mul_pos hα0 (sq_pos_of_pos (by linarith))
  linarith

private lemma mpG_zu_Ioo {α u : ℝ} (hα : 1 < α) (hu : u ∈ Ioo 0 (ue α)) :
    mpG α (zu α u) = α * u := by
  have hα0 : 0 < α := by linarith
  have hu0 : 0 < u := hu.1
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsq : √α ^ 2 = α := sq_sqrt hα0.le
  have hzu_lt : zu α u < wm α := zu_lt_wm_of_mem_Ioo hα hu
  have htz : α * zu α u < Ridge.lamMinus α := by
    rw [wm_eq hα0, lt_div_iff₀ hα0] at hzu_lt; linarith
  have hmpG : mpG α (zu α u) = α * ∫ t, (t - α * zu α u)⁻¹ ∂(mpLaw α) := by
    rw [mpG, integral_mpLaw'_eq hα0, integral_mpLaw_eq hα0, ← MeasureTheory.integral_const_mul]
    congr 1; ext t
    have : 1 / (t / α - zu α u) = α * (t - α * zu α u)⁻¹ := by
      field_simp [hα0.ne']
    rw [this]; ring
  rw [hmpG, integral_inv_sub_mpLaw_lt hα htz]
  have h1 : α + 1 - α * zu α u = α * u / (1 + u) + (1 + u) / u := by
    rw [zu]; field_simp [hα0.ne', hu0.ne', (by linarith : 1 + u ≠ 0)]; ring
  have h2 : (α + 1 - α * zu α u) ^ 2 - 4 * α = ((1 + u) / u - α * u / (1 + u)) ^ 2 := by
    rw [h1]; field_simp [hu0.ne', (by linarith : 1 + u ≠ 0)]; ring
  have h3 : 0 ≤ (1 + u) / u - α * u / (1 + u) := by
    have hlt : √α * u < 1 + u := by
      have : u < 1 / (√α - 1) := hu.2
      rw [lt_div_iff₀ (by linarith)] at this; linarith
    have hsq_lt : α * u ^ 2 < (1 + u) ^ 2 := by
      have : (√α * u) ^ 2 < (1 + u) ^ 2 := sq_lt_sq' (by nlinarith [hu0]) hlt
      nlinarith [hsq]
    rw [sub_nonneg, div_le_div_iff₀ (by linarith) hu0]; linarith
  rw [h2, sqrt_sq h3]
  have h4 : (1 + u) / u - α * u / (1 + u) + α - 1 - α * zu α u = 2 / u := by
    have h4' : (1 + u) / u - α * u / (1 + u) + α - 1 - α * zu α u = 2 * ((1 + u) / u) - 2 := by linarith [h1]
    rw [h4']; field_simp [hu0.ne']; ring
  rw [h4]; field_simp [hu0.ne']

private lemma hasDerivAt_mpL {α z : ℝ} (hα : 1 < α) (hz : z < wm α) :
    HasDerivAt (mpL α) (-mpG α z) z := by
  have hα0 : 0 < α := by linarith
  have : IsProbabilityMeasure (mpLaw' α) := isProbabilityMeasure_mpLaw' hα
  set r := (wm α - z) / 2 with hr_def
  have hr : 0 < r := by rw [hr_def]; linarith
  have h1 : ∀ᶠ z' in 𝓝 z, AEStronglyMeasurable (fun w => log (w - z')) (mpLaw' α) := by
    filter_upwards [Metric.ball_mem_nhds z hr] with z' hz'
    have hdist : |z' - z| < r := by simpa [Real.dist_eq] using Metric.mem_ball.1 hz'
    have hz'_lt : z' < wm α := by rw [hr_def] at hdist; linarith [(abs_lt.1 hdist).2]
    exact (integrable_mpLaw'_of_continuousOn hα0
      (ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun w hw =>
        (sub_pos.2 (hz'_lt.trans_le hw.1)).ne')).aestronglyMeasurable
  have h2 : Integrable (fun w => log (w - z)) (mpLaw' α) :=
    integrable_mpLaw'_of_continuousOn hα0
      (ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun w hw =>
        (sub_pos.2 (hz.trans_le hw.1)).ne')
  have h3 : AEStronglyMeasurable (fun w => -(1 / (w - z))) (mpLaw' α) :=
    (integrable_mpLaw'_of_continuousOn hα0
      (ContinuousOn.neg (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun w hw =>
        (sub_pos.2 (hz.trans_le hw.1)).ne'))).aestronglyMeasurable
  have h4 : ∀ᵐ w ∂(mpLaw' α), ∀ z' ∈ Metric.ball z r, ‖-(1 / (w - z'))‖ ≤ r⁻¹ := by
    filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw z' hz'
    have hdist : |z' - z| < r := by simpa [Real.dist_eq] using Metric.mem_ball.1 hz'
    have hpos : r < w - z' := by
      have : z' - z < r := (abs_lt.1 hdist).2
      have : 2 * r = wm α - z := by rw [hr_def]; ring
      linarith [hw.1]
    rw [norm_neg, Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.2 (hr.trans hpos))]
    exact inv_anti₀ hr hpos.le
  have h5 : ∀ᵐ w ∂(mpLaw' α), ∀ z' ∈ Metric.ball z r,
      HasDerivAt (fun x => log (w - x)) (-(1 / (w - z'))) z' := by
    filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw z' hz'
    have hdist : |z' - z| < r := by simpa [Real.dist_eq] using Metric.mem_ball.1 hz'
    have hpos : 0 < w - z' := by
      have : z' - z < r := (abs_lt.1 hdist).2
      have : 2 * r = wm α - z := by rw [hr_def]; ring
      linarith [hw.1]
    have hd : HasDerivAt (fun x : ℝ => w - x) (-1) z' := by
      simpa using (hasDerivAt_id z').const_sub w
    have hd2 := hd.log hpos.ne'
    have hd_eq : -1 / (w - z') = -(1 / (w - z')) := by ring
    rwa [hd_eq] at hd2
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z' w => log (w - z')) (F' := fun z' w => -(1 / (w - z')))
    (bound := fun _ => r⁻¹) (Metric.ball_mem_nhds z hr)
    h1 h2 h3 h4 (integrable_const r⁻¹) h5).2
  rw [integral_neg] at hres
  exact hres

private lemma mpL_zu_Ioo {α u : ℝ} (hα : 1 < α) (hu : u ∈ Ioo 0 (ue α)) :
    mpL α (zu α u) = Au α u := by
  have hα0 : 0 < α := by linarith
  have : IsProbabilityMeasure (mpLaw' α) := isProbabilityMeasure_mpLaw' hα
  set F : ℝ → ℝ := fun v => mpL α (zu α v) - Au α v
  have hF_deriv : ∀ v ∈ Ioo 0 (ue α), HasDerivAt F 0 v := fun v hv => by
    have h1 := (hasDerivAt_mpL hα (zu_lt_wm_of_mem_Ioo hα hv)).comp v (hasDerivAt_zu hα0 hv.1)
    rw [mpG_zu_Ioo hα hv] at h1
    have h2 := hasDerivAt_Au hα0 hv.1
    have hsub := h1.sub h2
    have h0 : -(α * v) * (1 / (α * v ^ 2) - 1 / (1 + v) ^ 2) -
        -α * v * (1 / (α * v ^ 2) - 1 / (1 + v) ^ 2) = 0 := by ring
    rw [h0] at hsub
    exact hsub
  have hF_const : ∀ v ∈ Ioo 0 (ue α), F v = F u := fun v hv => by
    rcases lt_trichotomy v u with hlt | rfl | hgt
    · have hcont : ContinuousOn F (Icc v u) := fun x hx =>
        (hF_deriv x ⟨hv.1.trans_le hx.1, hx.2.trans_lt hu.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hlt hcont
        (fun x hx => hF_deriv x ⟨hv.1.trans hx.1, hx.2.trans hu.2⟩)
      have h0 : F u - F v = 0 := (div_eq_zero_iff.1 hc.symm).resolve_right (sub_ne_zero.2 hlt.ne')
      linarith
    · rfl
    · have hcont : ContinuousOn F (Icc u v) := fun x hx =>
        (hF_deriv x ⟨hu.1.trans_le hx.1, hx.2.trans_lt hv.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hgt hcont
        (fun x hx => hF_deriv x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩)
      have h0 : F v - F u = 0 := (div_eq_zero_iff.1 hc.symm).resolve_right (sub_ne_zero.2 hgt.ne')
      linarith
  have hF_tend : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hsmall : ∀ᶠ v in 𝓝[>] (0 : ℝ),
        F v = log (1 - α * v / (1 + v)) +
          (∫ w, log (1 + w / (-zu α v)) ∂(mpLaw' α)) - α * log (1 + v) + α * v / (1 + v) := by
      have hmem : Ioo 0 (min (ue α) (1 / (2 * α))) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (lt_min (ue_pos hα) (by positivity))
      filter_upwards [hmem] with v hv
      have hv0 : 0 < v := hv.1
      have hv_small : α * v < 1 / 2 := by
        have : v < 1 / (2 * α) := hv.2.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ (by positivity)] at this; linarith
      have h1m : 0 < 1 - α * v / (1 + v) := by
        have : α * v / (1 + v) < 1 / 2 := by
          rw [div_lt_iff₀ (by linarith)]; linarith
        linarith
      have hneg_zu : -zu α v = (1 / (α * v)) * (1 - α * v / (1 + v)) := by
        rw [zu]; field_simp [hα0.ne', hv0.ne', (by linarith : 1 + v ≠ 0)]; ring
      have hneg_pos : 0 < -zu α v := by rw [hneg_zu]; positivity
      have hlog_split : ∀ᵐ w ∂(mpLaw' α), log (w - zu α v) = log (-zu α v) + log (1 + w / (-zu α v)) := by
        filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
        have hw_pos : 0 < w := (wm_pos hα).trans hw.1
        have h1w : 0 < 1 + w / (-zu α v) := by positivity
        rw [← log_mul hneg_pos.ne' h1w.ne']
        congr 1
        have hzu_ne : zu α v ≠ 0 := by linarith
        field_simp [hneg_pos.ne', hzu_ne]; ring
      have hint_w : Integrable (fun w => log (1 + w / (-zu α v))) (mpLaw' α) :=
        integrable_mpLaw'_of_continuousOn hα0
          (ContinuousOn.log (continuousOn_const.add (continuousOn_id.div_const _)) fun w hw => by
            have hw_pos : 0 < w := (wm_pos hα).trans_le hw.1
            positivity)
      have hmpL_eq : mpL α (zu α v) = log (-zu α v) + ∫ w, log (1 + w / (-zu α v)) ∂(mpLaw' α) := by
        rw [mpL, integral_congr_ae hlog_split, integral_add (integrable_const _) hint_w, integral_const]
        simp [Measure.real]
      have hlog_neg : log (-zu α v) = -log (α * v) + log (1 - α * v / (1 + v)) := by
        rw [hneg_zu, log_mul (by positivity) h1m.ne', one_div, log_inv]
      simp only [F, Au, hmpL_eq, hlog_neg]; ring
    rw [tendsto_congr' hsmall]
    have ht1 : Tendsto (fun v : ℝ => log (1 - α * v / (1 + v))) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun v : ℝ => log (1 - α * v / (1 + v))) 0 :=
        ContinuousAt.log (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.add continuousAt_id) (show (1 : ℝ) + 0 ≠ 0 by norm_num)))
          (show (1 : ℝ) - α * 0 / (1 + 0) ≠ 0 by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have ht3 : Tendsto (fun v : ℝ => α * log (1 + v)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun v : ℝ => α * log (1 + v)) 0 :=
        continuousAt_const.mul (ContinuousAt.log (continuousAt_const.add continuousAt_id)
          (show (1 : ℝ) + 0 ≠ 0 by norm_num))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have ht4 : Tendsto (fun v : ℝ => α * v / (1 + v)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun v : ℝ => α * v / (1 + v)) 0 :=
        (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id)
          (show (1 : ℝ) + 0 ≠ 0 by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun v : ℝ => ∫ w, log (1 + w / (-zu α v)) ∂(mpLaw' α)) (𝓝[>] 0) (𝓝 0) := by
      have hlin : Tendsto (fun v : ℝ => 2 * α * wp α * v) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun v : ℝ => 2 * α * wp α * v) 0 := continuousAt_const.mul continuousAt_id
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' ?_ ?_ hlin
      · filter_upwards [Ioo_mem_nhdsGT (lt_min (ue_pos hα) (by positivity : (0 : ℝ) < 1 / (2 * α)))] with v hv
        have hv0 : 0 < v := hv.1
        have hv_small : α * v < 1 / 2 := by
          have : v < 1 / (2 * α) := hv.2.trans_le (min_le_right _ _)
          rw [lt_div_iff₀ (by positivity)] at this; linarith
        have hneg_pos : 0 < -zu α v := by
          rw [zu]; have : 1 / (1 + v) < 1 / (α * v) := by
            rw [div_lt_div_iff₀ (by linarith) (by positivity)]; linarith
          linarith
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
        have hw_pos : 0 < w := (wm_pos hα).trans hw.1
        exact log_nonneg (by linarith [div_pos hw_pos hneg_pos])
      · filter_upwards [Ioo_mem_nhdsGT (lt_min (ue_pos hα) (by positivity : (0 : ℝ) < 1 / (2 * α)))] with v hv
        have hv0 : 0 < v := hv.1
        have hv_small : α * v < 1 / 2 := by
          have : v < 1 / (2 * α) := hv.2.trans_le (min_le_right _ _)
          rw [lt_div_iff₀ (by positivity)] at this; linarith
        have hneg_ge : 1 / (2 * α * v) ≤ -zu α v := by
          rw [zu, neg_sub, sub_eq_add_neg]
          have h1 : 1 / (1 + v) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
          have h2 : 1 ≤ 1 / (2 * α * v) := one_le_div (by positivity) |>.2 (by linarith)
          have h3 : 1 / (α * v) = 2 * (1 / (2 * α * v)) := by field_simp [hα0.ne', hv0.ne']
          linarith
        have hneg_pos : 0 < -zu α v := lt_of_lt_of_le (by positivity) hneg_ge
        calc ∫ w, log (1 + w / (-zu α v)) ∂(mpLaw' α)
            ≤ ∫ _, (2 * α * wp α * v) ∂(mpLaw' α) := by
              refine integral_mono_ae
                (integrable_mpLaw'_of_continuousOn hα0
                  (ContinuousOn.log (continuousOn_const.add (continuousOn_id.div_const _)) fun w hw => by
                    have hw_pos : 0 < w := (wm_pos hα).trans_le hw.1
                    positivity))
                (integrable_const _) ?_
              filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
              have hw_pos : 0 < w := (wm_pos hα).trans hw.1
              have hle1 : log (1 + w / (-zu α v)) ≤ w / (-zu α v) := by
                have := add_one_le_exp (w / (-zu α v))
                have hpos : 0 < 1 + w / (-zu α v) := by positivity
                linarith [log_le_log hpos (by linarith : 1 + w / (-zu α v) ≤ exp (w / (-zu α v))),
                  log_exp (w / (-zu α v))]
              have hle2 : w / (-zu α v) ≤ wp α / (1 / (2 * α * v)) :=
                div_le_div₀ (by linarith [one_lt_wp hα]) hw.2.le (by positivity) hneg_ge
              have hle3 : wp α / (1 / (2 * α * v)) = 2 * α * wp α * v := by
                field_simp [hα0.ne', hv0.ne']
              linarith
          _ = 2 * α * wp α * v := by simp [Measure.real]
    simpa using ((ht1.add ht2).sub ht3).add ht4
  have hF_const_ev : ∀ᶠ v in 𝓝[>] (0 : ℝ), F v = F u := by
    filter_upwards [Ioo_mem_nhdsGT (ue_pos hα)] with v hv
    exact hF_const v hv
  have hFu_zero : F u = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hF_const_ev.mono fun _ h => h.symm)) hF_tend
  linarith [hFu_zero]

/-- **`lem:mpinv`** (inverse Stieltjes parametrisation). `u ↦ z(u)` is increasing from `(0, u_e]` onto `(−∞, w'₋]`,
and `𝖦(z(u)) = αu`, `𝖫(z(u)) = 𝖠(u)` there. -/
theorem lem_mpinv {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (zu α) (Ioc 0 (ue α)) ∧ zu α '' Ioc 0 (ue α) = Iic (wm α) ∧
      ∀ u ∈ Ioc 0 (ue α), mpG α (zu α u) = α * u ∧ mpL α (zu α u) = Au α u := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsq : √α ^ 2 = α := sq_sqrt hα0.le
  have hue : 0 < ue α := ue_pos hα
  have hcont_zu : ContinuousOn (zu α) (Ioc 0 (ue α)) :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu =>
      show (1 : ℝ) + u ≠ 0 by linarith [hu.1]).sub
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun u hu =>
        show α * u ≠ 0 by have := hu.1; positivity)
  have hmono : StrictMonoOn (zu α) (Ioc 0 (ue α)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (ue α)) hcont_zu fun u hu => ?_
    rw [interior_Ioc] at hu
    have hu0 : 0 < u := hu.1
    rw [(hasDerivAt_zu hα0 hu0).deriv]
    have hlt : √α * u < 1 + u := by
      have : u < 1 / (√α - 1) := hu.2
      rw [lt_div_iff₀ (by linarith)] at this; linarith
    have hsq_lt : α * u ^ 2 < (1 + u) ^ 2 := by
      have : (√α * u) ^ 2 < (1 + u) ^ 2 := sq_lt_sq' (by nlinarith [hu0]) hlt
      nlinarith [hsq]
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have himg : zu α '' Ioc 0 (ue α) = Iic (wm α) := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_Iic, ← zu_ue hα]
      exact hmono.monotoneOn hu ⟨hue, le_rfl⟩ hu.2
    · intro hz
      by_cases hzeq : z = wm α
      · exact ⟨ue α, ⟨hue, le_rfl⟩, by rw [hzeq, zu_ue hα]⟩
      · have hzlt : z < wm α := lt_of_le_of_ne hz hzeq
        set u0 := min (ue α / 2) (1 / (α * (1 + max 0 (-z) + 1)))
        have hu0_pos : 0 < u0 := lt_min (by linarith) (by positivity)
        have hu0_le : u0 ≤ ue α := (min_le_left _ _).trans (by linarith)
        have hzu0_lt : zu α u0 ≤ z := by
          have h1 : 1 / (1 + u0) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
          have h2 : 1 + max 0 (-z) + 1 ≤ 1 / (α * u0) := by
            have hu0' : u0 ≤ 1 / (α * (1 + max 0 (-z) + 1)) := min_le_right _ _
            rw [le_div_iff₀ (by positivity)] at hu0'
            rw [le_div_iff₀ (by positivity)]
            linarith
          have h3 : -z ≤ max 0 (-z) := le_max_right _ _
          rw [zu]; linarith
        have hmem : z ∈ Icc (zu α u0) (zu α (ue α)) := ⟨hzu0_lt, by rw [zu_ue hα]; exact hz⟩
        obtain ⟨u, hu, hzu⟩ := intermediate_value_Icc hu0_le
          (hcont_zu.mono (fun x hx => ⟨hu0_pos.trans_le hx.1, hx.2⟩)) hmem
        exact ⟨u, ⟨hu0_pos.trans_le hu.1, hu.2⟩, hzu⟩
  refine ⟨hmono, himg, fun u hu => ?_⟩
  by_cases hueq : u < ue α
  · exact ⟨mpG_zu_Ioo hα ⟨hu.1, hueq⟩, mpL_zu_Ioo hα ⟨hu.1, hueq⟩⟩
  · have hu_eq : u = ue α := le_antisymm hu.2 (not_lt.1 hueq)
    subst hu_eq
    have : IsProbabilityMeasure (mpLaw' α) := isProbabilityMeasure_mpLaw' hα
    set s : ℕ → ℝ := fun k => ((k : ℝ) + 1) / ((k : ℝ) + 2) * ue α
    have hs_mem : ∀ k, s k ∈ Ioo 0 (ue α) := fun k => by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (k : ℝ) + 1 < (k : ℝ) + 2 := by linarith
      refine ⟨by simp only [s]; positivity, ?_⟩
      simp only [s]
      have : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 hk2
      nlinarith
    have hs_mono : Monotone s := fun i j hij => by
      simp only [s]
      refine mul_le_mul_of_nonneg_right ?_ hue.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
      nlinarith
    have hs_tend : Tendsto s atTop (𝓝 (ue α)) := by
      have h1 : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have h2 : (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2)) = fun k : ℕ => 1 - 1 / ((k : ℝ) + 2) :=
        funext fun k => by field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]; ring
      rw [sub_zero] at h1
      have h3 := h1.mul_const (ue α)
      rw [one_mul] at h3
      exact h3.congr fun k => by simp only [s]; rw [congrFun h2 k]
    have hzs_lt : ∀ k, zu α (s k) < wm α := fun k => by
      rw [← zu_ue hα]; exact hmono ⟨(hs_mem k).1, (hs_mem k).2.le⟩ ⟨hue, le_rfl⟩ (hs_mem k).2
    have hzs_mono : Monotone (fun k => zu α (s k)) := fun i j hij =>
      hmono.monotoneOn ⟨(hs_mem i).1, (hs_mem i).2.le⟩ ⟨(hs_mem j).1, (hs_mem j).2.le⟩ (hs_mono hij)
    have hzs_tend : Tendsto (fun k => zu α (s k)) atTop (𝓝 (wm α)) := by
      rw [← zu_ue hα]
      have hc : ContinuousAt (zu α) (ue α) :=
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) (show (1 : ℝ) + ue α ≠ 0 by linarith)).sub
          (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (show α * ue α ≠ 0 by positivity))
      exact hc.tendsto.comp hs_tend
    constructor
    · -- mpG α (zu α (ue α)) = α * ue α by MCT
      rw [zu_ue hα, mpG]
      set g : ℕ → ℝ → ℝ≥0∞ := fun k w =>
        (Ioo (wm α) (wp α)).indicator (fun w => ENNReal.ofReal (1 / (w - zu α (s k)))) w
      have hmeas_g : ∀ k, Measurable (g k) := fun k =>
        ((measurable_const.div (measurable_id.sub measurable_const)).ennreal_ofReal).indicator measurableSet_Ioo
      have hmono_g : Monotone g := fun i j hij w => by
        simp only [g]
        by_cases hw : w ∈ Ioo (wm α) (wp α)
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
          exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (sub_pos.2 ((hzs_lt j).trans hw.1))
            (by linarith [hzs_mono hij]))
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
      have hsup_ae : ∀ᵐ w ∂(mpLaw' α),
          ENNReal.ofReal (1 / (w - wm α)) = ⨆ k, g k w := by
        filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
        have hgk : ∀ k, g k w = ENNReal.ofReal (1 / (w - zu α (s k))) := fun k =>
          Set.indicator_of_mem hw _
        simp_rw [hgk]
        have ht : Tendsto (fun k => ENNReal.ofReal (1 / (w - zu α (s k)))) atTop
            (𝓝 (ENNReal.ofReal (1 / (w - wm α)))) :=
          (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
            (((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
              (sub_pos.2 hw.1).ne').tendsto).comp hzs_tend)
        have hmon : Monotone (fun k => ENNReal.ofReal (1 / (w - zu α (s k)))) := fun i j hij =>
          ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (sub_pos.2 ((hzs_lt j).trans hw.1))
            (by linarith [hzs_mono hij]))
        exact tendsto_nhds_unique ht (tendsto_atTop_iSup hmon)
      have hlint_k : ∀ k, ∫⁻ w, g k w ∂(mpLaw' α) = ENNReal.ofReal (α * s k) := fun k => by
        have hcongr : ∫⁻ w, g k w ∂(mpLaw' α) = ∫⁻ w, ENNReal.ofReal (1 / (w - zu α (s k))) ∂(mpLaw' α) :=
          lintegral_congr_ae (by filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw; exact Set.indicator_of_mem hw _)
        rw [hcongr]
        have hint_k : Integrable (fun w => 1 / (w - zu α (s k))) (mpLaw' α) :=
          integrable_mpLaw'_of_continuousOn hα0
            (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun w hw =>
              (sub_pos.2 ((hzs_lt k).trans_le hw.1)).ne')
        have hnn_k : ∀ᵐ w ∂(mpLaw' α), 0 ≤ 1 / (w - zu α (s k)) := by
          filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
          exact div_nonneg zero_le_one (sub_pos.2 ((hzs_lt k).trans hw.1)).le
        rw [← ofReal_integral_eq_lintegral_ofReal hint_k hnn_k]
        exact congrArg ENNReal.ofReal (mpG_zu_Ioo hα (hs_mem k))
      have hlint : ∫⁻ w, ENNReal.ofReal (1 / (w - wm α)) ∂(mpLaw' α) = ENNReal.ofReal (α * ue α) := by
        rw [lintegral_congr_ae hsup_ae, lintegral_iSup hmeas_g hmono_g]
        simp_rw [hlint_k]
        have ht : Tendsto (fun k => ENNReal.ofReal (α * s k)) atTop (𝓝 (ENNReal.ofReal (α * ue α))) :=
          (ENNReal.continuous_ofReal.continuousAt.tendsto).comp (hs_tend.const_mul α)
        have hmon : Monotone (fun k => ENNReal.ofReal (α * s k)) := fun i j hij =>
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hs_mono hij) hα0.le)
        exact tendsto_nhds_unique (tendsto_atTop_iSup hmon) ht
      have hnn : ∀ᵐ w ∂(mpLaw' α), 0 ≤ 1 / (w - wm α) := by
        filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
        exact div_nonneg zero_le_one (sub_pos.2 hw.1).le
      have hint : Integrable (fun w => 1 / (w - wm α)) (mpLaw' α) := by
        refine ⟨(measurable_const.div (measurable_id.sub measurable_const)).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hcongr : ∫⁻ w, ‖1 / (w - wm α)‖ₑ ∂(mpLaw' α) = ∫⁻ w, ENNReal.ofReal (1 / (w - wm α)) ∂(mpLaw' α) :=
          lintegral_congr_ae (hnn.mono fun w hw => Real.eNorm_eq_ofReal hw)
        rw [hcongr, hlint]
        exact ENNReal.ofReal_lt_top
      have hof : ENNReal.ofReal (∫ w, 1 / (w - wm α) ∂(mpLaw' α)) = ENNReal.ofReal (α * ue α) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint hnn, hlint]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (by positivity)).1 hof
    · -- mpL α (zu α (ue α)) = Au α (ue α) by MCT on M - log (w - z)
      rw [zu_ue hα, mpL]
      set M := log (wp α - zu α (s 0))
      set g : ℕ → ℝ → ℝ≥0∞ := fun k w =>
        (Ioo (wm α) (wp α)).indicator (fun w => ENNReal.ofReal (M - log (w - zu α (s k)))) w
      have hmeas_g : ∀ k, Measurable (g k) := fun k =>
        ((measurable_const.sub (Real.measurable_log.comp (measurable_id.sub measurable_const))).ennreal_ofReal).indicator
          measurableSet_Ioo
      have hmono_g : Monotone g := fun i j hij w => by
        simp only [g]
        by_cases hw : w ∈ Ioo (wm α) (wp α)
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
          exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
            (log_le_log (sub_pos.2 ((hzs_lt j).trans hw.1)) (by linarith [hzs_mono hij])) M)
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
      have hsup_ae : ∀ᵐ w ∂(mpLaw' α),
          ENNReal.ofReal (M - log (w - wm α)) = ⨆ k, g k w := by
        filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
        have hgk : ∀ k, g k w = ENNReal.ofReal (M - log (w - zu α (s k))) := fun k =>
          Set.indicator_of_mem hw _
        simp_rw [hgk]
        have ht : Tendsto (fun k => ENNReal.ofReal (M - log (w - zu α (s k)))) atTop
            (𝓝 (ENNReal.ofReal (M - log (w - wm α)))) :=
          (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
            ((continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).log (sub_pos.2 hw.1).ne')).tendsto.comp hzs_tend)
        have hmon : Monotone (fun k => ENNReal.ofReal (M - log (w - zu α (s k)))) := fun i j hij =>
          ENNReal.ofReal_le_ofReal (sub_le_sub_left
            (log_le_log (sub_pos.2 ((hzs_lt j).trans hw.1)) (by linarith [hzs_mono hij])) M)
        exact tendsto_nhds_unique ht (tendsto_atTop_iSup hmon)
      have hlint_k : ∀ k, ∫⁻ w, g k w ∂(mpLaw' α) = ENNReal.ofReal (M - Au α (s k)) := fun k => by
        have hcongr : ∫⁻ w, g k w ∂(mpLaw' α) = ∫⁻ w, ENNReal.ofReal (M - log (w - zu α (s k))) ∂(mpLaw' α) :=
          lintegral_congr_ae (by filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw; exact Set.indicator_of_mem hw _)
        rw [hcongr]
        have hint_log : Integrable (fun w => log (w - zu α (s k))) (mpLaw' α) :=
          integrable_mpLaw'_of_continuousOn hα0
            (ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun w hw =>
              (sub_pos.2 ((hzs_lt k).trans_le hw.1)).ne')
        have hint_k : Integrable (fun w => M - log (w - zu α (s k))) (mpLaw' α) :=
          (integrable_const M).sub hint_log
        have hnn_k : ∀ᵐ w ∂(mpLaw' α), 0 ≤ M - log (w - zu α (s k)) := by
          filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
          have hle : w - zu α (s k) ≤ wp α - zu α (s 0) := by linarith [hw.2, hzs_mono (Nat.zero_le k)]
          exact sub_nonneg.2 (log_le_log (sub_pos.2 ((hzs_lt k).trans hw.1)) hle)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_k hnn_k,
          integral_sub (integrable_const M) hint_log, integral_const]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        exact congrArg (fun x => ENNReal.ofReal (M - x)) (mpL_zu_Ioo hα (hs_mem k))
      have hAu_tend : Tendsto (fun k => M - Au α (s k)) atTop (𝓝 (M - Au α (ue α))) := by
        have hc : ContinuousAt (Au α) (ue α) :=
          ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log
            (show (1 : ℝ) + ue α ≠ 0 by linarith))).sub
            ((continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id)
              (show (1 : ℝ) + ue α ≠ 0 by linarith))).sub
            ((continuousAt_const.mul continuousAt_id).log (show α * ue α ≠ 0 by positivity))
        exact (continuousAt_const.sub hc).tendsto.comp hs_tend
      have hAu_nn : ∀ k, 0 ≤ M - Au α (s k) := fun k => by
        have hnn_k : ∀ᵐ w ∂(mpLaw' α), 0 ≤ M - log (w - zu α (s k)) := by
          filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
          exact sub_nonneg.2 (log_le_log (sub_pos.2 ((hzs_lt k).trans hw.1))
            (by linarith [hw.2, hzs_mono (Nat.zero_le k)]))
        have hint_log : Integrable (fun w => log (w - zu α (s k))) (mpLaw' α) :=
          integrable_mpLaw'_of_continuousOn hα0
            (ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun w hw =>
              (sub_pos.2 ((hzs_lt k).trans_le hw.1)).ne')
        have h0 := integral_nonneg_of_ae hnn_k
        rw [integral_sub (integrable_const M) hint_log, integral_const] at h0
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h0
        have := mpL_zu_Ioo hα (hs_mem k)
        rw [mpL] at this; linarith
      have hMAu_nn : 0 ≤ M - Au α (ue α) := ge_of_tendsto' hAu_tend hAu_nn
      have hlint : ∫⁻ w, ENNReal.ofReal (M - log (w - wm α)) ∂(mpLaw' α) =
          ENNReal.ofReal (M - Au α (ue α)) := by
        rw [lintegral_congr_ae hsup_ae, lintegral_iSup hmeas_g hmono_g]
        simp_rw [hlint_k]
        have ht : Tendsto (fun k => ENNReal.ofReal (M - Au α (s k))) atTop
            (𝓝 (ENNReal.ofReal (M - Au α (ue α)))) :=
          (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hAu_tend
        have hmon : Monotone (fun k => ENNReal.ofReal (M - Au α (s k))) := fun i j hij => by
          show ENNReal.ofReal (M - Au α (s i)) ≤ ENNReal.ofReal (M - Au α (s j))
          rw [← hlint_k i, ← hlint_k j]
          exact lintegral_mono (hmono_g hij)
        exact tendsto_nhds_unique (tendsto_atTop_iSup hmon) ht
      have hnn : ∀ᵐ w ∂(mpLaw' α), 0 ≤ M - log (w - wm α) := by
        filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
        have hle : w - wm α ≤ wp α - zu α (s 0) := by linarith [hw.2, hzs_lt 0]
        exact sub_nonneg.2 (log_le_log (sub_pos.2 hw.1) hle)
      have hint : Integrable (fun w => M - log (w - wm α)) (mpLaw' α) := by
        refine ⟨(measurable_const.sub (Real.measurable_log.comp (measurable_id.sub measurable_const))).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hcongr : ∫⁻ w, ‖M - log (w - wm α)‖ₑ ∂(mpLaw' α) =
            ∫⁻ w, ENNReal.ofReal (M - log (w - wm α)) ∂(mpLaw' α) :=
          lintegral_congr_ae (hnn.mono fun w hw => Real.eNorm_eq_ofReal hw)
        rw [hcongr, hlint]
        exact ENNReal.ofReal_lt_top
      have hof : ENNReal.ofReal (∫ w, (M - log (w - wm α)) ∂(mpLaw' α)) =
          ENNReal.ofReal (M - Au α (ue α)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint hnn, hlint]
      have hval : ∫ w, (M - log (w - wm α)) ∂(mpLaw' α) = M - Au α (ue α) :=
        (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hMAu_nn).1 hof
      have hint_log : Integrable (fun w => log (w - wm α)) (mpLaw' α) := by
        convert (integrable_const M).sub hint using 1
        ext w; simp only [Pi.sub_apply]; ring
      rw [integral_sub (integrable_const M) hint_log, integral_const] at hval
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hval
      linarith

/-! ### `lem:mp` (`sec:example`) -/

private lemma lem_mp_pos {α s : ℝ} (hα : 1 < α) (hs : s ∈ window α) :
    ∀ w ∈ Icc ((√α - 1) ^ 2) ((√α + 1) ^ 2), 0 < 1 + 2 * ((1 - s) / (2 * s)) * (w - s * α) := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsq : √α ^ 2 = α := sq_sqrt hα0.le
  have hs_lo : 1 - (√α)⁻¹ < s := by
    have := hs.1; rwa [rpow_neg_half hα0] at this
  have hs_hi : s < 1 + (√α)⁻¹ := by
    have := hs.2; rwa [rpow_neg_half hα0] at this
  have hs_pos : 0 < s := by
    have : (√α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsα
    linarith
  intro w hw
  have hrew : 1 + 2 * ((1 - s) / (2 * s)) * (w - s * α) =
      (s + (1 - s) * (w - s * α)) / s := by field_simp [hs_pos.ne']
  rw [hrew, div_pos_iff_of_pos_right hs_pos]
  rcases lt_trichotomy s 1 with hlt | rfl | hgt
  · have h1 : (√α - 1) ^ 2 ≤ w := hw.1
    have h2 : s + (1 - s) * ((√α - 1) ^ 2 - s * α) = ((1 - s) * √α - 1) ^ 2 := by
      ring_nf; rw [hsq]; ring
    have h3 : (1 - s) * √α < 1 := by
      have : 1 - s < 1 / √α := by rw [one_div]; linarith
      rwa [lt_div_iff₀ (by linarith)] at this
    have h4 : 0 < ((1 - s) * √α - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    nlinarith
  · norm_num
  · have h1 : w ≤ (√α + 1) ^ 2 := hw.2
    have h2 : s + (1 - s) * ((√α + 1) ^ 2 - s * α) = ((s - 1) * √α - 1) ^ 2 := by
      ring_nf; rw [hsq]; ring
    have h3 : (s - 1) * √α < 1 := by
      have : s - 1 < 1 / √α := by rw [one_div]; linarith
      rwa [lt_div_iff₀ (by linarith)] at this
    have h4 : 0 < ((s - 1) * √α - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    nlinarith

private lemma lem_mp_first_int {α s : ℝ} (hα : 1 < α) (hs : s ∈ window α) (hs1 : s ≠ 1) :
    let x := s * α
    let θ := (1 - s) / (2 * s)
    ∫ w, (w - x) / (1 + 2 * θ * (w - x)) ∂(mpLaw α) = 0 := by
  intro x θ
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsq : √α ^ 2 = α := sq_sqrt hα0.le
  have hs_lo : 1 - (√α)⁻¹ < s := by
    have := hs.1; rwa [rpow_neg_half hα0] at this
  have hs_hi : s < 1 + (√α)⁻¹ := by
    have := hs.2; rwa [rpow_neg_half hα0] at this
  have hs_pos : 0 < s := by linarith [inv_lt_one_of_one_lt₀ hsα]
  have hθ0 : θ ≠ 0 := by simp only [θ]; exact div_ne_zero (sub_ne_zero.2 hs1.symm) (by linarith)
  have : IsProbabilityMeasure (mpLaw α) := isProbabilityMeasure_mpLaw hα
  set z := x - 1 / (2 * θ)
  have hz_eq : z = s * α - s / (1 - s) := by
    simp only [z, x, θ]; field_simp [hs_pos.ne', sub_ne_zero.2 hs1.symm]
  have hinv_int : ∫ w, (w - z)⁻¹ ∂(mpLaw α) = 2 * θ := by
    rcases lt_or_gt_of_ne hs1 with hlt | hgt
    · -- s < 1: use lem_mpinv at u = 1/s - 1
      set u := 1 / s - 1
      have hu_pos : 0 < u := by simp only [u]; rw [sub_pos, one_lt_div hs_pos]; exact hlt
      have hu_lt : u < ue α := by
        simp only [u, ue]
        have h2 : (√α - 1) / √α < s := by
          have : 1 - (√α)⁻¹ = (√α - 1) / √α := by field_simp [(by linarith : √α ≠ 0)]
          linarith
        have h3 : 0 < √α / (√α - 1) := div_pos (by linarith) (by linarith)
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hs_pos]
        have h4 : 1 / (√α - 1) + 1 = √α / (√α - 1) := by field_simp [(by linarith : √α - 1 ≠ 0)]; ring
        rw [h4, mul_comm, ← div_lt_iff₀ h3, one_div_div]
        exact h2
      have hzu : α * zu α u = z := by
        rw [hz_eq, zu]; simp only [u]
        field_simp [hα0.ne', hs_pos.ne', (by linarith : 1 - s ≠ 0)]
        ring
      have hG := (lem_mpinv hα).2.2 u ⟨hu_pos, hu_lt.le⟩ |>.1
      have hG' : mpG α (zu α u) = α * ∫ w, (w - z)⁻¹ ∂(mpLaw α) := by
        rw [mpG, integral_mpLaw'_eq hα0, integral_mpLaw_eq hα0, ← MeasureTheory.integral_const_mul, ← hzu]
        congr 1; ext t
        have : 1 / (t / α - zu α u) = α * (t - α * zu α u)⁻¹ := by field_simp [hα0.ne']
        rw [this]; ring
      have hu_val : u = 2 * θ := by simp only [u, θ]; field_simp [hs_pos.ne']
      rw [hG'] at hG
      have : ∫ w, (w - z)⁻¹ ∂(mpLaw α) = u := by nlinarith
      rw [this, hu_val]
    · -- s > 1: z > lamPlus α, use integral_inv_sub_mpLaw_gt
      have hz_gt : Ridge.lamPlus α < z := by
        rw [Ridge.lamPlus]
        have h3 : (s - 1) * √α < 1 := by
          have : s - 1 < 1 / √α := by rw [one_div]; linarith
          rwa [lt_div_iff₀ (by linarith)] at this
        have h4 : 0 < ((s - 1) * √α - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
        have hrew : z - (√α + 1) ^ 2 = ((s - 1) * √α - 1) ^ 2 / (s - 1) := by
          rw [hz_eq]; field_simp [(by linarith : 1 - s ≠ 0), (by linarith : s - 1 ≠ 0)]
          ring_nf; rw [hsq]; ring
        have hpos : 0 < z - (√α + 1) ^ 2 := by rw [hrew]; exact div_pos h4 (by linarith)
        linarith
      rw [integral_inv_sub_mpLaw_gt hα hz_gt]
      have h1 : z - α - 1 = (s - 1) * α + 1 / (s - 1) := by
        rw [hz_eq]; field_simp [(by linarith : 1 - s ≠ 0), (by linarith : s - 1 ≠ 0)]; ring
      have h2 : (z - α - 1) ^ 2 - 4 * α = (1 / (s - 1) - (s - 1) * α) ^ 2 := by
        rw [h1]; field_simp [(by linarith : s - 1 ≠ 0)]; ring
      have h3 : 0 ≤ 1 / (s - 1) - (s - 1) * α := by
        have hlt : (s - 1) * √α < 1 := by
          have : s - 1 < 1 / √α := by rw [one_div]; linarith
          rwa [lt_div_iff₀ (by linarith)] at this
        have hsq_lt : (s - 1) ^ 2 * α < 1 := by
          have : ((s - 1) * √α) ^ 2 < 1 ^ 2 := sq_lt_sq' (by nlinarith [hgt]) hlt
          nlinarith [hsq]
        rw [sub_nonneg, le_div_iff₀ (by linarith)]; nlinarith
      rw [h2, sqrt_sq h3]
      have hden : 1 / (s - 1) - (s - 1) * α + z + 1 - α = 2 * s / (s - 1) := by
        have hden' : 1 / (s - 1) - (s - 1) * α + z + 1 - α = 2 * (1 / (s - 1)) + 2 := by linarith [h1]
        rw [hden']; field_simp [(by linarith : s - 1 ≠ 0)]; ring
      rw [hden]; simp only [θ]; field_simp [hs_pos.ne', (by linarith : s - 1 ≠ 0)]; ring
  have hsplit : ∀ᵐ w ∂(mpLaw α),
      (w - x) / (1 + 2 * θ * (w - x)) = (1 / (2 * θ)) * (1 - (1 / (2 * θ)) * (w - z)⁻¹) := by
    filter_upwards [ae_mem_Ioo_mpLaw hα0] with w hw
    have hpos := lem_mp_pos hα hs w ⟨hw.1.le, hw.2.le⟩
    have hfac : 1 + 2 * θ * (w - x) = 2 * θ * (w - z) := by
      simp only [z]; field_simp [hθ0]; ring
    have hwz : w - z ≠ 0 := fun h => by rw [h, mul_zero] at hfac; linarith
    rw [hfac]; field_simp [hθ0, hwz]; simp only [z]; field_simp [hθ0]; ring
  have hint_inv : Integrable (fun w => (w - z)⁻¹) (mpLaw α) :=
    integrable_mpLaw_of_continuousOn hα0 (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun w hw => by
      have hpos := lem_mp_pos hα hs w hw
      have hfac : 1 + 2 * θ * (w - x) = 2 * θ * (w - z) := by simp only [z]; field_simp [hθ0]; ring
      show w - z ≠ 0
      intro h; rw [h, mul_zero] at hfac; linarith)
  rw [integral_congr_ae hsplit, MeasureTheory.integral_const_mul,
    integral_sub (integrable_const 1) (hint_inv.const_mul _), integral_const,
    MeasureTheory.integral_const_mul, hinv_int]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  field_simp [hθ0]; ring

/-- **`lem:mp`** (a Marchenko–Pastur identity). For `α > 1`, `s ∈ (1 − α^{-1/2}, 1 + α^{-1/2})`, `s ≠ 1`,
`x = sα` and `θ* = (1 − s)/(2s)`: `1 + 2θ*(w − x) > 0` on `[w₋, w₊]`, `∫ (w − x)/(1 + 2θ*(w − x)) dμ = 0`, and
`½ ∫ log(1 + 2θ*(w − x)) dμ = (α/2)(s − 1 − log s)`. -/
theorem lem_mp {α s : ℝ} (hα : 1 < α) (hs : s ∈ window α) (hs1 : s ≠ 1) :
    let x := s * α
    let θ := (1 - s) / (2 * s)
    (∀ w ∈ Icc ((√α - 1) ^ 2) ((√α + 1) ^ 2), 0 < 1 + 2 * θ * (w - x)) ∧
      ∫ w, (w - x) / (1 + 2 * θ * (w - x)) ∂(mpLaw α) = 0 ∧
      (1 / 2) * ∫ w, log (1 + 2 * θ * (w - x)) ∂(mpLaw α) = Irate α s := by
  refine ⟨lem_mp_pos hα hs, lem_mp_first_int hα hs hs1, ?_⟩
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsq : √α ^ 2 = α := sq_sqrt hα0.le
  have hs_lo : 1 - (√α)⁻¹ < s := by
    have := hs.1; rwa [rpow_neg_half hα0] at this
  have hs_hi : s < 1 + (√α)⁻¹ := by
    have := hs.2; rwa [rpow_neg_half hα0] at this
  have hs_pos : 0 < s := by linarith [inv_lt_one_of_one_lt₀ hsα]
  have : IsProbabilityMeasure (mpLaw α) := isProbabilityMeasure_mpLaw hα
  have : IsProbabilityMeasure (mpLaw' α) := isProbabilityMeasure_mpLaw' hα
  rcases lt_or_gt_of_ne hs1 with hlt | hgt
  · -- s < 1: direct algebraic reduction to lem_mpinv!
    set u := 1 / s - 1
    have hu_pos : 0 < u := by simp only [u]; rw [sub_pos, one_lt_div hs_pos]; exact hlt
    have hu_lt : u < ue α := by
      simp only [u, ue]
      have h2 : (√α - 1) / √α < s := by
        have : 1 - (√α)⁻¹ = (√α - 1) / √α := by field_simp [(by linarith : √α ≠ 0)]
        linarith
      have h3 : 0 < √α / (√α - 1) := div_pos (by linarith) (by linarith)
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hs_pos]
      have h4 : 1 / (√α - 1) + 1 = √α / (√α - 1) := by field_simp [(by linarith : √α - 1 ≠ 0)]; ring
      rw [h4, mul_comm, ← div_lt_iff₀ h3, one_div_div]; exact h2
    have hL := (lem_mpinv hα).2.2 u ⟨hu_pos, hu_lt.le⟩ |>.2
    have hlog_eq : ∫ w, log (1 + 2 * ((1 - s) / (2 * s)) * (w - s * α)) ∂(mpLaw α) =
        log (α * u) + mpL α (zu α u) := by
      rw [mpL, integral_mpLaw_eq hα0, integral_mpLaw'_eq hα0]
      have h1 : ∀ t ∈ Ioo (Ridge.lamMinus α) (Ridge.lamPlus α),
          1 + 2 * ((1 - s) / (2 * s)) * (t - s * α) = (α * u) * (t / α - zu α u) := fun t _ => by
        rw [zu]; simp only [u]; field_simp [hα0.ne', hs_pos.ne', (by linarith : 1 - s ≠ 0)]; ring
      have h2 : ∀ t, Ridge.mpDensity α t * log (1 + 2 * ((1 - s) / (2 * s)) * (t - s * α)) =
          Ridge.mpDensity α t * (log (α * u) + log (t / α - zu α u)) := fun t => by
        by_cases ht : t ∈ Ioo (Ridge.lamMinus α) (Ridge.lamPlus α)
        · have hpos := lem_mp_pos hα hs t ⟨ht.1.le, ht.2.le⟩
          rw [h1 t ht] at hpos ⊢
          have hpos2 : 0 < t / α - zu α u := (mul_pos_iff_of_pos_left (by positivity : 0 < α * u)).1 hpos
          rw [log_mul (by positivity) hpos2.ne']
        · simp [Ridge.mpDensity, ht]
      simp_rw [h2]
      have h3 : ∀ t, Ridge.mpDensity α t * (log (α * u) + log (t / α - zu α u)) =
          log (α * u) * Ridge.mpDensity α t + Ridge.mpDensity α t * log (t / α - zu α u) := fun t => by ring
      simp_rw [h3]
      have hint1 : Integrable (fun t => log (α * u) * Ridge.mpDensity α t) volume :=
        (Ridge.integral_mpDensity hα0).1.const_mul _
      have hint2 : Integrable (fun t => Ridge.mpDensity α t * log (t / α - zu α u)) volume := by
        refine (Ridge.integral_mpDensity_mul hα0 ?_).1
        refine ContinuousOn.log ((continuousOn_id.div_const α).sub continuousOn_const) fun t ht => ?_
        have hpos := lem_mp_pos hα hs t ht
        have heq : 1 + 2 * ((1 - s) / (2 * s)) * (t - s * α) = (α * u) * (t / α - zu α u) := by
          rw [zu]; simp only [u]; field_simp [hα0.ne', hs_pos.ne', (by linarith : 1 - s ≠ 0)]; ring
        rw [heq] at hpos
        exact ((mul_pos_iff_of_pos_left (by positivity : 0 < α * u)).1 hpos).ne'
      rw [integral_add hint1 hint2, MeasureTheory.integral_const_mul, (Ridge.integral_mpDensity hα0).2,
        min_eq_left hα.le, mul_one]
    rw [hlog_eq, hL, Au, Irate]
    have h1u : 1 + u = s⁻¹ := by simp only [u]; field_simp [hs_pos.ne']; ring
    have hu1u : u / (1 + u) = 1 - s := by simp only [u]; field_simp [hs_pos.ne']; ring
    rw [h1u, log_inv, show α * u / s⁻¹ = α * (1 - s) by rw [← h1u, mul_div_assoc, hu1u]]
    ring
  · -- s > 1: differentiate g(r) = (1/2) ∫ log(1 + (1-r)/r * (w - rα)) dμ - Irate α r on [1, 1 + α^(-1/2))
    set hi := 1 + (√α)⁻¹
    set g : ℝ → ℝ := fun r =>
      (1 / 2) * ∫ w, log (1 + 2 * ((1 - r) / (2 * r)) * (w - r * α)) ∂(mpLaw α) - Irate α r
    have hpos_r : ∀ r ∈ Ico 1 hi, ∀ w ∈ Icc (Ridge.lamMinus α) (Ridge.lamPlus α),
        0 < 1 + 2 * ((1 - r) / (2 * r)) * (w - r * α) := fun r hr w hw =>
      lem_mp_pos hα ⟨by rw [rpow_neg_half hα0]; linarith [hr.1, inv_pos.2 (by linarith : 0 < √α)],
        by rw [rpow_neg_half hα0]; exact hr.2⟩ w hw
    have hg_cont : ContinuousOn g (Ico 1 hi) := by
      refine ContinuousOn.sub ?_ ?_
      · refine continuousOn_const.mul ?_
        refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun ⟨r, hr⟩ => ?_)
        set δ := min ((hi - r) / 2) (1 / 2)
        have hδ : 0 < δ := lt_min (by linarith [hr.2]) (by norm_num)
        -- Uniform lower bound on 1 + (1-r')/r' * (w - r'α) on [r - δ', r + δ] × [λ₋, λ₊]
        have hK_comp : IsCompact (Icc (max 1 (r - δ)) (r + δ) ×ˢ Icc (Ridge.lamMinus α) (Ridge.lamPlus α)) :=
          isCompact_Icc.prod isCompact_Icc
        set ψ : ℝ × ℝ → ℝ := fun p => 1 + 2 * ((1 - p.1) / (2 * p.1)) * (p.2 - p.1 * α)
        have hψ_cont : ContinuousOn ψ (Icc (max 1 (r - δ)) (r + δ) ×ˢ Icc (Ridge.lamMinus α) (Ridge.lamPlus α)) := by
          refine continuousOn_const.add ((continuousOn_const.mul ?_).mul ?_)
          · exact (continuousOn_const.sub continuousOn_fst).div (continuousOn_const.mul continuousOn_fst)
              fun p hp => show (2 : ℝ) * p.1 ≠ 0 by have : 1 ≤ p.1 := (le_max_left _ _).trans hp.1.1; linarith
          · exact continuousOn_snd.sub (continuousOn_fst.mul continuousOn_const)
        have hψ_pos : ∀ p ∈ Icc (max 1 (r - δ)) (r + δ) ×ˢ Icc (Ridge.lamMinus α) (Ridge.lamPlus α), 0 < ψ p :=
          fun p hp => hpos_r p.1 ⟨(le_max_left _ _).trans hp.1.1, by linarith [hp.1.2, min_le_left ((hi - r) / 2) (1 / 2)]⟩
            p.2 hp.2
        have hne : (Icc (max 1 (r - δ)) (r + δ) ×ˢ Icc (Ridge.lamMinus α) (Ridge.lamPlus α)).Nonempty :=
          ⟨(r, Ridge.lamMinus α), ⟨⟨max_le hr.1 (by linarith), by linarith⟩,
            left_mem_Icc.2 (Ridge.lamMinus_lt_lamPlus hα0).le⟩⟩
        obtain ⟨p0, hp0, hp0_min⟩ := hK_comp.exists_isMinOn hne hψ_cont
        obtain ⟨p1, hp1, hp1_max⟩ := hK_comp.exists_isMaxOn hne hψ_cont
        have hm_pos : 0 < ψ p0 := hψ_pos p0 hp0
        have hM_pos : 0 < ψ p1 := hψ_pos p1 hp1
        set B := max |log (ψ p0)| |log (ψ p1)|
        refine continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B) ?_
        · exact Eventually.of_forall fun ⟨r', hr'⟩ =>
            (integrable_mpLaw_of_continuousOn hα0 (ContinuousOn.log
              (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
              fun w hw => (hpos_r r' hr' w hw).ne')).aestronglyMeasurable
        · filter_upwards [Metric.ball_mem_nhds (⟨r, hr⟩ : Ico 1 hi) hδ] with ⟨r', hr'⟩ hball
          have hdist : |r' - r| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.1 hball
          have hr'_mem : r' ∈ Icc (max 1 (r - δ)) (r + δ) :=
            ⟨max_le hr'.1 (by linarith [(abs_lt.1 hdist).1]), by linarith [(abs_lt.1 hdist).2]⟩
          filter_upwards [ae_mem_Ioo_mpLaw hα0] with w hw
          have hpm : (r', w) ∈ Icc (max 1 (r - δ)) (r + δ) ×ˢ Icc (Ridge.lamMinus α) (Ridge.lamPlus α) :=
            ⟨hr'_mem, ⟨hw.1.le, hw.2.le⟩⟩
          have hlo : ψ p0 ≤ ψ (r', w) := hp0_min hpm
          have hhi : ψ (r', w) ≤ ψ p1 := hp1_max hpm
          rw [Real.norm_eq_abs]
          have hlog_lo : log (ψ p0) ≤ log (ψ (r', w)) := log_le_log hm_pos hlo
          have hlog_hi : log (ψ (r', w)) ≤ log (ψ p1) := log_le_log (lt_of_lt_of_le hm_pos hlo) hhi
          exact abs_le.2 ⟨by linarith [neg_abs_le (log (ψ p0)), le_max_left |log (ψ p0)| |log (ψ p1)|],
            by linarith [le_abs_self (log (ψ p1)), le_max_right |log (ψ p0)| |log (ψ p1)|]⟩
        · filter_upwards [ae_mem_Ioo_mpLaw hα0] with w hw
          have hc1 : ContinuousAt (fun x : ℝ => log (1 + 2 * ((1 - x) / (2 * x)) * (w - x * α))) r :=
            ContinuousAt.log (continuousAt_const.add ((continuousAt_const.mul
              ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.mul continuousAt_id)
                (show (2 : ℝ) * r ≠ 0 by linarith [hr.1]))).mul
              (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))))
              (hpos_r r hr w ⟨hw.1.le, hw.2.le⟩).ne'
          exact hc1.comp (continuous_subtypeVal.continuousAt (x := (⟨r, hr⟩ : Ico 1 hi)))
      · exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).sub
          (ContinuousOn.log continuousOn_id fun r hr => show r ≠ 0 by linarith [hr.1]))
    have hg_deriv : ∀ r ∈ Ioo 1 hi, HasDerivAt g 0 r := fun r hr => by
      have hr_win : r ∈ window α := ⟨by rw [rpow_neg_half hα0]; linarith [hr.1, inv_pos.2 (by linarith : 0 < √α)],
        by rw [rpow_neg_half hα0]; exact hr.2⟩
      have hr_pos : 0 < r := by linarith [hr.1]
      set δ := min ((r - 1) / 2) ((hi - r) / 2)
      have hδ : 0 < δ := lt_min (by linarith [hr.1]) (by linarith [hr.2])
      have hK_comp : IsCompact (Icc (r - δ) (r + δ) ×ˢ Icc (Ridge.lamMinus α) (Ridge.lamPlus α)) :=
        isCompact_Icc.prod isCompact_Icc
      set ψ : ℝ × ℝ → ℝ := fun p => 1 + 2 * ((1 - p.1) / (2 * p.1)) * (p.2 - p.1 * α)
      have hψ_cont : ContinuousOn ψ (Icc (r - δ) (r + δ) ×ˢ Icc (Ridge.lamMinus α) (Ridge.lamPlus α)) :=
        continuousOn_const.add ((continuousOn_const.mul
          ((continuousOn_const.sub continuousOn_fst).div (continuousOn_const.mul continuousOn_fst)
            fun p hp => show (2 : ℝ) * p.1 ≠ 0 by linarith [hp.1.1, min_le_left ((r - 1) / 2) ((hi - r) / 2)])).mul
          (continuousOn_snd.sub (continuousOn_fst.mul continuousOn_const)))
      have hψ_pos : ∀ p ∈ Icc (r - δ) (r + δ) ×ˢ Icc (Ridge.lamMinus α) (Ridge.lamPlus α), 0 < ψ p :=
        fun p hp => hpos_r p.1 ⟨by linarith [hp.1.1, min_le_left ((r - 1) / 2) ((hi - r) / 2)],
          by linarith [hp.1.2, min_le_right ((r - 1) / 2) ((hi - r) / 2)]⟩ p.2 hp.2
      have hne : (Icc (r - δ) (r + δ) ×ˢ Icc (Ridge.lamMinus α) (Ridge.lamPlus α)).Nonempty :=
        ⟨(r, Ridge.lamMinus α), ⟨⟨by linarith, by linarith⟩, left_mem_Icc.2 (Ridge.lamMinus_lt_lamPlus hα0).le⟩⟩
      obtain ⟨p0, hp0, hp0_min⟩ := hK_comp.exists_isMinOn hne hψ_cont
      have hm_pos : 0 < ψ p0 := hψ_pos p0 hp0
      set dψ : ℝ → ℝ → ℝ := fun r' w =>
        (-(1 / r' ^ 2) * (w - r' * α) - α * ((1 - r') / r')) / (1 + 2 * ((1 - r') / (2 * r')) * (w - r' * α))
      have hdψ_has : ∀ w ∈ Ioo (Ridge.lamMinus α) (Ridge.lamPlus α), ∀ r' ∈ Metric.ball r δ,
          HasDerivAt (fun x => log (1 + 2 * ((1 - x) / (2 * x)) * (w - x * α))) (dψ r' w) r' := by
        intro w hw r' hr'
        have hdist : |r' - r| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.1 hr'
        have hr'_gt1 : 1 < r' := by linarith [(abs_lt.1 hdist).1, min_le_left ((r - 1) / 2) ((hi - r) / 2)]
        have hr'_lt : r' < hi := by linarith [(abs_lt.1 hdist).2, min_le_right ((r - 1) / 2) ((hi - r) / 2)]
        have hpos' := hpos_r r' ⟨hr'_gt1.le, hr'_lt⟩ w ⟨hw.1.le, hw.2.le⟩
        have h1 : HasDerivAt (fun x : ℝ => (1 - x) / x) (-(1 / r' ^ 2)) r' := by
          have hd := ((hasDerivAt_id r').const_sub (1 : ℝ)).fun_div (hasDerivAt_id r') (show r' ≠ 0 by linarith)
          rw [show -(1 / r' ^ 2) = (-1 * id r' - (1 - id r') * 1) / id r' ^ 2 by
            simp only [id_eq]; field_simp [(by linarith : r' ≠ 0)]; ring]
          exact hd
        have h2 : HasDerivAt (fun x : ℝ => w - x * α) (-α) r' := by
          have hd := ((hasDerivAt_id r').mul_const α).const_sub w
          rw [show -α = -(1 * α) by ring]
          exact hd
        have h3 : HasDerivAt (fun x : ℝ => 1 + (1 - x) / x * (w - x * α))
            (-(1 / r' ^ 2) * (w - r' * α) + (1 - r') / r' * (-α)) r' :=
          (h1.fun_mul h2).const_add 1
        have h4 : (fun x : ℝ => 1 + 2 * ((1 - x) / (2 * x)) * (w - x * α)) =ᶠ[𝓝 r']
            fun x : ℝ => 1 + (1 - x) / x * (w - x * α) := by
          filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < r')] with x hx
          have hx0 : 0 < x := mem_Ioi.1 hx
          field_simp [hx0.ne']
        have h5 := (h3.congr_of_eventuallyEq h4).log hpos'.ne'
        convert h5 using 1
        simp only [dψ]; ring
      have hB_bound : ∃ B : ℝ, ∀ᵐ w ∂(mpLaw α), ∀ r' ∈ Metric.ball r δ, ‖dψ r' w‖ ≤ B := by
        have hhi_pos : 0 < hi := by simp only [hi]; positivity
        refine ⟨(Ridge.lamPlus α + hi * α + α * hi) / ψ p0, ?_⟩
        filter_upwards [ae_mem_Ioo_mpLaw hα0] with w hw r' hr'
        have hdist : |r' - r| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.1 hr'
        have hr'_mem : r' ∈ Icc (r - δ) (r + δ) := ⟨by linarith [(abs_lt.1 hdist).1], by linarith [(abs_lt.1 hdist).2]⟩
        have hr'_gt1 : 1 < r' := by linarith [hr'_mem.1, min_le_left ((r - 1) / 2) ((hi - r) / 2)]
        have hr'_lt : r' < hi := by linarith [hr'_mem.2, min_le_right ((r - 1) / 2) ((hi - r) / 2)]
        have hlo : ψ p0 ≤ ψ (r', w) := hp0_min ⟨hr'_mem, ⟨hw.1.le, hw.2.le⟩⟩
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hm_pos hlo)]
        refine div_le_div₀ (by
          have hlp : 0 < Ridge.lamPlus α := (Ridge.lamMinus_nonneg α).trans_lt (Ridge.lamMinus_lt_lamPlus hα0)
          positivity) ?_ hm_pos hlo
        have hnum1 : |-(1 / r' ^ 2) * (w - r' * α)| ≤ Ridge.lamPlus α + hi * α := by
          rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / r' ^ 2)]
          have h1 : 1 / r' ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
          have hw_nn : 0 ≤ w := (Ridge.lamMinus_nonneg α).trans hw.1.le
          have h2 : |w - r' * α| ≤ Ridge.lamPlus α + hi * α :=
            (abs_sub w (r' * α)).trans (add_le_add (by rw [abs_of_nonneg hw_nn]; exact hw.2.le)
              (by rw [abs_of_pos (by positivity : 0 < r' * α)]; nlinarith))
          calc 1 / r' ^ 2 * |w - r' * α| ≤ 1 * (Ridge.lamPlus α + hi * α) :=
                mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = Ridge.lamPlus α + hi * α := one_mul _
        have hnum2 : |α * ((1 - r') / r')| ≤ α * hi := by
          rw [abs_mul, abs_of_pos hα0, abs_div, abs_of_pos (by linarith : 0 < r')]
          have h1 : |1 - r'| ≤ hi := by rw [abs_of_neg (by linarith)]; linarith
          have h2 : |1 - r'| / r' ≤ |1 - r'| := div_le_self (abs_nonneg _) hr'_gt1.le
          nlinarith
        exact (abs_sub _ _).trans (add_le_add hnum1 hnum2)
      obtain ⟨B, hB⟩ := hB_bound
      have hint_deriv : HasDerivAt (fun x => ∫ w, log (1 + 2 * ((1 - x) / (2 * x)) * (w - x * α)) ∂(mpLaw α))
          (∫ w, dψ r w ∂(mpLaw α)) r := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r hδ) ?_ ?_ ?_
          hB (integrable_const B) ?_).2
        · filter_upwards [Metric.ball_mem_nhds r hδ] with r' hr'
          have hdist : |r' - r| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.1 hr'
          have hr'_mem : r' ∈ Ico 1 hi :=
            ⟨by linarith [(abs_lt.1 hdist).1, min_le_left ((r - 1) / 2) ((hi - r) / 2)],
             by linarith [(abs_lt.1 hdist).2, min_le_right ((r - 1) / 2) ((hi - r) / 2)]⟩
          exact (integrable_mpLaw_of_continuousOn hα0 (ContinuousOn.log
            (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
            fun w hw => (hpos_r r' hr'_mem w hw).ne')).aestronglyMeasurable
        · exact integrable_mpLaw_of_continuousOn hα0 (ContinuousOn.log
            (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
            fun w hw => (hpos_r r ⟨hr.1.le, hr.2⟩ w hw).ne')
        · exact (integrable_mpLaw_of_continuousOn hα0 (ContinuousOn.div
            ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub continuousOn_const)
            (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
            fun w hw => (hpos_r r ⟨hr.1.le, hr.2⟩ w hw).ne')).aestronglyMeasurable
        · filter_upwards [ae_mem_Ioo_mpLaw hα0] with w hw
          exact hdψ_has w hw
      -- Now evaluate ∫ dψ r w dμ = α * (1 - 1/r)!
      have hdψ_val : ∫ w, dψ r w ∂(mpLaw α) = α * (1 - 1 / r) := by
        have h1 : ∀ w, dψ r w = -(1 / r ^ 2) * ((w - r * α) / (1 + 2 * ((1 - r) / (2 * r)) * (w - r * α))) -
            α * (((1 - r) / r) / (1 + 2 * ((1 - r) / (2 * r)) * (w - r * α))) := fun w => by
          simp only [dψ]; ring
        simp_rw [h1]
        have hi1 : Integrable (fun w => -(1 / r ^ 2) * ((w - r * α) / (1 + 2 * ((1 - r) / (2 * r)) * (w - r * α)))) (mpLaw α) :=
          (integrable_mpLaw_of_continuousOn hα0 (ContinuousOn.div (continuousOn_id.sub continuousOn_const)
            (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
            fun w hw => (hpos_r r ⟨hr.1.le, hr.2⟩ w hw).ne')).const_mul _
        have hi2 : Integrable (fun w => α * (((1 - r) / r) / (1 + 2 * ((1 - r) / (2 * r)) * (w - r * α)))) (mpLaw α) :=
          (integrable_mpLaw_of_continuousOn hα0 (ContinuousOn.div continuousOn_const
            (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
            fun w hw => (hpos_r r ⟨hr.1.le, hr.2⟩ w hw).ne')).const_mul _
        rw [integral_sub hi1 hi2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          lem_mp_first_int hα hr_win hr.1.ne', mul_zero, zero_sub]
        -- Second integral: ∫ ((1-r)/r) / (1 + (1-r)/r * (w - rα)) dμ = ∫ (w - z)⁻¹ dμ = (1 - r) / r
        set z := r * α - r / (1 - r)
        have hrew : ∀ w, ((1 - r) / r) / (1 + 2 * ((1 - r) / (2 * r)) * (w - r * α)) = (w - z)⁻¹ := fun w => by
          simp only [z]; field_simp [hr_pos.ne', (by linarith [hr.1] : 1 - r ≠ 0)]; ring
        simp_rw [hrew]
        have hz_gt : Ridge.lamPlus α < z := by
          rw [Ridge.lamPlus]
          have h3 : (r - 1) * √α < 1 := by
            have : r - 1 < 1 / √α := by rw [one_div]; linarith [hr.2]
            rwa [lt_div_iff₀ (by linarith)] at this
          have h4 : 0 < ((r - 1) * √α - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
          have h5 : z - (√α + 1) ^ 2 = ((r - 1) * √α - 1) ^ 2 / (r - 1) := by
            simp only [z]; field_simp [(by linarith [hr.1] : 1 - r ≠ 0), (by linarith [hr.1] : r - 1 ≠ 0)]
            ring_nf; rw [hsq]; ring
          linarith [div_pos h4 (by linarith [hr.1] : 0 < r - 1)]
        rw [integral_inv_sub_mpLaw_gt hα hz_gt]
        have h1' : z - α - 1 = (r - 1) * α + 1 / (r - 1) := by
          simp only [z]; field_simp [(by linarith [hr.1] : 1 - r ≠ 0), (by linarith [hr.1] : r - 1 ≠ 0)]; ring
        have h2' : (z - α - 1) ^ 2 - 4 * α = (1 / (r - 1) - (r - 1) * α) ^ 2 := by
          rw [h1']; field_simp [(by linarith [hr.1] : r - 1 ≠ 0)]; ring
        have h3' : 0 ≤ 1 / (r - 1) - (r - 1) * α := by
          have hlt : (r - 1) * √α < 1 := by
            have : r - 1 < 1 / √α := by rw [one_div]; linarith [hr.2]
            rwa [lt_div_iff₀ (by linarith)] at this
          have hsq_lt : (r - 1) ^ 2 * α < 1 := by
            have : ((r - 1) * √α) ^ 2 < 1 ^ 2 := sq_lt_sq' (by nlinarith [hr.1]) hlt
            nlinarith [hsq]
          rw [sub_nonneg, le_div_iff₀ (by linarith [hr.1])]; nlinarith
        rw [h2', sqrt_sq h3']
        have hden : 1 / (r - 1) - (r - 1) * α + z + 1 - α = 2 * r / (r - 1) := by
          have hden' : 1 / (r - 1) - (r - 1) * α + z + 1 - α = 2 * (1 / (r - 1)) + 2 := by linarith [h1']
          rw [hden']; field_simp [(by linarith [hr.1] : r - 1 ≠ 0)]; ring
        rw [hden]; field_simp [hr_pos.ne', (by linarith [hr.1] : r - 1 ≠ 0)]
      have hI_deriv : HasDerivAt (Irate α) (α / 2 * (1 - 1 / r)) r := by
        have h1 := (((hasDerivAt_id r).sub_const 1).fun_sub (hasDerivAt_log hr_pos.ne')).const_mul (α / 2)
        rw [show Irate α = fun y => α / 2 * (id y - 1 - log y) from rfl,
          show α / 2 * (1 - 1 / r) = α / 2 * (1 - r⁻¹) by rw [one_div]]
        exact h1
      have hcomp := (hint_deriv.const_mul (1 / 2)).sub hI_deriv
      rw [hdψ_val] at hcomp
      convert hcomp using 1; ring
    have hg_eq : g s = g 1 := by
      have hsub_co : Icc 1 s ⊆ Ico 1 hi := fun r hr => ⟨hr.1, hr.2.trans_lt hs_hi⟩
      have hsub_oo : Ioo 1 s ⊆ Ioo 1 hi := fun r hr => ⟨hr.1, hr.2.trans hs_hi⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hgt (hg_cont.mono hsub_co)
        (fun r hr => hg_deriv r (hsub_oo hr))
      have hsub0 : g s - g 1 = 0 := by
        have h1 : (g s - g 1) / (s - 1) = 0 := hslope.symm
        exact (div_eq_zero_iff.1 h1).resolve_right (sub_ne_zero.2 hgt.ne')
      linarith
    have hg1 : g 1 = 0 := by
      simp [g, Irate]
    have hgs : g s = 0 := hg_eq.trans hg1
    simp only [g] at hgs
    linarith

/-- The lower-tail rate of `|Y|²/n`, `Y = √B h⁽⁰⁾ + √(1−B) h⁽¹⁾` (per `n`):
`I_h(s;B) = sup_{t ≥ 0} [−ts + tB/(1 + 2t(1−B)) + ½ log(1 + 2t(1−B))]`. -/
def Ih (s B : ℝ) : ℝ :=
  sSup ((fun t => -t * s + t * B / (1 + 2 * t * (1 - B)) + (1 / 2) * log (1 + 2 * t * (1 - B))) '' Ici 0)

/-- `D(B) = B/(2(1−B)) + ½ log(1 − B)`. -/
def Dcost (B : ℝ) : ℝ := B / (2 * (1 - B)) + (1 / 2) * log (1 - B)

/-- `K(s;B) = α I_h(s;B) − D(B)`. -/
def Kroot (α s B : ℝ) : ℝ := α * Ih s B - Dcost B

/-- `u_s = min(u_e, 1/s − 1)`. -/
def us (α s : ℝ) : ℝ := min (ue α) (1 / s - 1)

/-- `c_s = αu_s(s − z(u_s))`. -/
def cs (α s : ℝ) : ℝ := α * us α s * (s - zu α (us α s))

/-! ### `lem:rootrep` and `thm:twophase` (`sec:condensation`) -/

private def aU (α u : ℝ) : ℝ := α * (log (1 + u) - u / (1 + u))
private def cU (α s u : ℝ) : ℝ := 1 + α * u * s - α * u / (1 + u)
private def kUQ (α s u q : ℝ) : ℝ := (1 / 2) * (aU α u + 1 + log q - q * cU α s u)
private def PhiU (α s u : ℝ) : ℝ := (1 / 2) * (aU α u - log (cU α s u))

private lemma aU_nonneg {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u) : 0 ≤ aU α u := by
  rw [aU]
  have h1u : 0 < 1 + u := by linarith
  have hlog : log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.2 h1u)
  rw [log_inv] at hlog
  have hsub : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u.ne']; ring
  exact mul_nonneg hα.le (by linarith)

private lemma cU_eq_mul_sub {α s u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    cU α s u = α * u * (s - zu α u) := by
  rw [cU, zu]; field_simp [hα.ne', hu.ne', (by linarith : 1 + u ≠ 0)]; ring

private lemma cU_eq_gordon_add_sq {α s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    cU α s u = 1 - α * (1 - √s) ^ 2 + α * (√s * (1 + u) - 1) ^ 2 / (1 + u) := by
  have hsq : √s ^ 2 = s := sq_sqrt hs
  rw [cU]; field_simp [(by linarith : 1 + u ≠ 0)]
  ring_nf; rw [hsq]

private lemma cU_pos {α s u : ℝ} (hα : 1 < α) (hs : s ∈ Ioo (wm α) 1) (hu : 0 ≤ u) :
    0 < cU α s u := by
  have hα0 : 0 < α := by linarith
  have hs_pos : 0 < s := (wm_pos hα).trans hs.1
  have h1 : 0 < 1 - α * (1 - √s) ^ 2 := by
    have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
    have hsqα : √α ^ 2 = α := sq_sqrt hα0.le
    have hlt1 : √s < 1 := by rw [← sqrt_one]; exact sqrt_lt_sqrt hs_pos.le hs.2
    have hlo : 1 - (√α)⁻¹ < √s := by
      have hnn : 0 ≤ 1 - (√α)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hsα]
      have hwm' : wm α = (1 - (√α)⁻¹) ^ 2 := by rw [wm, rpow_neg_half hα0]
      have hlt := sqrt_lt_sqrt (sq_nonneg _) (hwm' ▸ hs.1)
      rwa [sqrt_sq hnn] at hlt
    have h2 : 1 - √s < 1 / √α := by rw [one_div]; linarith
    have h3 : (1 - √s) ^ 2 < (1 / √α) ^ 2 := sq_lt_sq' (by linarith [div_pos one_pos (by linarith : 0 < √α)]) h2
    rw [div_pow, one_pow, hsqα] at h3
    have := mul_lt_mul_of_pos_left h3 hα0
    rw [mul_one_div_cancel hα0.ne'] at this
    linarith
  rw [cU_eq_gordon_add_sq hs_pos.le hu]
  have hterm : 0 ≤ α * (√s * (1 + u) - 1) ^ 2 / (1 + u) := by positivity
  linarith

private lemma PhiU_eq_Au {α s u : ℝ} (hα : 1 < α) (hs : s ∈ Ioo (wm α) 1) (hu : 0 < u) :
    PhiU α s u = (1 / 2) * (Au α u - log (s - zu α u)) := by
  have hα0 : 0 < α := by linarith
  have hcpos : 0 < cU α s u := cU_pos hα hs hu.le
  rw [cU_eq_mul_sub hα0 hu] at hcpos
  rw [PhiU, cU_eq_mul_sub hα0 hu]
  have hsz : 0 < s - zu α u := (mul_pos_iff_of_pos_left (by positivity : 0 < α * u)).1 hcpos
  rw [log_mul (by positivity) hsz.ne', aU, Au]
  ring

private lemma kUQ_le_PhiU {α s u q : ℝ} (hα : 1 < α) (hs : s ∈ Ioo (wm α) 1) (hu : 0 ≤ u) (hq : 0 < q) :
    kUQ α s u q ≤ PhiU α s u := by
  have hc : 0 < cU α s u := cU_pos hα hs hu
  have hlog : log (q * cU α s u) ≤ q * cU α s u - 1 := log_le_sub_one_of_pos (mul_pos hq hc)
  rw [log_mul hq.ne' hc.ne'] at hlog
  rw [kUQ, PhiU]; linarith

private lemma kUQ_eq_PhiU {α s u : ℝ} (hα : 1 < α) (hs : s ∈ Ioo (wm α) 1) (hu : 0 ≤ u) :
    kUQ α s u (1 / cU α s u) = PhiU α s u := by
  have hc : 0 < cU α s u := cU_pos hα hs hu
  rw [kUQ, PhiU, one_div (cU α s u), log_inv, inv_mul_cancel₀ hc.ne']; ring

private lemma kUQ_le_one_of_gt {α s u q : ℝ} (hq : 1 ≤ q) (hc : 1 ≤ cU α s u) :
    kUQ α s u q ≤ kUQ α s u 1 := by
  have hq0 : 0 < q := by linarith
  have hlog : log q ≤ q - 1 := log_le_sub_one_of_pos hq0
  have hmul : q - 1 ≤ (q - 1) * cU α s u := le_mul_of_one_le_right (by linarith) hc
  rw [kUQ, kUQ, log_one, one_mul]; linarith

private lemma kUQ_one_le_Irate {α s u : ℝ} (hα : 0 < α) (hs : 0 < s) (hu : 0 ≤ u) :
    kUQ α s u 1 ≤ Irate α s := by
  have h1u : 0 < 1 + u := by linarith
  have hlog : log (s * (1 + u)) ≤ s * (1 + u) - 1 := log_le_sub_one_of_pos (mul_pos hs h1u)
  rw [log_mul hs.ne' h1u.ne'] at hlog
  have h1 : kUQ α s u 1 = α / 2 * (log (1 + u) - u * s) := by
    rw [kUQ, aU, cU, log_one]; ring
  rw [h1, Irate]
  nlinarith

private lemma hasDerivAt_PhiU {α s u : ℝ} (hα : 1 < α) (hs : s ∈ Ioo (wm α) 1) (hu : 0 < u) :
    HasDerivAt (PhiU α s) ((1 / (α * u ^ 2) - 1 / (1 + u) ^ 2) * (1 - cU α s u) / (2 * (s - zu α u))) u := by
  have hα0 : 0 < α := by linarith
  have hcpos : 0 < cU α s u := cU_pos hα hs hu.le
  have hsz : 0 < s - zu α u := by
    rw [cU_eq_mul_sub hα0 hu] at hcpos
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < α * u)).1 hcpos
  have h1 : HasDerivAt (fun t => (1 / 2) * (Au α t - log (s - zu α t)))
      ((1 / 2) * (-α * u * (1 / (α * u ^ 2) - 1 / (1 + u) ^ 2) -
        (-(1 / (α * u ^ 2) - 1 / (1 + u) ^ 2)) / (s - zu α u))) u := by
    have hd1 := hasDerivAt_Au hα0 hu
    have hd2 := ((hasDerivAt_zu hα0 hu).const_sub s).log hsz.ne'
    exact (hd1.fun_sub hd2).const_mul (1 / 2)
  have hev : PhiU α s =ᶠ[𝓝 u] fun t => (1 / 2) * (Au α t - log (s - zu α t)) := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    exact PhiU_eq_Au hα hs (mem_Ioi.1 ht)
  have h2 := h1.congr_of_eventuallyEq hev
  rw [show (1 / (α * u ^ 2) - 1 / (1 + u) ^ 2) * (1 - cU α s u) / (2 * (s - zu α u)) =
      (1 / 2) * (-α * u * (1 / (α * u ^ 2) - 1 / (1 + u) ^ 2) -
        (-(1 / (α * u ^ 2) - 1 / (1 + u) ^ 2)) / (s - zu α u)) by
    rw [cU_eq_mul_sub hα0 hu]; field_simp [hsz.ne']; ring]
  exact h2

private lemma continuousOn_PhiU {α s : ℝ} (hα : 1 < α) (hs : s ∈ Ioo (wm α) 1) :
    ContinuousOn (PhiU α s) (Ici 0) := by
  have h1 : ContinuousOn (aU α) (Ici 0) :=
    continuousOn_const.mul ((ContinuousOn.log (continuousOn_const.add continuousOn_id)
      fun u hu => show (1 : ℝ) + u ≠ 0 by have := mem_Ici.1 hu; linarith).sub
      (continuousOn_id.div (continuousOn_const.add continuousOn_id)
        fun u hu => show (1 : ℝ) + u ≠ 0 by have := mem_Ici.1 hu; linarith))
  have h2 : ContinuousOn (cU α s) (Ici 0) :=
    (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).sub
      ((continuousOn_const.mul continuousOn_id).div (continuousOn_const.add continuousOn_id)
        fun u hu => show (1 : ℝ) + u ≠ 0 by have := mem_Ici.1 hu; linarith)
  exact continuousOn_const.mul (h1.sub (h2.log fun u hu => (cU_pos hα hs (mem_Ici.1 hu)).ne'))

private lemma PhiU_le_us {α s u : ℝ} (hα : 1 < α) (hs : s ∈ Ioo (wm α) 1) (hu0 : 0 ≤ u)
    (hu_le : u ≤ 1 / s - 1) : PhiU α s u ≤ PhiU α s (us α s) := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsq : √α ^ 2 = α := sq_sqrt hα0.le
  have hs_pos : 0 < s := (wm_pos hα).trans hs.1
  have h1s_pos : 0 < 1 / s - 1 := by rw [sub_pos, one_lt_div hs_pos]; exact hs.2
  have hus_pos : 0 < us α s := lt_min (ue_pos hα) h1s_pos
  have hcont := continuousOn_PhiU hα hs
  have hderiv_sign : ∀ t > 0, (0 < 1 / (α * t ^ 2) - 1 / (1 + t) ^ 2 ↔ t < ue α) := fun t ht => by
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, ue, lt_div_iff₀ (by linarith)]
    constructor
    · intro h
      have h1 : √α * t < 1 + t := by
        have hlt := sqrt_lt_sqrt (by positivity) h
        rw [sqrt_mul hα0.le, sqrt_sq ht.le, sqrt_sq (by linarith : 0 ≤ 1 + t)] at hlt
        exact hlt
      linarith
    · intro h
      have h1 : √α * t < 1 + t := by linarith
      have h2 := sq_lt_sq' (by nlinarith [ht]) h1
      nlinarith [hsq]
  have hmono_left : MonotoneOn (PhiU α s) (Icc 0 (us α s)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (us α s))
      (hcont.mono fun x hx => hx.1)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hasDerivAt_PhiU hα hs hx.1).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hasDerivAt_PhiU hα hs hx.1).deriv]
        have hx_ue : x < ue α := hx.2.trans_le (min_le_left _ _)
        have hx_1s : x ≤ 1 / s - 1 := hx.2.le.trans (min_le_right _ _)
        have hz' : 0 < 1 / (α * x ^ 2) - 1 / (1 + x) ^ 2 := (hderiv_sign x hx.1).2 hx_ue
        have hc : cU α s x ≤ 1 := by
          rw [cU]; have h1 : s * (1 + x) ≤ 1 := by
            rw [le_sub_iff_add_le, le_div_iff₀ hs_pos] at hx_1s; linarith
          have h2 : α * x * s * (1 + x) ≤ α * x := by nlinarith [mul_pos hα0 hx.1]
          have h3 : α * x * s ≤ α * x / (1 + x) := (le_div_iff₀ (by linarith [hx.1])).2 h2
          linarith
        have hsz : 0 < s - zu α x := by
          have := cU_pos hα hs hx.1.le
          rw [cU_eq_mul_sub hα0 hx.1] at this
          exact (mul_pos_iff_of_pos_left (mul_pos hα0 hx.1)).1 this
        exact div_nonneg (mul_nonneg hz'.le (by linarith)) (by linarith))
  have hanti_right : AntitoneOn (PhiU α s) (Icc (us α s) (1 / s - 1)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (us α s) (1 / s - 1))
      (hcont.mono fun x hx => hus_pos.le.trans hx.1)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hasDerivAt_PhiU hα hs (hus_pos.trans hx.1)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        have hx0 : 0 < x := hus_pos.trans hx.1
        rw [(hasDerivAt_PhiU hα hs hx0).deriv]
        have hue_lt : ue α < x := by
          have : us α s = ue α := by
            by_contra hne
            have : us α s = 1 / s - 1 := min_eq_right (le_of_not_ge fun h => hne (min_eq_left h))
            linarith [hx.1, hx.2]
          linarith [hx.1]
        have hz' : 1 / (α * x ^ 2) - 1 / (1 + x) ^ 2 ≤ 0 := by
          by_contra hpos
          have := (hderiv_sign x hx0).1 (not_le.1 hpos)
          linarith
        have hc : cU α s x ≤ 1 := by
          rw [cU]; have h1 : s * (1 + x) ≤ 1 := by
            have hx_1s : x ≤ 1 / s - 1 := hx.2.le
            rw [le_sub_iff_add_le, le_div_iff₀ hs_pos] at hx_1s; linarith
          have h2 : α * x * s * (1 + x) ≤ α * x := by nlinarith [mul_pos hα0 hx0]
          have h3 : α * x * s ≤ α * x / (1 + x) := (le_div_iff₀ (by linarith [hx0])).2 h2
          linarith
        have hsz : 0 < s - zu α x := by
          have := cU_pos hα hs hx0.le
          rw [cU_eq_mul_sub hα0 hx0] at this
          exact (mul_pos_iff_of_pos_left (mul_pos hα0 hx0)).1 this
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hz' (by linarith)) (by linarith))
  rcases le_total u (us α s) with hle | hge
  · exact hmono_left ⟨hu0, hle⟩ ⟨hus_pos.le, le_rfl⟩ hle
  · exact hanti_right ⟨le_rfl, min_le_right _ _⟩ ⟨hge, hu_le⟩ hge

private lemma PhiU_le_us_Icc_ue {α s u : ℝ} (hα : 1 < α) (hs : s ∈ Ioo (wm α) 1) (hu0 : 0 ≤ u)
    (hu_le : u ≤ ue α) : PhiU α s u ≤ PhiU α s (us α s) := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsq : √α ^ 2 = α := sq_sqrt hα0.le
  have hs_pos : 0 < s := (wm_pos hα).trans hs.1
  have h1s_pos : 0 < 1 / s - 1 := by rw [sub_pos, one_lt_div hs_pos]; exact hs.2
  have hus_pos : 0 < us α s := lt_min (ue_pos hα) h1s_pos
  rcases le_total u (1 / s - 1) with hle | hge
  · exact PhiU_le_us hα hs hu0 hle
  · have hcont := continuousOn_PhiU hα hs
    have hanti : AntitoneOn (PhiU α s) (Icc (1 / s - 1) (ue α)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / s - 1) (ue α))
        (hcont.mono fun x hx => h1s_pos.le.trans hx.1)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hasDerivAt_PhiU hα hs (h1s_pos.trans hx.1)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          have hx0 : 0 < x := h1s_pos.trans hx.1
          rw [(hasDerivAt_PhiU hα hs hx0).deriv]
          have hz' : 0 < 1 / (α * x ^ 2) - 1 / (1 + x) ^ 2 := by
            have hlt : √α * x < 1 + x := by
              have : x < 1 / (√α - 1) := hx.2
              rw [lt_div_iff₀ (by linarith)] at this; linarith
            have hsq_lt : α * x ^ 2 < (1 + x) ^ 2 := by
              have := sq_lt_sq' (by nlinarith [hx0]) hlt; nlinarith [hsq]
            rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
          have hc : 1 ≤ cU α s x := by
            rw [cU]; have h1 : 1 ≤ s * (1 + x) := by
              have hx_ge : 1 / s - 1 ≤ x := hx.1.le
              rw [sub_le_iff_le_add, div_le_iff₀ hs_pos] at hx_ge; linarith
            have h2 : α * x ≤ α * x * s * (1 + x) := by nlinarith [mul_pos hα0 hx0]
            have h3 : α * x / (1 + x) ≤ α * x * s := (div_le_iff₀ (by linarith [hx0])).2 h2
            linarith
          have hsz : 0 < s - zu α x := by
            have := cU_pos hα hs hx0.le
            rw [cU_eq_mul_sub hα0 hx0] at this
            exact (mul_pos_iff_of_pos_left (mul_pos hα0 hx0)).1 this
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz'.le (by linarith)) (by linarith))
    have hus_eq : us α s = 1 / s - 1 := min_eq_right (hge.trans hu_le)
    rw [hus_eq]
    exact hanti ⟨le_rfl, hge.trans hu_le⟩ ⟨hge, hu_le⟩ hge

private lemma Kroot_eq_sSup_kUQ {α s B : ℝ} (hα : 1 < α) (hs : s ∈ Ioo (wm α) 1) (hB : B ∈ Ico (0 : ℝ) 1) :
    Kroot α s B = sSup ((fun u => kUQ α s u (1 / (1 - B))) '' Ici 0) := by
  have hα0 : 0 < α := by linarith
  have hs_pos : 0 < s := (wm_pos hα).trans hs.1
  have h1B : 0 < 1 - B := by linarith [hB.2]
  set q := 1 / (1 - B)
  have hq : 1 ≤ q := (one_le_div h1B).2 (by linarith [hB.1])
  have hq0 : 0 < q := by linarith
  have hfun : ∀ t : ℝ, 0 ≤ t →
      α * (-t * s + t * B / (1 + 2 * t * (1 - B)) + (1 / 2) * log (1 + 2 * t * (1 - B))) - Dcost B =
      kUQ α s (2 * t * (1 - B)) q := fun t _ => by
    rw [Dcost, kUQ, aU, cU]
    have hlogq : log q = -log (1 - B) := by simp only [q, one_div, log_inv]
    rw [hlogq]
    simp only [q]
    have h1u : 1 + 2 * t * (1 - B) ≠ 0 := by
      have : 0 ≤ 2 * t * (1 - B) := by positivity
      linarith
    field_simp [h1B.ne', h1u]; ring
  -- Express Kroot α s B = α * sSup S - Dcost B = sSup ((fun y => α * y - Dcost B) '' S)
  set fI : ℝ → ℝ := fun t => -t * s + t * B / (1 + 2 * t * (1 - B)) + (1 / 2) * log (1 + 2 * t * (1 - B))
  have hne : (fI '' Ici 0).Nonempty := ⟨fI 0, ⟨0, Set.self_mem_Ici, rfl⟩⟩
  have hbdd_k : BddAbove ((fun u => kUQ α s u q) '' Ici 0) := by
    refine ⟨PhiU α s (us α s), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    by_cases hcu : cU α s u ≤ 1
    · have hu_le : u ≤ 1 / s - 1 := by
        by_cases hu0 : u = 0
        · subst hu0; rw [sub_nonneg, one_le_div hs_pos]; exact hs.2.le
        · have hup : 0 < u := lt_of_le_of_ne (mem_Ici.1 hu) (Ne.symm hu0)
          rw [cU] at hcu
          have h1 : α * u * s ≤ α * u / (1 + u) := by linarith
          rw [le_div_iff₀ (by linarith)] at h1
          have h2 : s * (1 + u) ≤ 1 := by nlinarith [mul_pos hα0 hup]
          rw [le_sub_iff_add_le, le_div_iff₀ hs_pos]; linarith
      exact (kUQ_le_PhiU hα hs (mem_Ici.1 hu) hq0).trans (PhiU_le_us hα hs (mem_Ici.1 hu) hu_le)
    · have h1 : kUQ α s u q ≤ kUQ α s u 1 := kUQ_le_one_of_gt hq (le_of_not_ge hcu)
      have h2 : kUQ α s u 1 ≤ Irate α s := kUQ_one_le_Irate hα0 hs_pos (mem_Ici.1 hu)
      have h1s_pos : 0 < 1 / s - 1 := by rw [sub_pos, one_lt_div hs_pos]; exact hs.2
      have h3 : Irate α s = PhiU α s (1 / s - 1) := by
        have hc1 : cU α s (1 / s - 1) = 1 := by rw [cU]; field_simp [hs_pos.ne']; ring
        rw [PhiU, hc1, log_one, sub_zero, aU, Irate]
        have h1u : 1 + (1 / s - 1) = s⁻¹ := by field_simp [hs_pos.ne']; ring
        have hu1u : (1 / s - 1) / (1 + (1 / s - 1)) = 1 - s := by field_simp [hs_pos.ne']; ring
        rw [hu1u, h1u, log_inv]; ring
      exact (h1.trans h2).trans (h3 ▸ PhiU_le_us hα hs h1s_pos.le le_rfl)
  have himg : (fun y => α * y - Dcost B) '' (fI '' Ici 0) = (fun u => kUQ α s u q) '' Ici 0 := by
    ext v; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨2 * t * (1 - B), mem_Ici.2 (by have := mem_Ici.1 ht; positivity), (hfun t (mem_Ici.1 ht)).symm⟩
    · rintro ⟨u, hu, rfl⟩
      set t := u / (2 * (1 - B))
      have ht : 0 ≤ t := div_nonneg (mem_Ici.1 hu) (by positivity)
      have h2t : 2 * t * (1 - B) = u := by simp only [t]; field_simp [h1B.ne']
      exact ⟨fI t, ⟨t, ht, rfl⟩, by dsimp only [fI]; rw [hfun t ht, h2t]⟩
  have hbdd_fI : BddAbove (fI '' Ici 0) := by
    obtain ⟨M, hM⟩ := hbdd_k
    refine ⟨(M + Dcost B) / α, ?_⟩
    rintro y hy
    have hmem : α * y - Dcost B ∈ (fun u => kUQ α s u q) '' Ici 0 := himg ▸ ⟨y, hy, rfl⟩
    have hle : α * y - Dcost B ≤ M := hM hmem
    rw [le_div_iff₀ hα0]; linarith
  have hmono : Monotone fun y : ℝ => α * y - Dcost B := fun x y hxy => by nlinarith
  have hcont : Continuous fun y : ℝ => α * y - Dcost B := (continuous_const.mul continuous_id).sub continuous_const
  rw [Kroot, Ih, ← himg]
  exact hmono.map_csSup_of_continuousAt hcont.continuousAt hne hbdd_fI

/-- **`lem:rootrep`** (root representation of the quenched rate). For `s ∈ (w'₋, 1)`: `0 < c_s ≤ 1`,
`sup_{B ∈ [0,1)} K(s;B) = K(s; 1 − c_s) = I_q(s) = ½[𝖠(u_s) − log(s − z(u_s))]`; the maximiser is `0` exactly in the
window; and `I_q(s) ≥ −½ log(1 − α(1 − √s)²)`. `K(s; 0) = I(s)`. -/
theorem lem_rootrep {α s : ℝ} (hα : 1 < α) (hs : s ∈ Ioo (wm α) 1) :
    0 < cs α s ∧ cs α s ≤ 1 ∧
      IsGreatest (Kroot α s '' Ico 0 1) (Kroot α s (1 - cs α s)) ∧
      Kroot α s (1 - cs α s) = Iq α s ∧
      Iq α s = (1 / 2) * (Au α (us α s) - log (s - zu α (us α s))) ∧
      (1 - cs α s = 0 ↔ 1 - α ^ (-(1 / 2 : ℝ)) ≤ s) ∧
      -(1 / 2) * log (1 - α * (1 - √s) ^ 2) ≤ Iq α s ∧
      Kroot α s 0 = Irate α s := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsqα : √α ^ 2 = α := sq_sqrt hα0.le
  have hs_pos : 0 < s := (wm_pos hα).trans hs.1
  have h1s_pos : 0 < 1 / s - 1 := by rw [sub_pos, one_lt_div hs_pos]; exact hs.2
  have hus_pos : 0 < us α s := lt_min (ue_pos hα) h1s_pos
  have hcs_eq : cs α s = cU α s (us α s) := (cU_eq_mul_sub hα0 hus_pos).symm
  have hcs_pos : 0 < cs α s := hcs_eq ▸ cU_pos hα hs hus_pos.le
  have hcs_le : cs α s ≤ 1 := by
    rw [hcs_eq, cU]
    have hu_le : us α s ≤ 1 / s - 1 := min_le_right _ _
    rw [le_sub_iff_add_le, le_div_iff₀ hs_pos] at hu_le
    have h1 : α * us α s * s * (1 + us α s) ≤ α * us α s := by nlinarith [mul_pos hα0 hus_pos]
    have h2 : α * us α s * s ≤ α * us α s / (1 + us α s) := (le_div_iff₀ (by linarith)).2 h1
    linarith
  have hBstar_mem : 1 - cs α s ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hK_le_Phi : ∀ B ∈ Ico (0 : ℝ) 1, Kroot α s B ≤ PhiU α s (us α s) := fun B hB => by
    rw [Kroot_eq_sSup_kUQ hα hs hB]
    have h1B : 0 < 1 - B := by linarith [hB.2]
    have hq : 1 ≤ 1 / (1 - B) := (one_le_div h1B).2 (by linarith [hB.1])
    have hq0 : 0 < 1 / (1 - B) := by linarith
    refine csSup_le ⟨kUQ α s 0 (1 / (1 - B)), 0, Set.self_mem_Ici, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases hcu : cU α s u ≤ 1
    · have hu_le : u ≤ 1 / s - 1 := by
        by_cases hu0 : u = 0
        · subst hu0; exact h1s_pos.le
        · have hup : 0 < u := lt_of_le_of_ne (mem_Ici.1 hu) (Ne.symm hu0)
          rw [cU] at hcu
          have h1 : α * u * s ≤ α * u / (1 + u) := by linarith
          rw [le_div_iff₀ (by linarith)] at h1
          have h2 : s * (1 + u) ≤ 1 := by nlinarith [mul_pos hα0 hup]
          rw [le_sub_iff_add_le, le_div_iff₀ hs_pos]; linarith
      exact (kUQ_le_PhiU hα hs (mem_Ici.1 hu) hq0).trans (PhiU_le_us hα hs (mem_Ici.1 hu) hu_le)
    · have h1 := kUQ_le_one_of_gt hq (le_of_not_ge hcu)
      have h2 := kUQ_one_le_Irate hα0 hs_pos (mem_Ici.1 hu)
      have h3 : Irate α s = PhiU α s (1 / s - 1) := by
        have hc1 : cU α s (1 / s - 1) = 1 := by rw [cU]; field_simp [hs_pos.ne']; ring
        rw [PhiU, hc1, log_one, sub_zero, aU, Irate]
        have h1u : 1 + (1 / s - 1) = s⁻¹ := by field_simp [hs_pos.ne']; ring
        have hu1u : (1 / s - 1) / (1 + (1 / s - 1)) = 1 - s := by field_simp [hs_pos.ne']; ring
        rw [hu1u, h1u, log_inv]; ring
      exact (h1.trans h2).trans (h3 ▸ PhiU_le_us hα hs h1s_pos.le le_rfl)
  have hK_star : Kroot α s (1 - cs α s) = PhiU α s (us α s) := by
    refine le_antisymm (hK_le_Phi _ hBstar_mem) ?_
    rw [Kroot_eq_sSup_kUQ hα hs hBstar_mem]
    have hsub : 1 - (1 - cs α s) = cU α s (us α s) := by rw [← hcs_eq]; ring
    rw [hsub]
    have hbdd : BddAbove ((fun u => kUQ α s u (1 / cU α s (us α s))) '' Ici 0) := by
      refine ⟨PhiU α s (us α s), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hq : 1 ≤ 1 / cU α s (us α s) := (one_le_div (hcs_eq ▸ hcs_pos)).2 (hcs_eq ▸ hcs_le)
      have hq0 : 0 < 1 / cU α s (us α s) := by linarith
      by_cases hcu : cU α s u ≤ 1
      · have hu_le : u ≤ 1 / s - 1 := by
          by_cases hu0 : u = 0
          · subst hu0; exact h1s_pos.le
          · have hup : 0 < u := lt_of_le_of_ne (mem_Ici.1 hu) (Ne.symm hu0)
            rw [cU] at hcu
            have h1 : α * u * s ≤ α * u / (1 + u) := by linarith
            rw [le_div_iff₀ (by linarith)] at h1
            have h2 : s * (1 + u) ≤ 1 := by nlinarith [mul_pos hα0 hup]
            rw [le_sub_iff_add_le, le_div_iff₀ hs_pos]; linarith
        exact (kUQ_le_PhiU hα hs (mem_Ici.1 hu) hq0).trans (PhiU_le_us hα hs (mem_Ici.1 hu) hu_le)
      · have h1 := kUQ_le_one_of_gt hq (le_of_not_ge hcu)
        have h2 := kUQ_one_le_Irate hα0 hs_pos (mem_Ici.1 hu)
        have h3 : Irate α s = PhiU α s (1 / s - 1) := by
          have hc1 : cU α s (1 / s - 1) = 1 := by rw [cU]; field_simp [hs_pos.ne']; ring
          rw [PhiU, hc1, log_one, sub_zero, aU, Irate]
          have h1u : 1 + (1 / s - 1) = s⁻¹ := by field_simp [hs_pos.ne']; ring
          have hu1u : (1 / s - 1) / (1 + (1 / s - 1)) = 1 - s := by field_simp [hs_pos.ne']; ring
          rw [hu1u, h1u, log_inv]; ring
        exact (h1.trans h2).trans (h3 ▸ PhiU_le_us hα hs h1s_pos.le le_rfl)
    calc PhiU α s (us α s) = kUQ α s (us α s) (1 / cU α s (us α s)) := (kUQ_eq_PhiU hα hs hus_pos.le).symm
      _ ≤ sSup ((fun u => kUQ α s u (1 / cU α s (us α s))) '' Ici 0) :=
          le_csSup hbdd ⟨us α s, hus_pos.le, rfl⟩
  have hIq_eq : Iq α s = PhiU α s (us α s) := by
    have : IsProbabilityMeasure (mpLaw' α) := isProbabilityMeasure_mpLaw' hα
    have hT : Tset α s = Ico 0 (1 / (2 * (s - wm α))) := by simp [Tset, hs.2.le]
    set J : ℝ → ℝ := fun t => (1 / 2) * ∫ w, log (1 + 2 * t * (w - s)) ∂(mpLaw' α)
    have hJ0 : J 0 = 0 := by simp [J]
    have hJ_pos : ∀ t ∈ Ioo 0 (1 / (2 * (s - wm α))), ∃ u ∈ Ioo 0 (ue α), J t = PhiU α s u := by
      intro t ht
      have ht0 : 0 < t := ht.1
      set z := s - 1 / (2 * t)
      have hz_lt : z < wm α := by
        have h1 : t * (2 * (s - wm α)) < 1 := (lt_div_iff₀ (by linarith [hs.1] : 0 < 2 * (s - wm α))).1 ht.2
        have h2 : s - wm α < 1 / (2 * t) := (lt_div_iff₀ (by linarith : 0 < 2 * t)).2 (by linarith)
        simp only [z]; linarith
      have hz_mem : z ∈ Iic (wm α) := hz_lt.le
      rw [← (lem_mpinv hα).2.1] at hz_mem
      obtain ⟨u, hu, hzu⟩ := hz_mem
      have hu_lt : u < ue α := lt_of_le_of_ne hu.2 fun heq => by rw [heq, zu_ue hα] at hzu; linarith
      refine ⟨u, ⟨hu.1, hu_lt⟩, ?_⟩
      have hL := (lem_mpinv hα).2.2 u hu |>.2
      rw [hzu] at hL
      have hsz : 0 < s - z := by simp only [z]; linarith [div_pos one_pos (by linarith : 0 < 2 * t)]
      have hlog_eq : ∀ᵐ w ∂(mpLaw' α), log (1 + 2 * t * (w - s)) = log (w - z) - log (s - z) := by
        filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
        have hwz : 0 < w - z := by linarith [hw.1, hz_lt]
        have hfac : 1 + 2 * t * (w - s) = (w - z) / (s - z) := by
          simp only [z]; field_simp [ht0.ne']; ring
        rw [hfac, log_div hwz.ne' hsz.ne']
      have hint_w : Integrable (fun w => log (w - z)) (mpLaw' α) :=
        integrable_mpLaw'_of_continuousOn hα0 (ContinuousOn.log (continuousOn_id.sub continuousOn_const)
          fun w hw => (sub_pos.2 (hz_lt.trans_le hw.1)).ne')
      have hJ_val : J t = (1 / 2) * (mpL α z - log (s - z)) := by
        rw [show J t = (1 / 2) * ∫ w, log (1 + 2 * t * (w - s)) ∂(mpLaw' α) from rfl,
          integral_congr_ae hlog_eq, integral_sub hint_w (integrable_const _), integral_const]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mpL]
      rw [hJ_val, hL, ← hzu, PhiU_eq_Au hα hs hu.1]
    have hPhi_mem : ∀ u ∈ Ioo 0 (ue α), PhiU α s u ∈ J '' Tset α s := by
      intro u hu
      have hzu_lt : zu α u < wm α := zu_lt_wm_of_mem_Ioo hα hu
      have hsz : 0 < s - zu α u := by linarith [hs.1, hzu_lt]
      set t := 1 / (2 * (s - zu α u))
      have ht_mem : t ∈ Ioo 0 (1 / (2 * (s - wm α))) := by
        refine ⟨div_pos one_pos (by linarith), ?_⟩
        exact one_div_lt_one_div_of_lt (by linarith [hs.1]) (by linarith)
      have hL := (lem_mpinv hα).2.2 u ⟨hu.1, hu.2.le⟩ |>.2
      have hlog_eq : ∀ᵐ w ∂(mpLaw' α), log (1 + 2 * t * (w - s)) = log (w - zu α u) - log (s - zu α u) := by
        filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
        have hwz : 0 < w - zu α u := by linarith [hw.1, hzu_lt]
        have hfac : 1 + 2 * t * (w - s) = (w - zu α u) / (s - zu α u) := by
          simp only [t]; field_simp [hsz.ne']; ring
        rw [hfac, log_div hwz.ne' hsz.ne']
      have hint_w : Integrable (fun w => log (w - zu α u)) (mpLaw' α) :=
        integrable_mpLaw'_of_continuousOn hα0 (ContinuousOn.log (continuousOn_id.sub continuousOn_const)
          fun w hw => (sub_pos.2 (hzu_lt.trans_le hw.1)).ne')
      have hJt : J t = PhiU α s u := by
        rw [show J t = (1 / 2) * ∫ w, log (1 + 2 * t * (w - s)) ∂(mpLaw' α) from rfl,
          integral_congr_ae hlog_eq, integral_sub hint_w (integrable_const _), integral_const]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        change (1 / 2) * (mpL α (zu α u) - log (s - zu α u)) = PhiU α s u
        rw [hL, PhiU_eq_Au hα hs hu.1]
      exact ⟨t, by rw [hT]; exact ⟨ht_mem.1.le, ht_mem.2⟩, hJt⟩
    have hJ_le : ∀ t ∈ Tset α s, J t ≤ PhiU α s (us α s) := by
      intro t ht
      rw [hT] at ht
      by_cases ht0 : t = 0
      · subst ht0; rw [hJ0]
        have hPhi0 : PhiU α s 0 = 0 := by simp [PhiU, aU, cU]
        rw [← hPhi0]; exact PhiU_le_us_Icc_ue hα hs le_rfl (ue_pos hα).le
      · obtain ⟨u, hu, hJt⟩ := hJ_pos t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        rw [hJt]; exact PhiU_le_us_Icc_ue hα hs hu.1.le hu.2.le
    have hbdd_J : BddAbove (J '' Tset α s) := ⟨PhiU α s (us α s), by rintro _ ⟨t, ht, rfl⟩; exact hJ_le t ht⟩
    refine le_antisymm ?_ ?_
    · rw [Iq]
      refine csSup_le ⟨J 0, 0, by rw [hT]; exact ⟨le_rfl, div_pos one_pos (by linarith [hs.1])⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hJ_le t ht
    · by_cases hus_lt : us α s < ue α
      · exact le_csSup hbdd_J (hPhi_mem (us α s) ⟨hus_pos, hus_lt⟩)
      · have hus_eq : us α s = ue α := le_antisymm (min_le_left _ _) (not_lt.1 hus_lt)
        rw [hus_eq]
        set seq : ℕ → ℝ := fun k => ((k : ℝ) + 1) / ((k : ℝ) + 2) * ue α
        have hseq_mem : ∀ k, seq k ∈ Ioo 0 (ue α) := fun k => by
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hk2 : (k : ℝ) + 1 < (k : ℝ) + 2 := by linarith
          refine ⟨by simp only [seq]; positivity [ue_pos hα], ?_⟩
          simp only [seq]
          have : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 hk2
          nlinarith [ue_pos hα]
        have hseq_tend : Tendsto seq atTop (𝓝 (ue α)) := by
          have h1 : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          have h2 : (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2)) = fun k : ℕ => 1 - 1 / ((k : ℝ) + 2) :=
            funext fun k => by field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]; ring
          rw [sub_zero] at h1
          have h3 := h1.mul_const (ue α)
          rw [one_mul] at h3
          exact h3.congr fun k => by simp only [seq]; rw [congrFun h2 k]
        have hPhi_tend : Tendsto (fun k => PhiU α s (seq k)) atTop (𝓝 (PhiU α s (ue α))) :=
          ((continuousOn_PhiU hα hs).continuousAt (Ici_mem_nhds (ue_pos hα))).tendsto.comp hseq_tend
        exact le_of_tendsto hPhi_tend (Eventually.of_forall fun k =>
          le_csSup hbdd_J (hPhi_mem (seq k) (hseq_mem k)))
  have hK0 : Kroot α s 0 = Irate α s := by
    rw [Kroot_eq_sSup_kUQ hα hs ⟨le_rfl, zero_lt_one⟩]
    simp only [sub_zero, div_one]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨kUQ α s 0 1, 0, Set.self_mem_Ici, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact kUQ_one_le_Irate hα0 hs_pos (mem_Ici.1 hu)
    · have hbdd : BddAbove ((fun u => kUQ α s u 1) '' Ici 0) :=
        ⟨Irate α s, by rintro _ ⟨u, hu, rfl⟩; exact kUQ_one_le_Irate hα0 hs_pos (mem_Ici.1 hu)⟩
      have heq : kUQ α s (1 / s - 1) 1 = Irate α s := by
        rw [kUQ, aU, cU, log_one, Irate]
        have h1u : 1 + (1 / s - 1) = s⁻¹ := by field_simp [hs_pos.ne']; ring
        have hu1u : (1 / s - 1) / (1 + (1 / s - 1)) = 1 - s := by field_simp [hs_pos.ne']; ring
        rw [h1u, log_inv]; field_simp [hs_pos.ne']; ring
      rw [← heq]
      exact le_csSup hbdd ⟨1 / s - 1, h1s_pos.le, rfl⟩
  have hwin_iff : 1 - cs α s = 0 ↔ 1 - α ^ (-(1 / 2 : ℝ)) ≤ s := by
    rw [rpow_neg_half hα0, sub_eq_zero, eq_comm, hcs_eq]
    have hiff1 : 1 - (√α)⁻¹ ≤ s ↔ 1 / s - 1 ≤ ue α := by
      have h1 : 1 / (√α - 1) + 1 = √α / (√α - 1) := by field_simp [(by linarith : √α - 1 ≠ 0)]; ring
      have h2 : 1 - (√α)⁻¹ = (√α - 1) / √α := by field_simp [(by linarith : √α ≠ 0)]
      have h3 : 0 < √α / (√α - 1) := div_pos (by linarith) (by linarith)
      rw [ue, h2, sub_le_iff_le_add, h1, div_le_iff₀ hs_pos, mul_comm, ← div_le_iff₀ h3, one_div_div]
    rw [hiff1]
    constructor
    · intro hc1
      by_contra hlt
      push Not at hlt
      have hus_eq : us α s = ue α := min_eq_left hlt.le
      rw [hus_eq, cU] at hc1
      have h1 : s * (1 + ue α) = 1 := by
        have h2 : α * ue α * s = α * ue α / (1 + ue α) := by linarith
        have h3 := (eq_div_iff (by linarith [ue_pos hα] : 1 + ue α ≠ 0)).1 h2
        nlinarith [mul_pos hα0 (ue_pos hα)]
      have : ue α = 1 / s - 1 := by field_simp [hs_pos.ne']; linarith
      linarith
    · intro hle
      have hus_eq : us α s = 1 / s - 1 := min_eq_right hle
      rw [hus_eq, cU]; field_simp [hs_pos.ne']; ring
  have hgordon : -(1 / 2) * log (1 - α * (1 - √s) ^ 2) ≤ Iq α s := by
    set um := (√s)⁻¹ - 1
    have hum_pos : 0 < um := by
      have hlt1 : √s < 1 := by rw [← sqrt_one]; exact sqrt_lt_sqrt hs_pos.le hs.2
      have : 1 < (√s)⁻¹ := one_lt_inv₀ (sqrt_pos.2 hs_pos) |>.2 hlt1
      simp only [um]; linarith
    have hcum : cU α s um = 1 - α * (1 - √s) ^ 2 := by
      rw [cU_eq_gordon_add_sq hs_pos.le hum_pos.le]
      have h0 : √s * (1 + um) - 1 = 0 := by simp only [um]; field_simp [(sqrt_pos.2 hs_pos).ne']; ring
      rw [h0]; ring
    have hcum_pos : 0 < cU α s um := cU_pos hα hs hum_pos.le
    have hcum_le : cU α s um ≤ 1 := by rw [hcum]; nlinarith [sq_nonneg (1 - √s)]
    have hB_mem : 1 - cU α s um ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1 : -(1 / 2) * log (1 - α * (1 - √s) ^ 2) ≤ PhiU α s um := by
      rw [PhiU, hcum]; linarith [aU_nonneg hα0 hum_pos.le]
    have h2 : PhiU α s um ≤ Kroot α s (1 - cU α s um) := by
      rw [Kroot_eq_sSup_kUQ hα hs hB_mem, show 1 - (1 - cU α s um) = cU α s um by ring,
        ← kUQ_eq_PhiU hα hs hum_pos.le]
      have hbdd : BddAbove ((fun u => kUQ α s u (1 / cU α s um)) '' Ici 0) := by
        refine ⟨PhiU α s (us α s), ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        have hq : 1 ≤ 1 / cU α s um := (one_le_div hcum_pos).2 hcum_le
        have hq0 : 0 < 1 / cU α s um := by linarith
        by_cases hcu : cU α s u ≤ 1
        · have hu_le : u ≤ 1 / s - 1 := by
            by_cases hu0 : u = 0
            · subst hu0; exact h1s_pos.le
            · have hup : 0 < u := lt_of_le_of_ne (mem_Ici.1 hu) (Ne.symm hu0)
              rw [cU] at hcu
              have h1' : α * u * s ≤ α * u / (1 + u) := by linarith
              rw [le_div_iff₀ (by linarith)] at h1'
              have h2' : s * (1 + u) ≤ 1 := by nlinarith [mul_pos hα0 hup]
              rw [le_sub_iff_add_le, le_div_iff₀ hs_pos]; linarith
          exact (kUQ_le_PhiU hα hs (mem_Ici.1 hu) hq0).trans (PhiU_le_us hα hs (mem_Ici.1 hu) hu_le)
        · have h1' := kUQ_le_one_of_gt hq (le_of_not_ge hcu)
          have h2' := kUQ_one_le_Irate hα0 hs_pos (mem_Ici.1 hu)
          have h3' : Irate α s = PhiU α s (1 / s - 1) := by
            have hc1 : cU α s (1 / s - 1) = 1 := by rw [cU]; field_simp [hs_pos.ne']; ring
            rw [PhiU, hc1, log_one, sub_zero, aU, Irate]
            have h1u : 1 + (1 / s - 1) = s⁻¹ := by field_simp [hs_pos.ne']; ring
            have hu1u : (1 / s - 1) / (1 + (1 / s - 1)) = 1 - s := by field_simp [hs_pos.ne']; ring
            rw [hu1u, h1u, log_inv]; ring
          exact (h1'.trans h2').trans (h3' ▸ PhiU_le_us hα hs h1s_pos.le le_rfl)
      exact le_csSup hbdd ⟨um, hum_pos.le, rfl⟩
    exact (h1.trans h2).trans ((hK_le_Phi _ hB_mem).trans hIq_eq.symm.le)
  refine ⟨hcs_pos, hcs_le, ⟨⟨1 - cs α s, hBstar_mem, rfl⟩, ?_⟩, hK_star.trans hIq_eq.symm,
    hIq_eq.trans (PhiU_eq_Au hα hs hus_pos), hwin_iff, hgordon, hK0⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [hK_star]; exact hK_le_Phi B hB

/-- **`thm:twophase`** (two-phase form of the quenched rate). With `y* = 1 − α^{-1/2}`, `C(√m) = −½ log(1 − m)`:
`I_q(s) = min {C(√m) + I(y) : m ∈ [0,1), y ≥ y*, mw'₋ + (1−m)y = s}`, attained at `m = 1 − c_s`, `y = max(s, y*)`.
Without the constraint `y ≥ y*` the minimum is `I(s)`, at `m = 0`. -/
theorem thm_twophase {α s : ℝ} (hα : 1 < α) (hs : s ∈ Ioo (wm α) 1) :
    let ystar := 1 - α ^ (-(1 / 2 : ℝ))
    IsLeast {v | ∃ m ∈ Ico (0 : ℝ) 1, ∃ y, ystar ≤ y ∧ m * wm α + (1 - m) * y = s ∧
        v = Ccos (√m) + Irate α y} (Iq α s) ∧
      Iq α s = Ccos (√(1 - cs α s)) + Irate α (max s ystar) ∧
      (1 - cs α s) * wm α + cs α s * max s ystar = s ∧
      IsLeast {v | ∃ m ∈ Ico (0 : ℝ) 1, ∃ y, 0 < y ∧ m * wm α + (1 - m) * y = s ∧
        v = Ccos (√m) + Irate α y} (Irate α s) := by
  intro ystar
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsqα : √α ^ 2 = α := sq_sqrt hα0.le
  have hwm_pos : 0 < wm α := wm_pos hα
  have hs_pos : 0 < s := hwm_pos.trans hs.1
  have hystar_eq : ystar = 1 - (√α)⁻¹ := by simp only [ystar, rpow_neg_half hα0]
  have hystar_pos : 0 < ystar := by rw [hystar_eq]; linarith [inv_lt_one_of_one_lt₀ hsα]
  have hwm_lt_ystar : wm α < ystar := by
    rw [wm, rpow_neg_half hα0, hystar_eq]
    have h1 : 0 < 1 - (√α)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hsα]
    have h2 : 1 - (√α)⁻¹ < 1 := by linarith [inv_pos.2 (by linarith : 0 < √α)]
    nlinarith
  obtain ⟨hcs_pos, hcs_le, _, hK_eq_Iq, hIq_Au, hwin_iff, _, hK0⟩ := lem_rootrep hα hs
  -- Define y(m) = (s - m * wm α) / (1 - m) and f(m) = -(1/2) * log (1 - m) + Irate α (y(m))
  set ym : ℝ → ℝ := fun m => (s - m * wm α) / (1 - m)
  set fm : ℝ → ℝ := fun m => -(1 / 2) * log (1 - m) + Irate α (ym m)
  have hym_pos : ∀ m ∈ Ico (0 : ℝ) 1, 0 < ym m := fun m hm => by
    have h1m : 0 < 1 - m := by linarith [hm.2]
    have hnum : 0 < s - m * wm α := by nlinarith [hs.1, hm.1, hm.2, hwm_pos]
    exact div_pos hnum h1m
  have hym_gt_wm : ∀ m ∈ Ico (0 : ℝ) 1, wm α < ym m := fun m hm => by
    have h1m : 0 < 1 - m := by linarith [hm.2]
    rw [lt_div_iff₀ h1m]; nlinarith [hs.1]
  have hfm_eq : ∀ m ∈ Ico (0 : ℝ) 1, fm m = Ccos (√m) + Irate α (ym m) := fun m hm => by
    simp only [fm, Ccos, sq_sqrt hm.1]
  have hfm_deriv : ∀ m ∈ Ico (0 : ℝ) 1, HasDerivAt fm (α * (ym m - ystar) ^ 2 / (2 * ym m * (1 - m))) m := by
    intro m hm
    have h1m : 0 < 1 - m := by linarith [hm.2]
    have hy : 0 < ym m := hym_pos m hm
    have hdy : HasDerivAt ym ((ym m - wm α) / (1 - m)) m := by
      have hd1 : HasDerivAt (fun x => s - x * wm α) (-wm α) m := by
        have := ((hasDerivAt_id m).mul_const (wm α)).const_sub s
        rw [show -wm α = -(1 * wm α) by ring]; exact this
      have hd2 : HasDerivAt (fun x => 1 - x) (-1) m := by
        simpa using (hasDerivAt_id m).const_sub (1 : ℝ)
      have hd := hd1.fun_div hd2 h1m.ne'
      rw [show (ym m - wm α) / (1 - m) = (-wm α * (1 - m) - (s - m * wm α) * -1) / (1 - m) ^ 2 by
        simp only [ym]; field_simp [h1m.ne']; ring]
      exact hd
    have hdI : HasDerivAt (Irate α) (α / 2 * (1 - 1 / ym m)) (ym m) := by
      have h1 := (((hasDerivAt_id (ym m)).sub_const 1).fun_sub (hasDerivAt_log hy.ne')).const_mul (α / 2)
      rw [show Irate α = fun x => α / 2 * (id x - 1 - log x) from rfl,
        show α / 2 * (1 - 1 / ym m) = α / 2 * (1 - (ym m)⁻¹) by rw [one_div]]
      exact h1
    have hdC : HasDerivAt (fun x => -(1 / 2) * log (1 - x)) (1 / (2 * (1 - m))) m := by
      have hd := (((hasDerivAt_id m).const_sub (1 : ℝ)).log h1m.ne').const_mul (-(1 / 2))
      rw [show 1 / (2 * (1 - m)) = -(1 / 2) * (-1 / (1 - m)) by field_simp [h1m.ne']]
      exact hd
    have hsum := hdC.fun_add (hdI.comp m hdy)
    have hval : α * (ym m - ystar) ^ 2 / (2 * ym m * (1 - m)) =
        1 / (2 * (1 - m)) + α / 2 * (1 - 1 / ym m) * ((ym m - wm α) / (1 - m)) := by
      rw [hystar_eq, wm, rpow_neg_half hα0]
      field_simp [hy.ne', h1m.ne', (by linarith : √α ≠ 0)]
      ring_nf; rw [hsqα]; ring
    rw [hval]
    exact hsum
  have hfm_mono : MonotoneOn fm (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun m hm => (hfm_deriv m hm).continuousAt.continuousWithinAt)
      (fun m hm => (hfm_deriv m (interior_subset hm)).differentiableAt.differentiableWithinAt)
      (fun m hm => by
        rw [(hfm_deriv m (interior_subset hm)).deriv]
        have h1m : 0 < 1 - m := by linarith [(interior_subset hm).2]
        have hy : 0 < ym m := hym_pos m (interior_subset hm)
        positivity)
  have hym_mono : StrictMonoOn ym (Ico 0 1) := by
    intro m1 hm1 m2 hm2 hlt
    have h1m1 : 0 < 1 - m1 := by linarith [hm1.2]
    have h1m2 : 0 < 1 - m2 := by linarith [hm2.2]
    simp only [ym]
    rw [div_lt_div_iff₀ h1m1 h1m2]
    nlinarith [hs.1]
  have hfm0 : fm 0 = Irate α s := by simp [fm, ym]
  -- Now prove the exact identity at m* = 1 - cs α s, y* = max s ystar
  have hcomb : (1 - cs α s) * wm α + cs α s * max s ystar = s := by
    by_cases hwin : ystar ≤ s
    · have h0 : 1 - cs α s = 0 := hwin_iff.2 hwin
      have h1 : cs α s = 1 := by linarith
      rw [h0, h1, max_eq_left hwin]; ring
    · push Not at hwin
      rw [max_eq_right hwin.le]
      have hus_eq : us α s = ue α := by
        apply min_eq_left
        by_contra hlt; push Not at hlt
        have hwin' : ystar ≤ s := by
          rw [hystar_eq]
          have h1 : 1 / (√α - 1) + 1 = √α / (√α - 1) := by field_simp [(by linarith : √α - 1 ≠ 0)]; ring
          have h2 : 1 - (√α)⁻¹ = (√α - 1) / √α := by field_simp [(by linarith : √α ≠ 0)]
          rw [ue, sub_lt_iff_lt_add, div_lt_iff₀ hs_pos] at hlt
          rw [h1, mul_comm, ← div_lt_iff₀ (div_pos (by linarith) (by linarith)), one_div_div] at hlt
          linarith
        linarith
      have hcs_val : cs α s = α * ue α * (s - wm α) := by rw [cs, hus_eq, zu_ue hα]
      have hydiff : ystar - wm α = 1 / (α * ue α) := by
        rw [hystar_eq, wm, rpow_neg_half hα0, ue]
        field_simp [(by linarith : √α ≠ 0), (by linarith : √α - 1 ≠ 0), hα0.ne']
        ring_nf; rw [hsqα]
      rw [hcs_val]
      have : (1 - α * ue α * (s - wm α)) * wm α + α * ue α * (s - wm α) * ystar =
          wm α + α * ue α * (s - wm α) * (ystar - wm α) := by ring
      rw [this, hydiff]
      field_simp [hα0.ne', (ue_pos hα).ne']; ring
  have hIq_val : Iq α s = Ccos (√(1 - cs α s)) + Irate α (max s ystar) := by
    by_cases hwin : ystar ≤ s
    · have h0 : 1 - cs α s = 0 := hwin_iff.2 hwin
      rw [h0, max_eq_left hwin, ← hK_eq_Iq, h0, hK0]
      simp [Ccos]
    · push Not at hwin
      rw [max_eq_right hwin.le]
      have hus_eq : us α s = ue α := by
        apply min_eq_left
        by_contra hlt; push Not at hlt
        have hwin' : ystar ≤ s := by
          rw [hystar_eq]
          have h1 : 1 / (√α - 1) + 1 = √α / (√α - 1) := by field_simp [(by linarith : √α - 1 ≠ 0)]; ring
          have h2 : 1 - (√α)⁻¹ = (√α - 1) / √α := by field_simp [(by linarith : √α ≠ 0)]
          rw [ue, sub_lt_iff_lt_add, div_lt_iff₀ hs_pos] at hlt
          rw [h1, mul_comm, ← div_lt_iff₀ (div_pos (by linarith) (by linarith)), one_div_div] at hlt
          linarith
        linarith
      rw [hIq_Au, hus_eq, zu_ue hα, Ccos, sq_sqrt (by linarith : 0 ≤ 1 - cs α s),
        show 1 - (1 - cs α s) = cs α s by ring]
      have hcs_val : cs α s = α * ue α * (s - wm α) := by rw [cs, hus_eq, zu_ue hα]
      have hy_eq : ystar = (1 + ue α)⁻¹ := by
        rw [hystar_eq, ue]; field_simp [(by linarith : √α ≠ 0), (by linarith : √α - 1 ≠ 0)]; ring
      have hI_ystar : Irate α ystar = (1 / 2) * (Au α (ue α) + log (α * ue α)) := by
        rw [Irate, Au, hy_eq, log_inv]
        have : (1 + ue α)⁻¹ - 1 = -(ue α / (1 + ue α)) := by
          field_simp [(by linarith [ue_pos hα] : 1 + ue α ≠ 0)]; ring
        rw [this]; ring
      rw [hI_ystar, hcs_val, log_mul (mul_pos hα0 (ue_pos hα)).ne' (sub_pos.2 hs.1).ne']
      ring
  have hmstar_mem : 1 - cs α s ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hym_star : ym (1 - cs α s) = max s ystar := by
    simp only [ym, show 1 - (1 - cs α s) = cs α s by ring]
    rw [div_eq_iff hcs_pos.ne']
    linarith [hcomb]
  refine ⟨⟨⟨1 - cs α s, hmstar_mem, max s ystar, le_max_right _ _,
    by rwa [show 1 - (1 - cs α s) = cs α s by ring], hIq_val⟩, ?_⟩,
    hIq_val, hcomb,
    ⟨⟨0, ⟨le_rfl, zero_lt_one⟩, s, hs_pos, by ring, by simp [Ccos]⟩, ?_⟩⟩
  · rintro _ ⟨m, hm, y, hy_ge, hmy, rfl⟩
    have h1m : 0 < 1 - m := by linarith [hm.2]
    have hy_eq : y = ym m := by simp only [ym]; rw [eq_div_iff h1m.ne']; linarith
    rw [hy_eq, ← hfm_eq m hm, hIq_val, ← hym_star, ← hfm_eq _ hmstar_mem]
    have hm_le : 1 - cs α s ≤ m := by
      by_contra hlt; push Not at hlt
      have hylt := hym_mono hm hmstar_mem hlt
      rw [hym_star] at hylt
      have : max s ystar ≤ y := max_le (by
        have : ym 0 ≤ ym m := hym_mono.monotoneOn ⟨le_rfl, zero_lt_one⟩ hm hm.1
        simpa [ym, ← hy_eq] using this) hy_ge
      linarith
    exact hfm_mono hmstar_mem hm hm_le
  · rintro _ ⟨m, hm, y, _, hmy, rfl⟩
    have h1m : 0 < 1 - m := by linarith [hm.2]
    have hy_eq : y = ym m := by simp only [ym]; rw [eq_div_iff h1m.ne']; linarith
    rw [hy_eq, ← hfm_eq m hm, ← hfm0]
    exact hfm_mono ⟨le_rfl, zero_lt_one⟩ hm hm.1

end FrozenCGMT.Limit
