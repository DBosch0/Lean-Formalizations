import GaussianComparison.Limit.PercRow
import GaussianComparison.Gaussian.IBP
import GaussianComparison.Static.ThreeWells

/-! Gaussian spin term in the square-root dual coordinate. -/
open Real MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace GaussianComparison.Limit.Perc

def spin (t : ℝ) := ∫ z, log (2 * cosh (t*z)) ∂N01
def response (t : ℝ) := ∫ z, 1 / cosh (t*z)^2 ∂N01

private lemma strInt {f g : ℝ → ℝ} (hi : Integrable f N01) (hj : Integrable g N01)
    (h : ∀ z, z ≠ 0 → f z < g z) : ∫ z, f z ∂N01 < ∫ z, g z ∂N01 := by
  have : NullSingletonClass N01 := nullSingletonClass_gaussianReal one_ne_zero
  have hn : ∀ᵐ z ∂N01, z ≠ 0 := by simp [ae_iff]
  have hh : ∀ᵐ z ∂N01, 0 < g z - f z := hn.mono fun z hz => sub_pos.mpr (h z hz)
  rw [← sub_pos, ← integral_sub hj hi]
  by_contra! he
  have h0 := le_antisymm he (integral_nonneg_of_ae (hh.mono fun _ e => e.le))
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hh.mono fun _ e => e.le) (hj.sub hi)).mp h0
  obtain ⟨z,hz1,hz2⟩ := (hh.and hz).exists
  exact hz1.ne hz2.symm

private lemma respInt (t : ℝ) : Integrable (fun z => 1 / cosh (t*z)^2) N01 := by
  refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) 1 (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact div_le_self zero_le_one (one_le_pow₀ (one_le_cosh _))

theorem response_anti : StrictAntiOn response (Set.Ici 0) := by
  intro s hs t ht hst
  refine strInt (respInt t) (respInt s) fun z hz => ?_
  have h : cosh (s*z) < cosh (t*z) := by
    rw [cosh_lt_cosh,abs_mul,abs_mul,abs_of_nonneg (Set.mem_Ici.mp hs),
      abs_of_nonneg (Set.mem_Ici.mp ht)]
    exact mul_lt_mul_of_pos_right hst (abs_pos.mpr hz)
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

private lemma td (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.sinh / Real.cosh = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [e] at h
  convert h using 1
  rw [← Real.cosh_sq_sub_sinh_sq x]; ring

private lemma bd (t z : ℝ) : ‖z * tanh (t*z)‖ ≤ |z| := by
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one _).le

private lemma tc : Continuous tanh := continuous_iff_continuousAt.mpr fun x => (td x).continuousAt

private lemma dInt (t : ℝ) : Integrable (fun z => z * tanh (t*z)) N01 :=
  integrable_N01_abs.mono' (by have := tc; fun_prop) (ae_of_all _ (bd t))

private lemma stein (t : ℝ) : (∫ z, z * tanh (t*z) ∂N01) = t * response t := by
  have h : Integrable (fun z => tanh (t*z)) N01 :=
    Integrable.of_bound (by have := tc; fun_prop) 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact (abs_tanh_lt_one _).le)
  unfold response
  rw [← integral_const_mul]
  apply Gauss.stein_gauss _ (dInt t) ((respInt t).const_mul t) h
  intro z
  convert (td (t*z)).comp z ((hasDerivAt_id' z).const_mul t) using 1
  · rfl
  · ring

theorem spin_deriv (t : ℝ) : HasDerivAt spin (t * response t) t := by
  rw [← stein]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z => log (2 * cosh (t*z))) (F' := fun t z => z * tanh (t*z))
    Filter.univ_mem (Eventually.of_forall fun s => (integrable_log_two_cosh s).1)
    (integrable_log_two_cosh t) (dInt t).1 (ae_of_all _ fun z x _ => bd x z)
    integrable_N01_abs (ae_of_all _ fun z x _ => ?_)).2
  have h := (((hasDerivAt_cosh (x*z)).comp x ((hasDerivAt_id' x).mul_const z)).const_mul 2).log
    (by simp only [Function.comp_apply]; positivity)
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, tanh_eq_sinh_div_cosh]
    field_simp

theorem spin_strict : StrictConvexOn ℝ Set.univ spin := by
  have hm : StrictMono tanh := strictMono_of_deriv_pos fun x => by
    rw [(td x).deriv]; positivity
  have hd : StrictMono (deriv spin) := by
    intro s t hst
    rw [(spin_deriv s).deriv,(spin_deriv t).deriv,← stein,← stein]
    refine strInt (dInt s) (dInt t) fun z hz => ?_
    rcases lt_or_gt_of_ne hz with h|h
    · exact mul_lt_mul_of_neg_left (hm (mul_lt_mul_of_neg_right hst h)) h
    · exact mul_lt_mul_of_pos_left (hm (mul_lt_mul_of_pos_right hst h)) h
  exact (hd.strictMonoOn _).strictConvexOn_of_deriv convex_univ
    (fun x _ => (spin_deriv x).continuousAt.continuousWithinAt)


def dual (q t : ℝ) := spin t - t^2 * (1-q)/2

private lemma dd (q t : ℝ) : HasDerivAt (dual q) (t * (response t - (1-q))) t := by
  convert (spin_deriv t).sub (((hasDerivAt_pow 2 t).mul_const (1-q)).div_const 2) using 1
  · rfl
  · ring

theorem dual_strict {q t : ℝ} (ht : 0 < t) (he : response t = 1-q)
    {s : ℝ} (hs : 0 ≤ s) (hne : s ≠ t) : dual q s < dual q t := by
  have hc : Continuous (dual q) := continuous_iff_continuousAt.mpr fun x => (dd q x).continuousAt
  rcases lt_or_gt_of_ne hne with h|h
  · have hm : StrictMonoOn (dual q) (Set.Icc 0 t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn ?_
      rw [interior_Icc]
      intro x hx
      rw [(dd q x).deriv,← he]
      exact mul_pos hx.1 (sub_pos.mpr (response_anti hx.1.le ht.le hx.2))
    exact hm ⟨hs,h.le⟩ ⟨ht.le,le_rfl⟩ h
  · have hm : StrictAntiOn (dual q) (Set.Ici t) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn ?_
      rw [interior_Ici]
      intro x hx
      have hp := ht.trans hx
      rw [(dd q x).deriv,← he]
      exact mul_neg_of_pos_of_neg hp (sub_neg.mpr (response_anti ht.le hp.le hx))
    exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h

private lemma spin_upper (t : ℝ) (ht : 0 ≤ t) :
    spin t ≤ log 2 + t * (∫ z, |z| ∂N01) := by
  have h := integral_mono (integrable_log_two_cosh t)
    ((integrable_const (log 2)).add (integrable_N01_abs.const_mul t))
    (fun z => by
      change log (2*cosh (t*z)) ≤ log 2 + t*|z|
      rw [← log_exp (t*|z|),← log_mul two_ne_zero (exp_pos _).ne']
      apply log_le_log (by positivity)
      rw [Real.cosh_eq]
      have h1 := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self z) ht)
      have h2 := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs z) ht)
      rw [mul_neg] at h2
      linarith)
  rw [integral_add' (integrable_const _) (integrable_N01_abs.const_mul t), integral_const,
    probReal_univ,one_smul,integral_const_mul] at h
  exact h

def odds (q : ℝ) := 1 / (1-q)

theorem entropy_ge (α : ℝ) {q t : ℝ} (hq : q < 1) (ht : 0 ≤ t) :
    dual q t + α * rowTerm (odds q) ≤ salpha α q := by
  let C := ∫ z, |z| ∂N01
  have hp := sub_pos.mpr hq
  have hb : BddAbove ((fun r => dual q (√r)) '' Set.Ici 0) := by
    refine ⟨log 2 + C^2 / (2*(1-q)),?_⟩
    rintro _ ⟨r,_,rfl⟩
    unfold dual
    have h := spin_upper (√r) (sqrt_nonneg _)
    change spin (√r) ≤ log 2 + √r * C at h
    apply le_trans (sub_le_sub h (le_refl _))
    field_simp
    nlinarith [sq_nonneg (√r*(1-q)-C)]
  have he : (fun r => dual q (√r)) '' Set.Ici 0 =
      (fun r => spin (√r) - r*(1-q)/2) '' Set.Ici 0 := by
    apply Set.image_congr
    intro r hr
    simp only [dual,sq_sqrt (Set.mem_Ici.mp hr)]
  have hl := le_csSup hb (Set.mem_image_of_mem _ (Set.mem_Ici.mpr (sq_nonneg t)))
  rw [sqrt_sq ht,he] at hl
  unfold salpha rowTerm
  rw [show odds q - 1 = q / (1-q) by unfold odds; field_simp; ring]
  exact add_le_add hl le_rfl

theorem entropy_eq (α : ℝ) {q t : ℝ} (hq : q < 1) (ht : 0 < t)
    (he : response t = 1-q) : salpha α q = dual q t + α * rowTerm (odds q) := by
  apply le_antisymm _ (entropy_ge α hq ht.le)
  unfold salpha rowTerm
  rw [show odds q - 1 = q / (1-q) by unfold odds; field_simp; ring]
  apply add_le_add (csSup_le ((Set.nonempty_Ici).image _) ?_) le_rfl
  rintro _ ⟨r,hr,rfl⟩
  change spin (√r) - r*(1-q)/2 ≤ _
  have hu : dual q (√r) ≤ dual q t := by
    by_cases hh : √r = t
    · rw [hh]
    exact (dual_strict ht he (sqrt_nonneg _) hh).le
  simpa only [dual,sq_sqrt (Set.mem_Ici.mp hr)] using hu

theorem response_cont : Continuous response := by
  refine continuous_of_dominated (μ := N01) (F := fun t z : ℝ => 1 / cosh (t*z)^2)
    (fun t => (respInt t).1) (fun t => ae_of_all _ fun z => ?_) (integrable_const 1)
    (ae_of_all _ fun z => by fun_prop (disch := intro t; positivity))
  rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact div_le_self zero_le_one (one_le_pow₀ (one_le_cosh _))

theorem response_pos {t : ℝ} (ht : 0 ≤ t) : 0 < response t := by
  have h : 0 ≤ response (t+1) := integral_nonneg fun z => by positivity
  exact h.trans_lt (response_anti ht (show 0 ≤ t+1 by linarith) (by linarith))

theorem spin_slope_limit : Tendsto (fun t => t * response t) atTop (𝓝 √(2/π)) := by
  have ha : (∫ z, |z| ∂N01) = √(2/π) := GaussianComparison.Static.ThreeWells.integral_abs_gaussianReal_std
  have hl : Tendsto (fun t : ℝ => √(2/π) - spin 0/t) atTop (𝓝 √(2/π)) := by
    simpa using (tendsto_const_nhds (x := √(2/π))).sub
      ((tendsto_const_nhds (x := spin 0)).div_atTop (tendsto_id (α := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have h := integral_mono (integrable_N01_abs.const_mul t) (integrable_log_two_cosh t)
      (fun z => by
        change t*|z| ≤ log (2*cosh (t*z))
        rw [show t*|z|=|t*z| by rw [abs_mul,abs_of_nonneg ht.le]]
        apply (le_log_iff_exp_le (by positivity)).mpr
        rw [Real.cosh_eq]
        rcases le_total 0 (t*z) with hz|hz
        · rw [abs_of_nonneg hz]; linarith [exp_pos (-(t*z))]
        · rw [abs_of_nonpos hz]; linarith [exp_pos (t*z)])
    rw [integral_const_mul,ha] at h
    have hs := spin_strict.slope_lt_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) ht (spin_deriv t)
    rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr ht)] at hs
    change √(2/π) - spin 0/t ≤ t * response t
    rw [sub_div' ht.ne',div_le_iff₀ ht]
    unfold spin at *
    linarith
  · exact Eventually.of_forall fun t => by
      rw [← stein,← ha]
      exact integral_mono (dInt t) integrable_N01_abs fun z => (le_abs_self _).trans (bd t z)

theorem reciprocal_limit : Tendsto (fun t => 1/response t) atTop atTop := by
  simp only [one_div]
  apply tendsto_inv_nhdsGT_zero.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨(spin_slope_limit.div_atTop tendsto_id).congr' ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change t * response t / t = response t
    field_simp
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact response_pos ht.le
