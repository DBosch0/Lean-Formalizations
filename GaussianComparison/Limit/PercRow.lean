import GaussianComparison.Limit.Perceptron
import GaussianComparison.Limit.PureCode

/-! At zero margin the symmetrised Gaussian row probability is a Laplace
transform. This gives convexity in the odds without a numerical certificate. -/
open Real MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace GaussianComparison.Limit.Perc

private abbrev U := volume.restrict (Set.Ioc (0 : ℝ) 1)
private def kernel (s t : ℝ) : ℝ := exp (-(1+t^2)*s/2) / (1+t^2)
private def L (s : ℝ) := ∫ t, kernel s t ∂U
private lemma ki (s : ℝ) : Integrable (kernel s) U :=
  (show Continuous (kernel s) by unfold kernel; fun_prop (disch := intro t; positivity)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma lapDer (x : ℝ) : HasDerivAt (fun y => L (y^2))
    (-(exp (-(x^2)/2)) * (∫ t in (0:ℝ)..x, exp (-(t^2)/2))) x := by
  let F' := fun y t : ℝ => -y * exp (-(1+t^2)*y^2/2)
  have hd : HasDerivAt (fun y => L (y^2)) (∫ t, F' x t ∂U) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y t => kernel (y^2) t) (F' := F')
      (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall fun y => (ki _).1)
      (ki _) (by unfold F'; fun_prop) ?_ (integrable_const (μ := U) (|x|+1)) ?_).2
    · refine ae_of_all _ fun t y hy => ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      unfold F'
      rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (exp_pos _)]
      apply (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr ?_)).trans
      · rw [abs_le]; constructor <;> linarith [le_abs_self x,neg_le_abs x]
      · exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) (sq_nonneg _)) (by norm_num)
    · refine ae_of_all _ fun t y _ => ?_
      have h := ((((hasDerivAt_pow 2 y).const_mul (-(1+t^2))).div_const 2).exp).div_const (1+t^2)
      unfold kernel F'
      convert h using 1
      field_simp
      ring
  convert hd using 1
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ => exp (-(t^2)/2)) x
  rw [mul_zero,mul_one,smul_eq_mul,intervalIntegral.integral_of_le zero_le_one] at hs
  rw [← hs, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  unfold F'
  rw [show -(1+t^2)*x^2/2 = -(x^2)/2 + -((x*t)^2)/2 by ring,exp_add]
  ring

private lemma laplace (x : ℝ) : L (x^2) = π * (PhiN x * PhiN (-x)) := by
  have h (y : ℝ) : HasDerivAt (fun z => L (z^2) - π * (PhiN z * PhiN (-z))) 0 y := by
    have hpdf : ∀ z, gaussianPDFReal 0 1 z = (√(2*π))⁻¹ * exp (-(z^2)/2) := by
      intro z
      simp [gaussianPDFReal]
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := y) (f := PhiN) (f' := gaussianPDFReal 0 1)
      (fun z _ => hasDerivAt_PhiN z) ((show Continuous (gaussianPDFReal 0 1) by simp_rw [show gaussianPDFReal 0 1 = _ from funext hpdf]; fun_prop).intervalIntegrable _ _)
    simp_rw [hpdf] at hi
    rw [intervalIntegral.integral_const_mul, PhiN_zero] at hi
    have hd := (lapDer y).sub (((hasDerivAt_PhiN y).mul
      ((hasDerivAt_PhiN (-y)).comp y (hasDerivAt_id' y).neg)).const_mul π)
    convert hd using 1
    · rfl
    simp only [Function.comp_apply]
    rw [hpdf, hpdf, neg_sq, PhiN_neg]
    have hs := Real.sq_sqrt (show 0 ≤ 2*π by positivity)
    rw [show PhiN y = _ from (eq_add_of_sub_eq hi.symm)]
    field_simp
    linear_combination (norm := ring) (2*(∫ t in (0:ℝ)..y, exp (-(t^2)/2)) * exp (-(y^2)/2)) * hs
  have he := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x 0
  have h0 : L (0^2) = π/4 := by
    unfold L
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [kernel, zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,exp_zero,
      integral_one_div_one_add_sq,arctan_zero,arctan_one,sub_zero]
  rw [h0, neg_zero,PhiN_zero] at he
  linarith


private lemma Lpos {s : ℝ} (hs : 0 ≤ s) : 0 < L s := by
  rw [← sq_sqrt hs, laplace]
  exact mul_pos pi_pos (mul_pos (PhiN_pos _) (PhiN_pos _))

private lemma lc {s r a b : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    log (L (a*s+b*r)) ≤ a * log (L s) + b * log (L r) := by
  let c := a * log (L s) + b * log (L r)
  have hu : L (a*s+b*r) / exp c ≤ 1 := by
    have hm := integral_mono ((ki (a*s+b*r)).div_const (exp c))
      ((((ki s).div_const (L s)).const_mul a).add (((ki r).div_const (L r)).const_mul b))
      (fun t => by
        change kernel _ t / exp c ≤ a * (kernel s t / L s) + b * (kernel r t / L r)
        have h := convexOn_exp.2 (Set.mem_univ (-(1+t^2)*s/2 - log (L s)))
          (Set.mem_univ (-(1+t^2)*r/2 - log (L r))) ha hb hab
        simp only [smul_eq_mul] at h
        rw [show a * (-(1+t^2)*s/2 - log (L s)) + b * (-(1+t^2)*r/2 - log (L r)) =
          -(1+t^2)*(a*s+b*r)/2 - c by unfold c; ring, exp_sub,exp_sub,exp_sub,
          exp_log (Lpos hs),exp_log (Lpos hr)] at h
        have h' := div_le_div_of_nonneg_right h (show 0 ≤ 1+t^2 by positivity)
        unfold kernel
        convert h' using 1 <;> ring)
    rw [integral_add' (((ki s).div_const _).const_mul _) (((ki r).div_const _).const_mul _),
      integral_const_mul,integral_const_mul, integral_div, integral_div, integral_div] at hm
    change L _ / exp c ≤ a * (L s / L s) + b * (L r / L r) at hm
    rwa [div_self (Lpos hs).ne', div_self (Lpos hr).ne',mul_one,mul_one,hab] at hm
  exact (log_le_iff_le_exp (Lpos (by positivity))).2 ((div_le_one (exp_pos c)).mp hu)

def rowTerm (u : ℝ) := ∫ z, log (PhiN (√(u-1) * z)) ∂N01

private lemma pair (u z : ℝ) (hu : 1 ≤ u) :
    log (PhiN (√(u-1)*z)) + log (PhiN (√(u-1)*(-z))) =
      log (L ((u-1)*z^2)) - log π := by
  rw [mul_neg, ← log_mul (PhiN_pos _).ne' (PhiN_pos _).ne',
    ← sq_sqrt (sub_nonneg.mpr hu),sqrt_sq (sqrt_nonneg _),← mul_pow,laplace,
    log_mul pi_pos.ne' (mul_pos (PhiN_pos _) (PhiN_pos _)).ne']
  ring

private lemma ri (u : ℝ) (hu : 1 ≤ u) :
    Integrable (fun z => log (L ((u-1)*z^2)) - log π) N01 ∧
    (∫ z, log (L ((u-1)*z^2)) - log π ∂N01) = 2 * rowTerm u := by
  simp_rw [← pair u _ hu]
  have h := integrable_log_PhiN_mul (√(u-1))
  have h' : Integrable (fun z => log (PhiN (√(u-1)*(-z)))) N01 := by
    simpa only [neg_mul,mul_neg] using integrable_log_PhiN_mul (-√(u-1))
  refine ⟨h.add h',?_⟩
  rw [integral_add h h', integral_N01_neg (fun z => log (PhiN (√(u-1)*z))), two_mul]
  rfl

theorem row_convex : ConvexOn ℝ (Set.Ici 1) rowTerm := by
  refine ⟨convex_Ici _,fun u hu v hv a b ha hb hab => ?_⟩
  simp only [Set.mem_Ici] at hu hv
  have hw : 1 ≤ a*u+b*v := by nlinarith
  simp only [smul_eq_mul]
  have hh := integral_mono (ri _ hw).1
    ((((ri _ hu).1).const_mul a).add (((ri _ hv).1).const_mul b)) (fun z => by
      have he := lc (s := (u-1)*z^2) (r := (v-1)*z^2)
        (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg _)) ha hb hab
      rw [show a*((u-1)*z^2)+b*((v-1)*z^2)=(a*u+b*v-1)*z^2 by
        linear_combination -z^2 * hab] at he
      simp only [Pi.add_apply]
      linear_combination he + log π * hab)
  rw [integral_add' (((ri _ hu).1).const_mul _) (((ri _ hv).1).const_mul _),
    integral_const_mul,integral_const_mul,(ri _ hu).2,(ri _ hv).2,(ri _ hw).2] at hh
  linarith


/-! The logarithmic derivative of the Laplace transform is a weighted
average of slopes between -1 and -1/2. -/
private def dk (s t : ℝ) := -exp (-(1+t^2)*s/2)/2
private def rate (s : ℝ) := (∫ t, dk s t ∂U) / L s

private lemma allpos (s : ℝ) : 0 < L s := by
  apply (integral_pos_iff_support_of_nonneg
    (fun t => show 0 ≤ kernel s t by unfold kernel; positivity) (ki s)).2
  have he : Function.support (kernel s) = Set.univ :=
    Set.eq_univ_of_forall fun t => show kernel s t ≠ 0 by unfold kernel; positivity
  simp [he,U]

private lemma dkBound (s : ℝ) : ∀ᵐ t ∂U, ∀ u ∈ Metric.ball s 1, ‖dk u t‖ ≤ exp (|s|+1) := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht u hu
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have hh : -(1+t^2)*u/2 ≤ |s|+1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1+t^2 by positivity)
      (show 0 ≤ u+(|s|+1) by linarith [neg_le_abs s]),
      mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ |s|+1 by positivity)]
  rw [dk,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (exp_pos _),abs_of_pos two_pos]
  linarith [exp_le_exp.mpr hh,exp_pos (|s|+1)]

private lemma Lder (s : ℝ) : Integrable (dk s) U ∧ HasDerivAt L (∫ t, dk s t ∂U) s := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel) (F' := dk) (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun u => (ki u).1) (ki s)
    (by unfold dk; fun_prop) (dkBound s) (integrable_const _) (ae_of_all _ fun t u _ => ?_)
  have h := ((((hasDerivAt_id' u).const_mul (-(1+t^2))).div_const 2).exp).div_const (1+t^2)
  unfold kernel dk
  convert h using 1
  field_simp

private lemma rateC : Continuous rate := by
  have hc : Continuous L := continuous_iff_continuousAt.mpr fun s => (Lder s).2.continuousAt
  apply Continuous.div _ hc (fun s => (allpos s).ne')
  apply continuous_iff_continuousAt.mpr
  intro s
  apply continuousAt_of_dominated (F := dk)
    (Eventually.of_forall fun u => (Lder u).1.1) _ (integrable_const (exp (|s|+1)))
    (ae_of_all _ fun _ => by unfold dk; fun_prop)
  filter_upwards [Metric.ball_mem_nhds s zero_lt_one] with u hu
  exact (dkBound s).mono fun _ h => h u hu

private lemma rate_range (s : ℝ) : -1 ≤ rate s ∧ rate s ≤ -(1/2) := by
  unfold rate
  rw [le_div_iff₀ (allpos s),div_le_iff₀ (allpos s)]
  unfold L
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae ((ki s).const_mul _) (Lder s).1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    unfold kernel dk
    field_simp
    nlinarith [ht.1,ht.2]
  · apply integral_mono_ae (Lder s).1 ((ki s).const_mul _)
    filter_upwards with t
    unfold kernel dk
    field_simp
    nlinarith [sq_nonneg t]

def rowSlope (u : ℝ) := (∫ z, rate ((u-1)*z^2) * z^2 ∂N01) / 2

private lemma dom (u z : ℝ) : ‖rate ((u-1)*z^2) * z^2‖ ≤ z^2 := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg z)]
  apply mul_le_of_le_one_left (sq_nonneg _)
  exact abs_le.mpr ⟨(rate_range _).1, (rate_range _).2.trans (by norm_num)⟩

theorem slope_cont : Continuous rowSlope := by
  have := rateC
  exact (continuous_of_dominated (μ := N01) (F := fun u z => rate ((u-1)*z^2)*z^2)
    (fun _ => by fun_prop) (fun u => ae_of_all _ (dom u)) integrable_sq_gauss
    (ae_of_all _ fun _ => by fun_prop)).div_const _

theorem row_deriv {u : ℝ} (hu : 1 < u) : HasDerivAt rowTerm (rowSlope u) u := by
  have hc := rateC
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := N01) (F := fun v z => log (L ((v-1)*z^2)) - log π)
    (F' := fun v z => rate ((v-1)*z^2)*z^2)
    (Ioi_mem_nhds hu) (Eventually.mono (Ioi_mem_nhds hu) fun v hv => (ri v hv.le).1.1)
    (ri u hu.le).1 (by fun_prop) (ae_of_all _ fun z v _ => dom v z)
    integrable_sq_gauss (ae_of_all _ fun z v _ => by
      have g := ((hasDerivAt_id' v).sub_const 1).mul_const (z^2)
      have hh := (((Lder ((v-1)*z^2)).2.log (allpos _).ne').comp v g).sub_const (log π)
      simpa only [one_mul,Function.comp_def,rate] using hh)).2.div_const 2
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with v hv
  rw [(ri _ hv.le).2]; ring

theorem row_slope_upper (u : ℝ) : rowSlope u ≤ -(1/4) := by
  have := rateC
  have h := integral_mono (integrable_sq_gauss.mono' (by fun_prop :
    AEStronglyMeasurable (fun z => rate ((u-1)*z^2)*z^2) N01) (ae_of_all _ (dom u)))
    (integrable_sq_gauss.const_mul (-(1/2))) (fun z =>
      mul_le_mul_of_nonneg_right (rate_range _).2 (sq_nonneg _))
  rw [integral_const_mul,integral_sq_gauss] at h
  unfold rowSlope
  linarith


private lemma lap_lower {d s : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hs : 0 ≤ s) :
    log (d/2) - (1+d^2)*s/2 ≤ log (L s) := by
  let c := exp (-(1+d^2)*s/2)/2
  have h1 : Set.Ioc (0:ℝ) d ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc_right hd'
  have hi := setIntegral_mono_set (ki s)
    (ae_of_all U fun t => show 0 ≤ kernel s t by unfold kernel; positivity) (ae_of_all volume (fun t => show t ∈ Set.Ioc (0:ℝ) d → t ∈ Set.Ioc (0:ℝ) 1 from @h1 t))
  have hl : (∫ _t in Set.Ioc (0:ℝ) d, c) ≤ L s := by
    refine le_trans (integral_mono_ae (integrable_const c) ((ki s).mono_measure
      (Measure.restrict_mono h1 le_rfl)) ?_) hi
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have ht' : t^2 ≤ d^2 := by nlinarith [ht.1,ht.2]
    unfold kernel c
    exact div_le_div₀ (by positivity) (exp_le_exp.mpr (by nlinarith)) (by positivity) (by nlinarith)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hd.le,sub_zero,smul_eq_mul] at hl
  apply (le_log_iff_exp_le (allpos _)).mpr
  rw [sub_eq_add_neg,exp_add,exp_log (by positivity)]
  unfold c at hl
  convert hl using 1
  rw [show -((1+d^2)*s/2) = -(1+d^2)*s/2 by ring]
  ring

theorem row_lower {d u : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hu : 1 ≤ u) :
    (log (d/2)-log π)/2 - (1+d^2)*(u-1)/4 ≤ rowTerm u := by
  let c := log (d/2)-log π
  let a := (1+d^2)*(u-1)/2
  have hi : Integrable (fun _ => c) N01 := integrable_const _
  have hj := integrable_sq_gauss.const_mul a
  have hh := integral_mono (hi.sub hj) (ri u hu).1 (fun z => by
    change c - a*z^2 ≤ _
    unfold c a
    linarith [lap_lower hd hd' (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg z))])
  rw [integral_sub' hi hj,integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_sq_gauss,(ri _ hu).2] at hh
  unfold c a at hh
  linarith


theorem slope_limit : Tendsto rowSlope atTop (𝓝 (-(1/4))) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => Eventually.of_forall fun u =>
    (row_slope_upper u).trans_lt hb⟩
  obtain ⟨d,hd,hd',hd''⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ b < -(1+d^2)/4 := by
    have hh : Tendsto (fun d : ℝ => -(1+d^2)/4) (𝓝[>] 0) (𝓝 (-(1/4))) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), add_zero,neg_div] using (show Continuous (fun d : ℝ => -(1+d^2)/4) by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi (0:ℝ)) |>.tendsto
    have hm : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
    obtain ⟨d,h1,h2,h3⟩ := (hm.and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).and (hh.eventually (lt_mem_nhds hb)))).exists
    exact ⟨d,h1,h2.le,h3⟩
  let c := (log (d/2)-log π)/2
  have hp : 0 < -(1+d^2)/4-b := by linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (1+(rowTerm 1-c)/(-(1+d^2)/4-b))] with u hu hv
  have he := (div_lt_iff₀ hp).mp (show (rowTerm 1-c)/(-(1+d^2)/4-b) < u-1 by linarith)
  have hs := row_convex.slope_le_of_hasDerivAt (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hu.le) hu (row_deriv hu)
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hu)] at hs
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hu.le)
  unfold c at he
  linarith [row_lower hd hd' hu.le]

