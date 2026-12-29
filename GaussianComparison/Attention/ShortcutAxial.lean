import GaussianComparison.Attention.ShortcutMatched
import GaussianComparison.Attention.ShortcutPotentials

/-! Paper VII, Section 5. From derivative and endpoint enclosures to the
unique axial equilibrium, absence of overshoot and geometric convergence. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def axisStep (B : ℝ → ℝ) (δ z : ℝ) := z*(1-δ+B (z^2))

structure AxisBounds (B : ℝ → ℝ) (δ Q s : ℝ) : Prop where
  slope : 0 < s
  smooth : ∀ q ∈ Icc 0 Q, DifferentiableAt ℝ B q
  decrease : ∀ q ∈ Icc 0 Q, deriv B q ≤ -s
  increasing : ∀ q ∈ Icc 0 Q, 0 < 1-δ+B q+2*q*deriv B q

variable {B : ℝ → ℝ} {δ Q s z r l a b : ℝ}

theorem AxisBounds.secant (h : AxisBounds B δ Q s) {x y : ℝ}
    (hx : x ∈ Icc 0 Q) (hy : y ∈ Icc 0 Q) (hxy : x ≤ y) :
    s*(y-x) ≤ B x - B y := by
  have hd (q : ℝ) (hq : q ∈ Icc 0 Q) :
      HasDerivAt (fun t => B t + s*t) (deriv B q + s*1) q :=
    (h.smooth q hq).hasDerivAt.add ((hasDerivAt_id' q).const_mul s)
  have hm : AntitoneOn (fun t => B t + s*t) (Icc 0 Q) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun q hq => (hd q hq).continuousAt.continuousWithinAt
    · exact fun q hq => (hd q (interior_subset hq)).differentiableAt.differentiableWithinAt
    · intro q hq
      rw [(hd q (interior_subset hq)).deriv]
      linarith [h.decrease q (interior_subset hq)]
  linarith [hm hx hy hxy]

theorem AxisBounds.root (h : AxisBounds B δ Q s) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Q)
    (hlo : δ < B a) (hhi : B b < δ) :
    ∃ r : ℝ, 0 < r ∧ r^2 ∈ Ioo a b ∧ B (r^2) = δ ∧
      ∀ q ∈ Icc 0 Q, B q = δ → q = r^2 := by
  have hc : ContinuousOn B (Icc a b) := fun x hx =>
    (h.smooth x ⟨ha.le.trans hx.1,hx.2.trans hb⟩).continuousAt.continuousWithinAt
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc' hab hc (show δ ∈ Icc (B b) (B a) from ⟨hhi.le,hlo.le⟩)
  have hp := ha.trans_le hq.1
  refine ⟨√q,sqrt_pos.2 hp,?_⟩
  rw [sq_sqrt hp.le]
  refine ⟨⟨hq.1.lt_of_ne ?_,hq.2.lt_of_ne ?_⟩,he,?_⟩
  · rintro rfl
    exact hlo.ne he.symm
  · rintro rfl
    exact hhi.ne he
  intro x hx ex
  have hq' : q ∈ Icc 0 Q := ⟨hp.le,hq.2.trans hb⟩
  rcases lt_trichotomy x q with hxq | e | hqx
  · linarith [h.secant hx hq' hxq.le,mul_pos h.slope (sub_pos.mpr hxq)]
  · exact e
  · linarith [h.secant hq' hx hqx.le,mul_pos h.slope (sub_pos.mpr hqx)]

theorem AxisBounds.step_deriv (h : AxisBounds B δ Q s) (hz : z^2 ≤ Q) :
    HasDerivAt (axisStep B δ) (1-δ+B (z^2)+2*z^2*deriv B (z^2)) z := by
  have hd := (h.smooth _ ⟨sq_nonneg z,hz⟩).hasDerivAt.comp z ((hasDerivAt_id' z).pow 2)
  unfold axisStep
  convert (hasDerivAt_id' z).mul (hd.const_add (1-δ)) using 1
  · rfl
  simp
  ring

theorem AxisBounds.mono (h : AxisBounds B δ Q s) (hz : 0 ≤ z)
    (hrQ : r^2 ≤ Q) (hzr : z ≤ r) :
    axisStep B δ z ≤ axisStep B δ r := by
  have bound (x : ℝ) (hx : x ∈ Icc z r) : x^2 ≤ Q :=
    (pow_le_pow_left₀ (hz.trans hx.1) hx.2 2).trans hrQ
  have hm : StrictMonoOn (axisStep B δ) (Icc z r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x hx => (h.step_deriv (bound x hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hq := bound x (interior_subset hx)
      rw [(h.step_deriv hq).deriv]
      exact h.increasing _ ⟨sq_nonneg _,hq⟩
  exact hm.monotoneOn ⟨le_rfl,hzr⟩ ⟨hzr,le_rfl⟩ hzr

theorem AxisBounds.multiplier (h : AxisBounds B δ Q s) (hr : 0 < r) (hrQ : r^2 ≤ Q)
    (he : B (r^2) = δ) : deriv (axisStep B δ) r ∈ Ioo 0 1 := by
  rw [(h.step_deriv hrQ).deriv]
  have hq : r^2 ∈ Icc 0 Q := ⟨sq_nonneg _,hrQ⟩
  refine ⟨h.increasing _ hq,?_⟩
  have hn := lt_of_le_of_lt (h.decrease _ hq) (neg_neg_of_pos h.slope)
  linarith [mul_neg_of_pos_of_neg (show 0 < 2*r^2 by positivity) hn]


theorem AxisBounds.rate (h : AxisBounds B δ Q s) (hl : 0 < l) (hlr : l ≤ r)
    (hrQ : r^2 ≤ Q) (he : B (r^2) = δ) : 1-s*l*(l+r) ∈ Ioo 0 1 := by
  have hq : r^2 ∈ Icc 0 Q := ⟨sq_nonneg _,hrQ⟩
  have hs := h.slope
  have hr := hl.trans_le hlr
  have hb : s*l*(l+r) ≤ s*r*(r+r) := by gcongr
  refine ⟨?_,sub_lt_self _ (by positivity)⟩
  linarith [h.increasing _ hq,mul_le_mul_of_nonneg_left (h.decrease _ hq) (sq_nonneg r)]

theorem AxisBounds.contract (h : AxisBounds B δ Q s) (hl : 0 < l) (hlr : l ≤ r)
    (hrQ : r^2 ≤ Q) (he : B (r^2) = δ) (hlz : l ≤ z) (hzQ : z^2 ≤ Q) :
    axisStep B δ z ∈ Icc (min z r) (max z r) ∧
    |axisStep B δ z-r| ≤ (1-s*l*(l+r))*|z-r| := by
  have hr := hl.trans_le hlr
  have hz := hl.trans_le hlz
  have hs := h.slope
  have hq : r^2 ∈ Icc 0 Q := ⟨sq_nonneg _,hrQ⟩
  have hp : z^2 ∈ Icc 0 Q := ⟨sq_nonneg _,hzQ⟩
  have hf : axisStep B δ r = r := by unfold axisStep; rw [he]; ring
  have hb : s*l*(l+r) ≤ s*z*(z+r) := by gcongr
  rcases le_total z r with hzr|hrz
  · have hu := (h.mono hz.le hrQ hzr).trans hf.le
    have hd := h.secant hp hq (pow_le_pow_left₀ hz.le hzr 2)
    have hj : s*l*(l+r)*(r-z) ≤ axisStep B δ z-z := by
      unfold axisStep
      rw [he] at hd
      linarith only [mul_le_mul_of_nonneg_left hd hz.le,
        mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hzr)]
    rw [min_eq_left hzr,max_eq_right hzr,abs_of_nonpos (sub_nonpos.mpr hu),
      abs_of_nonpos (sub_nonpos.mpr hzr)]
    exact ⟨⟨by linarith [show 0 ≤ s*l*(l+r)*(r-z) by have := sub_nonneg.mpr hzr; positivity],hu⟩,
      by linarith only [hj]⟩
  · have hu := hf.ge.trans (h.mono hr.le hzQ hrz)
    have hd := h.secant hq hp (pow_le_pow_left₀ hr.le hrz 2)
    have hj : s*l*(l+r)*(z-r) ≤ z-axisStep B δ z := by
      unfold axisStep
      rw [he] at hd
      linarith only [mul_le_mul_of_nonneg_left hd hz.le,
        mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hrz)]
    rw [min_eq_right hrz,max_eq_left hrz,abs_of_nonneg (sub_nonneg.mpr hu),
      abs_of_nonneg (sub_nonneg.mpr hrz)]
    exact ⟨⟨hu,by linarith [show 0 ≤ s*l*(l+r)*(z-r) by have := sub_nonneg.mpr hrz; positivity]⟩,
      by linarith only [hj]⟩

theorem AxisBounds.iterate (h : AxisBounds B δ Q s) (hl : 0 < l) (hlr : l ≤ r)
    (hrQ : r^2 ≤ Q) (he : B (r^2) = δ) (hlz : l ≤ z) (hzQ : z^2 ≤ Q) (n : ℕ) :
    (axisStep B δ)^[n] z ∈ Icc (min z r) (max z r) ∧
    |(axisStep B δ)^[n] z-r| ≤ (1-s*l*(l+r))^n*|z-r| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlo := (le_min hlz hlr).trans ih.1.1
    have hhi : ((axisStep B δ)^[n] z)^2 ≤ Q := by
      refine (pow_le_pow_left₀ (hl.le.trans hlo) ih.1.2 2).trans ?_
      rcases le_total z r with hzr|hrz
      · rwa [max_eq_right hzr]
      · rwa [max_eq_left hrz]
    obtain ⟨hm,hd⟩ := h.contract hl hlr hrQ he hlo hhi
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ⟨⟨(le_min ih.1.1 (min_le_right _ _)).trans hm.1,
      hm.2.trans (max_le ih.1.2 (le_max_right _ _))⟩,
      hd.trans (mul_le_mul_of_nonneg_left ih.2 (h.rate hl hlr hrQ he).1.le)⟩


theorem AxisBounds.converges (h : AxisBounds B δ Q s) (hr : 0 < r)
    (hrQ : r^2 ≤ Q) (he : B (r^2) = δ) (hz : 0 < z) (hzQ : z^2 ≤ Q) :
    Tendsto (fun n : ℕ => (axisStep B δ)^[n] z) atTop (𝓝 r) := by
  have hl := lt_min hz hr
  have hr' := h.rate hl (min_le_right _ _) hrQ he
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr'.1.le hr'.2).mul_const |z-r|
  rw [zero_mul] at ht
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact
      (h.iterate hl (min_le_right _ _) hrQ he (min_le_left _ _) hzQ n).2) ht)

open MeasureTheory ProbabilityTheory

def logisticFactor (t x : ℝ) := (sigmoid x-t)*(sigmoid x*(1-sigmoid x))
def logisticSlope (t x : ℝ) := (sigmoid x*(1-sigmoid x))^2 +
  (sigmoid x-t)*(sigmoid x*(1-sigmoid x)*(1-2*sigmoid x))

theorem logisticFactor_deriv (t x : ℝ) :
    HasDerivAt (logisticFactor t) (logisticSlope t x) x := by
  have hd := hasDerivAt_sigmoid x
  unfold logisticFactor logisticSlope
  convert (hd.sub_const t).mul (hd.mul (hd.const_sub 1)) using 1
  simp only [Pi.mul_apply]
  ring

theorem logisticFactor_bounds {t : ℝ} (ht : t ∈ Icc 0 1) (x : ℝ) :
    |logisticFactor t x| ≤ 1/4 ∧ |logisticSlope t x| ≤ 5/16 := by
  have hx := sigmoid_nonneg x
  have hy := sigmoid_le_one x
  have h1 : |sigmoid x-t| ≤ 1 := abs_le.mpr
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h2 : |sigmoid x*(1-sigmoid x)| ≤ 1/4 := by
    rw [abs_of_nonneg (mul_nonneg hx (sub_nonneg.mpr hy))]
    nlinarith [sq_nonneg (sigmoid x-1/2)]
  have h3 : |1-2*sigmoid x| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have ha := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at ha
  refine ⟨ha,(abs_add_le _ _).trans ?_⟩
  rw [abs_pow,← mul_assoc (sigmoid x-t),abs_mul _ (1-2*sigmoid x)]
  linarith [pow_le_pow_left₀ (abs_nonneg _) h2 2,
    mul_le_mul ha h3 (abs_nonneg _) (by norm_num)]

def axialGain (L T : ℝ × ℝ → ℝ) (q : ℝ) :=
  -4 * ∫ z, L z * logisticFactor (T z) (q*L z) ∂pairLaw (1/4)
def axialSlope (L T : ℝ × ℝ → ℝ) (q : ℝ) :=
  -4 * ∫ z, L z ^ 2 * logisticSlope (T z) (q*L z) ∂pairLaw (1/4)

theorem axialGain_deriv {L T : ℝ × ℝ → ℝ} (hc : Continuous L) (ht : Continuous T)
    (hb : ∀ z, T z ∈ Icc 0 1) (hi : Integrable (fun z => L z^2) (pairLaw (1/4)))
    (q : ℝ) : HasDerivAt (axialGain L T) (axialSlope L T q) q := by
  let F := fun (x : ℝ) z => L z * logisticFactor (T z) (x*L z)
  let G := fun (x : ℝ) z => L z ^ 2 * logisticSlope (T z) (x*L z)
  have hf (x : ℝ) : Continuous (F x) := by unfold F logisticFactor; fun_prop
  have hg (x : ℝ) : Continuous (G x) := by unfold G logisticSlope; fun_prop
  have hi' : Integrable (F q) (pairLaw (1/4)) := by
    refine (hi.add (integrable_const 1)).mono' (hf q).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [F,Real.norm_eq_abs,abs_mul,Pi.add_apply]
    nlinarith [sq_nonneg (|L z|-1),sq_abs (L z),
      mul_le_mul_of_nonneg_left (logisticFactor_bounds (hb z) (q*L z)).1 (abs_nonneg (L z))]
  have he : Integrable (G q) (pairLaw (1/4)) ∧
      HasDerivAt (fun x => ∫ z, F x z ∂pairLaw (1/4)) (∫ z, G q z ∂pairLaw (1/4)) q := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (s := Set.univ) univ_mem (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
      hi' (hg q).aestronglyMeasurable (ae_of_all _ fun z x _ => ?_) (hi.mul_const (5/16))
      (ae_of_all _ fun z x _ => ?_)
    · simp only [G,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (L z))]
      exact mul_le_mul_of_nonneg_left (logisticFactor_bounds (hb z) _).2 (sq_nonneg _)
    · unfold G F
      convert ((logisticFactor_deriv (T z) (x*L z)).comp x
        ((hasDerivAt_id' x).mul_const (L z))).const_mul (L z) using 1
      · rfl
      · ring
  exact he.2.const_mul (-4)


def shiftedAxis (a : ℝ) (z : ℝ × ℝ) := teacherLogit (a+z.1,-a+z.2)
def meanTarget (_ : ℝ × ℝ) := 1/2 + tau teacherLaw
def trueTarget (z : ℝ × ℝ) := 1/2 + teacherField z

theorem shiftedAxis_moments (a : ℝ) : Moments (pairLaw (1/4)) (shiftedAxis a) := by
  have hx : Moments (pairLaw (1/4)) (fun z => z.1) :=
    ⟨continuous_fst,fun p hp =>
      (IsGaussian.memLp_id teacherLaw p hp).comp_measurePreserving measurePreserving_fst⟩
  have hy : Moments (pairLaw (1/4)) (fun z => z.2) :=
    ⟨continuous_snd,fun p hp =>
      (IsGaussian.memLp_id teacherLaw p hp).comp_measurePreserving measurePreserving_snd⟩
  have hp := (constantMom _ a).plus hx
  exact hp.times (hp.minus ((constantMom _ (-a)).plus hy))

theorem shiftedAxis_deriv (a q : ℝ) :
    HasDerivAt (axialGain (shiftedAxis a) meanTarget)
      (axialSlope (shiftedAxis a) meanTarget q) q := by
  have h := shiftedAxis_moments a
  apply axialGain_deriv (T := meanTarget) h.cont continuous_const _ (((h.powers 2).lp 1 (by simp)).integrable le_rfl)
  intro z
  unfold meanTarget
  constructor <;> linarith [teacher_moments.1,teacher_upper.1]

theorem semanticAxis_deriv (q : ℝ) :
    HasDerivAt (axialGain teacherLogit trueTarget) (axialSlope teacherLogit trueTarget q) q := by
  have h := shiftedAxis_moments 0
  have he : shiftedAxis 0 = teacherLogit := by ext z; simp [shiftedAxis]
  rw [he] at h
  apply axialGain_deriv h.cont _ _ (((h.powers 2).lp 1 (by simp)).integrable le_rfl)
  · unfold trueTarget teacherField deviationAt teacherLogit
    fun_prop
  · intro z
    unfold trueTarget teacherField
    obtain ⟨a,b⟩ := abs_le.mp (deviation_bound (teacherLogit z))
    constructor <;> linarith

theorem shiftedAxis_origin (a : ℝ) :
    axialGain (shiftedAxis a) meanTarget 0 = (2*a^2+1/4)*tau teacherLaw := by
  have he (z : ℝ × ℝ) : shiftedAxis a z * logisticFactor (meanTarget z) (0*shiftedAxis a z) =
      (-tau teacherLaw/4)*shiftedAxis a z := by
    simp only [logisticFactor,meanTarget,zero_mul,sigmoid_zero]
    ring
  unfold axialGain
  simp_rw [he]
  rw [integral_const_mul]
  unfold shiftedAxis
  rw [shifted_logit]
  norm_num
  ring

theorem semanticAxis_origin : axialGain teacherLogit trueTarget 0 = beta teacherLaw := by
  have he (z : ℝ × ℝ) : teacherLogit z * logisticFactor (trueTarget z) (0*teacherLogit z) =
      (-1/4)*(teacherField z * teacherLogit z) := by
    simp only [logisticFactor,trueTarget,zero_mul,sigmoid_zero]
    ring
  unfold axialGain
  simp_rw [he]
  rw [integral_const_mul]
  change -4 * (-1/4 * beta teacherLaw) = _
  ring


/-- Numerical inputs to the axial argument. Only the upper derivative,
positive amplitude derivative and two signed endpoints are needed. -/
structure AxialChecks (L T : ℝ × ℝ → ℝ) (Q s a b : ℝ) : Prop where
  upper : ∀ q ∈ Icc 0 Q, axialSlope L T q ≤ -s
  positive : ∀ q ∈ Icc 0 Q, 0 < 1-0.01+axialGain L T q+2*q*axialSlope L T q
  left : 0.01 < axialGain L T a
  right : axialGain L T b < 0.005

structure AxisSolution (B : ℝ → ℝ) (δ Q s a b r : ℝ) : Prop where
  bounds : AxisBounds B δ Q s
  positive : 0 < r
  bracket : r^2 ∈ Ioo a b
  within : r^2 ≤ Q
  root : B (r^2) = δ
  unique : ∀ q ∈ Icc 0 Q, B q = δ → q = r^2

theorem AxialChecks.solve {L T : ℝ × ℝ → ℝ} (h : AxialChecks L T Q s a b)
    (hd : ∀ q, HasDerivAt (axialGain L T) (axialSlope L T q) q)
    (hδ : δ ∈ Icc 0.005 0.01) (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Q) :
    ∃ r, AxisSolution (axialGain L T) δ Q s a b r := by
  have H : AxisBounds (axialGain L T) δ Q s := by
    refine ⟨hs,fun q _ => (hd q).differentiableAt,?_,?_⟩
    · intro q hq
      rw [(hd q).deriv]
      exact h.upper q hq
    · intro q hq
      rw [(hd q).deriv]
      linarith [h.positive q hq,hδ.2]
  obtain ⟨r,hr,hb',he,hu⟩ := H.root ha hab hb (hδ.2.trans_lt h.left) (h.right.trans_le hδ.1)
  exact ⟨r,H,hr,hb',hb'.2.le.trans hb,he,hu⟩

abbrev posGain := axialGain (shiftedAxis 1) meanTarget
abbrev offAxisGain := axialGain (shiftedAxis 0) meanTarget
abbrev semGain := axialGain teacherLogit trueTarget

structure LogisticChecks : Prop where
  M : AxialChecks (shiftedAxis 1) meanTarget (1/4) 0.630 0.077687 0.080550
  N : AxialChecks (shiftedAxis 0) meanTarget (1/4) 0.054 0.119890 0.203784
  S : AxialChecks teacherLogit trueTarget (3/4) 0.035 0.575786 0.693856

structure LogisticAxes (δ M N S : ℝ) : Prop where
  pos : AxisSolution posGain δ (1/4) 0.630 0.077687 0.080550 M
  off : AxisSolution offAxisGain δ (1/4) 0.054 0.119890 0.203784 N
  sem : AxisSolution semGain δ (3/4) 0.035 0.575786 0.693856 S

theorem LogisticChecks.roots (h : LogisticChecks) (hδ : δ ∈ Icc 0.005 0.01) :
    ∃ M N S, LogisticAxes δ M N S := by
  obtain ⟨M,hm⟩ := h.M.solve (shiftedAxis_deriv 1) hδ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N,hn⟩ := h.N.solve (shiftedAxis_deriv 0) hδ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨S,hs⟩ := h.S.solve semanticAxis_deriv hδ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨M,N,S,hm,hn,hs⟩

theorem LogisticAxes.cycle {M N S : ℝ} (h : LogisticAxes δ M N S) :
    M < N ∧
    (∀ j : ℕ, (axisStep offAxisGain δ)^[j] M ∈ Icc M N ∧
      (axisStep posGain δ)^[j] N ∈ Icc M N) ∧
    Tendsto (fun n : ℕ => (axisStep offAxisGain δ)^[n] M) atTop (𝓝 N) ∧
    Tendsto (fun n : ℕ => (axisStep posGain δ)^[n] N) atTop (𝓝 M) := by
  have m := h.pos
  have n := h.off
  have hmn : M < N := by nlinarith [m.bracket.2,n.bracket.1,m.positive,n.positive]
  refine ⟨hmn,fun j => ?_,n.bounds.converges n.positive n.within n.root m.positive m.within,
    m.bounds.converges m.positive m.within m.root n.positive n.within⟩
  constructor
  · simpa only [min_eq_left hmn.le,max_eq_right hmn.le] using
      (n.bounds.iterate m.positive hmn.le n.within n.root le_rfl m.within j).1
  · simpa only [min_eq_right hmn.le,max_eq_left hmn.le] using
      (m.bounds.iterate m.positive le_rfl m.within m.root hmn.le n.within j).1

end
end GaussianComparison.Attention.Shortcut
