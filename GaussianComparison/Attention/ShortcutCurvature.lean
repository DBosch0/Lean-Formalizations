import GaussianComparison.Attention.ShortcutSymmetry

/-! Section 5. The full population Jacobian and its quadratic variation at zero. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped InnerProductSpace
noncomputable section

def scoreD (t l : ℝ) := 2 * logisticSlope (1/2+t) l

theorem score_deriv (t l : ℝ) : HasDerivAt (score 2 t) (scoreD t l) l := by
  have he : score 2 t = fun x => 2 * logisticFactor (1/2+t) x := by
    ext x
    unfold score residual logisticFactor
    ring
  rw [he]
  exact (logisticFactor_deriv _ _).const_mul _

theorem score_bounds {t : ℝ} (ht : |t| ≤ 1/2) (l : ℝ) :
    |score 2 t l| ≤ 1/2 ∧ |scoreD t l| ≤ 1 := by
  rw [abs_le] at ht
  obtain ⟨ha,hb⟩ := logisticFactor_bounds
    (show 1/2+t ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) l
  have he : score 2 t l = 2*logisticFactor (1/2+t) l := by
    unfold score residual logisticFactor
    ring
  rw [he,scoreD,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> linarith

theorem score_variation {t : ℝ} (ht : |t| ≤ 1/2) (l : ℝ) :
    |score 2 t l - score 2 t 0| ≤ |l| := by
  have H := (convex_Icc (𝕜 := ℝ) (-|l|) |l|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (score_deriv t a).hasDerivWithinAt)
    (fun a _ => by rw [Real.norm_eq_abs]; exact (score_bounds ht a).2)
    (show 0 ∈ Set.Icc (-|l|) |l| from abs_le.mp (by simp))
    (show l ∈ Set.Icc (-|l|) |l| from abs_le.mp le_rfl)
  simpa using H

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rowHessian (x p : E) (t : ℝ) (w : E) : E →L[ℝ] E :=
  scoreD t (logit x p w) • (innerSL ℝ (symOp x p w)).smulRight (symOp x p w) +
    score 2 t (logit x p w) • symOp x p

theorem rowGrad_deriv (x p w : E) (t : ℝ) :
    HasFDerivAt (rowGrad x p 2 t) (rowHessian x p t w) w := by
  have hd := (score_deriv t _).comp_hasFDerivAt w (logit_deriv x p w)
  apply (hd.smul (symOp x p).hasFDerivAt).congr_fderiv
  ext y
  simp only [Function.comp_apply,rowHessian,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
  module

theorem rowGrad_norm {t : ℝ} (ht : |t| ≤ 1/2) (x p w : E) :
    ‖rowGrad x p 2 t w‖ ≤ ‖x‖*‖p‖*‖w‖ := by
  rw [rowGrad,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (score_bounds ht _).1 (sym_bound _ _ _) (norm_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))

theorem rowHessian_zero (x p : E) (t : ℝ) :
    rowHessian x p t 0 = score 2 t 0 • symOp x p := by
  ext y
  simp [rowHessian,logit]

theorem rowHessian_diff {t : ℝ} (ht : |t| ≤ 1/2) (x p w : E) :
    ‖rowHessian x p t w - rowHessian x p t 0‖ ≤ 6*(‖x‖*‖p‖)^2*‖w‖^2 := by
  rw [rowHessian_zero,rowHessian,add_sub_assoc,← sub_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    ContinuousLinearMap.norm_smulRight_apply]
  have hs : ‖symOp x p‖ ≤ 2*‖x‖*‖p‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (sym_bound _ _)
  have hi : ‖innerSL ℝ (symOp x p w)‖ ≤ 2*‖x‖*‖p‖*‖w‖ :=
    ((innerSL ℝ).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_innerSL_le ℝ)).trans (sym_bound _ _ _))
  apply (add_le_add (mul_le_mul (score_bounds ht _).2
    (mul_le_mul hi (sym_bound x p w) (norm_nonneg _) (by positivity)) (by positivity) zero_le_one)
    (mul_le_mul ((score_variation ht _).trans (logit_bound x p w)) hs
      (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

theorem rowHessian_norm {t : ℝ} (ht : |t| ≤ 1/2) (x p w : E) :
    ‖rowHessian x p t w‖ ≤ 6*(‖x‖*‖p‖)^2*‖w‖^2 + ‖x‖*‖p‖ := by
  refine (norm_le_norm_sub_add _ (rowHessian x p t 0)).trans (add_le_add
    (rowHessian_diff ht _ _ _) ?_)
  rw [rowHessian_zero,norm_smul,Real.norm_eq_abs]
  have hs : ‖symOp x p‖ ≤ 2*‖x‖*‖p‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (sym_bound _ _)
  exact (mul_le_mul (score_bounds ht _).1 hs (norm_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))


def rowSize (g : E) (a : E × E) := ‖shiftedToken g a‖*‖shiftedDiff g a‖
def tokenGrad (g v w : E) (a : E × E) :=
  rowGrad (shiftedToken g a) (shiftedDiff g a) 2 (targetField v a) w
def tokenHess (g v w : E) (a : E × E) :=
  rowHessian (shiftedToken g a) (shiftedDiff g a) (targetField v a) w

theorem tokenGrad_cont (g v w : E) : Continuous (tokenGrad g v w) := by
  obtain ⟨hx,hp⟩ := shifted_cont g
  have ht := target_cont v
  unfold tokenGrad rowGrad score logit residual
  simp only [sym_apply]
  fun_prop

theorem tokenHess_cont (g v w : E) : Continuous (tokenHess g v w) := by
  obtain ⟨hx,hp⟩ := shifted_cont g
  have ht := target_cont v
  have tensor {X Y : E × E → E} (hX : Continuous X) (hY : Continuous Y) :
      Continuous (fun a => (innerSL ℝ (X a)).smulRight (Y a)) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂.comp
      (((innerSL ℝ).continuous.comp hX).prodMk hY)
  have hs : Continuous (fun a => symOp (shiftedToken g a) (shiftedDiff g a)) :=
    (tensor hx hp).add (tensor hp hx)
  have hw : Continuous (fun a => symOp (shiftedToken g a) (shiftedDiff g a) w) :=
    hs.clm_apply continuous_const
  unfold tokenHess rowHessian
  have hd : Continuous (fun a => scoreD (targetField v a) (logit (shiftedToken g a) (shiftedDiff g a) w)) := by
    unfold scoreD logisticSlope logit; fun_prop
  have hc : Continuous (fun a => score 2 (targetField v a) (logit (shiftedToken g a) (shiftedDiff g a) w)) := by
    unfold score residual logit; fun_prop
  exact (hd.smul (tensor hw hw)).add (hc.smul hs)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem size_moments (g : E) :
    Integrable (rowSize g) (tokenLaw E) ∧
    Integrable (fun a => rowSize g a ^ 2) (tokenLaw E) := by
  have hc : Continuous (rowSize g) := (shifted_cont g).1.norm.mul (shifted_cont g).2.norm
  have hi : Integrable (fun a => rowSize g a ^ 3) (tokenLaw E) := token_moment g
  have hp (a : E × E) : 0 ≤ rowSize g a := by unfold rowSize; positivity
  have hb (a : E × E) (n : ℕ) (hn : n ≤ 3) : ‖rowSize g a ^ n‖ ≤ rowSize g a ^ 3 + 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hp _) _)]
    rcases le_total (rowSize g a) 1 with h|h
    · exact (pow_le_one₀ (hp _) h).trans (le_add_of_nonneg_left (pow_nonneg (hp _) _))
    · exact (pow_le_pow_right₀ h hn).trans (by linarith)
  have h := hi.add (integrable_const (1:ℝ))
  exact ⟨h.mono' hc.aestronglyMeasurable (ae_of_all _ fun a => by simpa using hb a 1 (by decide)),
    h.mono' (hc.pow 2).aestronglyMeasurable (ae_of_all _ fun a => hb a 2 (by decide))⟩

theorem tokenGrad_int (g v w : E) : Integrable (tokenGrad g v w) (tokenLaw E) :=
  ((size_moments g).1.mul_const ‖w‖).mono' (tokenGrad_cont g v w).aestronglyMeasurable
    (ae_of_all _ fun a => rowGrad_norm (target_bound v a) _ _ _)

theorem tokenHess_int (g v w : E) : Integrable (tokenHess g v w) (tokenLaw E) :=
  ((((size_moments g).2.const_mul 6).mul_const (‖w‖^2)).add (size_moments g).1).mono'
    (tokenHess_cont g v w).aestronglyMeasurable
    (ae_of_all _ fun a => rowHessian_norm (target_bound v a) _ _ _)

def avgGrad (g v w : E) := ∫ a, tokenGrad g v w a ∂tokenLaw E
def avgHess (g v w : E) := ∫ a, tokenHess g v w a ∂tokenLaw E
def curvature (g : E) := 6 * ∫ a, rowSize g a ^ 2 ∂tokenLaw E

theorem avgGrad_deriv (g v w : E) : HasFDerivAt (avgGrad g v) (avgHess g v w) w := by
  have hr : {z : E | ‖z‖ < ‖w‖+1} ∈ 𝓝 w :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith : ‖w‖ < ‖w‖ + 1))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := tokenGrad g v) (F' := tokenHess g v) hr
    (Eventually.of_forall fun z => (tokenGrad_int g v z).aestronglyMeasurable)
    (tokenGrad_int g v w) (tokenHess_int g v w).aestronglyMeasurable
    (ae_of_all _ fun a z hz => ?_)
    ((((size_moments g).2.const_mul 6).mul_const ((‖w‖+1)^2)).add (size_moments g).1)
    (ae_of_all _ fun a z _ => rowGrad_deriv _ _ _ _)
  apply (rowHessian_norm (target_bound v a) _ _ _).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hz) 2)
    (by positivity)) le_rfl

theorem avgHess_diff (g v w : E) :
    ‖avgHess g v w - avgHess g v 0‖ ≤ curvature g * ‖w‖^2 := by
  unfold avgHess
  rw [← integral_sub (tokenHess_int _ _ _) (tokenHess_int _ _ _)]
  apply (norm_integral_le_of_norm_le (((size_moments g).2.const_mul 6).mul_const (‖w‖^2))
    (ae_of_all _ fun a => rowHessian_diff (target_bound v a) _ _ _)).trans
  rw [integral_mul_const,integral_const_mul]
  exact le_rfl


theorem rowAverage_deriv (g v w : E) :
    HasFDerivAt (rowAverage g v) (innerSL ℝ (avgGrad g v w)) w := by
  have hr : {z : E | ‖z‖ < ‖w‖+1} ∈ 𝓝 w :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith : ‖w‖ < ‖w‖ + 1))
  have hi (z : E) : Integrable (sampleRow g v z) (tokenLaw E) :=
    row_integrable (shifted_cont _).1 (shifted_cont _).2 (target_cont _) (target_bound _) _
  let L : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ
  change HasFDerivAt (rowAverage g v) (L (∫ a, tokenGrad g v w a ∂tokenLaw E)) w
  rw [← L.integral_comp_comm (tokenGrad_int _ _ _)]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := sampleRow g v) (F' := fun z a => L (tokenGrad g v z a)) hr
    (Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi w)
    (L.integrable_comp (tokenGrad_int g v w)).aestronglyMeasurable
    (ae_of_all _ fun a z hz => ?_) ((size_moments g).1.mul_const (‖w‖+1))
    (ae_of_all _ fun a z _ => ?_)
  · apply (L.le_opNorm _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ)).trans
    exact (rowGrad_norm (target_bound v a) _ _ _).trans
      (mul_le_mul_of_nonneg_left (le_of_lt hz) (by positivity))
  · have hd := row_deriv (shiftedToken g a) (shiftedDiff g a) 2 (targetField v a) z
    unfold rowLoss at hd
    rw [show (2:ℝ)/2=1 by norm_num] at hd
    simp only [one_mul] at hd
    exact hd

theorem exact_pop_gradient (g v : E) (ρ : ℝ) (w : E) :
    gradient (population g v ρ) w = (1/2:ℝ) • avgGrad g v w + ρ • w := by
  have he : population g v ρ = fun x => (1/2:ℝ)*rowAverage g v x + ρ/2 * ‖x‖^2 := by
    ext x
    rw [population,rowAverage_neg]
    ring
  rw [he]
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  apply (((rowAverage_deriv g v w).const_mul (1/2:ℝ)).add (ridge_deriv ρ w)).congr_fderiv
  ext y
  simp

def popJac (g v : E) (ρ : ℝ) (w : E) :=
  (1-2*ρ) • ContinuousLinearMap.id ℝ E - avgHess g v w

theorem logisticMap_deriv (u v : E) (ρ : ℝ) (w : E) (b : Bool) :
    HasFDerivAt (logisticMap u v ρ b) (popJac (positionGate u b) v ρ w) w := by
  have he : logisticMap u v ρ b = fun x =>
      (1-2*ρ) • x - avgGrad (positionGate u b) v x := by
    funext x
    unfold logisticMap popStep positionGate
    rw [exact_pop_gradient]
    module
  rw [he]
  exact ((hasFDerivAt_id w).const_smul (1-2*ρ)).sub (avgGrad_deriv _ _ _)

theorem popJac_diff (g v : E) (ρ : ℝ) (w : E) :
    ‖popJac g v ρ w - popJac g v ρ 0‖ ≤ curvature g * ‖w‖^2 := by
  unfold popJac
  rw [sub_sub_sub_cancel_left,norm_sub_rev]
  exact avgHess_diff g v w


omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem linPart_clm (g v : E) (ρ : ℝ) :
    ∃ L : E →L[ℝ] E, ∀ x, L x = linPart g v ρ x := by
  refine ⟨offGain ρ • ContinuousLinearMap.id ℝ E +
    (2*tau teacherLaw) • (innerSL ℝ g).smulRight g +
    (beta teacherLaw - tau teacherLaw/4) • (innerSL ℝ v).smulRight v,fun x => ?_⟩
  simp only [linPart,add_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,mul_smul]

variable {u v : E}

theorem logisticMap_zero (u v : E) (ρ : ℝ) (b : Bool) :
    logisticMap u v ρ b 0 = 0 := by
  unfold logisticMap popStep
  rw [exact_pop_gradient]
  simp [avgGrad,tokenGrad,rowGrad]

theorem popJac_origin (h : Axes u v) (ρ : ℝ) (b : Bool) (x : E) :
    popJac (positionGate u b) v ρ 0 x = linPart (positionGate u b) v ρ x := by
  obtain ⟨L,hL⟩ := linPart_clm (positionGate u b) v ρ
  have hd : HasFDerivAt (logisticMap u v ρ b) L 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
    intro ε hε
    let K := 2+4*|popConstant (positionGate u b)|
    have ht : Tendsto (fun z : E => K * ‖z‖^2) (𝓝 0) (𝓝 0) := by
      simpa using ((tendsto_id (α := E) (x := 𝓝 0)).norm.pow 2).const_mul K
    filter_upwards [ht.eventually (gt_mem_nhds hε), Metric.ball_mem_nhds (0:E) zero_lt_one] with z hz hb
    simp only [zero_add,logisticMap_zero,sub_zero,hL]
    have hw : ‖z‖ ≤ 1 := by simpa [Metric.mem_ball] using le_of_lt (Metric.mem_ball.mp hb)
    refine (pop_step_bound u v ρ h.unitU h.unitV z hw b).trans ?_
    change K*‖z‖^3 ≤ ε*‖z‖
    rw [pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg _)
  rw [(logisticMap_deriv u v ρ 0 b).unique hd,hL]

theorem logistic_deviation (h : Axes u v) (ρ : ℝ) (b : Bool) {x y : E} {R : ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    let g := positionGate u b
    ‖logisticMap u v ρ b x - logisticMap u v ρ b y - linPart g v ρ (x-y)‖ ≤
      curvature g * R^2 * ‖x-y‖ := by
  intro g
  have hc : 0 ≤ curvature g := by
    unfold curvature
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  let F := logisticMap u v ρ b
  let L := popJac g v ρ 0
  have hd (z : E) : HasFDerivAt (fun w => F w - L w) (popJac g v ρ z - L) z :=
    (logisticMap_deriv u v ρ z b).sub L.hasFDerivAt
  have hm := (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivWithinAt)
    (fun z hz => (popJac_diff g v ρ z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (show ‖z‖ ≤ R by simpa using hz) 2) hc))
    (show y ∈ Metric.closedBall (0:E) R by simpa) (show x ∈ Metric.closedBall (0:E) R by simpa)
  rw [← popJac_origin h ρ b,map_sub]
  convert hm using 2
  change F x - F y - (L x - L y) = _
  abel


theorem coordinate_deviation (h : Axes u v) (ρ : ℝ) (b : Bool) (w a : E) (ha : ‖a‖ = 1)
    (hu : u = a ∨ ⟪a,u⟫_ℝ = 0) (hv : v = a ∨ ⟪a,v⟫_ℝ = 0)
    {L : ℝ} (hl : ∀ x, ⟪a,linPart (positionGate u b) v ρ x⟫_ℝ = L*⟪a,x⟫_ℝ) :
    |⟪a,logisticMap u v ρ b w⟫_ℝ - L*⟪a,w⟫_ℝ| ≤
      curvature (positionGate u b) * ‖w‖^2 * |⟪a,w⟫_ℝ| := by
  let y := w - ⟪a,w⟫_ℝ • a
  have ho : ⟪a,y⟫_ℝ = 0 := by simp [y,inner_sub_right,inner_smul_right,ha]
  have he : w-y = ⟪a,w⟫_ℝ • a := by unfold y; abel
  have hy : ‖y‖ ≤ ‖w‖ := by
    have hid : w = y + ⟪a,w⟫_ℝ • a := by unfold y; abel
    have H := norm_add_sq_real y (⟪a,w⟫_ℝ • a)
    rw [← hid,inner_smul_right,real_inner_comm a y,ho] at H
    nlinarith [norm_nonneg w,sq_nonneg ‖⟪a,w⟫_ℝ • a‖]
  have hz : ⟪a,logisticMap u v ρ b y⟫_ℝ = 0 :=
    popStep_zero_coordinate a ha hu hv h.unitV ρ ho b
  have H := (abs_real_inner_le_norm a _).trans
    (mul_le_mul_of_nonneg_left (logistic_deviation h ρ b le_rfl hy) (norm_nonneg _))
  rw [ha,one_mul,inner_sub_right,hl,inner_sub_right,hz,inner_sub_right,ho,sub_zero,sub_zero,
    he,norm_smul,Real.norm_eq_abs,ha,mul_one] at H
  exact H

def positionGain (ρ : ℝ) (b : Bool) := offGain ρ + (if b then 2*tau teacherLaw else 0)

theorem position_deviation (h : Axes u v) (ρ : ℝ) (b : Bool) (w : E) :
    |⟪u,logisticMap u v ρ b w⟫_ℝ - positionGain ρ b * ⟪u,w⟫_ℝ| ≤
      curvature (positionGate u b) * ‖w‖^2 * |⟪u,w⟫_ℝ| := by
  apply coordinate_deviation h ρ b w u h.unitU (.inl rfl) (.inr h.orth)
  intro x
  cases b <;> simp [linPart,positionGain,positionGate,inner_add_right,inner_smul_right,
    h.orth,h.unitU]
  ring

theorem semantic_deviation (h : Axes u v) (ρ : ℝ) (b : Bool) (w : E) :
    |⟪v,logisticMap u v ρ b w⟫_ℝ - teacherGain ρ * ⟪v,w⟫_ℝ| ≤
      curvature (positionGate u b) * ‖w‖^2 * |⟪v,w⟫_ℝ| := by
  have ho : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
  apply coordinate_deviation h ρ b w v h.unitV (.inr ho) (.inl rfl)
  intro x
  cases b <;> simp [linPart,teacherGain,offGain,positionGate,inner_add_right,inner_smul_right,
    ho,h.unitV] <;> ring

theorem residual_deviation (h : Axes u v) (ρ : ℝ) (b : Bool) (w : E) :
    ‖normalPart u v (logisticMap u v ρ b w) - offGain ρ • normalPart u v w‖ ≤
      curvature (positionGate u b) * ‖w‖^2 * ‖normalPart u v w‖ := by
  let K := LinearMap.ker (normalPart u v)
  have ho : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
  have hu : u ∈ K := by
    rw [LinearMap.mem_ker,normal_apply]
    simp [ho,h.unitU]
  have hv : v ∈ K := by
    rw [LinearMap.mem_ker,normal_apply]
    simp [h.orth,h.unitV]
  let y := ⟪u,w⟫_ℝ • u + ⟪v,w⟫_ℝ • v
  have hy : y ∈ K := K.add_mem (K.smul_mem _ hu) (K.smul_mem _ hv)
  have he : w-y = normalPart u v w := by rw [normal_apply]; unfold y; abel
  have hb : ‖y‖ ≤ ‖w‖ := by
    have ht : ‖y‖^2 = ⟪u,w⟫_ℝ^2 + ⟪v,w⟫_ℝ^2 := by
      unfold y
      rw [norm_add_sq_real]
      simp [norm_smul,inner_smul_right,real_inner_smul_left,h.orth,h.unitU,h.unitV]
    nlinarith [normal_decomp u v h.unitU h.unitV h.orth w,sq_nonneg ‖normalPart u v w‖,norm_nonneg w]
  have hf : normalPart u v (logisticMap u v ρ b y) = 0 :=
    popStep_mem K (.inl hu) (.inl hv) h.unitV ρ hy b
  have hz : normalPart u v y = 0 := hy
  have H := (normal_bound u v h.unitU h.unitV h.orth _).trans (logistic_deviation h ρ b le_rfl hb)
  rw [map_sub,map_sub,hf,sub_zero,positionGate,normal_linear u v h.unitU h.unitV h.orth,
    map_sub,hz,sub_zero,he] at H
  exact H


theorem logistic_lipschitz (u v : E) (ρ : ℝ) (b : Bool) (R : ℝ) :
    ∃ D : ℝ, 1 < D ∧ ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖logisticMap u v ρ b x - logisticMap u v ρ b y‖ ≤ D*‖x-y‖ := by
  let g := positionGate u b
  let D := curvature g * R^2 + ‖popJac g v ρ 0‖
  refine ⟨max D 2,lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_max_right _ _),?_⟩
  intro x y hx hy
  have hc : 0 ≤ curvature g := mul_nonneg (by norm_num : (0:ℝ)≤6) (integral_nonneg fun _ => sq_nonneg _)
  have hb (z : E) (hz : z ∈ Metric.closedBall (0:E) R) : ‖popJac g v ρ z‖ ≤ max D 2 := by
    refine (norm_le_norm_sub_add _ (popJac g v ρ 0)).trans (le_trans ?_ (le_max_left _ _))
    exact add_le_add ((popJac_diff _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (show ‖z‖ ≤ R by simpa using hz) 2) hc)) le_rfl
  exact (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (logisticMap_deriv u v ρ z b).hasFDerivWithinAt) hb (by simpa) (by simpa)

theorem logistic_continuous (u v : E) (ρ : ℝ) (b : Bool) :
    Continuous (logisticMap u v ρ b) :=
  continuous_iff_continuousAt.mpr fun w => (logisticMap_deriv u v ρ w b).continuousAt

def curvatureMax (u : E) := max (curvature u) (curvature (0:E))

theorem curvature_bound (u : E) (b : Bool) :
    0 ≤ curvature (positionGate u b) ∧ curvature (positionGate u b) ≤ curvatureMax u := by
  refine ⟨?_,?_⟩
  · unfold curvature
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  · cases b
    · exact le_max_right _ _
    · exact le_max_left _ _

theorem relative_step (h : Axes u v) (ρ : ℝ) (b : Bool) (w : E) (hb : 0 ≤ offGain ρ) :
    let y := logisticMap u v ρ b w
    let k := curvatureMax u * ‖w‖^2
    |⟪u,y⟫_ℝ - positionGain ρ b * ⟪u,w⟫_ℝ| ≤ k * |⟪u,w⟫_ℝ| ∧
    |⟪v,y⟫_ℝ - teacherGain ρ * ⟪v,w⟫_ℝ| ≤ k * |⟪v,w⟫_ℝ| ∧
    |‖normalPart u v y‖ - offGain ρ * ‖normalPart u v w‖| ≤ k * ‖normalPart u v w‖ := by
  intro y k
  have he := mul_le_mul_of_nonneg_right (curvature_bound u b).2 (sq_nonneg ‖w‖)
  refine ⟨(position_deviation h ρ b w).trans (mul_le_mul_of_nonneg_right he (abs_nonneg _)),
    (semantic_deviation h ρ b w).trans (mul_le_mul_of_nonneg_right he (abs_nonneg _)),?_⟩
  have hr := (abs_norm_sub_norm_le _ _).trans (residual_deviation h ρ b w)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

end
end GaussianComparison.Attention.Shortcut
