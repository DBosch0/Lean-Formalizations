import GaussianComparison.Attention.ShortcutHessian

/-! Paper VII, Proposition 2.1. Global remainders for the logistic row loss. -/
namespace GaussianComparison.Attention.Shortcut
open Real
open scoped InnerProductSpace
noncomputable section

private theorem scalar_bound (f d : ℝ → ℝ) (x K : ℝ)
    (hd : ∀ a, HasDerivAt f (d a) a) (hk : ∀ a, |a| ≤ |x| → |d a| ≤ K) :
    |f x - f 0| ≤ K*|x| := by
  have H := (convex_Icc (𝕜 := ℝ) (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (hd a).hasDerivWithinAt)
    (fun a h => by rw [Real.norm_eq_abs]; exact hk a (abs_le.mpr h))
    (show 0 ∈ Set.Icc (-|x|) |x| from abs_le.mp (by simp))
    (show x ∈ Set.Icc (-|x|) |x| from abs_le.mp le_rfl)
  simpa using H

theorem sigmoid_linear_bound (x : ℝ) : |sigmoid x - 1/2| ≤ |x|/4 := by
  have h := scalar_bound sigmoid (fun a => sigmoid a * (1-sigmoid a)) x (1/4)
    hasDerivAt_sigmoid (by
      intro a _
      rw [abs_of_nonneg (mul_nonneg (sigmoid_nonneg _) (sub_nonneg.mpr (sigmoid_le_one _)))]
      nlinarith [sq_nonneg (sigmoid a - 1/2)])
  rw [sigmoid_zero] at h
  convert h using 1 <;> first | ring1 | congr 1; ring1

theorem sigmoid_error (x : ℝ) : |sigmoid x - 1/2 - x/4| ≤ |x|^2/4 := by
  have h := scalar_bound (fun a => sigmoid a - a/4)
    (fun a => sigmoid a*(1-sigmoid a)-1/4) x (|x|/4)
    (fun a => (hasDerivAt_sigmoid a).sub ((hasDerivAt_id' a).div_const 4)) (by
      intro a ha
      rw [show sigmoid a*(1-sigmoid a)-1/4 = -(sigmoid a-1/2)^2 by ring,abs_neg,
        abs_of_nonneg (sq_nonneg _)]
      have h0 : |sigmoid a-1/2| ≤ 1 := abs_le.mpr
        ⟨by linarith [sigmoid_pos a],by linarith [sigmoid_lt_one a]⟩
      nlinarith [sigmoid_linear_bound a,sq_abs (sigmoid a-1/2),abs_nonneg (sigmoid a-1/2)])
  rw [sigmoid_zero] at h
  convert h using 1 <;> first | ring1 | congr 1; ring1

def rowRemainder (t x : ℝ) :=
  residual t x ^ 2 - t^2 + t*x/2 - x^2/16

def rowSlope (t x : ℝ) :=
  score 2 t x + t/2 - x/8

theorem rowRemainder_deriv (t x : ℝ) :
    HasDerivAt (rowRemainder t) (rowSlope t x) x := by
  convert ((((((hasDerivAt_sigmoid x).sub_const (1/2)).sub_const t).pow 2).sub_const
    (t^2)).add (((hasDerivAt_id' x).const_mul t).div_const 2)).sub
      (((hasDerivAt_id' x).pow 2).div_const 16) using 1
  · rfl
  simp [rowSlope,score,residual]
  ring


theorem rowSlope_bound {t : ℝ} (ht : |t| ≤ 1/2) (x : ℝ) :
    |rowSlope t x| ≤ |x|^2/4 := by
  have hr : |residual t x| ≤ 1 := by
    unfold residual
    rw [abs_le] at ht ⊢
    constructor <;> linarith [sigmoid_pos x,sigmoid_lt_one x]
  have he : rowSlope t x = (sigmoid x-1/2-x/4)/2 -
      2*residual t x*(sigmoid x-1/2)^2 := by
    unfold rowSlope score residual
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (sigmoid_linear_bound x) 2
  nlinarith [sigmoid_error x,mul_le_mul_of_nonneg_right hr (sq_nonneg |sigmoid x-1/2|)]

theorem rowRemainder_bound {t : ℝ} (ht : |t| ≤ 1/2) (x : ℝ) :
    |rowRemainder t x| ≤ |x|^3/4 := by
  have h := scalar_bound _ _ x (|x|^2/4) (rowRemainder_deriv t) (fun a ha =>
    (rowSlope_bound ht a).trans (by gcongr))
  rw [show rowRemainder t 0 = 0 by simp [rowRemainder,residual,sigmoid_zero],sub_zero] at h
  convert h using 1
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem logit_bound (x p w : E) : |logit x p w| ≤ ‖x‖*‖p‖*‖w‖^2 := by
  rw [logit,abs_mul]
  apply (mul_le_mul (abs_real_inner_le_norm x w) (abs_real_inner_le_norm p w)
    (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem sym_bound (x p w : E) : ‖symOp x p w‖ ≤ 2*‖x‖*‖p‖*‖w‖ := by
  rw [sym_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  apply (add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x w) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm p w) (norm_nonneg _))).trans
  exact le_of_eq (by ring)

theorem loss_sixth {t : ℝ} (ht : |t| ≤ 1/2) (x p w : E) :
    |rowRemainder t (logit x p w)| ≤ (‖x‖*‖p‖)^3/4 * ‖w‖^6 := by
  apply (rowRemainder_bound ht _).trans
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (logit_bound x p w) 3)
    (by norm_num : (0:ℝ) ≤ 4)).trans
  exact le_of_eq (by ring)

def remainderGrad (x p : E) (t : ℝ) (w : E) :=
  rowSlope t (logit x p w) • symOp x p w

theorem remainder_deriv (x p w : E) (t : ℝ) :
    HasFDerivAt (fun z => rowRemainder t (logit x p z)) (innerSL ℝ (remainderGrad x p t w)) w := by
  apply ((rowRemainder_deriv t _).comp_hasFDerivAt w (logit_deriv x p w)).congr_fderiv
  ext v
  simp [remainderGrad]

theorem gradient_fifth {t : ℝ} (ht : |t| ≤ 1/2) (x p w : E) :
    ‖remainderGrad x p t w‖ ≤ (‖x‖*‖p‖)^3/2 * ‖w‖^5 := by
  rw [remainderGrad,norm_smul,Real.norm_eq_abs]
  have h := (rowSlope_bound ht _).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (logit_bound x p w) 2) (by norm_num : (0:ℝ) ≤ 4))
  apply (mul_le_mul h (sym_bound x p w) (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)


open MeasureTheory Filter Topology

theorem slope_norm {t : ℝ} (ht : |t| ≤ 1/2) (x p w : E) :
    ‖innerSL ℝ (remainderGrad x p t w)‖ ≤ (‖x‖*‖p‖)^3/2 * ‖w‖^5 := by
  refine ((innerSL ℝ).le_opNorm _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ)).trans
    (gradient_fifth ht x p w)

variable {Ω : Type*} [TopologicalSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}
  {X P : Ω → E} {T : Ω → ℝ}

def meanError (μ : Measure Ω) (X P : Ω → E) (T : Ω → ℝ) (w : E) :=
  ∫ a, rowRemainder (T a) (logit (X a) (P a) w) ∂μ

def rowMoment (μ : Measure Ω) (X P : Ω → E) :=
  ∫ a, (‖X a‖*‖P a‖)^3 ∂μ

omit [TopologicalSpace Ω] [SecondCountableTopology Ω] [OpensMeasurableSpace Ω] in
theorem mean_sixth (ht : ∀ a, |T a| ≤ 1/2)
    (hi : Integrable (fun a => (‖X a‖*‖P a‖)^3) μ) (w : E) :
    |meanError μ X P T w| ≤ rowMoment μ X P / 4 * ‖w‖^6 := by
  have h := norm_integral_le_of_norm_le
    (f := fun a => rowRemainder (T a) (logit (X a) (P a) w))
    ((hi.div_const 4).mul_const (‖w‖^6))
    (ae_of_all _ (fun a => by rw [Real.norm_eq_abs]; exact loss_sixth (ht a) _ _ _))
  simpa only [meanError,rowMoment,Real.norm_eq_abs,integral_mul_const,integral_div] using h

omit [SecondCountableTopology Ω] in
theorem remainder_integrable (hx : Continuous X) (hp : Continuous P) (hc : Continuous T)
    (ht : ∀ a, |T a| ≤ 1/2) (hi : Integrable (fun a => (‖X a‖*‖P a‖)^3) μ) (w : E) :
    Integrable (fun a => rowRemainder (T a) (logit (X a) (P a) w)) μ := by
  apply ((hi.div_const 4).mul_const (‖w‖^6)).mono'
  · apply Continuous.aestronglyMeasurable
    unfold rowRemainder residual logit
    fun_prop
  exact ae_of_all _ (fun a => by rw [Real.norm_eq_abs]; exact loss_sixth (ht a) _ _ _)

theorem mean_deriv (hx : Continuous X) (hp : Continuous P) (hc : Continuous T)
    (ht : ∀ a, |T a| ≤ 1/2) (hi : Integrable (fun a => (‖X a‖*‖P a‖)^3) μ) (w : E) :
    HasFDerivAt (meanError μ X P T)
      (∫ a, innerSL ℝ (remainderGrad (X a) (P a) (T a) w) ∂μ) w := by
  have hr : {z : E | ‖z‖ < ‖w‖+1} ∈ 𝓝 w :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith : ‖w‖ < ‖w‖ + 1))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z a => rowRemainder (T a) (logit (X a) (P a) z))
    (F' := fun z a => innerSL ℝ (remainderGrad (X a) (P a) (T a) z)) hr
    (Eventually.of_forall fun z => (remainder_integrable hx hp hc ht hi z).aestronglyMeasurable)
    (remainder_integrable hx hp hc ht hi w) ?_ ?_
    ((hi.div_const 2).mul_const ((‖w‖+1)^5)) ?_
  · have : SecondCountableTopologyEither Ω (E →L[ℝ] ℝ) := ⟨Or.inl inferInstance⟩
    apply Continuous.aestronglyMeasurable
    simp only [remainderGrad,rowSlope,score,residual,logit,sym_apply]
    fun_prop
  · refine ae_of_all _ fun a z hz => (slope_norm (ht a) _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hz) _) (by positivity)
  · exact ae_of_all _ fun a z _ => remainder_deriv _ _ _ _

theorem mean_fifth (hx : Continuous X) (hp : Continuous P) (hc : Continuous T)
    (ht : ∀ a, |T a| ≤ 1/2) (hi : Integrable (fun a => (‖X a‖*‖P a‖)^3) μ) (w : E) :
    ‖fderiv ℝ (meanError μ X P T) w‖ ≤ rowMoment μ X P / 2 * ‖w‖^5 := by
  rw [(mean_deriv hx hp hc ht hi w).fderiv]
  have h := norm_integral_le_of_norm_le
    (f := fun a => innerSL ℝ (remainderGrad (X a) (P a) (T a) w))
    ((hi.div_const 2).mul_const (‖w‖^5)) (ae_of_all _ (fun a => slope_norm (ht a) _ _ _))
  simpa only [rowMoment,integral_mul_const,integral_div] using h


def meanRow (μ : Measure Ω) (X P : Ω → E) (T : Ω → ℝ) (w : E) :=
  ∫ a, residual (T a) (logit (X a) (P a) w)^2 ∂μ

def weightedMoment (μ : Measure Ω) (X P : Ω → E) (T : Ω → ℝ) (w : E) :=
  ∫ a, T a * logit (X a) (P a) w ∂μ

def fourthMoment (μ : Measure Ω) (X P : Ω → E) (w : E) :=
  ∫ a, logit (X a) (P a) w ^ 2 ∂μ

variable [IsFiniteMeasure μ]

omit [SecondCountableTopology Ω] in
theorem row_integrable (hx : Continuous X) (hp : Continuous P) (hc : Continuous T)
    (ht : ∀ a, |T a| ≤ 1/2) (w : E) :
    Integrable (fun a => residual (T a) (logit (X a) (P a) w)^2) μ := by
  refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun a => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold residual logit
    fun_prop
  have h : |residual (T a) (logit (X a) (P a) w)| ≤ 1 := by
    have h := abs_le.mp (ht a)
    unfold residual
    rw [abs_le]
    constructor <;> linarith [sigmoid_pos (logit (X a) (P a) w), sigmoid_lt_one (logit (X a) (P a) w)]
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) h

omit [SecondCountableTopology Ω] in
theorem mean_row_expansion (hx : Continuous X) (hp : Continuous P) (hc : Continuous T)
    (ht : ∀ a, |T a| ≤ 1/2) (hi : Integrable (fun a => (‖X a‖*‖P a‖)^3) μ) (w : E) :
    meanRow μ X P T w - meanRow μ X P T 0 =
      -weightedMoment μ X P T w / 2 + fourthMoment μ X P w / 16 + meanError μ X P T w := by
  have h0 (a : Ω) : residual (T a) (logit (X a) (P a) 0)^2 = (T a)^2 := by
    simp [residual,logit,sigmoid_zero]
  have hz := row_integrable (μ := μ) hx hp hc ht 0
  simp_rw [h0] at hz
  have h4 : Integrable (fun a => logit (X a) (P a) w ^ 2) μ := by
    refine (((integrable_const (1:ℝ)).add hi).mul_const (‖w‖^4)).mono' ?_ (ae_of_all _ fun a => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold logit
      fun_prop
    rw [Real.norm_eq_abs,abs_pow]
    apply (pow_le_pow_left₀ (abs_nonneg _) (logit_bound _ _ _) 2).trans
    rw [mul_pow,← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h (b : ℝ) (hb : 0 ≤ b) : b^2 ≤ 1+b^3 := by
      nlinarith [mul_nonneg hb (sq_nonneg (b-1)),sq_nonneg b,mul_nonneg (sq_nonneg b) (show 0 ≤ b from hb),
        mul_nonneg (sq_nonneg (b-1)) (show 0 ≤ b+1 by linarith)]
    exact h _ (by positivity)
  have h2 : Integrable (fun a => T a * logit (X a) (P a) w) μ := by
    refine (hz.add h4).mono' ?_ (ae_of_all _ fun a => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold logit
      fun_prop
    rw [Real.norm_eq_abs,abs_le]
    dsimp
    constructor <;> nlinarith [sq_nonneg (T a + logit (X a) (P a) w),
      sq_nonneg (T a - logit (X a) (P a) w)]
  unfold meanRow weightedMoment fourthMoment meanError rowRemainder
  simp_rw [h0]
  have hw := row_integrable (μ := μ) hx hp hc ht w
  erw [integral_sub ((hw.sub hz).add (h2.div_const 2)) (h4.div_const 16),
    integral_add (hw.sub hz) (h2.div_const 2),integral_sub hw hz,integral_div,integral_div]
  ring

end
end GaussianComparison.Attention.Shortcut
