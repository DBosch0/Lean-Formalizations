import GaussianComparison.Attention.ShortcutCurvature

/-! Paper VII, Theorem 6.4. Dimension-free cubic control by polarisation. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem polar_score {t : ℝ} (ht : |t| ≤ 1/2) (x p w z : E) :
    |⟪z,rowGrad x p 2 t w - rowHessian x p t 0 w⟫_ℝ| ≤
      logit x p w ^ 2 + (logit x p (w+z)^2 + logit x p (w-z)^2) / 8 := by
  have he : ⟪z,symOp x p w⟫_ℝ = (logit x p (w+z) - logit x p (w-z))/2 := by
    simp only [sym_apply,inner_add_right,inner_smul_right,real_inner_comm z,logit,inner_sub_right]
    ring
  rw [rowHessian_zero,smul_apply,rowGrad,← sub_smul,
    inner_smul_right,he,abs_mul]
  refine (mul_le_mul_of_nonneg_right (score_variation ht _) (abs_nonneg _)).trans ?_
  rw [← abs_mul,abs_le]
  generalize logit x p w = a
  generalize logit x p (w+z) = b
  generalize logit x p (w-z) = c
  constructor <;> nlinarith [sq_nonneg (4*a+(b-c)),sq_nonneg (4*a-(b-c)),sq_nonneg (b+c)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def offSquare (w : E) (a : E × E) := logit (shiftedToken 0 a) (shiftedDiff 0 a) w ^ 2

theorem off_square (w : E) :
    Integrable (offSquare w) (tokenLaw E) ∧
    (∫ a, offSquare w a ∂tokenLaw E) = ‖w‖^4/4 := by
  constructor
  · refine ((size_moments (0:E)).2.mul_const (‖w‖^4)).mono' ?_ (ae_of_all _ fun a => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold offSquare logit shiftedDiff shiftedToken
      fun_prop
    rw [offSquare,Real.norm_eq_abs,abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (logit_bound _ _ _) 2).trans ?_
    rw [mul_pow,← pow_mul]
    exact le_rfl
  · change fourthMoment _ _ _ _ = _
    rw [population_fourth,inner_zero_left]
    ring

theorem off_polar_integral (v w z : E) (hz : ‖z‖ = ‖w‖) :
    |⟪z,avgGrad 0 v w - avgHess 0 v 0 w⟫_ℝ| ≤ 3/4 * ‖w‖^4 := by
  have hi := tokenGrad_int 0 v w
  have hh := tokenHess_int 0 v 0
  have hj := hh.apply_continuousLinearMap w
  obtain ⟨ha,ea⟩ := off_square w
  obtain ⟨hb,eb⟩ := off_square (w+z)
  obtain ⟨hc,ec⟩ := off_square (w-z)
  erw [avgGrad,avgHess,ContinuousLinearMap.integral_apply hh,
    ← integral_sub hi hj,← integral_inner (𝕜 := ℝ) (hi.sub hj),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ha.add ((hb.add hc).div_const 8))
    (ae_of_all _ fun a => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact polar_score (target_bound v a) _ _ w z
  erw [integral_add ha ((hb.add hc).div_const 8),integral_div,integral_add hb hc,ea,eb,ec]
  have h := parallelogram_law_with_norm ℝ w z
  rw [hz] at h
  nlinarith only [congrArg (fun x : ℝ => x^2) h,
    mul_nonneg (sq_nonneg ‖w+z‖) (sq_nonneg ‖w-z‖)]


theorem off_uniform (u v : E) (ρ : ℝ) (w : E) :
    ‖logisticMap u v ρ false w - popJac 0 v ρ 0 w‖ ≤ 3/4*‖w‖^3 := by
  have he : logisticMap u v ρ false w - popJac 0 v ρ 0 w =
      -(avgGrad 0 v w - avgHess 0 v 0 w) := by
    simp only [logisticMap,popStep,Bool.false_eq_true,ite_false,exact_pop_gradient,
      popJac,sub_apply,smul_apply,ContinuousLinearMap.id_apply]
    module
  rw [he,norm_neg]
  let r := avgGrad 0 v w - avgHess 0 v 0 w
  by_cases hw : w = 0
  · subst w
    rw [map_zero,sub_zero]
    have hx : avgGrad 0 v 0 = 0 := by
      simp [avgGrad,tokenGrad,rowGrad]
    rw [hx]
    simp
  change ‖r‖ ≤ _
  by_cases hr : r = 0
  · rw [hr,norm_zero]; positivity
  have hp := norm_pos_iff.mpr hr
  let z := (‖w‖/‖r‖) • r
  have hz : ‖z‖ = ‖w‖ := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have hh : ⟪z,r⟫_ℝ = ‖w‖*‖r‖ := by
    unfold z
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  have hu : |⟪z,r⟫_ℝ| ≤ _ := off_polar_integral v w z hz
  rw [hh,abs_of_nonneg (by positivity)] at hu
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hw)).mp
  exact hu.trans (le_of_eq (by ring))


theorem off_linear_error {u v : E} (h : Axes u v) (ρ : ℝ) (w : E) :
    ‖logisticMap u v ρ false w -
      (offGain ρ • w + ((teacherGain ρ-offGain ρ)*⟪v,w⟫_ℝ) • v)‖ ≤ 3/4*‖w‖^3 := by
  have he := popJac_origin h ρ false w
  simp only [positionGate,Bool.false_eq_true,ite_false,linPart,smul_zero,add_zero] at he
  have hb : beta teacherLaw - tau teacherLaw/4 = teacherGain ρ-offGain ρ := by
    unfold teacherGain offGain
    ring
  rw [hb] at he
  rw [← he]
  exact off_uniform u v ρ w

theorem off_comparison {u v : E} (h : Axes u v) {ρ : ℝ}
    (hb : 0 ≤ offGain ρ) (hg : offGain ρ ≤ teacherGain ρ)
    {w : E} (hw : 0 ≤ ⟪v,w⟫_ℝ) :
    let y := logisticMap u v ρ false w
    ‖y‖ ≤ offGain ρ*‖w‖ + (teacherGain ρ-offGain ρ)*⟪v,w⟫_ℝ + 3/4*‖w‖^3 ∧
    |⟪v,y⟫_ℝ - teacherGain ρ*⟪v,w⟫_ℝ| ≤ 3/4*‖w‖^3 := by
  intro y
  let z := offGain ρ • w + ((teacherGain ρ-offGain ρ)*⟪v,w⟫_ℝ) • v
  have he : ‖y-z‖ ≤ 3/4*‖w‖^3 := off_linear_error h ρ w
  constructor
  · have hz : ‖z‖ ≤ offGain ρ*‖w‖ + (teacherGain ρ-offGain ρ)*⟪v,w⟫_ℝ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hb,
        Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hg) hw),h.unitV,mul_one]
    linarith [norm_sub_norm_le y z]
  · have hz : ⟪v,z⟫_ℝ = teacherGain ρ*⟪v,w⟫_ℝ := by
      simp only [z,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,h.unitV]
      ring
    rw [← hz,← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (by rw [h.unitV,one_mul]; exact he)

end
end GaussianComparison.Attention.Shortcut
