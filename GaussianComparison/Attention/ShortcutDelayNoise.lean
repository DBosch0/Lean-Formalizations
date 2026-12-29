import GaussianComparison.Attention.ShortcutDelayBall
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {D r : ℝ}

theorem translated_noise (a : E) (hr : 0 ≤ r)
    (hd : 4 ≤ D) (hk : D/2 ≤ (finrank ℝ E:ℝ)) (hu : (finrank ℝ E:ℝ) ≤ D) :
    (stdGaussian E).real {x |
      exp (-40)*(‖a‖+r*√D) > ‖a+r • x‖} ≤ exp (-5*D) := by
  have hD : 0 < D := by linarith
  let T := {x : E | ‖a+r • x‖ < exp (-32)*(r*√D)}
  have h₁ : (stdGaussian E).real T ≤ exp (-6*D) := by
    apply le_trans (gaussian_diameter hD.le (by norm_num : (0:ℝ) ≤ 31) ?_)
    · rw [exp_le_exp]; linarith
    intro x hx y hy
    change ‖a+r • x‖ < exp (-32)*(r*√D) at hx
    change ‖a+r • y‖ < exp (-32)*(r*√D) at hy
    have hp : 0 < r := by
      by_contra! hh
      rw [le_antisymm hh hr,zero_mul,mul_zero] at hx
      exact (norm_nonneg _).not_gt hx
    have hi := norm_sub_le (a+r • x) (a+r • y)
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hi
    have he : 2*exp (-32) ≤ exp (-31) := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le)
      rw [← exp_add,exp_le_exp]; norm_num
    apply le_of_mul_le_mul_left _ hp
    linarith only [hi,hx,hy,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ r*√D)]
  have h₂ : {x : E | exp (-40)*(‖a‖+r*√D) > ‖a+r • x‖} ⊆
      T ∪ {x | 8*√D < ‖x‖} := by
    intro x hx
    by_cases hh : 8*√D < ‖x‖
    · exact Or.inr hh
    left
    change ‖a+r • x‖ < exp (-32)*(r*√D)
    change ‖a+r • x‖ < exp (-40)*(‖a‖+r*√D) at hx
    by_contra! he
    have hi := norm_sub_le (a+r • x) (r • x)
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at hi
    have hu' : r*√D ≤ exp 32*‖a+r • x‖ := by
      simpa only [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] using
        mul_le_mul_of_nonneg_left he (exp_pos 32).le
    rw [exp_neg,lt_inv_mul_iff₀ (exp_pos _)] at hx
    have hj : 1+9*exp 32 ≤ exp 40 := by
      have hl : 10 ≤ exp 8 := by
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
          (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) 8
        rw [← exp_natCast_mul] at this
        norm_num at this
        linarith
      have hm := mul_le_mul_of_nonneg_right hl (exp_pos 32).le
      rw [← exp_add,show (8:ℝ)+32 = 40 by norm_num] at hm
      linarith [add_one_le_exp 32]
    linarith only [hx,hu',hi,mul_le_mul_of_nonneg_left (le_of_not_gt hh) hr,
      mul_le_mul_of_nonneg_right hj (norm_nonneg (a+r • x))]
  apply (measureReal_mono h₂).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add h₁ (gaussian_large_norm E hu)).trans
  have he : exp (-15*D) ≤ exp (-6*D) := exp_le_exp.mpr (by linarith)
  apply le_trans (b := 2*exp (-6*D)) (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp D] : 2 ≤ exp D)
    (exp_pos _).le)
  rw [← exp_add,exp_le_exp]; linarith


theorem projected_noise (P : Submodule ℝ E) (a : P) (hr : 0 ≤ r)
    (hd : 4 ≤ D) (hk : D/2 ≤ (finrank ℝ P:ℝ)) (hu : (finrank ℝ P:ℝ) ≤ D) :
    (stdGaussian E).real {x |
      exp (-40)*(‖a‖+r*√D) > ‖a+r • P.orthogonalProjectionOnto x‖} ≤ exp (-5*D) := by
  have hi := translated_noise a hr hd hk hu
  have hm : MeasurableSet {x : P | exp (-40)*(‖a‖+r*√D) > ‖a+r • x‖} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [Measure.real,← (project_normal P).measure_preimage hm.nullMeasurableSet] at hi
  exact hi

end
end GaussianComparison.Attention.Shortcut
