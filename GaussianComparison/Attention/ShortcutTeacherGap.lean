import GaussianComparison.Attention.ShortcutAxial

/-! Paper VII. Quadrature-free separation of the population off-gate gains. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
noncomputable section

private theorem times_variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv (n+1) (fun x => x*f x) =
      fun x => x * iteratedDeriv (n+1) f x + ((n:ℝ)+1)*iteratedDeriv n f x := by
  have hd (m : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) f x) x := by
    rw [iteratedDeriv_succ]
    have hm : ContDiff ℝ (↑(m+1:ℕ)) f := hf.of_le (by simp)
    exact (hm.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m) x).hasDerivAt
  induction n with
  | zero =>
    funext x
    have h := hd 0 x
    rw [iteratedDeriv_zero] at h
    erw [iteratedDeriv_succ,iteratedDeriv_zero,((hasDerivAt_id' x).mul h).deriv]
    simp [add_comm]
  | succ n ih =>
    rw [iteratedDeriv_succ (f := fun x => x*f x),ih]
    funext x
    erw [(((hasDerivAt_id' x).mul (hd (n+1) x)).add
      ((hd n x).const_mul ((n:ℝ)+1))).deriv]
    push_cast
    ring

theorem centered_moment_step (v : ℝ≥0) (n : ℕ) :
    (∫ x, x^(n+2) ∂gaussianReal 0 v) =
      (v:ℝ)*((n:ℝ)+1)*(∫ x, x^n ∂gaussianReal 0 v) := by
  let f := fun t : ℝ => exp (0*t+v*t^2/2)
  have hc : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have he (m : ℕ) : (∫ x, x^m ∂gaussianReal 0 v) = iteratedDeriv m f 0 := by
    unfold f
    rw [← mgf_fun_id_gaussianReal,iteratedDeriv_mgf_zero (by simp)]
    rfl
  have h : deriv f = fun t => (v:ℝ)*(t*f t) := by
    ext t
    have hd := ((((hasDerivAt_id' t).pow 2).const_mul (v:ℝ)).div_const 2).exp
    simp only [f,zero_mul,zero_add]
    erw [hd.deriv]
    simp only [Pi.pow_apply]
    ring
  have ht : ContDiff ℝ (↑(n+1:ℕ)) (fun t => t*f t) := by
    have hh : ContDiff ℝ ∞ (fun t => t*f t) := by fun_prop
    exact hh.of_le (by simp)
  rw [he,he,iteratedDeriv_succ',h,iteratedDeriv_const_mul _ ht.contDiffAt,times_variable hc]
  ring

theorem sigmoid_cubic_lower (x : ℝ) :
    x^2/4-x^4/48 ≤ (sigmoid x-1/2)*x := by
  let f := fun t : ℝ => sigmoid t - 1/2 - t/4 + t^3/48
  have hd (t : ℝ) : HasDerivAt f
      (sigmoid t*(1-sigmoid t)-1/4+3*t^2/48) t := by
    convert (((hasDerivAt_sigmoid t).sub_const (1/2:ℝ)).sub ((hasDerivAt_id' t).div_const 4)).add
      (((hasDerivAt_id' t).pow 3).div_const 48) using 1
    ring
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (sigmoid_linear_bound t) 2
    rw [sq_abs,div_pow,sq_abs] at hh
    nlinarith
  have hz : f 0 = 0 := by simp [f]
  have hs : 0 ≤ f x*x := by
    rcases le_total x 0 with hx|hx
    · exact mul_nonneg_of_nonpos_of_nonpos ((hm hx).trans hz.le) hx
    · exact mul_nonneg (hz.ge.trans (hm hx)) hx
  unfold f at hs
  linarith


theorem teacher_logit_fourth :
    Integrable (fun z => teacherLogit z^4) (pairLaw (1/4)) ∧
    (∫ z, teacherLogit z^4 ∂pairLaw (1/4)) = 51/64 := by
  have he (z : ℝ × ℝ) : teacherLogit z^4 =
      z.1^8 - 4*(z.1^7*z.2^1) + 6*(z.1^6*z.2^2) - 4*(z.1^5*z.2^3) + z.1^4*z.2^4 := by
    unfold teacherLogit
    ring
  have hi := gaussian_powers 0 (1/4)
  have h0 := (hi 8).comp_fst teacherLaw
  have h1 := ((hi 7).mul_prod (hi 1)).const_mul 4
  have h2 := ((hi 6).mul_prod (hi 2)).const_mul 6
  have h3 := ((hi 5).mul_prod (hi 3)).const_mul 4
  have h4 := (hi 4).mul_prod (hi 4)
  simp_rw [he]
  refine ⟨(((h0.sub h1).add h2).sub h3).add h4,?_⟩
  erw [integral_add (((h0.sub h1).add h2).sub h3) h4,integral_sub ((h0.sub h1).add h2) h3,
    integral_add (h0.sub h1) h2,integral_sub h0 h1,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_fun_fst (fun x : ℝ => x^8),
    integral_prod_mul (fun x : ℝ => x^7) (fun y => y^1),
    integral_prod_mul (fun x : ℝ => x^6) (fun y => y^2),
    integral_prod_mul (fun x : ℝ => x^5) (fun y => y^3),
    integral_prod_mul (fun x : ℝ => x^4) (fun y => y^4)]
  obtain ⟨a,b,c⟩ := gaussian_moments 0 (1/4)
  have h8 := centered_moment_step (1/4) 6
  have h6 := centered_moment_step (1/4) 4
  norm_num at h8 h6
  simp only [teacherLaw,probReal_univ,one_smul,h8,h6,a,b,c,pow_one,integral_id_gaussianReal]
  norm_num


theorem teacher_beta_lower : (2029:ℝ)/51200 ≤ beta teacherLaw := by
  have hi := shiftedAxis_moments 0
  rw [show shiftedAxis 0 = teacherLogit by ext z; simp [shiftedAxis]] at hi
  have hi1 := (hi.lp 1 (by simp)).integrable le_rfl
  have hi2 := ((hi.powers 2).lp 1 (by simp)).integrable le_rfl
  obtain ⟨hi4,h4⟩ := teacher_logit_fourth
  have ht : Integrable (fun z => teacherField z*teacherLogit z) (pairLaw (1/4)) := by
    refine hi1.norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold teacherField deviationAt teacherLogit
      fun_prop
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((deviation_bound _).trans (by norm_num))
  have h2 : (∫ z, teacherLogit z^2 ∂pairLaw (1/4)) = 1/4 := by
    have h := field_fourth 0 (1/4)
    norm_num [pairLaw] at h ⊢
    exact h
  have h1 : (∫ z, teacherLogit z ∂pairLaw (1/4)) = 1/4 := by
    simpa using shifted_logit 0 0 (1/4)
  have hh := integral_mono ((hi1.const_mul 0.03).add
    (((hi2.div_const 4).sub (hi4.div_const 48)).const_mul 0.7)) ht (fun z => by
      simp only [Pi.add_apply,Pi.sub_apply,teacherField,deviationAt]
      linarith [sigmoid_cubic_lower (teacherLogit z)])
  apply le_trans _ hh
  erw [integral_add (hi1.const_mul 0.03) (((hi2.div_const 4).sub (hi4.div_const 48)).const_mul 0.7),
    integral_const_mul,integral_const_mul,integral_sub (hi2.div_const 4) (hi4.div_const 48),
    integral_div,integral_div,h1,h2,h4]
  norm_num

theorem off_gain_gap {ρ : ℝ} (hρ : 2*ρ ≤ 0.01) :
    0 < offGain ρ ∧ offGain ρ + 0.01025 < teacherGain ρ ∧ 1.02962 < teacherGain ρ := by
  unfold offGain teacherGain
  have ht := teacher_upper.1
  have hl := teacher_moments.1
  have hb := teacher_beta_lower
  exact ⟨by linarith,by linarith,by linarith⟩

end
end GaussianComparison.Attention.Shortcut
