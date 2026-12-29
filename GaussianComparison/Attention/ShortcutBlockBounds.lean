import GaussianComparison.Attention.ShortcutQuadratic

/-! Paper VII. Analytic estimates on the two block moments for the escape test. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
noncomputable section

theorem paired_block (z : Fields) : pairedScore z = blockForm z z := by
  simp only [pairedScore,teacherScore,teacherLogit,blockForm,pairDot,blockMul,
    Prod.fst_swap,Prod.snd_swap]
  ring

theorem block_energy_lower : 2*(beta teacherLaw)^2 ≤ energyMean := by
  obtain ⟨hi,hm⟩ := pair_moment_sum (1/4) 2
  rw [(gaussian_moments 0 (1/4)).1] at hm
  norm_num at hm
  have hp := paired_moments.1.integrable (by norm_num)
  have hq := (block_energy_moments.lp 1 (by simp)).integrable le_rfl
  let c := 2*beta teacherLaw
  have h := integral_mono (((hp.const_mul (2*c)).sub (hi.const_mul (c^2)))) hq
    (fun z => by
      simp only [Pi.sub_apply,paired_block,blockForm,pairDot,blockEnergy]
      nlinarith only [sq_nonneg ((blockMul z z).1-c*z.1),sq_nonneg ((blockMul z z).2-c*z.2)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hp.const_mul (2*c)) (hi.const_mul (c^2)),integral_const_mul,
    integral_const_mul,hm,paired_moments.2] at h
  unfold energyMean
  unfold c at h
  linarith

theorem block_energy_positive : 0 < energyMean :=
  lt_of_lt_of_le (by have : 0 < beta teacherLaw := by linarith [teacher_beta_lower]
                     positivity) block_energy_lower

private theorem component_sq {a b : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (x y : ℝ) :
    ((2*a*x-(a+b)*y)/4)^2 ≤ (x^2+y^2)/8 := by
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) ha 2) (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg (a+b))
    ((abs_add_le a b).trans (add_le_add ha hb)) 2) (sq_nonneg y)
  rw [sq_abs] at h₁ h₂
  nlinarith only [h₁,h₂,sq_nonneg (2*a*x+(a+b)*y)]

theorem block_norm_bound (z w : Fields) :
    (blockMul z w).1^2+(blockMul z w).2^2 ≤ (w.1^2+w.2^2)/4 := by
  have ha : |teacherField z| ≤ 1/2 := deviation_bound _
  have hb : |teacherField z.swap| ≤ 1/2 := deviation_bound _
  simp only [blockMul]
  linarith only [component_sq ha hb w.1 w.2,component_sq hb ha w.2 w.1]

theorem block_form_bound (z w : Fields) :
    |blockForm z w| ≤ (w.1^2+w.2^2)/2 := by
  rw [abs_le]
  unfold blockForm pairDot
  constructor <;> nlinarith only [block_norm_bound z w,
    sq_nonneg (2*(blockMul z w).1-w.1),sq_nonneg (2*(blockMul z w).2-w.2),
    sq_nonneg (2*(blockMul z w).1+w.1),sq_nonneg (2*(blockMul z w).2+w.2)]

theorem third_form_bound (z : Fields) : |thirdForm z| ≤ (z.1^2+z.2^2)/8 := by
  exact (block_form_bound z (blockMul z z)).trans (by linarith only [block_norm_bound z z])

theorem block_truncation :
    |energyMean-teacherBoxIntegral blockEnergy| < 10^(-11 : ℤ) ∧
    |thirdMean-teacherBoxIntegral thirdForm| < 10^(-11 : ℤ) := by
  constructor
  · apply teacher_tail ((block_energy_moments.lp 1 (by simp)).integrable le_rfl)
    intro z _
    rw [abs_of_nonneg (by unfold blockEnergy; positivity)]
    unfold blockEnergy
    linarith [block_norm_bound z z,sq_nonneg z.1,sq_nonneg z.2]
  · have hi : Integrable thirdForm axisLaw2 := by
      have h := (pair_moment_sum (1/4) 2).1.div_const 8
      refine h.mono' ?_ (ae_of_all _ fun z => ?_)
      · apply Continuous.aestronglyMeasurable
        unfold thirdForm blockForm pairDot blockMul teacherField teacherLogit deviationAt
        fun_prop
      rw [Real.norm_eq_abs]
      exact third_form_bound z
    apply teacher_tail hi
    intro z _
    exact (third_form_bound z).trans (by linarith [sq_nonneg z.1,sq_nonneg z.2])


variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {v : ∀ d, F d} {N : ℕ → ℕ} {ρ : ℕ → ℝ}

theorem teacher_three_limits {α : ℝ} (ha : 2 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    ThreeLimits v N (fun d : ℕ => 0.01/((N d:ℝ)/d))
      (1-0.02/α+tau teacherLaw/4) (1-0.02/α+beta teacherLaw)
      (√(energyMean/(4*α))) (thirdMean/(4*α)^2) :=
  (exact_gaussian_limits ha hu block_energy_positive hd hv hr).2

theorem teacher_constant_limits {α b : ℝ} (ha : 0 < α)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hn : Tendsto N atTop atTop) (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hg : Tendsto (fun d => 1-2*ρ d) atTop (𝓝 b)) :
    HalfLimits v N ρ (b+tau teacherLaw/4) (b+beta teacherLaw)
      (√(energyMean/(4*α))) (thirdMean/(4*α)^2) :=
  half_gaussian_limits ha block_energy_positive hd hv hn hr hg

end
end GaussianComparison.Attention.Shortcut
