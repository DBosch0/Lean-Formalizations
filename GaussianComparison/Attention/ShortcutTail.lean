import GaussianComparison.Attention.ShortcutTransverse

/-! Paper VII, Appendices A and B. Gaussian truncation via variance change. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section

def density2 (v : ℝ≥0) (z : Fields) : ℝ :=
  (2 * π * v)⁻¹ * exp (-(z.1^2 + z.2^2) / (2 * v))

theorem density2_eq (v : ℝ≥0) (z : Fields) :
    (gaussianPDF 0 v z.1 * gaussianPDF 0 v z.2).toReal = density2 v z := by
  simp only [ENNReal.toReal_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  unfold gaussianPDFReal density2
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), ← exp_add]
  congr 2
  ring

theorem pair_density {v : ℝ≥0} (hv : v ≠ 0) (F : Fields → ℝ) :
    (∫ z, F z ∂pairLaw v) = (∫ z, density2 v z * F z) ∧
    (Integrable F (pairLaw v) ↔ Integrable (fun z => density2 v z * F z)) := by
  have hm : Measurable (fun z : Fields => gaussianPDF 0 v z.1 * gaussianPDF 0 v z.2) := ((measurable_gaussianPDF 0 v).comp (measurable_fst (β := ℝ))).mul
    ((measurable_gaussianPDF 0 v).comp (measurable_snd (α := ℝ)))
  have ht : ∀ᵐ z : Fields, gaussianPDF 0 v z.1 * gaussianPDF 0 v z.2 < ⊤ :=
    ae_of_all _ fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top
  rw [pairLaw, gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  change (∫ z, F z ∂(volume : Measure Fields).withDensity _) = _ ∧
    (Integrable F ((volume : Measure Fields).withDensity _) ↔ _)
  rw [integral_withDensity_eq_integral_toReal_smul hm ht,
    integrable_withDensity_iff_integrable_smul' hm ht]
  simp only [density2_eq, smul_eq_mul, and_self, iff_self, eq_self]


def box2 (R : ℝ) : Set Fields := Set.Icc (-R) R ×ˢ Set.Icc (-R) R

theorem tail_compare {v : ℝ≥0} (hv : v ≠ 0) {F G : Fields → ℝ}
    (hF : Integrable F axisLaw2) (hG : Integrable G (pairLaw v)) (hg : ∀ z, 0 ≤ G z)
    {R C : ℝ} (hr : 0 ≤ R) (hc : 0 ≤ C)
    (h : ∀ z : Fields, R^2 ≤ z.1^2 + z.2^2 →
      density2 (1/4) z * |F z| ≤ C * (density2 v z * G z)) :
    |(∫ z, F z ∂axisLaw2) - ∫ z in box2 R, density2 (1/4) z * F z| ≤
      C * ∫ z, G z ∂pairLaw v := by
  obtain ⟨e,i⟩ := pair_density (v := 1/4) (by norm_num) F
  obtain ⟨d,j⟩ := pair_density hv G
  have hm : MeasurableSet (box2 R) := measurableSet_Icc.prod measurableSet_Icc
  rw [e, d, ← integral_add_compl hm (i.mp hF), add_sub_cancel_left,
    ← integral_indicator hm.compl, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((j.mp hG).const_mul C)
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ box2 R
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz),norm_zero]
    exact mul_nonneg hc (mul_nonneg (by unfold density2; positivity) (hg z))
  rw [Set.indicator_of_mem hz,Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (show 0 ≤ density2 (1/4) z by unfold density2; positivity)]
  apply h
  simp only [box2,Set.mem_prod,Set.mem_Icc] at hz
  by_contra! hn
  apply hz
  constructor <;> constructor <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]


theorem density_tilt (v : ℝ≥0) (hv : v ≠ 0) (z : Fields) :
    density2 (1/4) z = 4 * (v : ℝ) *
      exp ((z.1^2 + z.2^2)/(2*v) - 2*(z.1^2 + z.2^2)) * density2 v z := by
  have hn : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  unfold density2
  rw [mul_mul_mul_comm (4*(v:ℝ)), ← exp_add]
  push_cast
  congr 1
  · field_simp
  · congr 1
    ring

private theorem exp_small {n : ℕ} {x b : ℝ} (hx : x ≤ -(n:ℝ))
    (hb : 1 / (2.718:ℝ)^n ≤ b) : exp x ≤ b := by
  apply (Real.exp_le_exp.mpr hx).trans
  rw [exp_neg, ← mul_one (n:ℝ), exp_natCast_mul, ← one_div]
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) (show 2.718 ≤ exp 1 by linarith [exp_one_gt_d9]) n)).trans hb

theorem pair_moment_sum (v : ℝ≥0) (n : ℕ) :
    Integrable (fun z : Fields => z.1^n + z.2^n) (pairLaw v) ∧
    (∫ z, z.1^n + z.2^n ∂pairLaw v) = 2 * ∫ x, x^n ∂gaussianReal 0 v := by
  have h := gaussian_powers 0 v n
  have i := h.comp_fst (gaussianReal 0 v)
  have j := h.comp_snd (gaussianReal 0 v)
  refine ⟨i.add j, ?_⟩
  rw [integral_add i j, integral_fun_fst (fun x : ℝ => x^n), integral_fun_snd (fun x : ℝ => x^n)]
  simp [two_mul]


theorem teacher_tail {F : Fields → ℝ} (hi : Integrable F axisLaw2)
    (h : ∀ z : Fields, 4^2 ≤ z.1^2 + z.2^2 → |F z| ≤ 5/8*(z.1^2+z.2^2)) :
    |(∫ z, F z ∂axisLaw2) - ∫ z in box2 4, density2 (1/4) z * F z| < 10^(-11 : ℤ) := by
  obtain ⟨i,m⟩ := pair_moment_sum 4 2
  refine lt_of_le_of_lt (tail_compare (by norm_num) hi i (fun z => by positivity)
    (by norm_num) (C := 10^(-12 : ℤ)) (by norm_num) ?_) ?_
  swap
  · rw [m, (gaussian_moments 0 4).1]
    norm_num
  intro z hz
  rw [density_tilt 4 (by norm_num)]
  push_cast
  have he : exp ((z.1^2 + z.2^2)/(2*4)-2*(z.1^2+z.2^2)) ≤ 10^(-13 : ℤ) :=
    exp_small (n := 30) (by norm_num; linarith) (by norm_num)
  have hd : 0 ≤ density2 4 z := by unfold density2; positivity
  calc
    _ ≤ 4*4*(10^(-13 : ℤ))*density2 4 z*(5/8*(z.1^2+z.2^2)) := by
      have hf := h z hz
      gcongr
    _ = _ := by ring


theorem teacher_truncation :
    |tau teacherLaw - ∫ z in box2 4, density2 (1/4) z * teacherField z| < 10^(-11 : ℤ) ∧
    |beta teacherLaw - ∫ z in box2 4, density2 (1/4) z * (teacherField z * teacherLogit z)|
      < 10^(-11 : ℤ) := by
  constructor
  · apply teacher_tail (field_integrable teacherLaw)
    intro z hz
    exact (deviation_bound _).trans (by linarith)
  have hl := logit_integrable (μ := teacherLaw) (gaussian_powers 0 _ 2)
  have htl : Integrable (fun z => teacherField z*teacherLogit z) axisLaw2 := by
    refine hl.norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold teacherField deviationAt teacherLogit
      fun_prop
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((deviation_bound _).trans (by norm_num : (1:ℝ)/2 ≤ 1))
  apply teacher_tail htl
  intro z _
  have hb : |teacherLogit z| ≤ 5/4*(z.1^2+z.2^2) := by
    unfold teacherLogit
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (z.1+2*z.2),sq_nonneg (z.1-z.2)]
  rw [abs_mul]
  exact (mul_le_mul (deviation_bound _) hb (abs_nonneg _) (by norm_num)).trans (by linarith)


theorem quartic_tail {F : Fields → ℝ} (hi : Integrable F axisLaw2) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ z : Fields, 5^2 ≤ z.1^2 + z.2^2 → |F z| ≤ K*(z.1^4+z.2^4)) :
    |(∫ z, F z ∂axisLaw2) - ∫ z in box2 5, density2 (1/4) z * F z| ≤
      8 * (3*10^(-19 : ℤ)) * K * 24 := by
  obtain ⟨i,m⟩ := pair_moment_sum 2 4
  refine le_trans (tail_compare (by norm_num) hi i (fun z => by positivity)
    (by norm_num) (C := 8 * (3*10^(-19 : ℤ)) * K) (by positivity) ?_) ?_
  swap
  · rw [m, (gaussian_moments 0 2).2.2]
    norm_num
  intro z hz
  rw [density_tilt 2 (by norm_num)]
  push_cast
  have he : exp ((z.1^2 + z.2^2)/(2*2)-2*(z.1^2+z.2^2)) ≤ 3*10^(-19 : ℤ) :=
    exp_small (n := 43) (by norm_num; linarith) (by norm_num)
  have hd : 0 ≤ density2 2 z := by unfold density2; positivity
  have hf := h z hz
  calc
    _ ≤ 4*2*(3*10^(-19 : ℤ))*density2 2 z*(K*(z.1^4+z.2^4)) := by gcongr
    _ = _ := by ring

theorem logistic_truncation {F : Fields → ℝ} (hi : Integrable F axisLaw2)
    (h : ∀ z : Fields, 5^2 ≤ z.1^2 + z.2^2 →
      |F z| ≤ 10^4 * (1 + √(z.1^2+z.2^2))^4) :
    |(∫ z, F z ∂axisLaw2) - ∫ z in box2 5, density2 (1/4) z * F z| < 10^(-11 : ℤ) := by
  refine lt_of_le_of_lt (quartic_tail hi (K := 41472) (by norm_num) ?_) (by norm_num)
  intro z hz
  have hs := Real.sq_sqrt (show 0 ≤ z.1^2+z.2^2 by positivity)
  have hr : 5 ≤ √(z.1^2+z.2^2) := by
    nlinarith [Real.sqrt_nonneg (z.1^2+z.2^2)]
  have hf : |F z| ≤ 41472 * (z.1^4+z.2^4) := by
    apply (h z hz).trans
    calc
      _ ≤ 10^4 * (6/5 * √(z.1^2+z.2^2))^4 := by gcongr; linarith
      _ ≤ _ := by
        rw [mul_pow,show √(z.1^2+z.2^2)^4 = (z.1^2+z.2^2)^2 by
          rw [show 4 = 2*2 from rfl, pow_mul, hs]]
        nlinarith [sq_nonneg (z.1^2-z.2^2)]
  exact hf

end
end GaussianComparison.Attention.Shortcut
