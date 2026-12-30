import Mathlib

/-! A variance modulus for expectations of measurable functions of quadratic growth.
Scaling the Gaussian density by its standard deviation orders the densities. -/
namespace GaussianComparison.Quant.VarianceDrift
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section

theorem ordered {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hi : Integrable f (gaussianReal 0 a))
    (hj : Integrable f (gaussianReal 0 b)) :
    √(a:ℝ)*(∫ x, f x ∂gaussianReal 0 a) ≤ √(b:ℝ)*(∫ x, f x ∂gaussianReal 0 b) := by
  have hb := ha.trans_le hab
  have h (v : ℝ≥0) (hv : 0 < v) (hi : Integrable f (gaussianReal 0 v)) :
      Integrable (fun x => gaussianPDFReal 0 v x • f x) volume := by
    rw [gaussianReal_of_var_ne_zero _ hv.ne',
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (by exact Filter.Eventually.of_forall fun x => gaussianPDF_lt_top)] at hi
    simpa [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using hi
  rw [integral_gaussianReal_eq_integral_smul ha.ne',integral_gaussianReal_eq_integral_smul hb.ne',
    ← integral_const_mul,← integral_const_mul]
  apply integral_mono ((h a ha hi).const_mul _) ((h b hb hj).const_mul _)
  intro x
  have he (v : ℝ≥0) (hv : 0 < v) :
      √(v:ℝ)*(gaussianPDFReal 0 v x • f x) =
        (√(2*π))⁻¹ * exp (-x^2/(2*v))*f x := by
    have hv' : 0 < (v:ℝ) := hv
    rw [smul_eq_mul,gaussianPDFReal,sqrt_mul (by positivity),sub_zero]
    field_simp
  simp only
  rw [he a ha,he b hb]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (by positivity)) (hf x)
  have ha' : 0 < (a:ℝ) := ha
  have hb' : 0 < (b:ℝ) := hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonpos_left (by gcongr) (by simp [sq_nonneg])

theorem quadratic (v : ℝ≥0) (C : ℝ) :
    Integrable (fun x => C*(1+x^2)) (gaussianReal 0 v) ∧
    (∫ x, C*(1+x^2) ∂gaussianReal 0 v) = C*(1+v) := by
  have hm : MemLp id 2 (gaussianReal 0 v) := by simpa using
    (memLp_id_gaussianReal (μ:=0) (v:=v) 2)
  have hi : Integrable (fun x => x^2) (gaussianReal 0 v) := hm.integrable_sq
  have hv := variance_fun_id_gaussianReal (μ:=0) (v:=v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simp only [integral_id_gaussianReal,sub_zero] at hv
  refine ⟨((integrable_const _).add hi).const_mul _,?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) hi,hv]
  simp
theorem control {C : ℝ} {f : ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ x, |f x| ≤ C*(1+x^2)) (v : ℝ≥0) :
    Integrable f (gaussianReal 0 v) ∧ |∫ x, f x ∂gaussianReal 0 v| ≤ C*(1+v) := by
  obtain ⟨hi,he⟩ := quadratic v C
  have hj := hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hf x)
  refine ⟨hj,(abs_integral_le_integral_abs).trans ?_⟩
  exact (integral_mono hj.abs hi hf).trans_eq he

private theorem upper {a b : ℝ≥0} (ha : 1 ≤ a) (hab : a ≤ b)
    {C : ℝ} (hc : 0 ≤ C) {f : ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ x, |f x| ≤ C*(1+x^2)) :
    (∫ x, f x ∂gaussianReal 0 b) - (∫ x, f x ∂gaussianReal 0 a) ≤ 5*C*(b-a:ℝ) := by
  have hp : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hq : (a:ℝ) ≤ b := hab
  let F := fun v => ∫ x, f x ∂gaussianReal 0 v
  let M := fun x : ℝ => C*(1+x^2)
  have hi (v) : Integrable (fun x => M x - f x) (gaussianReal 0 v) :=
    (quadratic v C).1.sub (control hm hf v).1
  have he (v) : (∫ x, M x - f x ∂gaussianReal 0 v) = C*(1+v) - F v := by
    rw [integral_sub (quadratic v C).1 (control hm hf v).1,(quadratic v C).2]
  have h := ordered (zero_lt_one.trans_le ha) hab (fun x => M x - f x)
    (fun x => sub_nonneg.mpr (le_trans (le_abs_self _) (hf x))) (hi a) (hi b)
  rw [he,he] at h
  have hs := sqrt_le_sqrt hq
  have hx : (√(b:ℝ)-√(a:ℝ))*(a:ℝ) ≤ √(b:ℝ)*(b-a:ℝ) := by
    have h1 : (a:ℝ) ≤ √(b:ℝ)*(√(b:ℝ)+√(a:ℝ)) := by
      nlinarith [sq_sqrt b.coe_nonneg,mul_nonneg (sqrt_nonneg (b:ℝ)) (sqrt_nonneg (a:ℝ))]
    refine (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs)).trans_eq ?_
    rw [show (√(b:ℝ)-√(a:ℝ))*(√(b:ℝ)*(√(b:ℝ)+√(a:ℝ))) =
      √(b:ℝ)*((√(b:ℝ))^2-(√(a:ℝ))^2) by ring,sq_sqrt b.coe_nonneg,sq_sqrt a.coe_nonneg]
  have ht : C*(1+(a:ℝ)) - F a ≤ 4*C*a := by
    have hh : - (C*(1+(a:ℝ))) ≤ F a := (abs_le.mp (control hm hf a).2).1
    nlinarith
  change F b - F a ≤ _
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr (by linarith : 0 < (b:ℝ)))
  linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left hx hc]

theorem lipschitz {a b : ℝ≥0} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {C : ℝ} (hc : 0 ≤ C) {f : ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ x, |f x| ≤ C*(1+x^2)) :
    |(∫ x, f x ∂gaussianReal 0 b) - (∫ x, f x ∂gaussianReal 0 a)| ≤
      5*C*|(b:ℝ)-a| := by
  have hh (u v : ℝ≥0) (hu : 1 ≤ u) (huv : u ≤ v) :
      |(∫ x, f x ∂gaussianReal 0 v) - (∫ x, f x ∂gaussianReal 0 u)| ≤
        5*C*|(v:ℝ)-u| := by
    have h := upper hu huv hc (f:=fun x => -f x) hm.neg
      (fun x => by rw [abs_neg]; exact hf x)
    rw [integral_neg,integral_neg] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (show (u:ℝ) ≤ v from huv)),abs_le]
    exact ⟨by linarith,upper hu huv hc hm hf⟩
  rcases le_total a b with h|h
  · exact hh _ _ ha h
  rw [abs_sub_comm,abs_sub_comm (b:ℝ)]
  exact hh _ _ hb h
end
end GaussianComparison.Quant.VarianceDrift
