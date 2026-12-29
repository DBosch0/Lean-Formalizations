import GaussianComparison.Attention.ShortcutMoments

/-! Paper VII, Gaussian identities for the population expansion. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Real
open scoped NNReal InnerProductSpace
noncomputable section

theorem gaussian_powers (a : ℝ) (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x^n) (gaussianReal a v) := by
  by_cases hn : n = 0
  · simp [hn]
  have h := (IsGaussian.memLp_id (gaussianReal a v) n (by simp)).integrable_norm_pow hn
  exact h.mono' (by fun_prop) (ae_of_all _ fun x => by simp)

theorem gaussian_moments (a : ℝ) (v : ℝ≥0) :
    (∫ x, x^2 ∂gaussianReal a v) = a^2+v ∧
    (∫ x, x^3 ∂gaussianReal a v) = a^3+3*a*v ∧
    (∫ x, x^4 ∂gaussianReal a v) = a^4+6*a^2*v+3*(v:ℝ)^2 := by
  let f := fun t : ℝ => Real.exp (a*t + v*t^2/2)
  let b := fun t : ℝ => a+v*t
  have hb (t : ℝ) : HasDerivAt b (v:ℝ) t := by
    simpa [b] using (((hasDerivAt_id' t).const_mul (v:ℝ)).const_add a)
  have hf (t : ℝ) : HasDerivAt f (b t * f t) t := by
    convert (((hasDerivAt_id' t).const_mul a).add
      ((((hasDerivAt_id' t).pow 2).const_mul (v:ℝ)).div_const 2)).exp using 1
    simp [b,f]
    ring
  have h1 : deriv f = fun t => b t * f t := funext fun t => (hf t).deriv
  have h2 : deriv (fun t => b t * f t) = fun t => (b t^2+v)*f t := by
    funext t
    erw [((hb t).mul (hf t)).deriv]
    ring
  have h3 : deriv (fun t => (b t^2+v)*f t) = fun t => (b t^3+3*b t*v)*f t := by
    funext t
    erw [((((hb t).pow 2).add_const (v:ℝ)).mul (hf t)).deriv]
    simp only [Pi.pow_apply]
    ring
  have h4 : deriv (fun t => (b t^3+3*b t*v)*f t) 0 =
      a^4+6*a^2*v+3*(v:ℝ)^2 := by
    erw [((((hb 0).pow 3).add (((hb 0).const_mul 3).mul_const (v:ℝ))).mul (hf 0)).deriv]
    simp [b,f]
    ring
  have he (n : ℕ) : (∫ x, x^n ∂gaussianReal a v) = iteratedDeriv n f 0 := by
    unfold f
    rw [← mgf_fun_id_gaussianReal, iteratedDeriv_mgf_zero (by simp)]
    rfl
  rw [he 2,he 3,he 4]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,h1,h2,h3,h4]
  simp [b,f]

theorem field_fourth (a : ℝ) (v : ℝ≥0) :
    (∫ z, teacherLogit z ^ 2 ∂(gaussianReal a v).prod (gaussianReal (-a) v)) =
      4*(v:ℝ)^2+14*v*a^2+4*a^4 := by
  have eq (z : ℝ × ℝ) : teacherLogit z ^ 2 =
      z.1^4 - 2*(z.1^3*z.2^1) + z.1^2*z.2^2 := by unfold teacherLogit; ring
  have h1 := (gaussian_powers a v 4).comp_fst (gaussianReal (-a) v)
  have h2 := ((gaussian_powers a v 3).mul_prod (gaussian_powers (-a) v 1)).const_mul 2
  have h3 := (gaussian_powers a v 2).mul_prod (gaussian_powers (-a) v 2)
  simp_rw [eq]
  erw [integral_add (h1.sub h2) h3,integral_sub h1 h2,integral_const_mul,
    integral_fun_fst (fun x : ℝ => x^4),integral_prod_mul (fun x : ℝ => x^3) (fun y => y^1),
    integral_prod_mul (fun x : ℝ => x^2) (fun y => y^2)]
  obtain ⟨h,h',h''⟩ := gaussian_moments a v
  simp only [h,h',h'',(gaussian_moments (-a) v).1,probReal_univ,one_smul,pow_one,
    integral_id_gaussianReal]
  ring


abbrev pairLaw (v : ℝ≥0) := (gaussianReal 0 v).prod (gaussianReal 0 v)

theorem shifted_logit (a b : ℝ) (v : ℝ≥0) :
    (∫ z, teacherLogit (a+z.1,b+z.2) ∂pairLaw v) = a*(a-b)+v := by
  have he (z : ℝ × ℝ) : teacherLogit (a+z.1,b+z.2) =
      a*(a-b) + (2*a-b)*z.1 - a*z.2 + z.1^2 - z.1*z.2 := by
    unfold teacherLogit
    ring
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 v) := by
    simpa using gaussian_powers 0 v 1
  have h1 := (hi.comp_fst (gaussianReal 0 v)).const_mul (2*a-b)
  have h2 := (hi.comp_snd (gaussianReal 0 v)).const_mul a
  have h3 := (gaussian_powers 0 v 2).comp_fst (gaussianReal 0 v)
  have h4 := hi.mul_prod hi
  have h0 := integrable_const (μ := pairLaw v) (a*(a-b))
  simp_rw [he]
  erw [integral_sub (((h0.add h1).sub h2).add h3) h4,
    integral_add ((h0.add h1).sub h2) h3,integral_sub (h0.add h1) h2,integral_add h0 h1,
    integral_const,integral_const_mul,integral_const_mul,
    integral_fun_fst (fun x : ℝ => x),integral_fun_snd (fun x : ℝ => x),
    integral_fun_fst (fun x : ℝ => x^2),integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)]
  simp [(gaussian_moments 0 v).1,integral_id_gaussianReal]

def coupled (a c : ℝ) (z n : ℝ × ℝ) :=
  teacherField z * teacherLogit (c*z.1+a+n.1,c*z.2-a+n.2)

theorem field_weighted (a c : ℝ) (v : ℝ≥0)
    (hi : Integrable (Function.uncurry (coupled a c)) ((pairLaw (1/4)).prod (pairLaw v))) :
    (∫ p, coupled a c p.1 p.2 ∂(pairLaw (1/4)).prod (pairLaw v)) =
      c^2*beta teacherLaw + (2*a^2+v)*tau teacherLaw := by
  let f := fun z => ∫ n, coupled a c z n ∂pairLaw v
  have hf : Integrable f (pairLaw (1/4)) := hi.integral_prod_left
  have he (z : ℝ × ℝ) : f z = teacherField z *
      ((c*z.1+a)*(c*z.1+a-(c*z.2-a))+v) := by
    unfold f coupled
    rw [integral_const_mul,shifted_logit]
  have hs : MeasurePreserving (fun x : ℝ => -x) teacherLaw teacherLaw :=
    ⟨by fun_prop,by rw [teacherLaw,gaussianReal_map_neg,neg_zero]⟩
  let r := Prod.map (fun x : ℝ => -x) (fun y : ℝ => -y)
  have hr : MeasurePreserving r (pairLaw (1/4)) (pairLaw (1/4)) := hs.prod hs
  have hneg : (∫ z, f (r z) ∂pairLaw (1/4)) = ∫ z, f z ∂pairLaw (1/4) := by
    simpa only [hr.map_eq] using
      (integral_map hr.measurable.aemeasurable
        (show AEStronglyMeasurable f ((pairLaw (1/4)).map r) by rw [hr.map_eq]; exact hf.aestronglyMeasurable)).symm
  have hz (z : ℝ × ℝ) : f z + f (r z) =
      (2*c^2)*(teacherField z*teacherLogit z) + (2*(2*a^2+v))*teacherField z := by
    rw [he,he,show teacherField (r z) = teacherField z by
      unfold teacherField
      congr 1
      simp only [teacherLogit,r,Prod.map]
      ring]
    simp only [teacherLogit,r,Prod.map]
    ring
  have ht := field_integrable teacherLaw
  have hl := logit_integrable (μ := teacherLaw) (gaussian_powers 0 _ 2)
  have htl : Integrable (fun z => teacherField z*teacherLogit z) (pairLaw (1/4)) := by
    refine hl.norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold teacherField deviationAt teacherLogit
      fun_prop
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((deviation_bound _).trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have H := integral_add hf (hr.integrable_comp_of_integrable hf)
  simp only [Function.comp_apply,hz,hneg] at H
  rw [integral_add (htl.const_mul _) (ht.const_mul _),integral_const_mul,integral_const_mul] at H
  erw [integral_prod _ hi]
  change (∫ z, f z ∂pairLaw (1/4)) = _
  unfold beta tau
  unfold pairLaw teacherLaw at *
  linarith


theorem group_pairs (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (ℝ × ℝ) × ℝ × ℝ => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have h1 := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have h2 := (MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc ν μ ν).symm _)
  have h3 := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ν))
  have h4 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ ν ν)
  have h5 := (measurePreserving_prodAssoc μ μ (ν.prod ν)).symm _
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def field (w : E) : E →L[ℝ] ℝ := innerSL ℝ ((1/2:ℝ) • w)

def fieldVar (w : E) : ℝ≥0 := Real.toNNReal (‖w‖^2/4)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fieldVar_coe (w : E) : (fieldVar w : ℝ) = ‖w‖^2/4 :=
  Real.coe_toNNReal _ (by positivity)

theorem field_cov (v w : E) :
    cov[⇑(field v), ⇑(field w); stdGaussian E] = ⟪v,w⟫_ℝ / 4 := by
  have h := covarianceBilin_apply_eq_cov
    (IsGaussian.memLp_two_id (μ := stdGaussian E)) ((1/2:ℝ) • v) ((1/2:ℝ) • w)
  rw [covarianceBilin_stdGaussian,innerSL_apply_apply,real_inner_smul_left,inner_smul_right] at h
  exact h.symm.trans (by ring)

theorem field_law (w : E) :
    MeasurePreserving (field w) (stdGaussian E) (gaussianReal 0 (fieldVar w)) := by
  have h := field_cov w w
  rw [covariance_self (field w).measurable.aemeasurable,real_inner_self_eq_norm_sq] at h
  refine ⟨(field w).measurable,?_⟩
  rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,h]
  rfl

theorem shifted_law (w : E) (a : ℝ) :
    MeasurePreserving (fun x => field w x + a) (stdGaussian E) (gaussianReal a (fieldVar w)) := by
  have h : MeasurePreserving (fun x : ℝ => x+a) (gaussianReal 0 (fieldVar w))
      (gaussianReal a (fieldVar w)) := ⟨by fun_prop,by rw [gaussianReal_map_add_const,zero_add]⟩
  exact h.comp (field_law w)

theorem field_split (v w : E) (hv : ‖v‖ = 1) (ho : ⟪v,w⟫_ℝ = 0) :
    MeasurePreserving (fun x => (field v x,field w x)) (stdGaussian E)
      (teacherLaw.prod (gaussianReal 0 (fieldVar w))) := by
  have hg : HasGaussianLaw (fun x => (field v x,field w x)) (stdGaussian E) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map ((field v).prod (field w))
  have hi := hg.indepFun_of_covariance_eq_zero (by rw [field_cov,ho,zero_div])
  have he : fieldVar v = 1/4 := by
    apply NNReal.eq
    simp [fieldVar_coe,hv]
  refine ⟨by fun_prop,?_⟩
  rw [hi.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
    (field_law v).map_eq,(field_law w).map_eq,he]

end
end GaussianComparison.Attention.Shortcut
