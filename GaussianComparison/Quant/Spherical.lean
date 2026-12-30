import Mathlib

/-! Spherical moments from orthogonal invariance, including dimension one. -/
namespace GaussianComparison.Quant.Spherical
open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {m : ℕ}

structure Uniform (μ : Measure E) : Prop where
  unit : ∀ᵐ x ∂μ, ‖x‖ = 1
  invariant : ∀ R : E ≃ₗᵢ[ℝ] E, μ.map R = μ

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
theorem projection (h : Uniform μ) {a b : E} (he : ‖a‖ = ‖b‖) :
    IdentDistrib (fun x => ⟪a,x⟫) (fun x => ⟪b,x⟫) μ μ := by
  let R := (Submodule.span ℝ ({a-b} : Set E))ᗮ.reflection
  have hr : R a = b := Submodule.reflection_sub he
  refine ⟨by fun_prop,by fun_prop,?_⟩
  conv_rhs => rw [← h.invariant R,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  change ⟪a,x⟫ = ⟪b,R x⟫
  rw [← hr,R.inner_map_map]

omit [FiniteDimensional ℝ E] in
theorem moment (h : Uniform μ) (a : E) (k : ℕ) :
    Integrable (fun x => ⟪a,x⟫^k) μ := by
  refine Integrable.mono' (integrable_const (‖a‖^k)) (by fun_prop) ?_
  filter_upwards [h.unit] with x hx
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [hx] using abs_real_inner_le_norm a x) _

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
theorem scale (h : Uniform μ) (a : E) {b : E} (hb : ‖b‖ = 1) (k : ℕ) :
    (∫ x, ⟪a,x⟫^k ∂μ) = ‖a‖^k * ∫ x, ⟪b,x⟫^k ∂μ := by
  have H := (projection h (a:=a) (b:=‖a‖ • b)
    (by rw [norm_smul,Real.norm_eq_abs,abs_norm,hb,mul_one])).comp
    (show Measurable (fun t : ℝ => t^k) by fun_prop)
  simpa only [Function.comp_def,real_inner_smul_left,mul_pow,integral_const_mul]
    using H.integral_eq

omit [FiniteDimensional ℝ E] in
theorem second (h : Uniform μ) (e : OrthonormalBasis (Fin m) ℝ E) (a : E) :
    (m:ℝ)*(∫ x, ⟪a,x⟫^2 ∂μ) = ‖a‖^2 := by
  have hp (x : E) : ∑ i, ⟪e i,x⟫^2 = ‖x‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_right x
  have he : ∀ᵐ x ∂μ, ∑ i, ⟪e i,x⟫^2 = 1 := by
    filter_upwards [h.unit] with x hx
    rw [hp,hx,one_pow]
  have hi := integral_congr_ae he
  rw [integral_finsetSum _ (fun i _ => moment h (e i) 2),integral_const,
    probReal_univ,one_smul] at hi
  calc
    _ = ∑ _ : Fin m, ∫ x, ⟪a,x⟫^2 ∂μ := by simp
    _ = ∑ i, ‖a‖^2 * ∫ x, ⟪e i,x⟫^2 ∂μ :=
      sum_congr rfl fun i _ => scale h a (e.orthonormal.1 i) 2
    _ = _ := by rw [← mul_sum,hi,mul_one]

omit [FiniteDimensional ℝ E] in
theorem product (h : Uniform μ) (a b : E) :
    Integrable (fun x => ⟪a,x⟫^2 * ⟪b,x⟫^2) μ := by
  refine Integrable.mono' (integrable_const (‖a‖^2*‖b‖^2)) (by fun_prop) ?_
  filter_upwards [h.unit] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
  exact mul_le_mul
    (pow_le_pow_left₀ (abs_nonneg _) (by simpa [hx] using abs_real_inner_le_norm a x) 2)
    (pow_le_pow_left₀ (abs_nonneg _) (by simpa [hx] using abs_real_inner_le_norm b x) 2)
    (by positivity) (by positivity)

omit [FiniteDimensional ℝ E] in
theorem mixed (h : Uniform μ) (a b : E) {u : E} (hu : ‖u‖ = 1) :
    3*(∫ x, ⟪a,x⟫^2*⟪b,x⟫^2 ∂μ) =
      (‖a‖^2*‖b‖^2+2*⟪a,b⟫^2)*(∫ x, ⟪u,x⟫^4 ∂μ) := by
  have e (x : E) : ⟪a+b,x⟫^4 + ⟪a-b,x⟫^4 =
      2*⟪a,x⟫^4 + 2*⟪b,x⟫^4 + 12*(⟪a,x⟫^2*⟪b,x⟫^2) := by
    rw [inner_add_left,inner_sub_left]; ring
  have hi : Integrable (fun x => 2*⟪a,x⟫^4 + 2*⟪b,x⟫^4) μ :=
    ((moment h a 4).const_mul _).add ((moment h b 4).const_mul _)
  have he := congrArg (fun f : E → ℝ => ∫ x, f x ∂μ) (funext e)
  rw [integral_add (moment h _ 4) (moment h _ 4),integral_add hi ((product h _ _).const_mul _),
    integral_add ((moment h _ 4).const_mul _) ((moment h _ 4).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,scale h (a+b) hu,
    scale h (a-b) hu,scale h a hu,scale h b hu,
    show ‖a+b‖^4 = (‖a+b‖^2)^2 by ring,show ‖a-b‖^4 = (‖a-b‖^2)^2 by ring,
    norm_add_sq_real,norm_sub_sq_real] at he
  linarith

omit [FiniteDimensional ℝ E] in
theorem fourth (h : Uniform μ) (e : OrthonormalBasis (Fin m) ℝ E)
    {u : E} (hu : ‖u‖ = 1) :
    (m:ℝ)*(m+2)*(∫ x, ⟪u,x⟫^4 ∂μ) = 3 := by
  have hp (x : E) : ∑ i, ⟪e i,x⟫^2 = ‖x‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_right x
  have he : ∀ᵐ x ∂μ, ∑ i, ⟪e i,x⟫^2 * ⟪u,x⟫^2 = ⟪u,x⟫^2 := by
    filter_upwards [h.unit] with x hx
    rw [← sum_mul,hp,hx,one_pow,one_mul]
  have hi := integral_congr_ae he
  rw [integral_finsetSum _ (fun i _ => product h _ _)] at hi
  have hs := congrArg (fun v : ℝ => 3*v) hi
  rw [mul_sum] at hs
  simp only [mixed h _ _ hu,e.orthonormal.1,hu,one_pow,
    ← sum_mul,sum_add_distrib,← mul_sum,hp,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hs
  have ht := second h e u
  rw [hu,one_pow] at ht
  linear_combination 3 * ht + (m:ℝ) * hs

omit [FiniteDimensional ℝ E] in
theorem diagonal (h : Uniform μ) (e : OrthonormalBasis (Fin m) ℝ E)
    (c : Fin m → ℝ) (hc : ∑ i, c i = 0) :
    (m:ℝ)*(m+2)*(∫ x, (∑ i, c i * ⟪e i,x⟫^2)^2 ∂μ) = 2*∑ i, c i^2 := by
  classical
  let f := fun (i j : Fin m) (x : E) => c i*c j*(⟪e i,x⟫^2*⟪e j,x⟫^2)
  have hi (i j : Fin m) : Integrable (f i j) μ := (product h _ _).const_mul _
  have he (x : E) : (∑ i, c i * ⟪e i,x⟫^2)^2 = ∑ i, ∑ j, f i j x := by
    rw [sq,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold f; ring
  have hf (i j : Fin m) : (m:ℝ)*(m+2)*(∫ x, f i j x ∂μ) =
      c i*c j + if i = j then 2*c i^2 else 0 := by
    unfold f
    rw [integral_const_mul]
    have hh := mixed h (e i) (e j) (e.orthonormal.1 i)
    rw [e.orthonormal.1,e.orthonormal.1,orthonormal_iff_ite.mp e.orthonormal] at hh
    have ht := fourth h e (e.orthonormal.1 i)
    by_cases hij : i = j
    · subst j
      simp at hh ⊢
      linear_combination (m:ℝ)*(m+2)*c i*c i/3 * hh + c i*c i * ht
    · simp [hij] at hh ⊢
      linear_combination (m:ℝ)*(m+2)*c i*c j/3 * hh + c i*c j/3 * ht
  have hj (i : Fin m) : Integrable (fun x => ∑ j, f i j x) μ :=
    integrable_finsetSum _ fun _ _ => hi _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hj i),mul_sum]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j),mul_sum,hf]
  simp [sum_add_distrib,← mul_sum,hc]

omit [FiniteDimensional ℝ E] in
theorem concentration (h : Uniform μ) (e : OrthonormalBasis (Fin m) ℝ E)
    (hm : 0 < m) (c : Fin m → ℝ) {B : ℝ} (hb : ∀ i, |c i| ≤ B) :
    (∫ x, ((∑ i, c i * ⟪e i,x⟫^2) - (∑ i, c i)/m)^2 ∂μ) ≤ 2*B^2/(m+2) := by
  let a := (∑ i, c i)/(m:ℝ)
  have hp : (0:ℝ) < m := by positivity
  have ha : m*a = ∑ i, c i := mul_div_cancel₀ _ hp.ne'
  have hc : ∑ i, (c i-a) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ha,sub_self]
  have he : ∀ᵐ x ∂μ, ((∑ i, c i * ⟪e i,x⟫^2) - a)^2 =
      (∑ i, (c i-a)*⟪e i,x⟫^2)^2 := by
    filter_upwards [h.unit] with x hx
    have h1 : ∑ i, ⟪e i,x⟫^2 = 1 := by
      simpa only [Real.norm_eq_abs,sq_abs,hx,one_pow] using e.sum_sq_norm_inner_right x
    simp only [sub_mul,sum_sub_distrib,← mul_sum,h1,mul_one]
  have hu : ∑ i, (c i-a)^2 ≤ m*B^2 := by
    have h1 : ∑ i, (c i-a)*a = 0 := by rw [← sum_mul,hc,zero_mul]
    have h2 : ∑ i, ((c i-a)^2+2*((c i-a)*a)) ≤ ∑ _ : Fin m, B^2 :=
      sum_le_sum fun i _ => by
        have ht := pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
        rw [sq_abs] at ht
        nlinarith [sq_nonneg a]
    rwa [sum_add_distrib,← mul_sum,h1,mul_zero,add_zero,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at h2
  rw [integral_congr_ae he,le_div_iff₀ (by positivity)]
  have ht := diagonal h e (fun i => c i-a) hc
  apply le_of_mul_le_mul_left _ hp
  linarith

end
end GaussianComparison.Quant.Spherical
