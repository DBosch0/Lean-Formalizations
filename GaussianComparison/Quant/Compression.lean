import GaussianComparison.Quant.QuadraticMean

namespace GaussianComparison.Quant.Compression
open LinearMap MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (F : E →ₗ[ℝ] E)

def dropOne := (1 : E →ₗ[ℝ] E) - (innerₗ E u).smulRight u
def shrink := dropOne u * F * dropOne u

theorem apply (x : E) : dropOne u x = x - ⟪u,x⟫ • u := rfl

theorem kill (hu : ‖u‖ = 1) (x : E) : ⟪u,dropOne u x⟫ = 0 := by
  rw [apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  ring

theorem idem (hu : ‖u‖ = 1) : dropOne u * dropOne u = dropOne u := by
  ext x
  rw [mul_apply_eq_comp,apply,kill u hu,zero_smul,sub_zero]

theorem restrict (hu : ‖u‖ = 1) {x : E} (hx : ⟪u,x⟫ = 0) :
    shrink u F x = F x - ⟪u,F x⟫ • u ∧ ⟪u,shrink u F x⟫ = 0 := by
  have h : dropOne u x = x := by rw [apply,hx,zero_smul,sub_zero]
  rw [shrink,mul_apply_eq_comp,h,mul_apply_eq_comp]
  exact ⟨rfl,kill u hu _⟩

variable [FiniteDimensional ℝ E]
theorem right (A : E →ₗ[ℝ] E) :
    trace ℝ E (A * dropOne u) = trace ℝ E A - ⟪u,A u⟫ := by
  have he : A * (innerₗ E u).smulRight u = (innerₗ E u).smulRight (A u) := by
    ext x
    rw [mul_apply_eq_comp,smulRight_apply,smulRight_apply,map_smul]
  rw [dropOne,mul_sub,mul_one,he,map_sub,trace_smulRight]
  rfl

theorem first (hu : ‖u‖ = 1) :
    trace ℝ E (shrink u F) = trace ℝ E F - ⟪u,F u⟫ := by
  rw [shrink,trace_mul_cycle,idem u hu,trace_mul_comm,right]

theorem second (hu : ‖u‖ = 1) :
    trace ℝ E (shrink u F ^ 2) = trace ℝ E (F^2) - (2*⟪u,(F^2) u⟫ - ⟪u,F u⟫^2) := by
  have he : shrink u F ^ 2 = shrink u (F * dropOne u * F) := by
    have hi := idem u hu
    unfold shrink
    rw [sq,mul_assoc (dropOne u * F) (dropOne u),← mul_assoc (dropOne u) _ (dropOne u),
      ← mul_assoc (dropOne u) (dropOne u),hi]
    simp only [mul_assoc]
  rw [he,first u _ hu,trace_mul_cycle,← sq,right,mul_apply_eq_comp,
    mul_apply_eq_comp,apply,map_sub,map_smul,inner_sub_right,real_inner_smul_right,
    sq F,mul_apply_eq_comp]
  ring

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {m : ℕ}

theorem exact_variance (h : Spherical.Uniform μ) (hd : Module.finrank ℝ E = m)
    (hm : 0 < m) (hs : F.IsSymmetric) :
    (∫ x, (⟪x,F x⟫ - trace ℝ E F/m)^2 ∂μ) =
      2*(trace ℝ E (F^2)/m - (trace ℝ E F/m)^2)/(m+2) := by
  let e := hs.eigenvectorBasis hd
  let c := hs.eigenvalues hd
  have hc (i : Fin m) : F (e i) = c i • e i := hs.apply_eigenvectorBasis hd i
  have ht : trace ℝ E F = ∑ i, c i := by
    rw [TraceStep.trace_sum e]
    simp [hc,real_inner_smul_right,e.orthonormal.1]
  have ht' : trace ℝ E (F^2) = ∑ i, c i^2 := by
    rw [TraceStep.trace_sum e]
    simp [sq,mul_apply_eq_comp,hc,map_smul,real_inner_smul_right,
      e.orthonormal.1]
  let a := trace ℝ E F / m
  have hp : (0:ℝ) < m := by positivity
  have ha : m*a = ∑ i, c i := (mul_div_cancel₀ _ hp.ne').trans ht
  have hz : ∑ i, (c i-a) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,ha,sub_self]
  have he : ∀ᵐ x ∂μ, (⟪x,F x⟫ - a)^2 = (∑ i, (c i-a)*⟪e i,x⟫^2)^2 := by
    filter_upwards [h.unit] with x hx
    have h1 : ∑ i, ⟪e i,x⟫^2 = 1 := by
      simpa only [Real.norm_eq_abs,sq_abs,hx,one_pow] using e.sum_sq_norm_inner_right x
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h1,mul_one]
    rw [← e.sum_inner_mul_inner x (F x)]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [← hs,hc,real_inner_smul_left,real_inner_comm (e i) x]
    ring
  have hv : ∑ i, (c i-a)^2 = trace ℝ E (F^2) - m*a^2 := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← ht',← ha]
    ring
  have hh := Spherical.diagonal h e _ hz
  rw [hv,← integral_congr_ae he] at hh
  change (∫ x, (⟪x,F x⟫ - a)^2 ∂μ) = 2*(trace ℝ E (F^2)/m - a^2)/(m+2)
  field_simp
  linarith

theorem quadLp (h : Spherical.Uniform μ) :
    MemLp (fun x => ⟪x,F x⟫) 2 μ := by
  have hc : Continuous (fun x => ⟪x,F x⟫) :=
    continuous_id.inner F.continuous_of_finiteDimensional
  refine MemLp.of_bound hc.aestronglyMeasurable ‖F.toContinuousLinearMap‖ ?_
  filter_upwards [h.unit] with x hx
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hx,one_mul]
  simpa [hx] using F.toContinuousLinearMap.le_opNorm x

theorem mean (h : Spherical.Uniform μ) (hd : Module.finrank ℝ E = m)
    (hm : 0 < m) : (∫ x, ⟪x,F x⟫ ∂μ) = trace ℝ E F/m := by
  refine (QuadraticMean.moments F h hd hm (B:=‖F.toContinuousLinearMap‖) ?_).1
  intro x hx
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hx,one_mul]
  simpa [hx] using F.toContinuousLinearMap.le_opNorm x

theorem deletion (h : Spherical.Uniform μ) (hd : Module.finrank ℝ E = m)
    (hm : 0 < m) (hs : F.IsSymmetric) :
    let a := trace ℝ E F/m
    let b := trace ℝ E (F^2)/m
    (∫ x, trace ℝ E F - trace ℝ E (shrink x F) ∂μ) = a ∧
    (∫ x, trace ℝ E (F^2) - trace ℝ E (shrink x F ^ 2) ∂μ) =
      2*b-a^2-2*(b-a^2)/(m+2) := by
  intro a b
  have hq := quadLp F h
  have hi := hq.integrable (by norm_num)
  have hj := (quadLp (F^2) h).integrable (by norm_num)
  have hh := exact_variance F h hd hm hs
  have he : (∫ x, (⟪x,F x⟫ - a)^2 ∂μ) =
      (∫ x, ⟪x,F x⟫^2 ∂μ) - 2*a*a+a^2 := by
    simp_rw [show ∀ x, (⟪x,F x⟫ - a)^2 = ⟪x,F x⟫^2 - (2*a)*⟪x,F x⟫ + a^2 from
      fun x => by ring]
    have hu : Integrable (fun x => ⟪x,F x⟫^2 - 2*a*⟪x,F x⟫) μ := hq.integrable_sq.sub (hi.const_mul _)
    rw [integral_add hu (integrable_const _),
      integral_sub hq.integrable_sq (hi.const_mul _),integral_const_mul,mean F h hd hm,
      integral_const,probReal_univ,one_smul]
  constructor
  · refine (integral_congr_ae ?_).trans (mean F h hd hm)
    filter_upwards [h.unit] with x hx
    rw [first x F hx,sub_sub_cancel]
  refine (integral_congr_ae (g:=fun x => 2*⟪x,(F^2) x⟫-⟪x,F x⟫^2) ?_).trans ?_
  · filter_upwards [h.unit] with x hx
    rw [second x F hx,sub_sub_cancel]
  rw [integral_sub (hj.const_mul _) hq.integrable_sq,integral_const_mul,mean _ h hd hm]
  change (∫ x, (⟪x,F x⟫ - a)^2 ∂μ) = 2*(b-a^2)/(m+2) at hh
  rw [he] at hh
  change 2*b - _ = _
  linarith

def spread (A : E →ₗ[ℝ] E) (d : ℝ) := trace ℝ E (A^2)/d - (trace ℝ E A/d)^2

theorem contraction (h : Spherical.Uniform μ) (hd : Module.finrank ℝ E = m)
    (hm : 1 < m) (hs : F.IsSymmetric) :
    (∫ x, spread (shrink x F) ((m:ℝ)-1) ∂μ) =
      ((m:ℝ)*(m-2)*(m+1)/((m-1)^2*(m+2))) * spread F m := by
  have hp : 0 < m := by omega
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hn := sub_pos.mpr hm'
  let a := trace ℝ E F / m
  let b := trace ℝ E (F^2) / m
  let q := fun x => ⟪x,F x⟫
  let r := fun x => ⟪x,(F^2) x⟫
  let d := (m:ℝ)-1
  have hd' : 0 < d := hn
  have he : ∀ᵐ x ∂μ, spread (shrink x F) d =
      (trace ℝ E (F^2) - (2*r x - q x^2))/d -
      (a^2 - (2*a/d)*(q x-a) + (q x-a)^2/d^2) := by
    filter_upwards [h.unit] with x hx
    rw [spread,first x F hx,second x F hx]
    unfold a q r d
    field_simp
    ring
  have hq : MemLp q 2 μ := quadLp F h
  have hi := hq.integrable (by norm_num)
  have hj : Integrable (fun x => 2*r x - q x^2) μ :=
    (((quadLp (F^2) h).integrable (by norm_num)).const_mul _).sub hq.integrable_sq
  have hk : MemLp (fun x => q x-a) 2 μ := hq.sub (memLp_const a)
  have hl := hk.integrable (by norm_num)
  have hv : Integrable (fun x => a^2 - (2*a/d)*(q x-a)) μ :=
    (integrable_const _).sub (hl.const_mul _)
  have hw : Integrable (fun x => trace ℝ E (F^2) - (2*r x - q x^2)) μ :=
    (integrable_const _).sub hj
  have hu : Integrable (fun x => a^2 - (2*a/d)*(q x-a) + (q x-a)^2/d^2) μ :=
    hv.add (hk.integrable_sq.div_const _)
  have h1 : (∫ x, 2*r x-q x^2 ∂μ) = 2*b-a^2-2*(b-a^2)/(m+2) := by
    refine (integral_congr_ae ?_).trans (deletion F h hd hp hs).2
    filter_upwards [h.unit] with x hx
    rw [second x F hx,sub_sub_cancel]
  have h2 : (∫ x, (q x-a)^2 ∂μ) = 2*(b-a^2)/(m+2) := exact_variance F h hd hp hs
  have h3 : (∫ x, q x-a ∂μ) = 0 := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
      show (∫ x, q x ∂μ) = a from mean F h hd hp,sub_self]
  rw [integral_congr_ae he,integral_sub (hw.div_const _) hu,integral_div,
    integral_sub (integrable_const _) hj,h1,integral_add hv (hk.integrable_sq.div_const _),
    integral_sub (integrable_const _) (hl.const_mul _),integral_const_mul,h3,integral_div,h2,
    integral_const,integral_const,probReal_univ,one_smul,one_smul]
  unfold spread a b d
  field_simp
  ring
end
end GaussianComparison.Quant.Compression
