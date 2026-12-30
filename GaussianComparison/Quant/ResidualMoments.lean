import GaussianComparison.Quant.Coefficients

namespace GaussianComparison.Quant.ResidualMoments
open MeasureTheory Spherical SphereRegression
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {m : ℕ} {f : ℝ → ℝ} {B : ℝ}

def fourth (m : ℕ) (x : E) := 3*(‖x‖^2/(m:ℝ))^2

theorem projection (h : Uniform μ) (e : OrthonormalBasis (Fin m) ℝ E)
    (hm : 0 < m) (x : E) :
    (∫ u, ⟪x,u⟫^4 ∂μ) ≤ fourth m x := by
  have hu := e.orthonormal.1 ⟨0,hm⟩
  have h1 := Spherical.fourth h e hu
  rw [scale h x hu 4,show (∫ u, ⟪e ⟨0,hm⟩,u⟫^4 ∂μ) = 3/((m:ℝ)*(m+2))
    from (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact h1)]
  unfold fourth
  field_simp
  nlinarith [show 0 ≤ ‖x‖^4 by positivity]

def cap (B : ℝ) (m : ℕ) (x : E) := 8*(B^4 + fourth m x)

theorem bound (h : Uniform μ) (e : OrthonormalBasis (Fin m) ℝ E)
    (hm : 0 < m) (hf : Measurable f) (hb : ∀ t, |f t| ≤ B) (q x : E) :
    Integrable (fun u => residual f q x u ^ 4) μ ∧
    (∫ u, residual f q x u ^ 4 ∂μ) ≤ cap B m x := by
  have hi : Integrable (fun u => B^4+⟪x,u⟫^4) μ := (integrable_const _).add (moment h x 4)
  have h1 (u : E) : residual f q x u ^ 4 ≤ 8*(B^4+⟪x,u⟫^4) := by
    let a := f ⟪q,u⟫
    let b := ⟪x,u⟫
    have ha : a^4 ≤ B^4 := by
      apply (le_abs_self _).trans
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 4
    change (a-b)^4 ≤ 8*(B^4+b^4)
    have hh : (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a+b)]
    linarith [pow_le_pow_left₀ (sq_nonneg _) hh 2,sq_nonneg (a^2-b^2)]
  have hj : Integrable (fun u => residual f q x u ^ 4) μ := by
    refine Integrable.mono' (hi.const_mul 8) (by apply Measurable.aestronglyMeasurable; unfold SphereRegression.residual; fun_prop) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact h1 u
  refine ⟨hj,(integral_mono hj (hi.const_mul _) h1).trans ?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) (moment h x 4),integral_const,
    probReal_univ,one_smul,cap]
  gcongr
  exact projection h e hm x

omit [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem pair {X Y : E → ℝ} {A C : ℝ}
    (hx : Integrable (fun u => X u ^ 4) μ) (hy : Integrable (fun u => Y u ^ 4) μ)
    (ha : (∫ u, X u ^ 4 ∂μ) ≤ A) (hc : (∫ u, Y u ^ 4 ∂μ) ≤ C)
    (hm : Measurable (fun u => X u*Y u)) :
    MemLp (fun u => X u*Y u) 2 μ ∧ (∫ u, (X u*Y u)^2 ∂μ) ≤ (A+C)/2 := by
  have hi : Integrable (fun u => X u ^ 4 + Y u ^ 4) μ := hx.add hy
  have he (u : E) : (X u*Y u)^2 ≤ (X u^4+Y u^4)/2 := by nlinarith [sq_nonneg (X u^2-Y u^2)]
  have hj : Integrable (fun u => (X u*Y u)^2) μ := by
    refine Integrable.mono' (hi.div_const 2) (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact he u
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hj,
    (integral_mono hj (hi.div_const _) he).trans ?_⟩
  rw [integral_div,integral_add hx hy]
  gcongr

def gamma (μ : Measure E) (f : ℝ → ℝ) (m : ℕ) (q x y : E) :=
  (∫ u, f ⟪q,u⟫^2 ∂μ) - SphereRegression.slope μ f q m * (⟪x,q⟫/m+⟪y,q⟫/m) + ⟪x,y⟫/m

theorem product (h : Uniform μ) (e : OrthonormalBasis (Fin m) ℝ E)
    (hm : 0 < m) (hf : Measurable f) (hb : ∀ t, |f t| ≤ B) (q x y : E)
    {X : E → ℝ} {a C v : ℝ} (hc : Replacement.Control μ X a C v) :
    let r := fun u => residual f q x u * residual f q y u
    let W := (cap B m x + cap B m y)/2
    |(∫ u, X u * r u ∂μ) - a*gamma μ f m q x y| ≤ Real.sqrt v * Real.sqrt W ∧
    (∫ u, (X u * r u)^2 ∂μ) ≤ C^2*W := by
  intro r W
  obtain ⟨hx,h1⟩ := bound h e hm hf hb q x
  obtain ⟨hy,h2⟩ := bound h e hm hf hb q y
  obtain ⟨hi,hw⟩ := pair (X:=SphereRegression.residual f q x)
    (Y:=SphereRegression.residual f q y) hx hy h1 h2 (by unfold SphereRegression.residual; fun_prop)
  have he : (∫ u, r u ∂μ) = gamma μ f m q x y := SphereRegression.gamma h hf hb e hm q x y
  rw [← he]
  exact ⟨hc.replace hi hw,hc.second hi hw⟩

theorem linear (h : Uniform μ) (e : OrthonormalBasis (Fin m) ℝ E)
    (hm : 0 < m) (hf : Measurable f) (hb : ∀ t, |f t| ≤ B) (q x y : E)
    {X : E → ℝ} {a C v : ℝ} (hc : Replacement.Control μ X a C v) :
    let r := fun u => ⟪y,u⟫ * residual f q x u
    let W := (fourth m y + cap B m x)/2
    |(∫ u, X u * r u ∂μ) - a*(⟪y,SphereRegression.slope μ f q m • q-x⟫/m)| ≤
      Real.sqrt v * Real.sqrt W ∧ (∫ u, (X u * r u)^2 ∂μ) ≤ C^2*W := by
  intro r W
  obtain ⟨hx,h1⟩ := bound h e hm hf hb q x
  obtain ⟨hi,hw⟩ := pair (X:=fun u => ⟪y,u⟫) (Y:=SphereRegression.residual f q x)
    (moment h y 4) hx (projection h e hm y) h1 (by unfold SphereRegression.residual; fun_prop)
  have he : (∫ u, r u ∂μ) = ⟪y,SphereRegression.slope μ f q m • q-x⟫/m := by
    have hl (z : E) : MemLp (fun u => ⟪z,u⟫) 2 μ :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr (moment h z 2)
    have hj : Integrable (fun u => ⟪y,u⟫*⟪x,u⟫) μ := (hl y).integrable_mul (hl x)
    have er : r = fun u => cross f y q u - ⟪y,u⟫*⟪x,u⟫ := by
      ext u
      exact mul_sub _ _ _
    rw [er,integral_sub (SphereRegression.integrable h hf hb _ _) hj,
      regression h hf hb,covariance h e hm,inner_sub_right,real_inner_smul_right,
      SphereRegression.slope]
    have hp : (m:ℝ) ≠ 0 := by positivity
    by_cases hn : ‖q‖ = 0
    · rw [hn]; ring
    field_simp
  rw [← he]
  exact ⟨hc.replace hi hw,hc.second hi hw⟩
end
end GaussianComparison.Quant.ResidualMoments
