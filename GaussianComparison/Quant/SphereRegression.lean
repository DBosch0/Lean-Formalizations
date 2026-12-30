import GaussianComparison.Quant.Spherical

/-! Exact regression before any Gaussian approximation. -/
namespace GaussianComparison.Quant.SphereRegression
open MeasureTheory ProbabilityTheory Spherical Real
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {M : ℝ} {m : ℕ}

def cross (f : ℝ → ℝ) (x y u : E) := ⟪x,u⟫ * f ⟪y,u⟫

theorem integrable (h : Uniform μ) (hf : Measurable f) (hb : ∀ t, |f t| ≤ M) (x y : E) :
    Integrable (cross f x y) μ := by
  refine Integrable.mono' (integrable_const (‖x‖*M)) (show Measurable (cross f x y) by unfold cross; fun_prop).aestronglyMeasurable ?_
  filter_upwards [h.unit] with u hu
  rw [cross,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (by simpa [hu] using abs_real_inner_le_norm x u)
    (hb _) (abs_nonneg _) (norm_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem orthogonal (h : Uniform μ) (hf : Measurable f) {x y : E}
    (hx : ⟪x,y⟫ = 0) : (∫ u, cross f x y u ∂μ) = 0 := by
  let R := (Submodule.span ℝ ({x} : Set E))ᗮ.reflection
  have hy : R y = y := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,hx]
  have he : R x = -x := by
    apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    exact Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span (Set.mem_singleton x))
  have hm : Measurable (cross f x y) := by unfold cross; fun_prop
  have h1 := integral_map (μ:=μ) R.continuous.measurable.aemeasurable
    (hm.aestronglyMeasurable (μ:=μ.map R))
  rw [h.invariant] at h1
  have hh (u : E) : cross f x y (R u) = -cross f x y u := by
    have h2 := R.inner_map_map x u
    have h3 := R.inner_map_map y u
    rw [he,inner_neg_left] at h2
    rw [hy] at h3
    unfold cross
    rw [h3,← h2,neg_mul,neg_neg]
  simp_rw [hh,integral_neg] at h1
  linarith

theorem regression (h : Uniform μ) (hf : Measurable f) (hb : ∀ t, |f t| ≤ M)
    (x y : E) :
    (∫ u, cross f x y u ∂μ) = ⟪x,y⟫/‖y‖^2 * ∫ u, cross f y y u ∂μ := by
  by_cases hy : y = 0
  · simp [hy,orthogonal h hf (x:=x) (y:=0) (by simp)]
  let c := ⟪x,y⟫/‖y‖^2
  have hx : ⟪x-c • y,y⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hy)),sub_self]
  have H := orthogonal h hf hx
  have he (u : E) : cross f (x-c • y) y u = cross f x y u - c*cross f y y u := by
    unfold cross
    rw [inner_sub_left,real_inner_smul_left]
    ring
  simp_rw [he] at H
  rw [integral_sub (integrable h hf hb x y) ((integrable h hf hb y y).const_mul _),
    integral_const_mul] at H
  exact sub_eq_zero.mp H

private theorem bilinear (h : Uniform μ) (x y : E) : Integrable (fun u => ⟪x,u⟫*⟪y,u⟫) μ := by
    refine Integrable.mono' (integrable_const (‖x‖*‖y‖)) (by fun_prop) ?_
    filter_upwards [h.unit] with u hu
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (by simpa [hu] using abs_real_inner_le_norm x u)
      (by simpa [hu] using abs_real_inner_le_norm y u) (abs_nonneg _) (norm_nonneg _)

theorem covariance (h : Uniform μ) (e : OrthonormalBasis (Fin m) ℝ E) (hm : 0 < m)
    (x y : E) :
    (∫ u, ⟪x,u⟫*⟪y,u⟫ ∂μ) = ⟪x,y⟫/m := by
  have hi := bilinear h x y
  have h1 := second h e (x+y)
  have he (u : E) : ⟪x+y,u⟫^2 = ⟪x,u⟫^2+⟪y,u⟫^2+2*(⟪x,u⟫*⟪y,u⟫) := by
    rw [inner_add_left]; ring
  have hh : Integrable (fun u => ⟪x,u⟫^2+⟪y,u⟫^2) μ :=
    (moment h x 2).add (moment h y 2)
  simp_rw [he] at h1
  rw [integral_add hh (hi.const_mul _),integral_add (moment h x 2) (moment h y 2),
    integral_const_mul,norm_add_sq_real] at h1
  rw [eq_div_iff (by positivity : (m:ℝ) ≠ 0)]
  linarith [second h e x,second h e y]

def slope (μ : Measure E) (f : ℝ → ℝ) (y : E) (m : ℕ) :=
  (m:ℝ)*(∫ u, cross f y y u ∂μ)/‖y‖^2

def residual (f : ℝ → ℝ) (q x u : E) := f ⟪q,u⟫ - ⟪x,u⟫

theorem gamma (h : Uniform μ) (hf : Measurable f) (hb : ∀ t, |f t| ≤ M)
    (e : OrthonormalBasis (Fin m) ℝ E) (hm : 0 < m) (q x y : E) :
    (∫ u, residual f q x u * residual f q y u ∂μ) =
      (∫ u, f ⟪q,u⟫ ^ 2 ∂μ) - slope μ f q m * (⟪x,q⟫/m+⟪y,q⟫/m) + ⟪x,y⟫/m := by
  have hi := bilinear h x y
  have hi' : Integrable (fun u => f ⟪q,u⟫^2) μ := by
    refine Integrable.mono' (integrable_const (M^2)) (Measurable.aestronglyMeasurable
      (by fun_prop)) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _) _
  have h1 := integrable h hf hb x q
  have h2 := integrable h hf hb y q
  have he (u : E) : residual f q x u * residual f q y u =
      f ⟪q,u⟫^2 - (cross f x q u + cross f y q u) + ⟪x,u⟫*⟪y,u⟫ := by
    unfold residual cross
    ring
  have hh : Integrable (fun u => cross f x q u + cross f y q u) μ := h1.add h2
  have ht : Integrable (fun u => f ⟪q,u⟫^2 - (cross f x q u + cross f y q u)) μ :=
    hi'.sub hh
  simp_rw [he]
  rw [integral_add ht hi,integral_sub hi' hh,integral_add h1 h2,covariance h e hm,
    regression h hf hb x,regression h hf hb y,slope]
  have hp : (m:ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv]
  field_simp
end
end GaussianComparison.Quant.SphereRegression
