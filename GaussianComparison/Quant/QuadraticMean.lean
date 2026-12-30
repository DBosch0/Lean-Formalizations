import GaussianComparison.Quant.TraceStep

/-! Quadratic forms on the sphere. The bound needs only a bound on the
quadratic form on unit vectors. The operator can be non-symmetric. -/
namespace GaussianComparison.Quant.QuadraticMean
open MeasureTheory Spherical LinearMap Finset
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (F : E →ₗ[ℝ] E)

theorem diagonalise (hd : Module.finrank ℝ E = m) :
    ∃ (b : OrthonormalBasis (Fin m) ℝ E) (c : Fin m → ℝ),
      (∀ i, c i = ⟪b i,F (b i)⟫) ∧ trace ℝ E F = ∑ i, c i ∧
      ∀ x, ⟪x,F x⟫ = ∑ i, c i * ⟪b i,x⟫^2 := by
  let A := (2⁻¹ : ℝ) • (F + LinearMap.adjoint F)
  have ha : A.IsSymmetric := by
    intro x y
    simp only [A,LinearMap.smul_apply,LinearMap.add_apply,real_inner_smul_left,
      real_inner_smul_right,inner_add_left,inner_add_right,adjoint_inner_left,adjoint_inner_right]
    ring
  have he (x : E) : ⟪x,F x⟫ = ⟪x,A x⟫ := by
    simp only [A,LinearMap.smul_apply,LinearMap.add_apply,real_inner_smul_right,
      inner_add_right,adjoint_inner_right,real_inner_comm x (F x)]
    ring
  let b := ha.eigenvectorBasis hd
  let c := ha.eigenvalues hd
  have hb (i : Fin m) : A (b i) = c i • b i := ha.apply_eigenvectorBasis hd i
  have hc (i : Fin m) : c i = ⟪b i,F (b i)⟫ := by
    rw [he,hb,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.1,one_pow,mul_one]
  refine ⟨b,c,hc,?_,fun x => ?_⟩
  · simp_rw [TraceStep.trace_sum b,hc]
  rw [he,← b.sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [← ha,hb,real_inner_smul_left,real_inner_comm (b i) x]
  ring

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

theorem moments (h : Uniform μ) (hd : Module.finrank ℝ E = m) (hm : 0 < m)
    {B : ℝ} (hb : ∀ x, ‖x‖ = 1 → |⟪x,F x⟫| ≤ B) :
    (∫ x, ⟪x,F x⟫ ∂μ) = trace ℝ E F/m ∧
    (∫ x, (⟪x,F x⟫ - trace ℝ E F/m)^2 ∂μ) ≤ 2*B^2/(m+2) := by
  obtain ⟨b,c,hc,ht,he⟩ := diagonalise F hd
  have hp : (0:ℝ) < m := by positivity
  simp_rw [he,ht]
  refine ⟨?_,concentration h b hm c fun i => (hc i).symm ▸ hb _ (b.orthonormal.1 i)⟩
  rw [integral_finsetSum _ (fun i _ => (moment h (b i) 2).const_mul _),Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,← mul_div_cancel_left₀
    (∫ x, ⟪b i,x⟫^2 ∂μ) hp.ne',second h b,b.orthonormal.1,one_pow]
  ring

theorem interval (h : Uniform μ) (hd : Module.finrank ℝ E = m) (hm : 0 < m)
    {a b : ℝ} (hb : ∀ x, ‖x‖ = 1 → ⟪x,F x⟫ ∈ Set.Icc a b) :
    (∫ x, (⟪x,F x⟫ - trace ℝ E F/m)^2 ∂μ) ≤ (b-a)^2/(2*(m+2)) := by
  let c := (a+b)/2
  let A := F - c • (LinearMap.id : E →ₗ[ℝ] E)
  have he (x : E) (hx : ‖x‖ = 1) : ⟪x,A x⟫ = ⟪x,F x⟫ - c := by
    simp [A,inner_sub_right,real_inner_smul_right,hx]
  have ha (x : E) (hx : ‖x‖ = 1) : |⟪x,A x⟫| ≤ (b-a)/2 := by
    rw [he _ hx,abs_le]
    obtain ⟨hl,hu⟩ := hb x hx
    unfold c
    constructor <;> linarith
  have hp : (m : ℝ) ≠ 0 := by positivity
  have ht : trace ℝ E A/m = trace ℝ E F/m - c := by
    unfold A
    rw [map_sub,map_smul,
      trace_id,hd,smul_eq_mul,sub_div,mul_div_cancel_right₀ _ hp]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) ((moments A h hd hm ha).2.trans ?_)
  · filter_upwards [h.unit] with x hx
    rw [he _ hx,ht,sub_sub_sub_cancel_right]
  · apply le_of_eq
    field_simp

end
end GaussianComparison.Quant.QuadraticMean
