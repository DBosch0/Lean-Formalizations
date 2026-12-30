import GaussianComparison.Quant.StepBounds
import GaussianComparison.Quant.RealRestriction

namespace GaussianComparison.Quant.StepIdentity
open Variational StepGeometry StepDrift DriftFields FieldDiscs RealRestriction
open scoped RealInnerProductSpace
noncomputable section
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {U : G →ₗᵢ[ℝ] E} {m : MetricData E} {T : E →ₗ[ℝ] E} {d p : ℕ} {z t : ℝ}
    {X : State}

theorem target_image (hr : LinearMap.range U.toLinearMap = m.S)
    (hq : ∀ x ∈ m.S, ⟪m.q,x⟫ = 0) (hz : 0 ≤ z) :
    U (target U m z) = Q m z - m.q := by
  have h : Q m z - m.q ∈ LinearMap.range U.toLinearMap := hr.symm ▸ feasible m hz
  have hu : LinearMap.adjoint U.toLinearMap m.q = 0 := by
    apply ext_inner_right ℝ
    intro x
    rw [LinearMap.adjoint_inner_left,inner_zero_left]
    exact hq _ (hr ▸ show U.toLinearMap x ∈ LinearMap.range U.toLinearMap from ⟨x,rfl⟩)
  simpa only [target,map_sub,hu,sub_zero] using FreeTrace.project U h

theorem covariance (hr : LinearMap.range U.toLinearMap = m.S)
    (h : Record X m p) (hp : 0 < p) (hz : 0 ≤ z) (ht : 0 ≤ t) (d : ℕ) :
    cov X (((d:ℝ)/p:ℝ):ℂ) z t = ((⟪target U m z,target U m t⟫/d:ℝ):ℂ) := by
  rw [← U.inner_map_map,target_image hr h.orth hz,target_image hr h.orth ht]
  exact RealRestriction.gram (d:=(d:ℝ)) h (by positivity) hz ht

theorem variance_eq (hr : LinearMap.range U.toLinearMap = m.S)
    (h : Record X m p) (hp : 0 < p) (d : ℕ) :
    variance X (((d:ℝ)/p:ℝ):ℂ) = ((SlopeError.V d (target U m 0) : ℝ):ℂ) := by
  change _ = ((‖target U m 0‖^2/d:ℝ):ℂ)
  simpa only [variance,Complex.ofReal_zero,real_inner_self_eq_norm_sq] using
    covariance hr h hp (z:=0) le_rfl (t:=0) le_rfl d

theorem gamma_eq (hr : LinearMap.range U.toLinearMap = m.S)
    (h : Record X m p) (hp : 0 < p) (hz : 0 ≤ z) (ht : 0 ≤ t) (d : ℕ) (f : ℝ → ℝ) :
    let v := SlopeError.V d (target U m 0)
    DriftFields.gamma X (((d:ℝ)/p:ℝ):ℂ) (CutoffMoments.A f v) (CutoffMoments.slope f v) z t =
      StepDrift.gamma U m f d z t := by
  have h1 := covariance hr h hp hz (t:=0) le_rfl d
  have h2 := covariance hr h hp ht (t:=0) le_rfl d
  simp only [Complex.ofReal_zero] at h1 h2
  simp only [DriftFields.gamma,StepDrift.gamma,h1,h2,covariance hr h hp hz ht d,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]

theorem traceDD {F : ℂ → ℂ} (hz : 0 ≤ z) (ht : 0 ≤ t)
    (he : ∀ x ≥ (0:ℝ), F x = ((TraceStep.total m T x/d:ℝ):ℂ))
    (hd : DifferentiableAt ℂ F z) :
    DiscEstimate.dd F z t = ((PathGram.dd (TraceStep.total m T) t z/d:ℝ):ℂ) := by
  by_cases h : z = t
  · subst t
    rw [DiscEstimate.dd,ite_eq_left rfl,PathGram.dd,ite_eq_left rfl,
      (TraceStep.total_deriv m T hz).derivWithin (uniqueDiffOn_Ici 0 z hz)]
    exact RealRestriction.derivative hz hd he ((TraceStep.total_deriv m T hz).div_const _)
  simp only [DiscEstimate.dd,PathGram.dd,Complex.ofReal_inj,ite_eq_right h,ite_eq_right (Ne.symm h),
    he z hz,he t ht]
  push_cast
  rw [← sub_div,← neg_sub (z:ℂ),← neg_sub (TraceStep.total m T z:ℂ),neg_div_neg_eq,div_right_comm]

theorem trace_eq {F : ℂ → ℂ} (hz : 0 ≤ z)
    (he : ∀ x ≥ (0:ℝ), F x = ((TraceStep.total m T x/d:ℝ):ℂ))
    (hd : DifferentiableAt ℂ F z)
    (hR : X.R z = ((TraceStep.total m LinearMap.id z/d:ℝ):ℂ)) :
    F z + (X.R z)⁻¹*deriv F z = StepTrace.mean m T d z := by
  have h := traceDD hz hz he hd
  rw [DiscEstimate.dd,ite_eq_left rfl] at h
  rw [h,he z hz,hR,StepTrace.mean,Coefficients.D,show TraceStep.total m LinearMap.id z =
    LinearMap.trace ℝ E (M m z) by rw [TraceStep.total,LinearMap.id_comp]]
  push_cast
  ring

theorem kernel {F : ℂ → ℂ} (hr : LinearMap.range U.toLinearMap = m.S)
    (hz : 0 ≤ z) (hd : 0 < d)
    (he : ∀ x ≥ (0:ℝ), F x = TestKernel.K m T p x t)
    (hf : DifferentiableAt ℂ F z) (hR : X.R z = ((TraceStep.total m LinearMap.id z/d:ℝ):ℂ))
    (f : ℝ → ℝ) :
    op (X.R z)⁻¹ (CutoffMoments.slope f (SlopeError.V d (target U m 0))) z F =
      ((((d:ℝ)/p)*first U m T f d z t:ℝ):ℂ) := by
  let b := CutoffMoments.slope f (SlopeError.V d (target U m 0))
  have h1 := RealRestriction.derivative hz hf he
    (TestKernel.derivative m T p t hz).differentiableWithinAt.hasDerivWithinAt
  have h2 := RealRestriction.divided hz hf he
    (TestKernel.derivative m T p t hz).differentiableWithinAt (y:=0) le_rfl
  rw [Complex.ofReal_zero] at h2
  have ha (r : ℝ) : ⟪linear U m T z t,target U m r⟫ =
      ⟪M m z (Q m r),T (TestKernel.err m t)⟫ := by
    have hu : M m z (T (TestKernel.err m t)) ∈ LinearMap.range U.toLinearMap := by
      rw [hr]
      exact (spec m hz _).1
    rw [target,LinearMap.adjoint_inner_right]
    change ⟪U (LinearMap.adjoint U.toLinearMap _),Q m r⟫ = _
    rw [FreeTrace.project U hu,← TraceStep.adjoint m hz,real_inner_comm]
  have h3 : ⟪linear U m T z t,b • target U m 0-target U m z⟫ =
      ⟪M m z (b • Q m 0-Q m z),T (TestKernel.err m t)⟫ := by
    rw [inner_sub_right,real_inner_smul_right,ha,ha,map_sub,map_smul,inner_sub_left,
      real_inner_smul_left]
  rw [op,h1,h2,← Complex.ofReal_mul,← Complex.ofReal_sub,TestKernel.drift m T p t _ hz,hR,
    show TraceStep.total m LinearMap.id z = LinearMap.trace ℝ E (M m z) by
      rw [TraceStep.total,LinearMap.id_comp],← Complex.ofReal_inv,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  unfold first Coefficients.D
  dsimp only
  rw [h3]
  have hd' : (d:ℝ) ≠ 0 := by positivity
  field_simp

  rfl

theorem allFields (hr : LinearMap.range U.toLinearMap = m.S)
    (hq : ∀ x ∈ m.S, ⟪m.q,x⟫ = 0) (hp : 0 < p) (hd : 0 < d) (hT : T.IsSymmetric)
    (he : ∀ j, ∀ x ≥ (0:ℝ), ∀ y ≥ (0:ℝ),
      read X (j,x,y) = FeatureState.observe m p d T j x y)
    (ha : ∀ j, ∀ x ≥ (0:ℝ), ∀ y ≥ (0:ℝ), AnalyticAt ℂ (fun w => read X (j,w,y)) x ∧
      AnalyticAt ℂ (fun w => read X (j,x,w)) y)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (j : Tag) (f : ℝ → ℝ) :
    let v := SlopeError.V d (target U m 0)
    variance X (((d:ℝ)/p:ℝ):ℂ) = ((v:ℝ):ℂ) ∧
    read (drift X (((d:ℝ)/p:ℝ):ℂ) (CutoffMoments.A f v) (CutoffMoments.slope f v)) (j,z,t) =
      mean U m T f p d j z t := by
  have h : Record X m p := ⟨fun x hx => he .L x hx 0 le_rfl,
    fun x hx => (ha .L x hx 0 le_rfl).1,he .B 0 le_rfl 0 le_rfl,hq⟩
  have hR (x : ℝ) (hx : 0 ≤ x) : X.R x = ((TraceStep.total m LinearMap.id x/d:ℝ):ℂ) :=
    he .R x hx 0 le_rfl
  have hJ (x : ℝ) (hx : 0 ≤ x) : X.J x = ((TraceStep.total m T x/d:ℝ):ℂ) := he .J x hx 0 le_rfl
  have hD (x : ℝ) (hx : 0 ≤ x) : (X.R x)⁻¹ = Coefficients.D m d x := by
    rw [hR x hx,Coefficients.D,TraceStep.total,LinearMap.id_comp,Complex.ofReal_inv]
  refine ⟨variance_eq hr h hp d,?_⟩
  cases j with
  | R => exact trace_eq hz hR (ha .R z hz t ht).1.differentiableAt (hR _ hz)
  | J => exact trace_eq hz hJ (ha .J z hz t ht).1.differentiableAt (hR _ hz)
  | B => simp only [FieldDiscs.read,DriftFields.drift,StepDrift.mean,Complex.ofReal_mul]
  | L =>
    simp only [FieldDiscs.read,DriftFields.drift,StepDrift.mean,hD z hz,gamma_eq hr h hp hz hz d f,Complex.ofReal_mul,mul_assoc]
  | K =>
    have h1 := kernel (F:=fun w => X.K w t) (t:=t) hr hz hd
      (fun x hx => he .K x hx t ht) (ha .K z hz t ht).1.differentiableAt (hR _ hz) f
    have h2 := kernel (F:=X.K z) (t:=z) hr ht hd
      (fun x hx => by rw [TestKernel.symmetric m T p hT x z]; exact he .K z hz x hx)
      (ha .K z hz t ht).2.differentiableAt (hR _ ht) f
    simp only [FieldDiscs.read,DriftFields.drift,StepDrift.mean,h1,h2,gamma_eq hr h hp hz ht d f,
      traceDD hz ht hJ (ha .J z hz t ht).1.differentiableAt]
    rw [hD _ hz,hD _ ht]
    push_cast
    ring

end
end GaussianComparison.Quant.StepIdentity
