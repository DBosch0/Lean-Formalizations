import GaussianComparison.Quant.PrefixValues

namespace GaussianComparison.Quant.PrefixMatch
open Trajectory Variational StepGeometry PrefixValues FieldDiscs
open scoped RealInnerProductSpace
noncomputable section
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {U : G →ₗᵢ[ℝ] E} {m : MetricData E} {s : State E} (T : E →ₗ[ℝ] E) (p d : ℕ)
    (f : ℝ → ℝ) {z t : ℝ}

structure Agrees (s : State E) (m : MetricData E) : Prop where
  fixed : s.fixed = m.q
  shifted : ∀ z ≥ 0, s.target z = Q m z ∧ ∀ y, s.inv z y = M m z y

variable (h : Agrees s m)
include h

theorem total (hz : 0 ≤ z) : tr T s z = TraceStep.total m T z := by
  rw [TraceStep.total,TraceStep.trace_sum (stdOrthonormalBasis ℝ E)]
  simp only [tr,(h.shifted z hz).2,LinearMap.comp_apply]

theorem inverse (hz : 0 ≤ z) : inv s d z = Coefficients.D m d z := by
  rw [PrefixValues.inv,total _ h hz,Coefficients.D,TraceStep.total,LinearMap.id_comp]

theorem mixed (hz : 0 ≤ z) (ht : 0 ≤ t) :
    mix T s z t = -PathGram.dd (TraceStep.total m T) t z := by
  rw [TraceStep.quotient m T ht hz,neg_neg,TraceStep.trace_sum (stdOrthonormalBasis ℝ E)]
  simp only [mix,(h.shifted z hz).2,(h.shifted t ht).2,LinearMap.comp_apply]

theorem observe (m₀ : MetricData E) (hH : m₀.H = m.H) (hw : m₀.w = m.w)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (j : Tag) :
    value m₀ T s p d j z t = FeatureState.observe m p d T j z t := by
  cases j <;> simp only [value,FeatureState.observe,total _ h hz,energy,obj,hH,hw,
    (h.shifted z hz).1,(h.shifted t ht).1,h.fixed,TestKernel.K,TestKernel.err]

variable (hr : LinearMap.range U.toLinearMap = m.S) (hq : ∀ x ∈ m.S, ⟪m.q,x⟫ = 0)
include hr hq

theorem centre (hz : 0 ≤ z) : centred s z = U (target U m z) := by
  rw [StepIdentity.target_image hr hq hz,centred,(h.shifted z hz).1,h.fixed]

theorem var_eq : var s d = SlopeError.V d (target U m 0) := by
  rw [var,centre h hr hq le_rfl]
  apply NNReal.eq
  simp [SlopeError.V,U.norm_map]

theorem gamma_eq (hz : 0 ≤ z) (ht : 0 ≤ t) :
    gamma s d f z t = StepDrift.gamma U m f d z t := by
  simp only [PrefixValues.gamma,PrefixValues.gram,StepDrift.gamma,var_eq d h hr hq,
    centre h hr hq hz,centre h hr hq ht,centre h hr hq (z:=0) le_rfl,U.inner_map_map]

theorem first_eq (m₀ : MetricData E) (hw : m₀.w = m.w) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    first m₀ T s d f z t = StepDrift.first U m T f d z t := by
  have hu : M m z (T (TestKernel.err m t)) ∈ LinearMap.range U.toLinearMap := by
    rw [hr]
    exact (spec m hz _).1
  have he : s.inv z (T (s.target t-m₀.w)) = U (linear U m T z t) := by
    rw [(h.shifted z hz).2,(h.shifted t ht).1,hw,linear,FreeTrace.project U hu]
    rfl
  simp only [PrefixValues.first,StepDrift.first,he,inverse d h hz,var_eq d h hr hq,
    centre h hr hq hz,centre h hr hq (z:=0) le_rfl,← map_smul,← map_sub,U.inner_map_map]

theorem mean (m₀ : MetricData E) (hw : m₀.w = m.w) (hz : 0 ≤ z) (ht : 0 ≤ t) (j : Tag) :
    predict m₀ T s p d f j z t = StepDrift.mean U m T f p d j z t := by
  cases j <;> simp only [predict,StepDrift.mean,StepTrace.mean,total _ h hz,
    inverse d h hz,inverse d h ht,mixed _ h hz hz,mixed _ h hz ht,gamma_eq d f h hr hq hz hz,
    gamma_eq d f h hr hq hz ht,var_eq d h hr hq,first_eq T d f h hr hq _ hw hz ht,
    first_eq T d f h hr hq _ hw ht hz]

end
end GaussianComparison.Quant.PrefixMatch
