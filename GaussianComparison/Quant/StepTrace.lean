import GaussianComparison.Quant.StepCost
import GaussianComparison.Quant.HaarCompression

namespace GaussianComparison.Quant.StepTrace
open MeasureTheory StepEstimate StepGeometry StepCost SlopeError Variational LinearMap
open scoped RealInnerProductSpace
noncomputable section
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    {U : G →ₗᵢ[ℝ] E} {m : MetricData E} {T : E →ₗ[ℝ] E} {d : ℕ} {H z t : ℝ}

def cost (a H z : ℝ) := StepCost.add (fixed ((H/a)^2))
  (StepCost.pivot a H z (tested a H (fixed 1)))

def mean (m : MetricData E) (T : E →ₗ[ℝ] E) (d : ℕ) (z : ℝ) :=
  TraceStep.total m T z/d - Coefficients.D m d z * (-PathGram.dd (TraceStep.total m T) z z / d)

variable (s : Coefficients.Setup (sphere G) U m d H)
include s

theorem bound (hz : 0 ≤ z) (ht : ∀ x, ‖T x‖ ≤ H*‖x‖) :
    |TraceStep.total m T z/d| ≤ H/m.a := by
  let A := (M m z).comp T
  have hr (x : E) : A x ∈ range U.toLinearMap := by
    rw [s.onto]
    exact (spec m hz _).1
  rw [TraceStep.total,trace_comp_comm',← FreeTrace.lift_trace U A hr]
  refine SpreadScale.average s.dim s.pos (HaarCompression.norm_pull U ?_)
  intro x
  refine (norm_bound m hz (T x)).trans ?_
  have h0 := m.pos
  change ‖T x‖/m.a ≤ _
  exact (div_le_div_of_nonneg_right (ht x) h0.le).trans_eq (by ring)

theorem pivot {X : G → ℝ} {b : ℝ} {c : Cost} {N : ℕ} {u : ℝ}
    (hz : 0 ≤ z) (h : Fits (sphere G) X b c (args d N u)) :
    Fits (sphere G) (fun x => Coefficients.pivot U m z x * X x)
      (Coefficients.D m d z*b) (StepCost.pivot m.a H z c) (args d N u) := by
  apply Estimate.weight h
  simpa only [args,pv,← div_eq_mul_one_div] using Coefficients.reciprocal s hz

theorem mix {X : G → ℝ} {b : ℝ} {c : Cost} {N : ℕ} {u : ℝ}
    (hz : 0 ≤ z) (hy : 0 ≤ t) (ht : ∀ x, ‖T x‖ ≤ H*‖x‖)
    (h : Fits (sphere G) X b c (args d N u)) :
    Fits (sphere G) (fun x => (Coefficients.pivot U m z x * Coefficients.pivot U m t x *
      test U m T z t x) * X x) (Coefficients.D m d z * Coefficients.D m d t *
        (-PathGram.dd (TraceStep.total m T) t z/d) * b)
      (mixed m.a H z t c) (args d N u) := by
  apply Estimate.weight h
  simpa only [args,pv,tv,test,← div_eq_mul_one_div] using Coefficients.mixed s hz hy T ht s.hpos.le

theorem trace (hz : 0 ≤ z) (ht : ∀ x, ‖T x‖ ≤ H*‖x‖) (N : ℕ) (u : ℝ) :
    Fits (sphere G) (traceChange U m T d z) (mean m T d z) (cost m.a H z) (args d N u) := by
  let a := TraceStep.total m T z/d
  have ha : Fits (sphere G) (fun _ => a) a (fixed ((H/m.a)^2)) (args d N u) :=
    (constant _ a).mono le_rfl (sq_le_sq.mpr ((bound s hz ht).trans (le_abs_self _)))
  have h1 : Fits (sphere G) (fun _ => 1) 1 (fixed 1) (args d N u) := by
    simpa [Fits,fixed] using constant (sphere G) 1
  have h2 : Fits (sphere G) (test U m T z z) (-PathGram.dd (TraceStep.total m T) z z/d)
      (tested m.a H (fixed 1)) (args d N u) := by
    have hk := Coefficients.tested s hz hz T ht s.hpos.le
    rw [div_eq_mul_one_div (2*(H/m.a^2)^2)] at hk
    unfold test
    simpa only [Fits,tested,weight,args,tv,mul_one,test] using Estimate.weight h1 hk
  have h3 := ha.add ((pivot s hz h2).scale (r:=-1) (by norm_num))
  unfold traceChange
  simpa only [traceChange,mean,a,cost,neg_one_mul,sub_eq_add_neg] using h3

end
end GaussianComparison.Quant.StepTrace
