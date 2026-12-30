import GaussianComparison.Quant.StepResidual
import GaussianComparison.Quant.FeatureState

namespace GaussianComparison.Quant.StepGeometry
open Variational LinearMap FeatureState FieldDiscs SphereRegression
open scoped RealInnerProductSpace
noncomputable section
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (U : G →ₗᵢ[ℝ] E) (m : MetricData E) (T : E →ₗ[ℝ] E)
    (f : ℝ → ℝ) (p d : ℕ)

def target (z : ℝ) := adjoint U.toLinearMap (Q m z)
def linear (z t : ℝ) := adjoint U.toLinearMap (M m z (T (TestKernel.err m t)))
def test (z t : ℝ) (x : G) := ⟪M m z (U x),T (M m t (U x))⟫
def rho (z : ℝ) := residual f (target U m 0) (target U m z)
def post (x : G) := pin m (U x) (m.q + f ⟪U x,Q m 0⟫ • U x)

def clock (d : ℕ) : Tag → ℝ
  | .R | .J => (d:ℝ)-1
  | _ => d

def traceChange (z : ℝ) (x : G) :=
  TraceStep.total m T z/d - Coefficients.pivot U m z x * test U m T z z x

def line (z t : ℝ) (x : G) :=
  Coefficients.pivot U m z x * (⟪linear U m T z t,x⟫ * rho U m f z x)

def crossTerm (z t : ℝ) (x : G) :=
  (Coefficients.pivot U m z x * Coefficients.pivot U m t x * test U m T z t x) *
    (rho U m f z x * rho U m f t x)

def change (j : Tag) (z t : ℝ) (x : G) := match j with
  | .R => traceChange U m LinearMap.id d z x
  | .J => traceChange U m T d z x
  | .L => ((d:ℝ)/p)*(Coefficients.pivot U m z x * (rho U m f z x * rho U m f z x))
  | .B => ((d:ℝ)/p)*(f ⟪target U m 0,x⟫ ^ 2)
  | .K => ((d:ℝ)/p)*(line U m T f z t x + line U m T f t z x + crossTerm U m T f z t x)

theorem dot (z : ℝ) (x : G) : ⟪target U m z,x⟫ = ⟪U x,Q m z⟫ := by
  rw [target,adjoint_inner_left,real_inner_comm]
  rfl

theorem dotLine {z : ℝ} (hz : 0 ≤ z) (t : ℝ) (x : G) :
    ⟪linear U m T z t,x⟫ = ⟪M m z (U x),T (TestKernel.err m t)⟫ := by
  rw [linear,adjoint_inner_left,← TraceStep.adjoint m hz,real_inner_comm]
  rfl

variable {d} {x : G} {z t : ℝ}

omit [FiniteDimensional ℝ G] in
theorem traceStep (hd : 2 ≤ d) (hz : 0 ≤ z) (hu : U x ∈ m.S) (hn : U x ≠ 0) :
    ((d:ℝ)-1)*(TraceStep.total (post U m f x) T z/(d-1:ℕ) - TraceStep.total m T z/d) =
      traceChange U m T d z x := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < (d:ℝ)-1 := by linarith
  have h2 : 0 < (d:ℝ) := by linarith
  rw [post,TraceStep.update m T hz hu hn,Nat.cast_sub (by omega),Nat.cast_one,
    traceChange,Coefficients.pivot,test,mul_sub,mul_div_cancel₀ _ h1.ne',
    sub_mul,one_mul,mul_div_cancel₀ _ h2.ne',div_eq_inv_mul]
  ring

theorem exactStep (hd : 2 ≤ d) (hT : T.IsSymmetric) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hu : U x ∈ m.S) (hn : ‖U x‖ = 1) (hq : ⟪U x,m.q⟫ = 0) (j : Tag) :
    clock d j * (observe (post U m f x) p (d-1) T j z t - observe m p d T j z t) =
      change U m T f p d j z t x := by
  have hne : U x ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  let y := m.q + f ⟪U x,Q m 0⟫ • U x
  have hy : y-m.q ∈ m.S := by simp only [y,add_sub_cancel_left]; exact m.S.smul_mem _ hu
  have he : ⟪U x,y⟫ = f ⟪U x,Q m 0⟫ := by
    rw [inner_add_right,hq,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    ring
  cases j with
  | R => exact traceStep U m _ f hd hz hu hne
  | J => exact traceStep U m _ f hd hz hu hne
  | L =>
    change (d:ℝ)*(obj m z (Q (pin m (U x) y) z)/p-obj m z (Q m z)/p) = _
    rw [← sub_div,(update m hz hu hne hy).2,he,change,rho,SphereRegression.residual,
      dot,dot,Coefficients.pivot,div_eq_mul_inv]
    ring
  | B =>
    change (d:ℝ)*(‖y‖^2/p-‖m.q‖^2/p) = _
    rw [change,dot,← sub_div,norm_add_sq_real,real_inner_smul_right,real_inner_comm (U x) m.q,hq,
      norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  | K =>
    change (d:ℝ)*(TestKernel.K (pin m (U x) y) T p z t-TestKernel.K m T p z t) = _
    rw [TestKernel.increment m T p hT hz ht hu hne hy]
    simp only [he,change,line,crossTerm,test,rho,SphereRegression.residual,dot,
      dotLine U m T hz,dotLine U m T ht,Coefficients.pivot,div_eq_mul_inv]
    ring

end
end GaussianComparison.Quant.StepGeometry
