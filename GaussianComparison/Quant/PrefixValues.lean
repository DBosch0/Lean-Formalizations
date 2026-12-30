import GaussianComparison.Quant.StepIdentity

namespace GaussianComparison.Quant.PrefixValues
open MeasureTheory ProbabilityTheory Trajectory Variational StepGeometry FieldDiscs
open scoped RealInnerProductSpace NNReal
noncomputable section

theorem integral (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable (fun v : ℝ≥0 => ∫ x, g x ∂gaussianReal 0 v) := by
  let F := fun v : ℝ≥0 => fun x : ℝ => g (Real.sqrt v * x)
  have hf : Measurable (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have hm := StronglyMeasurable.integral_prod_right (ν:=gaussianReal 0 1) (f:=F)
    hf.stronglyMeasurable
  convert hm.measurable using 1
  ext v
  have he : (gaussianReal 0 1).map (fun x => Real.sqrt (v:ℝ)*x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    apply NNReal.eq
    exact Real.sq_sqrt v.coe_nonneg
  rw [← he,integral_map (by fun_prop) hg.aestronglyMeasurable]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m : MetricData E) (T : E →ₗ[ℝ] E) (s : State E) (p d : ℕ) (f : ℝ → ℝ)

def tr (z : ℝ) := ∑ i, ⟪stdOrthonormalBasis ℝ E i,T (s.inv z (stdOrthonormalBasis ℝ E i))⟫
def mix (z t : ℝ) := ∑ i, ⟪stdOrthonormalBasis ℝ E i,
  T (s.inv t (s.inv z (stdOrthonormalBasis ℝ E i)))⟫
def inv (z : ℝ) := (tr LinearMap.id s z/d)⁻¹
def centred (z : ℝ) := s.target z - s.fixed
def var := SlopeError.V d (centred s 0)
def gram (z t : ℝ) := ⟪centred s z,centred s t⟫/d
def gamma (z t : ℝ) := CutoffMoments.A f (var s d) -
  CutoffMoments.slope f (var s d)*(gram s d z 0 + gram s d t 0) + gram s d z t
def first (z t : ℝ) := inv s d z * (⟪s.inv z (T (s.target t-m.w)),
  CutoffMoments.slope f (var s d) • centred s 0 - centred s z⟫/d)

def value (j : Tag) (z t : ℝ) := match j with
  | .R => tr LinearMap.id s z/d
  | .J => tr T s z/d
  | .L => obj m z (s.target z)/p
  | .B => ‖s.fixed‖^2/p
  | .K => ⟪s.target z-m.w,T (s.target t-m.w)⟫/p

def predict (j : Tag) (z t : ℝ) := match j with
  | .R => tr LinearMap.id s z/d - inv s d z * (mix LinearMap.id s z z/d)
  | .J => tr T s z/d - inv s d z * (mix T s z z/d)
  | .L => ((d:ℝ)/p)*(inv s d z * gamma s d f z z)
  | .B => ((d:ℝ)/p)*CutoffMoments.A f (var s d)
  | .K => ((d:ℝ)/p)*(first m T s d f z t + first m T s d f t z +
      inv s d z * inv s d t * (mix T s z t/d) * gamma s d f z t)

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable (hf : Measurable f) (i : ℕ) (j : Tag) (z t : ℝ) :
    Measurable (fun v => value m T (path m f v i) p d j z t) ∧
    Measurable (fun v => predict m T (path m f v i) p d f j z t) := by
  let S := fun v => path m f v i
  have h := Trajectory.measurable m f hf id i (fun k _ => measurable_pi_apply k)
  have hq : Measurable (fun v => (S v).fixed) := h.1
  have ht (r : ℝ) : Measurable (fun v => (S v).target r) := (h.2 r).1
  have hi (r : ℝ) (g : (ℕ → E) → E) (hg : Measurable g) :
      Measurable (fun v => (S v).inv r (g v)) := (h.2 r).2 g hg
  have hl (A : E →ₗ[ℝ] E) : Measurable A := A.continuous_of_finiteDimensional.measurable
  have htr (A : E →ₗ[ℝ] E) (r : ℝ) : Measurable (fun v => tr A (S v) r) := by
    unfold tr
    exact Finset.measurable_fun_sum _ (fun _ _ => measurable_const.inner
      ((hl A).comp (hi r _ measurable_const)))
  have hm (A : E →ₗ[ℝ] E) (r w : ℝ) : Measurable (fun v => mix A (S v) r w) := by
    unfold mix
    exact Finset.measurable_fun_sum _ (fun _ _ => measurable_const.inner
      ((hl A).comp (hi w _ (hi r _ measurable_const))))
  have hv : Measurable (fun v => var (S v) d) :=
    ((((ht 0).sub hq).norm.pow_const 2).div_const d).subtype_mk
  have hA : Measurable (CutoffMoments.A f) := integral _ (hf.pow_const 2)
  have hb : Measurable (CutoffMoments.slope f) :=
    (integral _ (measurable_id.mul hf)).div NNReal.continuous_coe.measurable
  have hH : Measurable (fun x => obj m z x) := by
    have he (x : E) : m.H x x =
        ⟪CompressedMetric.op (LinearIsometry.id (R:=ℝ) (E:=E)) m x,x⟫ :=
      (CompressedMetric.form (LinearIsometry.id (R:=ℝ) (E:=E)) m x x).symm
    simp only [obj,he]
    fun_prop
  change Measurable (fun v => value m T (S v) p d j z t) ∧
    Measurable (fun v => predict m T (S v) p d f j z t)
  have hT := hl T
  cases j <;> simp only [value,predict,inv,gamma,gram,first,centred] <;> constructor <;> fun_prop


end
end GaussianComparison.Quant.PrefixValues
