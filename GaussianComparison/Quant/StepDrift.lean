import GaussianComparison.Quant.StepTrace

namespace GaussianComparison.Quant.StepDrift
open MeasureTheory StepEstimate StepGeometry StepCost SlopeError Variational FieldDiscs
open scoped RealInnerProductSpace
noncomputable section
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (U : G →ₗᵢ[ℝ] E) (m : MetricData E) (T : E →ₗ[ℝ] E) (f : ℝ → ℝ) (p d : ℕ)

def gamma (z t : ℝ) :=
  let q := target U m 0
  CutoffMoments.A f (V d q) - CutoffMoments.slope f (V d q)*
    (⟪target U m z,q⟫/d+⟪target U m t,q⟫/d) + ⟪target U m z,target U m t⟫/d

def first (z t : ℝ) :=
  let q := target U m 0
  Coefficients.D m d z * (⟪linear U m T z t,CutoffMoments.slope f (V d q) • q -
    target U m z⟫/d)

def mean (j : Tag) (z t : ℝ) := match j with
  | .R => StepTrace.mean m LinearMap.id d z
  | .J => StepTrace.mean m T d z
  | .L => ((d:ℝ)/p)*(Coefficients.D m d z * gamma U m f d z z)
  | .B => ((d:ℝ)/p)*CutoffMoments.A f (V d (target U m 0))
  | .K => ((d:ℝ)/p)*(first U m T f d z t + first U m T f d t z +
      Coefficients.D m d z * Coefficients.D m d t *
        (-PathGram.dd (TraceStep.total m T) t z/d) * gamma U m f d z t)

def cost (a H B L : ℝ) (j : Tag) (z t : ℝ) := match j with
  | .R | .J => StepTrace.cost a H z
  | .L => StepCost.pivot a H z (product B L)
  | .B => decision B
  | .K => StepCost.add (StepCost.add (StepCost.pivot a H z (StepCost.line B L))
      (StepCost.pivot a H t (StepCost.line B L))) (mixed a H z t (product B L))

variable {U m T f p d} [MeasurableSpace G] [BorelSpace G]
    {H z t B L u : ℝ} (s : Coefficients.Setup (sphere G) U m d H)
    (e : OrthonormalBasis (Fin d) ℝ G)
    (hf : Monotone f) (grid : Finset ℝ) (hg : ∀ x, f x ∈ grid) (hb : ∀ x, |f x| ≤ B)
    (hu : 0 < u) (hu' : u < 1)

include s e hf hg hb hu hu'

theorem estimates (hp : d ≤ p) (hh : 1 ≤ H) (hT : ∀ x, ‖T x‖ ≤ H*‖x‖)
    (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hx : ‖target U m z‖/Real.sqrt d ≤ L) (hy : ‖target U m t‖/Real.sqrt d ≤ L)
    (hl : ‖linear U m T z t‖/Real.sqrt d ≤ L)
    (hr : ‖linear U m T t z‖/Real.sqrt d ≤ L) (j : Tag) :
    Fits (sphere G) (change U m T f p d j z t) (mean U m T f p d j z t)
      (cost m.a H B L j z t) (args d grid.card u) := by
  have hp' := s.pos.trans_le hp
  have ha : |(d:ℝ)/p| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hp
  have h1 {z t : ℝ} (hz' : 0 ≤ z) (hx' : ‖target U m z‖/Real.sqrt d ≤ L)
      (hl' : ‖linear U m T z t‖/Real.sqrt d ≤ L) :
      Fits (sphere G) (StepGeometry.line U m T f z t) (first U m T f d z t)
        (StepCost.pivot m.a H z (StepCost.line B L)) (args d grid.card u) := by
    exact StepTrace.pivot s hz' (X:=fun x => ⟪linear U m T z t,x⟫ * rho U m f z x)
      (StepResidual.linear e s.pos hf grid hg hb hu hu' (target U m 0) _ _ hx' hl')
  have h2 {z t : ℝ} (hx' : ‖target U m z‖/Real.sqrt d ≤ L)
      (hy' : ‖target U m t‖/Real.sqrt d ≤ L) :
      Fits (sphere G) (fun x => rho U m f z x * rho U m f t x)
        (gamma U m f d z t) (product B L) (args d grid.card u) :=
    StepResidual.product e s.pos hf grid hg hb hu hu' _ _ _ hx' hy'
  cases j with
  | R =>
    exact StepTrace.trace s hz (T:=LinearMap.id)
      (fun x => le_mul_of_one_le_left (norm_nonneg x) hh) _ _
  | J => exact StepTrace.trace s hz hT _ _
  | B =>
    have h3 : Fits (sphere G) (fun x => f ⟪target U m 0,x⟫^2)
        (CutoffMoments.A f (V d (target U m 0))) (decision B) (args d grid.card u) :=
      StepResidual.decision e s.pos hf grid hg hb hu hu' _
    exact h3.scale ha
  | L => exact (StepTrace.pivot s hz (h2 hx hx)).scale ha
  | K =>
    exact (((h1 hz hx hl).add (h1 ht hy hr)).add
      (StepTrace.mix s hz ht hT (h2 hx hy))).scale ha

end
end GaussianComparison.Quant.StepDrift
