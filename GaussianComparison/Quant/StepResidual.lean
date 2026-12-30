import GaussianComparison.Quant.StepEstimate

namespace GaussianComparison.Quant.StepResidual
open MeasureTheory ProbabilityTheory StepEstimate SlopeError Real ScalarMeans
open ResidualMoments SphereRegression
open scoped RealInnerProductSpace
noncomputable section

def budget (B L : ℝ) := 8*(B^4+3*L^4)
def err (B L : ℝ) (m N : ℕ) (u : ℝ) :=
  B^2*allowance m N u+B*(u+2*√(allowance m N u))*(L+L)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {f : ℝ → ℝ} {B L u : ℝ}

omit [InnerProductSpace ℝ E] in
theorem cap_le {x : E} (hx : ‖x‖/√(m:ℝ) ≤ L) : cap B m x ≤ budget B L := by
  have hh := pow_le_pow_left₀ (by positivity) hx 4
  rw [show 4 = 2*2 from rfl,pow_mul,div_pow,sq_sqrt (by positivity)] at hh
  unfold cap fourth budget
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis (Fin m) ℝ E) (hm : 0 < m)
    (hf : Monotone f) (grid : Finset ℝ) (hg : ∀ x, f x ∈ grid) (hb : ∀ x, |f x| ≤ B)
    (hu : 0 < u) (hu' : u < 1)

instance sph : IsProbabilityMeasure (sphere E) :=
  (Measure.isProbabilityMeasure_map_iff (by unfold DirectionLaw.direction; fun_prop)).mpr inferInstance

include e hm hf hg hb hu hu'

theorem product (q x y : E) (hx : ‖x‖/√(m:ℝ) ≤ L) (hy : ‖y‖/√(m:ℝ) ≤ L) :
    Estimate (sphere E) (fun t => residual f q x t * residual f q y t)
      (CutoffMoments.A f (V m q) - CutoffMoments.slope f (V m q)*(⟪x,q⟫/m+⟪y,q⟫/m) +
        ⟪x,y⟫/m) (err B L m grid.card u) (budget B L) := by
  have h : Spherical.Uniform (sphere E) := DirectionLaw.uniform e hm
  have mf := hf.measurable
  obtain ⟨h1,h2⟩ := bound h e hm mf hb q x
  obtain ⟨h3,h4⟩ := bound h e hm mf hb q y
  obtain ⟨hi,hw⟩ := pair (X:=residual f q x) (Y:=residual f q y)
    h1 h3 (h2.trans (cap_le hx)) (h4.trans (cap_le hy)) (by unfold SphereRegression.residual; fun_prop)
  refine ⟨hi,?_,by linarith⟩
  rw [show (∫ t, residual f q x t * residual f q y t ∂sphere E) =
    ResidualMoments.gamma (sphere E) f m q x y from SphereRegression.gamma h mf hb e hm q x y]
  have hp := (abs_nonneg _).trans (hb 0)
  refine (SlopeError.product e hm hf grid hg hb hu hu' q x y).trans ?_
  rw [err,add_div]
  gcongr

theorem decision (q : E) :
    Estimate (sphere E) (fun t => f ⟪q,t⟫^2) (CutoffMoments.A f (V m q))
      (B^2*allowance m grid.card u) (B^4) := by
  have mf := hf.measurable
  have ha (t : E) : ‖f ⟪q,t⟫^2‖ ≤ B^2 := by
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _) _
  have hi : MemLp (fun t => f ⟪q,t⟫^2) 2 (sphere E) :=
    MemLp.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) _ (Filter.Eventually.of_forall ha)
  refine ⟨hi,(means e hm hf grid hg hb hu hu' q).1,?_⟩
  refine (integral_mono hi.integrable_sq (integrable_const (B^4)) ?_).trans_eq (by simp)
  intro t
  change (f ⟪q,t⟫^2)^2 ≤ B^4
  rw [← pow_mul,← show 4=2*2 from rfl,← Even.pow_abs (by decide : Even 4)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb _) _


theorem linear (q x y : E) (hx : ‖x‖/√(m:ℝ) ≤ L) (hy : ‖y‖/√(m:ℝ) ≤ L) :
    Estimate (sphere E) (fun t => ⟪y,t⟫ * residual f q x t)
      (⟪y,CutoffMoments.slope f (V m q) • q-x⟫/m)
      (B*(u+2*√(allowance m grid.card u))*L) (budget B L) := by
  have h : Spherical.Uniform (sphere E) := DirectionLaw.uniform e hm
  have mf := hf.measurable
  obtain ⟨h1,h2⟩ := bound h e hm mf hb q x
  have h3 : fourth m y ≤ budget B L := by
    refine le_trans ?_ (cap_le hy)
    unfold cap fourth
    nlinarith [show 0 ≤ B^4 by positivity,sq_nonneg (‖y‖^2/m)]
  obtain ⟨hi,hw⟩ := pair (X:=fun t => ⟪y,t⟫) (Y:=residual f q x)
    (Spherical.moment h y 4) h1 ((projection h e hm y).trans h3) (h2.trans (cap_le hx))
    (by unfold SphereRegression.residual; fun_prop)
  refine ⟨hi,?_,by linarith⟩
  have hc : Replacement.Control (sphere E) (fun _ => 1) 1 1 0 :=
    ⟨by fun_prop,by simp,by simp,by simp⟩
  have hz := (ResidualMoments.linear h e hm mf hb q x y hc).1
  simp only [one_mul,sqrt_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at hz
  rw [hz]
  have hp := (abs_nonneg _).trans (hb 0)
  exact (linearError e hm hf grid hg hb hu hu' q x y).trans
    (mul_le_mul_of_nonneg_left hy (by positivity))

end
end GaussianComparison.Quant.StepResidual
