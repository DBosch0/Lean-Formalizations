import GaussianComparison.Quant.ScalarMeans
import GaussianComparison.Quant.ResidualMoments
import GaussianComparison.Quant.CutoffMoments

/-! A variance-free bound for the regression term, including a zero regressor. -/
namespace GaussianComparison.Quant.SlopeError
open MeasureTheory ProbabilityTheory DirectionLaw ScalarMeans Real
open scoped RealInnerProductSpace NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {f : ℝ → ℝ} {B u : ℝ}

def V (m : ℕ) (q : E) : ℝ≥0 := ⟨‖q‖^2/m,by positivity⟩
def sphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  (stdGaussian E).map direction

theorem gaussian (e : OrthonormalBasis (Fin m) ℝ E) (q : E) :
    (stdGaussian E).map (fun x => ⟪q,x⟫/√(m:ℝ)) = gaussianReal 0 (V m q) := by
  have h := ((linear e q).comp (show Measurable fun x : ℝ => x/√(m:ℝ) by fun_prop)).map_eq
  have he : (fun t : ℝ => t/√(m:ℝ)) ∘ (fun t => ‖q‖*t) = fun t => (‖q‖/√(m:ℝ))*t := by
    ext t; simp; ring
  rw [he,gaussianReal_map_const_mul,mul_zero,mul_one] at h
  refine h.trans ?_
  congr 1
  apply NNReal.eq
  simp [V,div_pow,sq_sqrt]
  rfl

section
variable (e : OrthonormalBasis (Fin m) ℝ E) (hm : 0 < m)
    (hf : Monotone f) (grid : Finset ℝ) (hg : ∀ x, f x ∈ grid) (hb : ∀ x, |f x| ≤ B)
    (hu : 0 < u) (hu' : u < 1)
include e hm hf hg hb hu hu'

theorem means (q : E) :
    |(∫ x, f ⟪q,x⟫^2 ∂sphere E) - CutoffMoments.A f (V m q)| ≤
      B^2*allowance m grid.card u ∧
    ∀ y : E, |(SphereRegression.slope (sphere E) f q m - CutoffMoments.slope f (V m q)) *
      (⟪y,q⟫/m)| ≤ B*(u+2*√(allowance m grid.card u))*(‖y‖/√(m:ℝ)) := by
  have mf := hf.measurable
  have md : Measurable (direction (E:=E)) := by unfold direction; fun_prop
  have g := gaussian e q
  obtain ⟨h1,h2⟩ := spherical e hm hf grid hg hb q hu hu'
  have hx : Measurable (fun x => ⟪q,x⟫/√(m:ℝ)) := by fun_prop
  constructor
  · rw [abs_sub_comm,CutoffMoments.A,← g,sphere,integral_map hx.aemeasurable
      (by fun_prop),integral_map md.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
    exact h1
  intro y
  have ha : 0 < (m:ℝ) := by positivity
  have hp : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  by_cases hq : q = 0
  · rw [hq,inner_zero_right,zero_div,mul_zero,abs_zero]
    positivity
  have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [SphereRegression.slope,CutoffMoments.slope,← g,sphere,integral_map md.aemeasurable
    (by unfold SphereRegression.cross; fun_prop),integral_map hx.aemeasurable (by fun_prop)]
  let c := fun x => ⟪q,x⟫/√(m:ℝ)
  let a := ∫ x, c x*f (c x) ∂stdGaussian E
  let b := ∫ x, SphereRegression.cross f q q (direction x) ∂stdGaussian E
  change |((m:ℝ)*b/‖q‖^2 - a/(‖q‖^2/m))*(⟪y,q⟫/m)| ≤ _
  rw [show ((m:ℝ)*b/‖q‖^2 - a/(‖q‖^2/m))*(⟪y,q⟫/m) =
    (b-a)*⟪y,q⟫/‖q‖^2 by field_simp,abs_div,abs_mul,abs_sub_comm,abs_of_pos (by positivity : 0 < ‖q‖^2)]
  have he : |a-b| ≤ B*√(‖q‖^2/m)*(u+2*√(allowance m grid.card u)) := h2
  refine (div_le_div_of_nonneg_right (mul_le_mul he (abs_real_inner_le_norm y q)
    (abs_nonneg _) (by positivity)) (sq_nonneg _)).trans_eq ?_
  rw [sqrt_div (by positivity),sqrt_sq (norm_nonneg _)]
  field_simp

theorem product (q x y : E) :
    |ResidualMoments.gamma (sphere E) f m q x y -
      (CutoffMoments.A f (V m q) - CutoffMoments.slope f (V m q)*(⟪x,q⟫/m+⟪y,q⟫/m) +
        ⟪x,y⟫/m)| ≤ B^2*allowance m grid.card u +
          B*(u+2*√(allowance m grid.card u))*((‖x‖+‖y‖)/√(m:ℝ)) := by
  obtain ⟨h1,h2⟩ := means e hm hf grid hg hb hu hu' q
  rw [ResidualMoments.gamma,add_sub_add_right_eq_sub,sub_sub_sub_comm,← sub_mul,mul_add,
    add_div,mul_add (B * _)]
  exact (abs_sub _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add (h2 x) (h2 y))))

theorem linearError (q x y : E) :
    |⟪y,SphereRegression.slope (sphere E) f q m • q-x⟫/m -
      ⟪y,CutoffMoments.slope f (V m q) • q-x⟫/m| ≤
      B*(u+2*√(allowance m grid.card u))*(‖y‖/√(m:ℝ)) := by
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    ← sub_div,sub_sub_sub_cancel_right,← sub_mul,mul_div_assoc]
  exact (means e hm hf grid hg hb hu hu' q).2 y
end
end
end GaussianComparison.Quant.SlopeError
