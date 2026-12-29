import GaussianComparison.Limit.Setting
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

open Finset Real MeasureTheory Matrix Filter Topology ProbabilityTheory
open GaussianComparison.Static
namespace GaussianComparison.Limit
noncomputable section
variable {n p k : ℕ}

/-- The two columns of the index set select the two arbitrary right matrices. -/
def processRows (R : Bool → Mat p k) (ω : Noise n p k → ℝ) (i : Fin n) (a : Bool × Fin k) :=
  (Xc ω * R a.1) i a.2

/-- Off-shell joint law, centering and independence of the paired rows. -/
theorem process_rows_gaussian (R : Bool → Mat p k) :
    HasGaussianLaw (processRows (n := n) R) (gam n p k) ∧
    (∀ i a, ∫ ω, processRows R ω i a ∂gam n p k = 0) ∧
    iIndepFun (fun i ω => processRows R ω i) (gam n p k) := by
  let L : (Noise n p k → ℝ) →ₗ[ℝ] (Fin n → Bool × Fin k → ℝ) :=
    { toFun := processRows R
      map_add' := by
        intro x y
        ext i a
        simp [processRows, Xc, Xof, Matrix.mul_apply, mul_add, add_mul, sum_add_distrib]
      map_smul' := by
        intro c x
        ext i a
        simp [processRows, Xc, Xof, Matrix.mul_apply, mul_sum]
        exact sum_congr rfl fun j _ => by ring }
  have hg (e : Noise n p k) : HasGaussianLaw (fun ω => ω e) (gam n p k) := by
    refine ⟨(measurable_pi_apply e).aemeasurable, ?_⟩
    change IsGaussian ((Measure.pi fun _ : Noise n p k => gaussianReal 0 1).map (Function.eval e))
    rw [(measurePreserving_eval (fun _ : Noise n p k => gaussianReal 0 1) e).map_eq]
    infer_instance
  have hn := iIndepFun.hasGaussianLaw hg (iIndepFun_pi (μ := fun _ => gaussianReal 0 1)
    (X := fun _ x => x) fun _ => aemeasurable_id)
  have hj : HasGaussianLaw (processRows R) (gam n p k) := hn.map L.toContinuousLinearMap
  have hz (e : Noise n p k) : ∫ ω, ω e ∂gam n p k = 0 := by
    have mp := measurePreserving_eval (fun _ : Noise n p k => gaussianReal 0 1) e
    have hm := integral_map (μ := gam n p k) mp.measurable.aemeasurable (f := id) (by fun_prop)
    rw [mp.map_eq] at hm
    exact hm.symm.trans integral_id_gaussianReal
  have hc (i : Fin n) (a : Bool × Fin k) : ∫ ω, processRows R ω i a ∂gam n p k = 0 := by
    simp only [processRows, Xc, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Xof, Matrix.of_apply]
    rw [integral_finsetSum _ (fun j _ => (((hg (.inl (i,j))).integrable.const_mul _).mul_const _))]
    simp_rw [integral_mul_const, integral_const_mul, hz, mul_zero, zero_mul, sum_const_zero]
  refine ⟨hj, hc, ?_⟩
  apply HasGaussianLaw.iIndepFun_of_covariance_eval
    (X := fun i a ω => processRows R ω i a) hj
  intro i j hij a b
  have hcoord (i : Fin n) (a : Bool × Fin k) : HasGaussianLaw (fun ω => processRows R ω i a) (gam n p k) :=
    (hj.eval i).eval a
  rw [covariance_eq_sub (hcoord i a).memLp_two (hcoord j b).memLp_two, hc, zero_mul, sub_zero]
  -- The two linear forms use disjoint rows of the underlying noise.
  let c (i : Fin n) (a : Bool × Fin k) (e : Noise n p k) : ℝ := match e with
    | .inl (i', l) => if i' = i then (√(p : ℝ))⁻¹ * R a.1 l a.2 else 0
    | .inr _ => 0
  have he (ω : Noise n p k → ℝ) (i : Fin n) (a : Bool × Fin k) :
      processRows R ω i a = ∑ e, c i a e * ω e := by
    rw [Fintype.sum_sum_type]
    simp only [c, zero_mul, sum_const_zero, add_zero, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [processRows, Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [Pi.mul_apply, he]
  rw [linform_cov, NNReal.coe_one, one_mul]
  refine Finset.sum_eq_zero fun e _ => ?_
  rcases e with ⟨r,l⟩ | e
  · by_cases hr : r = i
    · subst r; simp [c,hij]
    · simp [c,hr]
  · simp [c]

end
end GaussianComparison.Limit
