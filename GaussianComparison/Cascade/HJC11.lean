import GaussianComparison.Cascade.HJSmooth

open Real Matrix Finset Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise NNReal
noncomputable section
namespace GaussianComparison.Cascade

/-- Conversion from the Euclidean Lipschitz-gradient condition to the two
regularity hypotheses of hj_slice_semiconcave, including global Lipschitzness. -/
theorem c11_hypotheses {k : ℕ} {u : (Fin k → ℝ) → ℝ} {Q : KM k} {K : ℝ} (hk : 0 ≤ K)
    (hu : Differentiable ℝ u)
    (hq : ∀ x, (Q - vecMulVec (gradU u x) (gradU u x)).PosSemidef)
    (hl : ∀ x y, (gradU u y - gradU u x) ⬝ᵥ (gradU u y - gradU u x) ≤
      K ^ 2 * ((y - x) ⬝ᵥ (y - x))) :
    (Loss.lip u Q).OK ∧ ConvexOn ℝ Set.univ (fun y => K / 2 * (y ⬝ᵥ y) - u y) := by
  have gd (y v : Fin k → ℝ) : fderiv ℝ u y v = gradU u y ⬝ᵥ v := by
    have e : ∑ i, v i • Pi.single i (1 : ℝ) = v := by ext i; simp [Pi.single_apply]
    calc _ = fderiv ℝ u y (∑ i, v i • Pi.single i (1 : ℝ)) := congrArg _ e.symm
         _ = _ := by simp [map_sum, dotProduct, gradU, mul_comm]
  have line (x v : Fin k → ℝ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => u (x+s • v)) (gradU u (x+t • v) ⬝ᵥ v) t := by
    rw [← gd]
    have d : HasDerivAt (fun s : ℝ => x+s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (hu _).hasFDerivAt.comp_hasDerivAt t d
  constructor
  · have h2 : (vecMulVec (gradU u 0) (gradU u 0)).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (gradU u 0)
    refine ⟨?_,by simpa using (hq 0).add h2,Eventually.of_forall hq⟩
    let C := ∑ i, √(Q i i)
    refine ⟨⟨C,by unfold C; positivity⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    obtain ⟨t,_,e⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
      (fun r _ => (line y (x-y) r).continuousAt.continuousWithinAt) (fun r _ => line y (x-y) r)
    simp only [one_smul,add_sub_cancel,zero_smul,add_zero,sub_zero,div_one] at e
    rw [Real.dist_eq, dist_eq_norm,← e]
    unfold dotProduct
    refine (abs_sum_le_sum_abs _ _).trans ?_
    change _ ≤ (∑ i, √(Q i i)) * ‖x-y‖
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    refine mul_le_mul ?_ (by simpa using norm_le_pi_norm (x-y) i) (abs_nonneg _) (sqrt_nonneg _)
    have h := (hq (y+t • (x-y))).diag_nonneg (i := i)
    rw [Matrix.sub_apply,vecMulVec_apply] at h
    exact abs_le_sqrt (by nlinarith)
  have tangent (x y : Fin k → ℝ) :
      u y - u x ≤ gradU u x ⬝ᵥ (y-x) + K/2 * ((y-x) ⬝ᵥ (y-x)) := by
    let d := y-x
    let g := fun t : ℝ => u (x+t • d) - (t * (gradU u x ⬝ᵥ d) + t^2 * (K/2 * (d ⬝ᵥ d)))
    let h := fun t : ℝ => gradU u (x+t • d) ⬝ᵥ d - (gradU u x ⬝ᵥ d + 2*t*(K/2*(d ⬝ᵥ d)))
    have hd (t) : HasDerivAt g (h t) t := by
      simpa [g,h,Pi.sub_def,Pi.add_def] using! (line x d t).sub (((hasDerivAt_id' t).mul_const (gradU u x ⬝ᵥ d)).add
        (((hasDerivAt_id' t).pow 2).mul_const (K/2 * (d ⬝ᵥ d))))
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g h zero_lt_one
      (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r)
    let v := gradU u (x+t • d) - gradU u x
    have h1 : v ⬝ᵥ v ≤ K^2 * (t * (t * (d ⬝ᵥ d))) := by
      simpa [v,smul_dotProduct,dotProduct_smul] using hl x (x+t • d)
    have hn : 0 ≤ d ⬝ᵥ d := sum_nonneg fun i _ => mul_self_nonneg _
    have h2 : (v ⬝ᵥ d)^2 ≤ (v ⬝ᵥ v) * (d ⬝ᵥ d) := by
      simpa [dotProduct,pow_two] using sum_mul_sq_le_sq_mul_sq univ v d
    have h3 : v ⬝ᵥ d ≤ K*t*(d ⬝ᵥ d) := by
      have := ht.1
      exact le_of_sq_le_sq (by nlinarith [mul_le_mul_of_nonneg_right h1 hn]) (by positivity)
    rw [show v = _ from rfl,sub_dotProduct] at h3
    have h4 : h t ≤ 0 := by unfold h; linarith
    rw [he] at h4
    simp only [g,one_smul,zero_smul,show x+d=y by simp [d],add_zero,sub_zero,div_one,
      one_pow,one_mul,zero_pow (by decide : 2 ≠ 0),zero_mul] at h4
    change u y - u x ≤ gradU u x ⬝ᵥ d + K/2 * (d ⬝ᵥ d)
    linarith
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have l := mul_le_mul_of_nonneg_left (tangent z x) ha
  have r := mul_le_mul_of_nonneg_left (tangent z y) hb
  have lin (v : Fin k → ℝ) : a * (v ⬝ᵥ x) + b * (v ⬝ᵥ y) = v ⬝ᵥ z := by
    simp [z,dotProduct_add,dotProduct_smul]
  simp only [sub_dotProduct,dotProduct_sub,dotProduct_comm x z,dotProduct_comm y z] at l r
  change K/2 * (z ⬝ᵥ z) - u z ≤ a * (K/2 * (x ⬝ᵥ x) - u x) + b * (K/2 * (y ⬝ᵥ y) - u y)
  linear_combination l + r + (u z - gradU u z ⬝ᵥ z + K/2 * (z ⬝ᵥ z)) * hab +
    lin (gradU u z) - K * lin z
end GaussianComparison.Cascade
