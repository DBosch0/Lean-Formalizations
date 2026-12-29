import GaussianComparison.Cascade.CavApprox
open Real MeasureTheory Matrix Filter Topology Finset
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Bridge
open scoped MatrixOrder Matrix.Norms.Elementwise NNReal
noncomputable section
namespace GaussianComparison.Cascade.Cav
open TinExt TinLip
variable {k : ℕ} {u : (Fin k → ℝ) → ℝ} {Q : KM k} {c : ℝ≥0} {δ : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin k)

def liftU (u : (Fin k → ℝ) → ℝ) (x : E) := u (WithLp.ofLp x)
lemma liftU_lip (hu : LipschitzWith c u) : IsLip (liftU u) c := fun a b => by
  have h1 := hu.dist_le_mul (WithLp.ofLp a) (WithLp.ofLp b)
  rw [Real.dist_eq, dist_eq_norm] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ c.2)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by simpa using PiLp.norm_apply_le (a - b) i

lemma moll_grad (hu : LipschitzWith c u) (hd : 0 < δ) (y : Fin k → ℝ) :
    HasFDerivAt (uS (liftU u) δ) (dotL (gS (liftU u) δ y)) y := by
  have h := (hasFDerivAt_molF hd c.2 (liftU_lip hu) (eL k y)).comp y (eL k).hasFDerivAt
  rwa [comp_eL] at h

lemma moll_grad_eq (hu : LipschitzWith c u) (hd : 0 < δ) (y : Fin k → ℝ) :
    gradU (uS (liftU u) δ) y = gS (liftU u) δ y := by
  funext a
  simp [gradU, (moll_grad hu hd y).fderiv]

lemma moll_diff (hu : LipschitzWith c u) (hd : 0 < δ) (y v : Fin k → ℝ) {C : ℝ}
    (h : ∀ t : E, rhoD δ t ≠ 0 → |u (y - WithLp.ofLp t + v) - u (y - WithLp.ofLp t)| ≤ C) :
    |uS (liftU u) δ (y+v) - uS (liftU u) δ y| ≤ C := by
  have hi := molF_int hd c.2 (liftU_lip hu)
  unfold uS
  rw [molF_eq, molF_eq, ← integral_sub (hi _) (hi _)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((hi _).sub (hi _)).abs ((rhoD_int hd).mul_const C) ?_).trans_eq ?_)
  · intro t
    simp only [Pi.sub_apply]
    rw [← mul_sub, abs_mul, abs_of_nonneg (rhoD_nonneg hd t)]
    by_cases hz : rhoD δ t = 0
    · simp [hz]
    refine mul_le_mul_of_nonneg_left ?_ (rhoD_nonneg hd t)
    change |u (y+v-WithLp.ofLp t) - u (y-WithLp.ofLp t)| ≤ C
    rw [add_sub_right_comm]; exact h t hz
  · rw [integral_mul_const, integral_rhoD hd, one_mul]

private lemma dot_outer (g v : Fin k → ℝ) : v ⬝ᵥ (vecMulVec g g *ᵥ v) = (g ⬝ᵥ v)^2 := by
  have e : vecMulVec g g *ᵥ v = (g ⬝ᵥ v) • g := by
    ext i; simp [mulVec, dotProduct, vecMulVec, Finset.mul_sum, sum_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [e, dotProduct_smul, smul_eq_mul, dotProduct_comm v, pow_two]

private lemma grad_dot (y v : Fin k → ℝ) : fderiv ℝ u y v = gradU u y ⬝ᵥ v := by
  have e : ∑ i, v i • Pi.single i (1 : ℝ) = v := by ext i; simp [Pi.single_apply]
  calc _ = fderiv ℝ u y (∑ i, v i • Pi.single i (1 : ℝ)) := congrArg _ e.symm
       _ = _ := by simp [map_sum, dotProduct, gradU, mul_comm]

theorem moll_constraint (hu : LipschitzWith c u) (hd : 0 < δ) (hok : (Loss.lip u Q).OK) (y : Fin k → ℝ) :
    (Q - vecMulVec (gS (liftU u) δ y) (gS (liftU u) δ y)).PosSemidef := by
  have hQ : Q.PosSemidef := hok.2.1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hQ.1.sub ?_) fun v => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_vecMulVec]
  rw [star_trivial, sub_mulVec, dotProduct_sub, dot_outer, sub_nonneg]
  let r := √(v ⬝ᵥ (Q *ᵥ v))
  have hr : r ^ 2 = v ⬝ᵥ (Q *ᵥ v) := Real.sq_sqrt (by simpa using hQ.dotProduct_mulVec_nonneg v)
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h1 := (moll_grad hu hd y).comp_hasDerivAt_of_eq 0 hline (by simp)
  have h2 := HasDerivAt.le_of_lip' h1 (C := r) (Real.sqrt_nonneg _) (Eventually.of_forall fun t => by
    simp only [Function.comp_apply, zero_smul, add_zero, sub_zero, Real.norm_eq_abs]
    refine moll_diff hu hd y (t • v) fun z _ => dir_lip hu.locallyLipschitz _ ?_ _
    filter_upwards [ac_gaussV.ae_le hok.2.2] with x hx
    have hh := hx.dotProduct_mulVec_nonneg v
    rw [star_trivial, sub_mulVec, dotProduct_sub, dot_outer] at hh
    rw [map_smul, smul_eq_mul, abs_mul, mul_comm, grad_dot]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)) (abs_nonneg _))
  rw [Real.norm_eq_abs, dotL_apply] at h2
  exact (sq_le_sq.mpr (h2.trans (le_abs_self _))).trans_eq hr
end GaussianComparison.Cascade.Cav
