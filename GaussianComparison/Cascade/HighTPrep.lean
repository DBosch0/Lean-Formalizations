/-
Paper V, `thm:highT`: preparation. The landscapes of `thm:highT` (`HighPhi`: convex, `C²`, `eq:H1_k`, `D²Φ ⪯ K`)
have bounded first and second derivatives, as the standing assumptions of `sec:problem` (`Landscape`) require.
-/
import GaussianComparison.Cascade.HighT
import GaussianComparison.Cascade.Skew
import GaussianComparison.Cascade.StateDer

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

section Line

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma line_deriv {Φ : V → ℝ} (hΦ : ContDiff ℝ 2 Φ) (Y v : V) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Φ (Y + t • v)) (fderiv ℝ Φ (Y + t • v) v) t := by
  have h1 : HasDerivAt (fun t : ℝ => Y + t • v) v t :=
    (((hasDerivAt_id' t).smul_const v).const_add Y).congr_deriv (one_smul ℝ v)
  have hd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  exact (hd (Y + t • v)).hasFDerivAt.comp_hasDerivAt t h1

lemma line_deriv2 {Φ : V → ℝ} (hΦ : ContDiff ℝ 2 Φ) (Y v : V) :
    HasDerivAt (fun t : ℝ => fderiv ℝ Φ (Y + t • v) v) (fderiv ℝ (fderiv ℝ Φ) Y v v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Y + t • v) v 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add Y).congr_deriv (one_smul ℝ v)
  have hd : Differentiable ℝ (fderiv ℝ Φ) := (hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ Φ (Y + t • v)) (fderiv ℝ (fderiv ℝ Φ) Y v) 0 :=
    (hd Y).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have := h2.clm_apply (hasDerivAt_const (0 : ℝ) v)
  refine this.congr_deriv ?_
  rw [ContinuousLinearMap.map_zero, add_zero]

/-- A convex differentiable function of one variable whose derivative has a derivative `c` at `x₀` has `c ≥ 0`. -/
lemma convex_deriv2_nonneg {g g' : ℝ → ℝ} {c : ℝ} (hc : ConvexOn ℝ Set.univ g) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : HasDerivAt g' c 0) : 0 ≤ c := by
  have hder : deriv g = g' := funext fun t => (hg t).deriv
  have hmono : Monotone g' := by
    have := hc.monotoneOn_deriv fun x _ => (hg x).differentiableAt
    rw [hder] at this
    exact fun a b hab => this (Set.mem_univ a) (Set.mem_univ b) hab
  have := hmono.deriv_nonneg (x := 0)
  rwa [hg'.deriv] at this

lemma convexOn_line {f : V → ℝ} (hc : ConvexOn ℝ Set.univ f) (Y v : V) :
    ConvexOn ℝ Set.univ fun t : ℝ => f (Y + t • v) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab => by
    have e : a • (Y + x • v) + b • (Y + y • v) = Y + (a • x + b • y) • v := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, hab, one_smul, ← add_smul]
      simp [smul_eq_mul]
    have := hc.2 (Set.mem_univ (Y + x • v)) (Set.mem_univ (Y + y • v)) ha hb hab
    simp only; rw [← e]; simpa using this⟩

/-- The second derivative of a convex `C²` function is a nonnegative form. -/
lemma hess_nonneg_of_convex {Φ : V → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hc : ConvexOn ℝ Set.univ Φ) (Y v : V) :
    0 ≤ fderiv ℝ (fderiv ℝ Φ) Y v v :=
  convex_deriv2_nonneg (convexOn_line hc Y v) (line_deriv hΦ Y v) (line_deriv2 hΦ Y v)

/-- If `g − Φ` is convex, `g(Y + tv) = a + 2bt + t²c` on every line, then `D²Φ(Y)(v,v) ≤ 2c`. -/
lemma hess_le_of_quad {Φ g : V → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hc : ConvexOn ℝ Set.univ fun Y => g Y - Φ Y)
    (Y v : V) {a b c : ℝ} (hg : ∀ t : ℝ, g (Y + t • v) = a + 2 * b * t + t ^ 2 * c) :
    fderiv ℝ (fderiv ℝ Φ) Y v v ≤ 2 * c := by
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => g (Y + t • v) - Φ (Y + t • v))
      ((2 * b + 2 * c * t) - fderiv ℝ Φ (Y + t • v) v) t := fun t => by
    have e : (fun t : ℝ => g (Y + t • v)) = fun t => a + 2 * b * t + t ^ 2 * c := funext hg
    have hp : HasDerivAt (fun t : ℝ => g (Y + t • v)) (2 * b + 2 * c * t) t := by
      rw [e]
      exact ((((hasDerivAt_id' t).const_mul (2 * b)).const_add a).add
        ((hasDerivAt_pow 2 t).mul_const c)).congr_deriv (by push_cast; ring)
    exact hp.sub (line_deriv hΦ Y v t)
  have h2 : HasDerivAt (fun t : ℝ => (2 * b + 2 * c * t) - fderiv ℝ Φ (Y + t • v) v)
      (2 * c - fderiv ℝ (fderiv ℝ Φ) Y v v) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul (2 * c)).const_add (2 * b)).sub (line_deriv2 hΦ Y v)).congr_deriv
      (by ring)
  have := convex_deriv2_nonneg (convexOn_line hc Y v) h1 h2
  linarith

/-- A symmetric bilinear form with `0 ≤ B v v ≤ c‖v‖²` has norm at most `c`, as a `2`-multilinear map. -/
lemma iteratedFDeriv_two_le {Φ : V → ℝ} (hΦ : ContDiff ℝ 2 Φ) (Y : V) {c : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ Φ) Y v v) (h1 : ∀ v, fderiv ℝ (fderiv ℝ Φ) Y v v ≤ c * ‖v‖ ^ 2) :
    ‖iteratedFDeriv ℝ 2 Φ Y‖ ≤ c := by
  set B := fderiv ℝ (fderiv ℝ Φ) Y
  have hsym : ∀ u v, B u v = B v u := fun u v =>
    (hΦ.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])) u v
  refine ContinuousMultilinearMap.opNorm_le_bound hc fun m => ?_
  rw [iteratedFDeriv_two_apply]
  change ‖B (m 0) (m 1)‖ ≤ c * ∏ i, ‖m i‖
  rw [Fin.prod_univ_two, Real.norm_eq_abs]
  set u := m 0
  set v := m 1
  have hcs : (B u v) ^ 2 ≤ B u u * B v v := by
    refine disc_le (fun t => ?_) (h0 v)
    have := h0 (u - t • v)
    simp only [map_sub, map_smul, sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hsym v u] at this
    nlinarith [this]
  have h2 : (B u v) ^ 2 ≤ (c * ‖u‖ * ‖v‖) ^ 2 :=
    calc (B u v) ^ 2 ≤ B u u * B v v := hcs
      _ ≤ (c * ‖u‖ ^ 2) * (c * ‖v‖ ^ 2) := mul_le_mul (h1 u) (h1 v) (h0 v) (by positivity)
      _ = _ := by ring
  have := abs_le_of_sq_le_sq' h2 (by positivity)
  rw [← mul_assoc]; exact abs_le.2 this

end Line

variable {n k : ℕ}

lemma frob_line (Y v : Mat n k) (K t : ℝ) :
    K / 2 * frob (Y + t • v) (Y + t • v) = K / 2 * frob Y Y + 2 * (K / 2 * frob Y v) * t +
      t ^ 2 * (K / 2 * frob v v) := by
  rw [frob_add_left, frob_add_right, frob_add_right, frob_smul_left, frob_smul_right, frob_smul_left,
    frob_smul_right, frob_comm v Y]; ring

lemma frob_le_norm (w : Mat n k) : frob w w ≤ (n * k) * ‖w‖ ^ 2 := by
  unfold frob
  calc ∑ i, ∑ a, w i a * w i a ≤ ∑ _i : Fin n, ∑ _a : Fin k, ‖w‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => by
          have := norm_apply_le_norm w (i := i) (j := a)
          rw [Real.norm_eq_abs] at this
          have h0 := abs_nonneg (w i a)
          nlinarith [abs_mul_abs_self (w i a)]
    _ = (n * k) * ‖w‖ ^ 2 := by simp; ring

/-- `‖D²Φ‖ ≤ K n k` for the landscapes of `thm:highT`. -/
lemma HighPhi.hess_bdd {QL : KM k} {K : ℝ} {Φ : Mat n k → ℝ} (hΦ : HighPhi QL K Φ) (Y : Mat n k) :
    ‖iteratedFDeriv ℝ 2 Φ Y‖ ≤ K * (n * k) := by
  refine iteratedFDeriv_two_le hΦ.smooth Y (mul_nonneg hΦ.hK (by positivity))
    (hess_nonneg_of_convex hΦ.smooth hΦ.conv Y) fun v => ?_
  have := hess_le_of_quad hΦ.smooth hΦ.hess Y v (fun t => frob_line Y v K t)
  have h2 := mul_le_mul_of_nonneg_left (frob_le_norm v) hΦ.hK
  linarith

lemma trace_tmul_self (g : Mat n k) : trace (gᵀ * g) = frob g g := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, frob]
  rw [Finset.sum_comm]

/-- `‖DΦ‖ ≤ n k √(n tr Q_L)` for the landscapes of `thm:highT`, from `eq:H1_k`. -/
lemma HighPhi.grad_bdd {QL : KM k} {K : ℝ} {Φ : Mat n k → ℝ} (hΦ : HighPhi QL K Φ) (Y : Mat n k) :
    ‖iteratedFDeriv ℝ 1 Φ Y‖ ≤ n * k * √(n * trace QL) := by
  rw [norm_iteratedFDeriv_one]
  set g := gradM Φ Y
  have htr : frob g g ≤ n * trace QL := by
    have := (hΦ.grad Y).trace_nonneg
    rw [trace_sub, trace_smul, trace_tmul_self, smul_eq_mul] at this
    linarith
  have hent : ∀ i a, |g i a| ≤ √(n * trace QL) := fun i a => by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt (le_trans ?_ htr)
    unfold frob
    have h1 : g i a ^ 2 ≤ ∑ a', g i a' * g i a' :=
      (pow_two (g i a)).symm ▸ Finset.single_le_sum (f := fun a' => g i a' * g i a')
        (fun _ _ => mul_self_nonneg _) (mem_univ a)
    exact h1.trans (Finset.single_le_sum (f := fun i' => ∑ a', g i' a' * g i' a')
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ i))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  calc _ = |∑ i, ∑ a, g i a * v i a| := by
        rw [Real.norm_eq_abs]; exact congrArg abs (clm_eq_frob (fderiv ℝ Φ Y) v)
    _ ≤ ∑ i, ∑ a, |g i a * v i a| :=
        (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n, ∑ _a : Fin k, √(n * trace QL) * ‖v‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => by
          rw [abs_mul]
          have := norm_apply_le_norm v (i := i) (j := a)
          rw [Real.norm_eq_abs] at this
          exact mul_le_mul (hent i a) this (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = n * k * √(n * trace QL) * ‖v‖ := by simp; ring

end GaussianComparison.Cascade
