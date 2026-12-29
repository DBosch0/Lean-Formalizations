import GaussianComparison.Cascade.AmpGaussian
import GaussianComparison.Limit.CubeSMPhi
import GaussianComparison.Cascade.GaussDer
import GaussianComparison.AMP.Factor

/-! Gaussian integration by parts for the Lipschitz, finite-history
nonlinearities in the AMP state evolution equations. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Real Finset
open scoped NNReal ENNReal
open GaussianComparison.Limit GaussianComparison.Cascade
noncomputable section
namespace GaussianComparison.AMP

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev std (d : ℕ) := gaussV (E := Fin d) 1
variable {d m : ℕ}

lemma moments {f : Vec d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp f p (std d) := by
  have hi : MemLp id p (std d) := IsGaussian.memLp_id (Gauss.gaussPi d) p hp
  refine ((memLp_const |f 0|).add (hi.norm.const_mul (K : ℝ))).mono'
    hf.continuous.aestronglyMeasurable ?_
  filter_upwards with x
  have h := hf.dist_le_mul x 0
  rw [dist_zero_right, Real.dist_eq] at h
  simp only [Real.norm_eq_abs, Pi.add_apply, id_eq]
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

private lemma tilt {f : Vec d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (j : Fin d) :
    HasDerivAt (fun t : ℝ => ∫ x, exp (t*x j) * f x ∂std d)
      (∫ x, x j * f x ∂std d) 0 := by
  have hf2 : MemLp f 2 (std d) := moments hf (by norm_num)
  have he2 : MemLp (fun x : Vec d => exp (2 * ‖x‖)) 2 (std d) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    have he := (expMom_gauss (E := Fin d)).exp 0 4
    simpa only [pow_two, ← Real.exp_add, show ∀ t : ℝ, 2*t+2*t=4*t from fun t => by ring] using
      (show Integrable (fun x : Vec d => exp (4 * ‖x‖)) (std d) from he)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := std d)
    (F := fun t x => exp (t*x j) * f x) (F' := fun t x => exp (t*x j) * x j * f x)
    (x₀ := (0 : ℝ)) (bound := fun x => exp (2 * ‖x‖) * |f x|)
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun _ => by have := hf.continuous; fun_prop)
    (by simpa using hf2.integrable one_le_two)
    (by have := hf.continuous; fun_prop)
    (ae_of_all _ fun x t ht => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hx : |x j| ≤ ‖x‖ := norm_le_pi_norm x j
      have ht' : t*x j ≤ ‖x‖ := (le_abs_self _).trans (by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ht.le).trans hx)
      have hx' : |x j| ≤ exp ‖x‖ := hx.trans (by linarith [Real.add_one_le_exp ‖x‖])
      exact (mul_le_mul (exp_le_exp.mpr ht') hx' (abs_nonneg _) (exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, two_mul]))
    (he2.integrable_mul hf2.abs)
    (ae_of_all _ fun x t _ => by
      simpa using (((hasDerivAt_id' t).mul_const (x j)).exp.mul_const (f x)))
  simpa using h.2

-- A linear right inverse lets us recover differentiability of F from
-- differentiability of F ∘ A, even for rectangular prefix maps.
theorem stein {F : Vec m → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (A : Vec d →L[ℝ] Vec m) (B : Vec m →L[ℝ] Vec d) (hAB : ∀ x, A (B x) = x)
    (j : Fin d) :
    (∫ x, x j * F (A x) ∂std d) =
      ∑ i, (A (Pi.single j 1)) i * ∫ x, fderiv ℝ F (A x) (Pi.single i 1) ∂std d := by
  have h := hF.comp A.lipschitzWith
  have hd : ∀ᵐ x ∂std d, DifferentiableAt ℝ F (A x) := by
    have h1 : ∀ᵐ x ∂(volume : Measure (Vec d)), DifferentiableAt ℝ (F ∘ A) x := h.ae_differentiableAt
    filter_upwards [(AmpSE.gaussV_ac_fin _).ae_le h1] with x hx
    let r := fun y => x + B (y - A x)
    have hr : DifferentiableAt ℝ r (A x) := by unfold r; fun_prop
    have e : F = (F ∘ A) ∘ r := by
      funext y; simp [r, hAB]
    have er : r (A x) = x := by simp [r]
    exact e.symm ▸ (DifferentiableAt.comp (A x) (show DifferentiableAt ℝ (F ∘ A) (r (A x)) by rw [er]; exact hx) hr)
  have hint : Integrable (fun x => F (A x)) (std d) := (moments h (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).integrable one_le_two
  have der (e : Vec m) := hasDerivAt_integral_of_dominated_loc_of_lip (μ := std d)
    (F := fun t x => F (A x + t • e)) (F' := fun x => fderiv ℝ F (A x) e)
    (x₀ := (0 : ℝ)) (bound := fun _ => K * ‖e‖) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall fun t => (hF.continuous.measurable.comp
      (A.continuous.measurable.add measurable_const)).aestronglyMeasurable)
    (by simpa only [zero_smul,add_zero] using hint)
    ((measurable_fderiv_apply_const ℝ F e).comp A.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun x => by
      refine LipschitzOnWith.mono (LipschitzWith.lipschitzOnWith ?_) (Set.subset_univ _)
      refine LipschitzWith.of_dist_le_mul fun t u => ?_
      rw [Real.coe_nnabs, abs_of_nonneg (by positivity)]
      refine (hF.dist_le_mul _ _).trans (le_of_eq ?_)
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.dist_eq, Real.norm_eq_abs]; ring)
    (integrable_const _) (by
      filter_upwards [hd] with x hx
      have he : HasDerivAt (fun t : ℝ => A x + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (A x)
      exact hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 he (by simp))
  let v : Vec d := Pi.single j 1
  have hdexp : HasDerivAt (fun t : ℝ => exp (t^2 / 2)) 0 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 2).exp
  have hh := hdexp.mul (der (A v)).2
  have eq : (fun t : ℝ => ∫ x, exp (t*x j) * (F ∘ A) x ∂std d) =
      fun t => exp (t^2 / 2) * ∫ x, F (A x + t • A v) ∂std d := by
    funext t
    have ee := CubeSM.gauss_shift (t • v) (F ∘ A)
    have dot : ∀ x, (t • v) ⬝ᵥ x = t * x j := by intro x; simp [v,smul_dotProduct]
    have sqv : (∑ i, ((t • v) i)^2) = t^2 := by simp [v,Pi.single_apply]
    simp only [dot, sqv, Function.comp_apply, map_add, map_smul] at ee
    exact ee
  have hl := tilt h j
  rw [eq] at hl
  have key := hl.unique hh
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, exp_zero, zero_mul, one_mul, zero_add, Function.comp_apply] at key
  rw [key]
  have expd : ∀ x, fderiv ℝ F (A x) (A v) =
      ∑ i, A v i * fderiv ℝ F (A x) (Pi.single i 1) := by
    intro x
    have e : A v = ∑ i, A v i • Pi.single i (1 : ℝ) := by ext i; simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [e, map_sum]
    simp [map_smul]
  simp_rw [expd]
  rw [integral_finsetSum _ (fun i _ => (der (Pi.single i 1)).1.const_mul _)]
  exact sum_congr rfl fun i _ => integral_const_mul _ _

end GaussianComparison.AMP
