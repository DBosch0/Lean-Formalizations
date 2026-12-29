import GaussianComparison.General.AnnealedGaps
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open MeasureTheory RealInnerProductSpace GaussianComparison.Bridge
namespace GaussianComparison.Annealed

/-- The Gaussian value variance lemma only needs joint C¹ of the row gradient
and C¹ of the offset. The input derivative of the Hessian does not enter. -/
theorem rowFC1_of_gradient {K Ξ : Type*} [Fintype K] [DecidableEq K]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] {F : RowSide Ξ K} {C : ℝ}
    (hC : 0 ≤ C) (hg : RowC1 F C)
    (hd : ∀ ξ x, HasFDerivAt (F.f ξ) (innerSL ℝ (F.g ξ x)) x)
    (h0 : ContDiff ℝ 1 (fun ξ => F.f ξ 0)) :
    RowFC1 F (fun ξ => ‖fderiv ℝ (fun w => F.f w 0) ξ‖) C := by
  let G := fun (p : (Ξ × EuclideanSpace ℝ K) × ℝ) =>
    ⟪F.g p.1.1 (p.2 • p.1.2), p.1.2⟫
  have hG : ContDiff ℝ 1 G :=
    (hg.hC1.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))).inner ℝ
        (contDiff_snd.comp contDiff_fst)
  have hc1 : ContDiff ℝ 1 (fun p : Ξ × EuclideanSpace ℝ K => F.f p.1 p.2 - F.f p.1 0) := by
    have hi := hG.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)
    convert hi using 1
    funext p
    have d (t : ℝ) : HasDerivAt (fun s : ℝ => F.f p.1 (s • p.2)) (G (p,t)) t := by
      have e : HasDerivAt (fun s : ℝ => s • p.2) p.2 t := by
        simpa using (hasDerivAt_id' t).smul_const p.2
      exact (hd _ _).comp_hasDerivAt t e
    have hc : Continuous (fun t => G (p,t)) :=
      hG.continuous.comp (continuous_const.prodMk continuous_id)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      (hc.intervalIntegrable 0 1)
    simp only [zero_smul, one_smul] at he
    exact he.symm
  constructor
  · convert hc1.add (h0.comp contDiff_fst) using 1
    funext p
    simp
  · intro ξ y
    let B := fun w => F.f w y - F.f w 0
    have hB : ‖fderiv ℝ B ξ‖ ≤ C * ‖y‖ := by
      apply norm_fderiv_le_of_lip' ℝ (by positivity)
      filter_upwards with w
      have hder := fun z => (hd w z).sub (hd ξ z)
      have hdiff : ‖(F.f w y - F.f ξ y) - (F.f w 0 - F.f ξ 0)‖ ≤ C * ‖w - ξ‖ * ‖y - 0‖ := by
        refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (f := fun z => F.f w z - F.f ξ z) (fun z _ => (hder z).differentiableAt)
          (fun z _ => ?_) convex_univ (Set.mem_univ _) (Set.mem_univ _)
        change ‖fderiv ℝ (F.f w - F.f ξ) z‖ ≤ _
        rw [(hder z).fderiv, ← map_sub, innerSL_apply_norm]
        have hc : ContDiff ℝ 1 (fun x => F.g x z) :=
          hg.hC1.comp (contDiff_id.prodMk contDiff_const)
        exact Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ => hc.differentiable one_ne_zero x) (fun x _ => hg.hξ x z)
          convex_univ (Set.mem_univ _) (Set.mem_univ _)
      unfold B
      rw [sub_sub_sub_comm, mul_right_comm]
      simpa only [sub_zero] using hdiff
    have hc : ContDiff ℝ 1 B := hc1.comp (contDiff_id.prodMk contDiff_const)
    have e : (fun w => F.f w y) = fun w => F.f w 0 + B w := by ext; simp [B]
    rw [e, fderiv_fun_add (h0.differentiable one_ne_zero ξ) (hc.differentiable one_ne_zero ξ)]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hB)

end GaussianComparison.Annealed
