import GaussianComparison.Attention.ShortcutBulkNoise
import GaussianComparison.Attention.ShortcutEdgeTail

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory
noncomputable section

theorem top_proj_cont : Continuous (fun a : Fields × Fields => topProj a.1 a.2) := by
  have hc : Continuous teacherField := by unfold teacherField deviationAt teacherLogit; fun_prop
  have hr : Continuous blockRadius := by unfold blockRadius; fun_prop
  have hs : Continuous topSin :=
    Continuous.div (hc.add (hc.comp continuous_swap)) hr (fun z => (radius_bounds z).1.ne')
  have ht : Continuous topCos :=
    Continuous.div (hc.sub (hc.comp continuous_swap)) hr (fun z => (radius_bounds z).1.ne')
  unfold topProj
  fun_prop

theorem mean_projected (z : Fields) :
    (∫ y, fieldEnergy (topProj z y) ∂pairLaw 1) = 1 := by
  have he (y : Fields) : fieldEnergy (topProj z y) =
      ((1+topCos z)/2)*y.1^2+((1-topCos z)/2)*y.2^2-topSin z*(y.1*y.2) := by
    rw [top_energy]
    unfold pairDot topProj
    ring
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
    simpa using gaussian_powers 0 1 1
  have h₁ := ((gaussian_powers 0 1 2).comp_fst (gaussianReal 0 1)).const_mul ((1+topCos z)/2)
  have h₂ := ((gaussian_powers 0 1 2).comp_snd (gaussianReal 0 1)).const_mul ((1-topCos z)/2)
  simp_rw [he]
  erw [integral_sub (h₁.add h₂) ((hi.mul_prod hi).const_mul _),integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_fun_fst (fun x : ℝ => x^2),integral_fun_snd (fun x : ℝ => x^2),
    integral_prod_mul (fun x : ℝ => x) (fun x => x)]
  simp [(gaussian_moments 0 1).1,integral_id_gaussianReal]
  ring

theorem mean_energy_sq : (∫ y, fieldEnergy y ^ 2 ∂pairLaw 1) = 8 := by
  have he (y : Fields) : fieldEnergy y ^ 2 =
      y.1^4+y.2^4+2*(y.1^2*y.2^2) := by unfold fieldEnergy; ring
  have hi := gaussian_powers 0 1 2
  have h₁ := (gaussian_powers 0 1 4).comp_fst (gaussianReal 0 1)
  have h₂ := (gaussian_powers 0 1 4).comp_snd (gaussianReal 0 1)
  simp_rw [he]
  erw [integral_add (h₁.add h₂) ((hi.mul_prod hi).const_mul _),integral_add h₁ h₂,
    integral_const_mul,integral_fun_fst (fun x : ℝ => x^4),integral_fun_snd (fun x : ℝ => x^4),
    integral_prod_mul (fun x : ℝ => x^2) (fun x => x^2)]
  norm_num [(gaussian_moments 0 1).1,(gaussian_moments 0 1).2.2]

theorem energy_mom : Moments (pairLaw 1) fieldEnergy := by
  have hx : Moments (pairLaw 1) (fun z => z.1) :=
    ⟨continuous_fst,fun p hp =>
      (IsGaussian.memLp_id (gaussianReal 0 1) p hp).comp_measurePreserving measurePreserving_fst⟩
  have hy : Moments (pairLaw 1) (fun z => z.2) :=
    ⟨continuous_snd,fun p hp =>
      (IsGaussian.memLp_id (gaussianReal 0 1) p hp).comp_measurePreserving measurePreserving_snd⟩
  exact (hx.powers 2).plus (hy.powers 2)


theorem split_mom : Moments (axisLaw2.prod (pairLaw 1)) (Function.uncurry splitCost) := by
  have hc : Continuous (Function.uncurry splitCost) := by
    have ht := top_proj_cont
    have he := edge_function_continuous true
    change Continuous (fun a : Fields × Fields => splitCost a.1 a.2)
    unfold splitCost fieldEnergy
    fun_prop
  refine ⟨hc,fun p hp => ?_⟩
  have h := (((constantMom (pairLaw 1) 1.04).times energy_mom).plus
    ((constantMom (pairLaw 1) 0.00001).times (energy_mom.powers 2))).lp p hp
  apply (h.comp_measurePreserving (measurePreserving_snd (μ := axisLaw2))).mono'
    hc.aestronglyMeasurable
  refine ae_of_all _ fun ⟨z,y⟩ => ?_
  obtain ⟨ha,hb⟩ := top_energy_range z y
  obtain ⟨hd,he⟩ := edge_function_range true z
  simp only [Function.uncurry,splitCost,Function.comp_apply,Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  exact add_le_add_left (mul_le_mul he hb ha (by norm_num)) _

theorem split_mean : (∫ a, Function.uncurry splitCost a ∂axisLaw2.prod (pairLaw 1)) =
    (∫ z, edgeFunction true z ∂axisLaw2) + 0.00008 := by
  rw [integral_prod _ ((split_mom.lp 2 (by norm_num)).integrable (by norm_num))]
  have he (z : Fields) : (∫ y, splitCost z y ∂pairLaw 1) = edgeFunction true z+0.00008 := by
    have hi : Integrable (fun y => fieldEnergy (topProj z y)) (pairLaw 1) := by
      have hc : Continuous (fun y => fieldEnergy (topProj z y)) := by
        have ht : Continuous (topProj z) := top_proj_cont.comp (f := fun y : Fields => (z,y)) (continuous_const.prodMk continuous_id)
        unfold fieldEnergy
        fun_prop
      apply ((energy_mom.lp 2 (by norm_num)).integrable (by norm_num)).mono'
        hc.aestronglyMeasurable
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (top_energy_range z y).1]
      exact (top_energy_range z y).2
    have hs := ((energy_mom.powers 2).lp 2 (by norm_num)).integrable (by norm_num)
    unfold splitCost
    rw [integral_add (hi.const_mul _) (hs.const_mul _),integral_const_mul,integral_const_mul,
      mean_projected,mean_energy_sq]
    ring
  simp only [Function.uncurry,he]
  rw [integral_add (edge_function_integrable _) (integrable_const _)]
  simp

end
end GaussianComparison.Attention.Shortcut
