/- A uniform bound on the Marchenko–Pastur mass near the moving lower edge. -/
import GaussianComparison.Limit.EdgeSpacing
open MeasureTheory Real Filter Topology Set Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
open FiniteRank

theorem PhiM_edge_uniform {a b : ℝ} (ha : 1 < a) (hb : a ≤ b) :
    ∃ K ≥ (1:ℝ), ∀ q ∈ Icc a b, ∀ s ≥ (0:ℝ), PhiM q (wm q+s)^2 ≤ K*s^3 := by
  have hw := wm_pos ha
  have hb0 : 0 < b := by linarith
  have hp := one_lt_wp ha
  let C := b * √(wp a) / (2 * π * wm a)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨max 1 (C^2),le_max_left _ _,?_⟩
  rintro q ⟨haq,hqb⟩ s hs
  have hq : 0 < q := by linarith
  have hlow := wm_mono ha haq
  have hhigh := wp_anti ha haq
  let I := Icc (wm q) (wm q+s)
  have hu : PhiM q (wm q+s) ≤ s*(C*√s) := by
    rw [PhiM_eq_integral hq]
    let g := I.indicator (fun _ => C*√s)
    have hi : Integrable g volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    have hg : ∫ w, g w = s*(C*√s) := by
      unfold g I; rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,
        add_sub_cancel_left,max_eq_left hs,smul_eq_mul]
    rw [← hg]
    refine integral_mono_of_nonneg (ae_of_all _ fun w =>
      Set.indicator_nonneg (fun w _ => mpDens_nonneg hq w) w) hi (ae_of_all _ fun w => ?_)
    have hgn : 0 ≤ g w := Set.indicator_nonneg (fun _ _ => by positivity) w
    by_cases hw' : w ∈ Iic (wm q+s)
    · rw [indicator_of_mem hw']
      unfold mpDens
      split
      · rename_i h
        have hI : w ∈ I := ⟨h.1.le,hw'⟩
        have hw0 : 0 < w := by linarith [h.1]
        have h1 : wp q-w ≤ wp a := by linarith
        have h2 : w-wm q ≤ s := by linarith [hI.2]
        have h3 := mul_le_mul h1 h2 (sub_nonneg.mpr h.1.le) (by linarith)
        have h4 : 0 < wp a := by linarith
        unfold g C
        rw [indicator_of_mem hI,div_mul_eq_mul_div, mul_assoc b,← Real.sqrt_mul h4.le]
        gcongr
        linarith [h.1]
      · exact hgn
    · rw [indicator_of_notMem hw']; exact hgn
  have hnn : 0 ≤ PhiM q (wm q+s) := measureReal_nonneg
  refine (pow_le_pow_left₀ hnn hu 2).trans ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hs,show s^2*(C^2*s) = C^2*s^3 by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- A bound on the rank CDF at the perturbed location forces separation
when the perturbation is small compared with the classical edge distance. -/
theorem rank_separation {q K P j y e : ℝ} (hK : 1 ≤ K) (hp : 0 < P) (hj : 0 ≤ j)
    (hy : 0 ≤ y) (he : 0 ≤ e)
    (hm : ∀ s ≥ (0:ℝ), PhiM q (wm q+s)^2 ≤ K*s^3)
    (hr : j/P ≤ PhiM q (wm q+(y+2*e))) (herr : 128*K*P^2*e^3 ≤ j^2) :
    j^2 ≤ 8*K*P^2*y^3 := by
  have hk : 0 < K := by linarith
  have h := (pow_le_pow_left₀ (by positivity) hr 2).trans (hm _ (by positivity))
  rw [div_pow,div_le_iff₀ (by positivity)] at h
  have hu : (y+2*e)^3 ≤ 4*y^3 + 32*e^3 := by
    nlinarith [mul_nonneg (sq_nonneg (y-2*e)) (show 0 ≤ y+2*e by positivity)]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hk.le) (sq_nonneg P)
  linarith [show 0 ≤ K*P^2*e^3 by positivity]
end GaussianComparison.Limit
