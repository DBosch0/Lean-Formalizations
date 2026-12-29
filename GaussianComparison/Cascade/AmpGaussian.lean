import GaussianComparison.Cascade.CubeLim

/-! Gaussian and finite-dimensional bounds shared by state evolution and its application. -/
open Finset Real MeasureTheory ProbabilityTheory GaussianComparison.Static
namespace GaussianComparison.Cascade.AmpSE

lemma gaussV_ac_fin : ∀ m : ℕ, gaussV (E := Fin m) 1 ≪ (volume : Measure (Fin m → ℝ))
  | 0 => by
      rw [show gaussV (E := Fin 0) 1 = Measure.pi fun _ => gaussianReal 0 1 from rfl, MeasureTheory.volume_pi,
        Measure.pi_of_empty, Measure.pi_of_empty]
  | m + 1 => by
      have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal (0 : ℝ) 1) 0).symm
      have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      have h3 : (gaussianReal (0 : ℝ) 1).prod (Measure.pi fun _ : Fin m => gaussianReal 0 1) ≪
          (volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)) :=
        (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod (gaussV_ac_fin m)
      have h4 := h3.map h1.measurable
      rw [h1.map_eq] at h4
      refine h4.trans ?_
      rw [← h2.map_eq]
      rfl

lemma sq_le_sum_sq {K : ℕ} (x : Fin K → ℝ) (i : Fin K) : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
  Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma norm_sq_le_sum {K : ℕ} (x : Fin K → ℝ) : ‖x‖ ^ 2 ≤ ∑ j, x j ^ 2 := by
  have h : ‖x‖ ≤ √(∑ j, x j ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (sq_le_sum_sq x i)
  calc ‖x‖ ^ 2 ≤ √(∑ j, x j ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)

end GaussianComparison.Cascade.AmpSE
