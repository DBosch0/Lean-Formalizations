import GaussianComparison.Static.ShellCrossing
import GaussianComparison.Static.SpacingCriterion

open Finset MeasureTheory Real Matrix Filter Topology
open GaussianComparison.Gauss
namespace GaussianComparison.Static
noncomputable section
variable {IL IR : Type} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nontrivial IR] {N : ℕ}
local notation "γ" => gaussPi (N + 1)

/-- Apply with the first conclusion of shell_crossing. At zero density the
weighted limit vanishes, without conditioning on a null event. -/
theorem thin_ratio {μ : Measure (IL × IR → ℝ)} [IsProbabilityMeasure μ]
    {A B : Matrix (IL × IR) (Fin (N+1)) ℝ} {t : ℝ}
    (hl : ∀ W, Tendsto (fun u => ∫ f, tieRatio f W A B t u ∂μ) (𝓝[>] 0)
      (𝓝 (thinDensity μ W A B t))) (P : IL × IR → IL × IR → ℝ) :
    let d := thinDensity μ (fun _ _ => 1) A B t
    let w := thinDensity μ P A B t
    0 ≤ d ∧ w = d * (w/d) ∧ (0 < d → Tendsto (fun u =>
      (∫ f, tieRatio f P A B t u ∂μ) / ∫ f, tieRatio f (fun _ _ => 1) A B t u ∂μ)
      (𝓝[>] 0) (𝓝 (w/d))) := by
  intro d w
  have hd := hl (fun _ _ => 1)
  have dn : 0 ≤ d := by
    refine ge_of_tendsto hd ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    refine integral_nonneg fun f => ?_
    rw [spacing_probability_ratio]
    positivity
  refine ⟨dn,?_,fun h => (hl P).div hd h.ne'⟩
  by_cases h : d = 0
  · let K := univ.sup' univ_nonempty (fun z : (IL × IR) × (IL × IR) => |P z.1 z.2|)
    have hk (x y) : |P x y| ≤ K := le_sup' (fun z => |P z.1 z.2|) (mem_univ (x,y))
    have hb : |w| ≤ K * d := by
      refine le_of_tendsto_of_tendsto (hl P).abs (hd.const_mul K) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : 0 < u := hu
      have hi : Integrable (fun f => tieRatio f (fun _ _ => 1) A B t u) μ := by
        simp_rw [spacing_probability_ratio]
        let S := {z : (IL × IR → ℝ) × (Fin (N+1) → ℝ) | spacing (Ht A B z.1 t z.2) < u}
        have hs : MeasurableSet S := by
          refine measurableSet_lt (continuous_spacing.comp ?_).measurable measurable_const
          simp_rw [Ht_eq]
          exact ((contMV _).comp continuous_snd).add continuous_fst
        exact (Measure.integrable_measure_prodMk_left (μ := μ) (ν := γ) hs (measure_ne_top _ _)).const_mul _
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ => abs_nonneg _) (hi.const_mul K) (ae_of_all _ fun f => ?_))
      simp only [spacing_probability_ratio]
      exact abs_tieRatio_le f hk t hu'
    rw [h,mul_zero] at hb
    rw [abs_nonpos_iff.mp hb,zero_div,mul_zero]
  · field_simp
end
end GaussianComparison.Static
