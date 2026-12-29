import GaussianComparison.Static.Crossing

/-! Paper II. The independent landscape has any probability law with integrable sup norm.
All outer expectations precede optimization of the comparison. -/
open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Static
set_option linter.unusedSectionVars false
variable {IL IR : Type} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nonempty IR] {N : ℕ}

local notation "γ" => gaussPi (N + 1)
variable (A B : Matrix (IL × IR) (Fin (N+1)) ℝ)
variable {μ : Measure (IL × IR → ℝ)} [IsProbabilityMeasure μ] (hf : Integrable id μ)
include hf in
lemma random_value_int :
    Integrable (fun z : (IL × IR → ℝ) × (Fin (N+1) → ℝ) => Vmm (A *ᵥ z.2 + z.1)) (μ.prod γ) := by
  refine (((integrable_Vmm 0 zero_lt_one zero_lt_one A).norm.comp_snd μ).add
    (hf.norm.comp_fst γ)).mono' (continuous_Vmm.comp
      (((contMV A).comp continuous_snd).add continuous_fst)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simp only [id_eq, add_zero, Real.norm_eq_abs]
  rw [Pi.add_apply, add_comm |Vmm _|, ← sub_le_iff_le_add]
  refine (abs_sub_abs_le_abs_sub _ _).trans ((abs_Vmm_sub_le _ _).trans (sup'_le _ _ fun i _ => ?_))
  simpa using norm_le_pi_norm z.1 i
variable {β m : ℝ} (P : IL × IR → IL × IR → ℝ)
def landscapePair (β m : ℝ) (f : IL × IR → ℝ) (t : ℝ) :=
  ∫ g, avgPair β m (Ht A B f t g) P ∂γ

lemma landscapePair_sm : StronglyMeasurable (Function.uncurry (landscapePair A B P β m)) := by
  change StronglyMeasurable (fun z : (IL × IR → ℝ) × ℝ => ∫ g, avgPair β m (Ht A B z.1 z.2 g) P ∂γ)
  apply StronglyMeasurable.integral_prod_right
  apply Continuous.stronglyMeasurable
  apply (continuous_avgPair β m P).comp
  unfold Ht
  exact (((continuous_fst.snd.sqrt.smul ((contMV A).comp continuous_snd)).add
    ((continuous_const.sub continuous_fst.snd).sqrt.smul ((contMV B).comp continuous_snd))).add continuous_fst.fst)

lemma landscapePair_bound (f : IL × IR → ℝ) (t : ℝ) :
    ‖landscapePair A B P β m f t‖ ≤ ∑ x, ∑ y, |P x y| := by
  unfold landscapePair
  refine (norm_integral_le_of_norm_le_const (C := ∑ x, ∑ y, |P x y|) (ae_of_all _ fun g => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  exact abs_avgPair_le _ _ _ _

include hf
lemma random_free_int (hβ : 0 < β) (hm : 0 < m) :
    Integrable (fun f => ∫ g, Fnest β m (A *ᵥ g + f) ∂γ) μ :=
  (integrable_Fnest hβ hm (H := fun z : (IL × IR → ℝ) × (Fin (N+1) → ℝ) => A *ᵥ z.2 + z.1)
    (((contMV A).comp continuous_snd).add continuous_fst).aestronglyMeasurable
    (random_value_int A hf)).integral_prod_left

variable (hβ : 0 < β) (hm : 0 < m) (hAB : A * Bᵀ = 0) (n c : ℝ)
    (hD : ∀ x y, (A * Aᵀ - B * Bᵀ) x y = n * P x y - c)
    (hP : ∀ x y, x.2 = y.2 → P x y = 0)
include hβ hm hAB hD hP
theorem random_rsb_deriv {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => ∫ f, ∫ g, Fnest β m (Ht A B f s g) ∂γ ∂μ)
      (β*n*m/2 * ∫ f, landscapePair A B P β m f t ∂μ) t := by
  have hi : ∀ s, Integrable (fun f => ∫ g, Fnest β m (Ht A B f s g) ∂γ) μ := by
    intro s
    simp_rw [Ht_eq]
    exact random_free_int _ hf hβ hm
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s f => ∫ g, Fnest β m (Ht A B f s g) ∂γ)
    (F' := fun s f => β*n*m/2 * landscapePair A B P β m f s)
    (isOpen_Ioo.mem_nhds ht) (Eventually.of_forall fun s => (hi s).1) (hi t)
    ((stronglyMeasurable_const.mul ((landscapePair_sm A B P).comp_measurable
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
    (ae_of_all _ fun f s _ => ?_) (integrable_const (‖β*n*m/2‖ * ∑ x, ∑ y, |P x y|))
    (ae_of_all _ fun f s hs => prop_rsb_shell A B f hβ.ne' hm.ne' hAB n c P hD hP hs)).2
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (landscapePair_bound _ _ _ _ _) (norm_nonneg _)

theorem random_rsb :
    (∫ f, ∫ g, Fnest β m (A *ᵥ g + f) ∂γ ∂μ) - (∫ f, ∫ g, Fnest β m (B *ᵥ g + f) ∂γ ∂μ) =
      β*n*m/2 * ∫ t in (0:ℝ)..1, ∫ f, landscapePair A B P β m f t ∂μ ∧
    |(∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ) - (∫ f, ∫ g, Vmm (B *ᵥ g + f) ∂γ ∂μ) -
      β*n*m/2 * ∫ t in (0:ℝ)..1, ∫ f, landscapePair A B P β m f t ∂μ| ≤ epsBM IL IR β m := by
  have hi : Integrable (Function.uncurry (landscapePair A B P β m))
      (μ.prod (volume.restrict (Set.Ioc (0:ℝ) 1))) :=
    Integrable.of_bound (landscapePair_sm _ _ _).aestronglyMeasurable _
      (ae_of_all _ fun z => landscapePair_bound _ _ _ z.1 z.2)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_integral_swap hi, ← integral_const_mul]
  constructor
  · rw [← integral_sub (random_free_int A hf hβ hm) (random_free_int B hf hβ hm)]
    apply integral_congr_ae
    refine ae_of_all _ fun f => ?_
    dsimp only
    rw [rsb_identity A B f hβ.ne' hm.ne' hAB n c P hD hP, intervalIntegral.integral_of_le zero_le_one]
    rfl
  · have iA := (random_value_int A hf).integral_prod_left
    have iB := (random_value_int B hf).integral_prod_left
    have ie : Integrable (fun f => β*n*m/2 * ∫ t in Set.Ioc (0:ℝ) 1, landscapePair A B P β m f t) μ := hi.integral_prod_left.const_mul _
    have idiff : Integrable (fun f => (∫ g, Vmm (A *ᵥ g + f) ∂γ) - ∫ g, Vmm (B *ᵥ g + f) ∂γ) μ := iA.sub iB
    rw [← integral_sub iA iB, ← integral_sub idiff ie, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := epsBM IL IR β m) (ae_of_all _ fun f => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    have h := rsb_value_gauss A B f hβ hm hAB n c P hD hP
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    exact h
end GaussianComparison.Static
