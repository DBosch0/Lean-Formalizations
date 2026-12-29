/-
Paper V, tools for `lem:functionals` (b) and the cavity lemmas: the interpolation bound for a random base measure on a
countable set, independent of the interpolating Gaussian fields (`interp_rand`). The coefficients of the fields may depend on
the randomness of the base measure. The first part gives the measurability of replica averages.
-/
import GaussianComparison.Cascade.GibbsInterpInf

open Finset Real MeasureTheory Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.GI

/-! ### Measurable families of measures on a countable set -/

section Meas

variable {C X : Type*} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C] [MeasurableSpace X]

lemma measurable_of_singletons {G : X → Measure C} (h : ∀ c, Measurable fun x => G x {c}) : Measurable G := by
  refine Measure.measurable_of_measurable_coe _ fun A _ => ?_
  have e : ∀ x, G x A = ∑' c, A.indicator (fun c => G x {c}) c := fun x =>
    ((G x).tsum_indicator_apply_singleton A (Set.to_countable A).measurableSet).symm
  simp_rw [e]
  refine Measurable.tsum fun c => ?_
  by_cases hc : c ∈ A
  · simpa [hc] using h c
  · simp [hc]

lemma measurable_lintegral_ctb {G : X → Measure C} (hG : Measurable G) {f : X → C → ℝ≥0∞} (hf : ∀ c, Measurable fun x => f x c) :
    Measurable fun x => ∫⁻ c, f x c ∂G x := by
  simp_rw [lintegral_countable']
  exact Measurable.tsum fun c => (hf c).mul ((Measure.measurable_coe (measurableSet_singleton c)).comp hG)

lemma measurable_integral_exp {G : X → Measure C} (hG : Measurable G) {h : X → C → ℝ} (hh : ∀ c, Measurable fun x => h x c) :
    Measurable fun x => ∫ c, exp (h x c) ∂G x := by
  have e : ∀ x, ∫ c, exp (h x c) ∂G x = (∫⁻ c, ENNReal.ofReal (exp (h x c)) ∂G x).toReal := fun x =>
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le)
      (measurable_of_countable _).aestronglyMeasurable
  simp_rw [e]
  exact (measurable_lintegral_ctb hG fun c => (hh c).exp.ennreal_ofReal).ennreal_toReal

lemma measurable_tilted {G : X → Measure C} (hG : Measurable G) {h : X → C → ℝ} (hh : ∀ c, Measurable fun x => h x c) :
    Measurable fun x => (G x).tilted (h x) := by
  refine measurable_of_singletons fun c => ?_
  simp_rw [tilted_apply' _ _ (measurableSet_singleton c), lintegral_singleton]
  exact (((hh c).exp.div (measurable_integral_exp hG hh)).ennreal_ofReal).mul
    ((Measure.measurable_coe (measurableSet_singleton c)).comp hG)

lemma measurable_pi_meas {G : X → Measure C} (hG : Measurable G) (hfin : ∀ x, IsFiniteMeasure (G x)) (s : ℕ) :
    Measurable fun x => Measure.pi fun _ : Fin s => G x := by
  refine measurable_of_singletons fun c => ?_
  have e : ∀ x, (Measure.pi fun _ : Fin s => G x) {c} = ∏ i, G x {c i} := fun x => by
    have := hfin x
    exact Measure.pi_singleton _ _
  simp_rw [e]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (measurableSet_singleton _)).comp hG

/-- Replica averages are measurable in the randomness. -/
lemma measurable_repl {G : X → Measure C} (hG : Measurable G) (hfin : ∀ x, IsZeroOrProbabilityMeasure (G x)) {s : ℕ}
    {φ : X → (Fin s → C) → ℝ} (hφ : ∀ c, Measurable fun x => φ x c) :
    Measurable fun x => ∫ c, φ x c ∂Measure.pi fun _ : Fin s => G x := by
  have hfin' : ∀ x, IsFiniteMeasure (G x) := fun x => inferInstance
  let κ : ProbabilityTheory.Kernel X (Fin s → C) := ⟨_, measurable_pi_meas hG hfin' s⟩
  have hκ : ProbabilityTheory.IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun x => by
    show (Measure.pi fun _ : Fin s => G x) Set.univ ≤ 1
    rw [Measure.pi_univ]
    exact Finset.prod_le_one' fun i _ => prob_le_one⟩⟩
  have hm : Measurable (Function.uncurry φ) := measurable_from_prod_countable_left hφ
  exact (hm.stronglyMeasurable.integral_kernel_prod_right (κ := κ)).measurable

lemma abs_repl_le (G : Measure C) [IsZeroOrProbabilityMeasure G] {s : ℕ} {φ : (Fin s → C) → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, |φ x| ≤ M) : |∫ c, φ c ∂Measure.pi fun _ : Fin s => G| ≤ M := by
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hM x))).trans ?_
  refine mul_le_of_le_one_right hM0 ?_
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [Measure.pi_univ, ENNReal.ofReal_one]
  exact Finset.prod_le_one' fun i _ => prob_le_one

end Meas

/-! ### A random base measure -/

section Rand

variable {C J X : Type} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C] [MeasurableSpace X]
  (S : C → Finset J) (a b : X → C → J → ℝ) (μ : X → Measure C)

lemma measurable_GA (hμ : Measurable μ) (hma : ∀ c j, Measurable fun x => a x c j) (hmb : ∀ c j, Measurable fun x => b x c j)
    {s : ℕ} {φ : X → (Fin s → C) → ℝ} (hφ : ∀ c, Measurable fun x => φ x c) :
    Measurable fun p : (X × ℝ) × (J → ℝ) => GA S (a p.1.1) (b p.1.1) (μ p.1.1) s (φ p.1.1) p.1.2 p.2 := by
  refine measurable_repl (G := fun p : (X × ℝ) × (J → ℝ) => (μ p.1.1).tilted (HS S (a p.1.1) (b p.1.1) p.1.2 p.2))
    (φ := fun p => φ p.1.1) (measurable_tilted (hμ.comp (measurable_fst.comp measurable_fst)) fun c => ?_)
    (fun _ => inferInstance) fun c => (hφ c).comp (measurable_fst.comp measurable_fst)
  have h1 : ∀ j, Measurable fun p : (X × ℝ) × (J → ℝ) => cf (a p.1.1) (b p.1.1) p.1.2 c j := fun j => by
    unfold cf
    exact ((measurable_cos.comp (measurable_snd.comp measurable_fst)).mul ((hma c j).comp (measurable_fst.comp measurable_fst))).add
      ((measurable_sin.comp (measurable_snd.comp measurable_fst)).mul ((hmb c j).comp (measurable_fst.comp measurable_fst)))
  unfold HS
  exact (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_snd).mul (h1 j)).sub
    ((Finset.measurable_sum _ fun j _ => (h1 j).pow_const 2).const_mul _)

/-- **The interpolation bound with a random base measure.** -/
theorem interp_rand (Q : Measure X) [IsProbabilityMeasure Q] (hμ : Measurable μ) (hfin : ∀ᵐ x ∂Q, IsFiniteMeasure (μ x))
    (hne : ∀ᵐ x ∂Q, μ x ≠ 0) (hma : ∀ c j, Measurable fun x => a x c j) (hmb : ∀ c j, Measurable fun x => b x c j)
    (ha : ∀ x c, ∀ j ∉ S c, a x c j = 0) (hb : ∀ x c, ∀ j ∉ S c, b x c j = 0)
    (orth : ∀ x c c', ∑ j ∈ S c, a x c j * b x c' j = 0) {B : ℝ}
    (hB : ∀ x c c', |Kc S (b x) c c' - Kc S (a x) c c'| ≤ B) {s : ℕ} {φ : X → (Fin s → C) → ℝ}
    (hφ : ∀ c, Measurable fun x => φ x c) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x c, |φ x c| ≤ M) :
    |∫ x, ∫ ξ, GA S (a x) (b x) (μ x) s (φ x) (π / 2) ξ ∂gInf J ∂Q - ∫ x, ∫ ξ, GA S (a x) (b x) (μ x) s (φ x) 0 ξ ∂gInf J ∂Q| ≤
      2 * s * (s + 1) * M * ∫ t in (0 : ℝ)..(π / 2), ∫ x, ∫ ξ, GA S (a x) (b x) (μ x) 2
        (fun c => |Kc S (b x) (c 0) (c 1) - Kc S (a x) (c 0) (c 1)|) t ξ ∂gInf J ∂Q := by
  set K : X → (Fin 2 → C) → ℝ := fun x c => |Kc S (b x) (c 0) (c 1) - Kc S (a x) (c 0) (c 1)|
  have hKm : ∀ c, Measurable fun x => K x c := fun c => by
    simp only [K, Kc]
    exact ((Finset.measurable_sum _ fun j _ => (hmb _ j).mul (hmb _ j)).sub
      (Finset.measurable_sum _ fun j _ => (hma _ j).mul (hma _ j))).abs
  obtain ⟨x₀, _⟩ := hne.exists
  have hc : Nonempty C := by
    by_contra h; rw [not_nonempty_iff] at h
    obtain ⟨x, hx⟩ := hne.exists
    exact hx (Measure.eq_zero_of_isEmpty _)
  obtain ⟨c₀⟩ := hc
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x₀ c₀ c₀)
  have hKb : ∀ x c, |K x c| ≤ B := fun x c => by rw [abs_abs]; exact hB _ _ _
  have hE : ∀ {s : ℕ} {φ : X → (Fin s → C) → ℝ}, (∀ c, Measurable fun x => φ x c) →
      Measurable fun p : X × ℝ => ∫ ξ, GA S (a p.1) (b p.1) (μ p.1) s (φ p.1) p.2 ξ ∂gInf J := fun hφ =>
    ((measurable_GA S a b μ hμ hma hmb hφ).stronglyMeasurable.integral_prod_right' (ν := gInf J)).measurable
  have hEb : ∀ {s : ℕ} {φ : X → (Fin s → C) → ℝ} {M : ℝ}, 0 ≤ M → (∀ x c, |φ x c| ≤ M) → ∀ x t,
      ‖∫ ξ, GA S (a x) (b x) (μ x) s (φ x) t ξ ∂gInf J‖ ≤ M := fun {s φ M} hM0 hM x t => by
    have := norm_integral_le_of_norm_le_const (μ := gInf J) (f := fun ξ => GA S (a x) (b x) (μ x) s (φ x) t ξ) (C := M)
      (Eventually.of_forall fun ξ => abs_repl_le _ hM0 (hM x))
    simpa using this
  have hI : ∀ t, Integrable (fun x => ∫ ξ, GA S (a x) (b x) (μ x) s (φ x) t ξ ∂gInf J) Q := fun t =>
    (integrable_const M).mono' ((hE hφ).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => hEb hM0 hM x t)
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hprod : Integrable (Function.uncurry fun (x : X) (t : ℝ) => ∫ ξ, GA S (a x) (b x) (μ x) 2 (K x) t ξ ∂gInf J)
      (Q.prod (volume.restrict (Set.Ioc 0 (π / 2)))) :=
    (integrable_const B).mono' (hE hKm).aestronglyMeasurable (Eventually.of_forall fun p => hEb hB0 hKb p.1 p.2)
  rw [← integral_sub (hI _) (hI _), intervalIntegral.integral_of_le hpi, ← integral_integral_swap hprod, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae ((hI _).sub (hI _)).abs (hprod.integral_prod_left.const_mul _) ?_)
  filter_upwards [hfin, hne] with x hx1 hx2
  have := interp_inf S (a x) (b x) (μ x) (ha x) (hb x) (orth x) hx2 (hB x) hM0 (hM x)
  rwa [intervalIntegral.integral_of_le hpi] at this

end Rand

end GaussianComparison.Cascade.GI
