/-
Paper IV, `app:ampub`: from achievable fields to upper bounds on the risk.

**Status: proved.** `ach_test`: averages of a bounded, locally Lipschitz function of the fields of the weight of `explore_ach`.
`mp_data`: the data are `x = σ(z E^⊤ + G E_⊥^⊤)` with `z`, `G` independent standard Gaussian.
-/
import GaussianComparison.Attention.Achieve

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit

noncomputable section

namespace GaussianComparison.Attention

namespace Explore

variable {𝒵 : Type} [MeasurableSpace 𝒵] {L J K : ℕ}

/-- Squared Frobenius norm. -/
def nsq (H : Fin L → Fin K → ℝ) : ℝ := ∑ l, ∑ b, H l b ^ 2

lemma nsq_nonneg (H : Fin L → Fin K → ℝ) : 0 ≤ nsq H := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma nsq_le (H H' : Fin L → Fin K → ℝ) : nsq H ≤ 2 * nsq H' + 2 * nsq (H - H') := by
  simp only [nsq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun b _ => by
    simp only [Pi.sub_apply]; nlinarith [sq_nonneg (H' l b - (H l b - H' l b))]

lemma measurable_nsq : Measurable (nsq : (Fin L → Fin K → ℝ) → ℝ) := by unfold nsq; fun_prop

/-- Bounded measurable functions of `(z, H)`, locally Lipschitz in `H`. -/
structure TestFn (ζ : Measure 𝒵) (φ : 𝒵 → (Fin L → Fin K → ℝ) → ℝ) : Prop where
  meas : Measurable fun q : 𝒵 × (Fin L → Fin K → ℝ) => φ q.1 q.2
  bdd : ∃ G, ∀ z H, |φ z H| ≤ G
  lip : ∃ (Kc : ℝ) (ψ : 𝒵 → ℝ), 0 ≤ Kc ∧ Measurable ψ ∧ MemLp ψ 2 ζ ∧ (∀ z, 0 ≤ ψ z) ∧
    ∀ z H H', |φ z H - φ z H'| ≤ Kc * (ψ z + √(nsq H) + √(nsq H')) * √(nsq (H - H'))

lemma avg_mul_le {n : ℕ} (a b : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ μ, a μ * b μ ≤ √((n : ℝ)⁻¹ * ∑ μ, a μ ^ 2) * √((n : ℝ)⁻¹ * ∑ μ, b μ ^ 2) := by
  have h0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [← Real.sqrt_mul (mul_nonneg h0 (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  refine Real.le_sqrt_of_sq_le ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  calc ((n : ℝ)⁻¹ * ∑ μ, a μ * b μ) ^ 2 = (n : ℝ)⁻¹ ^ 2 * (∑ μ, a μ * b μ) ^ 2 := by ring
    _ ≤ (n : ℝ)⁻¹ ^ 2 * ((∑ μ, a μ ^ 2) * ∑ μ, b μ ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

section Main

variable {ζ : Measure 𝒵} [IsProbabilityMeasure ζ] {V : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ} {e : Fin J → ℝ}

lemma measurable_idealF (hV : OrthoFam ζ V e) (β : ℝ) (C : Fin K → Fin J → ℝ) : Measurable (idealF V β C) := by
  refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => Finset.measurable_sum _ fun j _ => ?_
  have := (measurable_pi_apply l).comp (hV.meas j)
  exact ((this.const_mul β).add (by fun_prop)).const_mul _

lemma memLp_idealF (hV : OrthoFam ζ V e) (β : ℝ) (C : Fin K → Fin J → ℝ) (l : Fin L) (b : Fin K) :
    MemLp (fun ω => idealF V β C ω l b) 2 (sampLaw ζ L J) :=
  memLp_finsetSum _ fun j _ => (((hV.l2 j l).const_mul β).add (memLp_g j l)).const_mul _

/-- **Averages of test functions.** `φ_j` may differ from `φ` by `D_j(z)` with `E D_j → 0`. -/
theorem ach_test (hV : OrthoFam ζ V e) {n p : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop) {β : ℝ}
    (hρ : Tendsto (fun j => √(p j : ℝ) / √(n j : ℝ)) atTop (𝓝 β)) (C : Fin K → Fin J → ℝ)
    {φ : 𝒵 → (Fin L → Fin K → ℝ) → ℝ} (hφ : TestFn ζ φ) {φ' : ℕ → 𝒵 → (Fin L → Fin K → ℝ) → ℝ} {D : ℕ → 𝒵 → ℝ}
    (hD : ∀ j z H, φ' j z H ≤ φ z H + D j z) (hDi : ∀ j, Integrable (D j) ζ) (hDm : ∀ j, Measurable (D j)) (hD0 : ∀ j z, 0 ≤ D j z)
    (hDl : Tendsto (fun j => ∫ z, D j z ∂ζ) atTop (𝓝 0)) :
    ∀ ε > 0, ProbTo1 (fun j => (Measure.pi fun _ : Fin (n j) => ζ).prod (gaussV (E := (Fin (n j) × Fin L) × Fin (p j)) 1))
      fun j => {y | ∃ R : Fin (p j) → Fin K → ℝ,
        (n j : ℝ)⁻¹ * ∑ μ, φ' j (y.1 μ) (fun l b => ∑ k, y.2 ((μ, l), k) * R k b) ≤
          ∫ ω, φ ω.1 (idealF V β C ω) ∂sampLaw ζ L J + ε ∧ ∑ k, ∑ b, R k b ^ 2 ≤ ∑ b, ∑ j, C b j ^ 2 + ε} := by
  obtain ⟨Φ, hΦ, hΔ, hR⟩ := explore_ach hV hn hp hρ C
  obtain ⟨G, hG⟩ := hφ.bdd
  obtain ⟨Kc, ψ, hKc, hψm, hψ2, hψ0, hlip⟩ := hφ.lip
  have hFm := measurable_idealF (β := β) hV C
  -- averages over samples
  have hav : ∀ {Y : 𝒵 × (Fin J → Fin L → ℝ) → ℝ}, Measurable Y → Integrable Y (sampLaw ζ L J) →
      ConvProb (fun j => bigLaw ζ (n j) L (p j) J) (fun j x => (n j : ℝ)⁻¹ * ∑ μ, Y (samp x μ)) (∫ ω, Y ω ∂sampLaw ζ L J) := fun {Y} hY hYi =>
    ConvProb.comp_mp (Y := fun j (ω : Fin (n j) → 𝒵 × (Fin J → Fin L → ℝ)) => (n j : ℝ)⁻¹ * ∑ μ, Y (ω μ))
      (fun j => mp_samp ζ (n j) (p j)) (fun k => (Finset.measurable_sum _ fun i _ => hY.comp (measurable_pi_apply i)).const_mul _)
      (lln_L1 _ hn hYi)
  have h1 := hav (Y := fun ω => ψ ω.1 ^ 2) ((hψm.comp measurable_fst).pow_const 2)
    (hψ2.comp_measurePreserving (measurePreserving_fst (μ := ζ) (ν := Measure.pi fun _ : Fin J => gaussV (E := Fin L) 1))).integrable_sq
  have h2 := hav (Y := fun ω => nsq (idealF V β C ω)) (measurable_nsq.comp hFm)
    (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun b _ => (memLp_idealF hV β C l b).integrable_sq)
  have hφm : Measurable fun ω => φ ω.1 (idealF V β C ω) := hφ.meas.comp (measurable_fst.prodMk hFm)
  have h3 := hav (Y := fun ω => φ ω.1 (idealF V β C ω)) hφm
    (Integrable.of_bound hφm.aestronglyMeasurable G (ae_of_all _ fun ω => hG _ _))
  have h4 : ConvProb (fun j => bigLaw ζ (n j) L (p j) J) (fun j x => (n j : ℝ)⁻¹ * ∑ μ, D j (x.1 μ)) 0 := by
    rw [convProb_iff_le]
    intro η hη δ hδ
    filter_upwards [hDl.eventually (ge_mem_nhds (show 0 < δ * η by positivity)), hn.eventually_gt_atTop 0] with j hj hj0
    have hm := markov_avg ζ hj0 (hDi j) (hD0 j) hη
    have hmp : MeasurePreserving (fun x : Big 𝒵 (n j) L (p j) J => x.1) (bigLaw ζ (n j) L (p j) J) (Measure.pi fun _ => ζ) := measurePreserving_fst
    have hs : MeasurableSet {ω : Fin (n j) → 𝒵 | η < (n j : ℝ)⁻¹ * ∑ i, D j (ω i)} :=
      measurableSet_lt measurable_const ((Finset.measurable_sum _ fun i _ => (hDm j).comp (measurable_pi_apply i)).const_mul _)
    have he : {x : Big 𝒵 (n j) L (p j) J | η < |(n j : ℝ)⁻¹ * ∑ μ, D j (x.1 μ) - 0|} =
        (fun x : Big 𝒵 (n j) L (p j) J => x.1) ⁻¹' {ω | η < (n j : ℝ)⁻¹ * ∑ i, D j (ω i)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_zero]
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hD0 j _))]
    rw [he, measureReal_def, hmp.measure_preimage hs.nullMeasurableSet, ← measureReal_def]
    refine hm.trans ?_
    rw [div_le_iff₀ hη]; exact hj
  -- the bad event
  let H : ∀ j, Big 𝒵 (n j) L (p j) J → Fin (n j) → Fin L → Fin K → ℝ := fun j x μ l b => ∑ k, Φ j x ((μ, l), k) * Rw C x.2.1 k b
  let S : Fin 4 → ∀ j, Big 𝒵 (n j) L (p j) J → ℝ := ![fun j x => (n j : ℝ)⁻¹ * ∑ μ, ψ (samp x μ).1 ^ 2,
    fun j x => (n j : ℝ)⁻¹ * ∑ μ, nsq (idealF V β C (samp x μ)), fun j x => (n j : ℝ)⁻¹ * ∑ μ, φ (samp x μ).1 (idealF V β C (samp x μ)),
    fun j x => (n j : ℝ)⁻¹ * ∑ μ, nsq (H j x μ - idealF V β C (samp x μ))]
  let sL : Fin 4 → ℝ := ![∫ ω, ψ ω.1 ^ 2 ∂sampLaw ζ L J, ∫ ω, nsq (idealF V β C ω) ∂sampLaw ζ L J,
    ∫ ω, φ ω.1 (idealF V β C ω) ∂sampLaw ζ L J, 0]
  have hS : ∀ i, ConvProb (fun j => bigLaw ζ (n j) L (p j) J) (S i) (sL i) := fun i => by
    match i with
    | 0 => exact h1
    | 1 => exact h2
    | 2 => exact h3
    | 3 => exact hΔ
  have hconv : ConvProb (fun j => bigLaw ζ (n j) L (p j) J) (fun j x => (n j : ℝ)⁻¹ * ∑ μ, φ (x.1 μ) (H j x μ))
      (∫ ω, φ ω.1 (idealF V β C ω) ∂sampLaw ζ L J) := by
    refine convProb_of_filter hS ?_
    set l : Filter (Σ j, Big 𝒵 (n j) L (p j) J) := comap (fun x => (x.1, fun i => S i x.1 x.2)) (atTop ×ˢ 𝓝 sL) with hl
    have hst : ∀ i, Tendsto (fun x : Σ j, Big 𝒵 (n j) L (p j) J => S i x.1 x.2) l (𝓝 (sL i)) := fun i =>
      (tendsto_pi_nhds.1 (tendsto_snd.comp (tendsto_comap (f := fun x : Σ j, Big 𝒵 (n j) L (p j) J => (x.1, fun i => S i x.1 x.2))))) i
    have t3 := hst 3
    have herr : Tendsto (fun x : Σ j, Big 𝒵 (n j) L (p j) J => Kc * (√(3 * S 0 x.1 x.2 + 9 * S 1 x.1 x.2 + 6 * S 3 x.1 x.2) * √(S 3 x.1 x.2)))
        l (𝓝 0) := by
      have := ((((hst 0).const_mul 3).add ((hst 1).const_mul 9)).add (t3.const_mul 6)).sqrt.mul t3.sqrt |>.const_mul Kc
      have hz : √(sL 3) = 0 := by change √(0 : ℝ) = 0; exact Real.sqrt_zero
      rw [hz, mul_zero, mul_zero] at this
      exact this
    have hdiff : Tendsto (fun x : Σ j, Big 𝒵 (n j) L (p j) J => (n x.1 : ℝ)⁻¹ * ∑ μ, φ (x.2.1 μ) (H x.1 x.2 μ) - S 2 x.1 x.2) l (𝓝 0) := by
      refine squeeze_zero_norm (fun x => ?_) herr
      change ‖(n x.1 : ℝ)⁻¹ * ∑ μ, φ (x.2.1 μ) (H x.1 x.2 μ) - (n x.1 : ℝ)⁻¹ * ∑ μ, φ (x.2.1 μ) (idealF V β C (samp x.2 μ))‖ ≤ _
      rw [← mul_sub, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n x.1 : ℝ)⁻¹ by positivity)]
      set A : Fin (n x.1) → ℝ := fun μ => ψ (x.2.1 μ) + √(nsq (H x.1 x.2 μ)) + √(nsq (idealF V β C (samp x.2 μ))) with hA
      set B : Fin (n x.1) → ℝ := fun μ => √(nsq (H x.1 x.2 μ - idealF V β C (samp x.2 μ))) with hB
      have hn0 : (0 : ℝ) ≤ (n x.1 : ℝ)⁻¹ := by positivity
      have e1 : (n x.1 : ℝ)⁻¹ * |∑ μ, (φ (x.2.1 μ) (H x.1 x.2 μ) - φ (x.2.1 μ) (idealF V β C (samp x.2 μ)))| ≤
          Kc * ((n x.1 : ℝ)⁻¹ * ∑ μ, A μ * B μ) := by
        rw [mul_left_comm, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)) hn0
        rw [← mul_assoc]; exact hlip _ _ _
      refine e1.trans (mul_le_mul_of_nonneg_left ((avg_mul_le A B).trans ?_) hKc)
      have e2 : (n x.1 : ℝ)⁻¹ * ∑ μ, B μ ^ 2 = S 3 x.1 x.2 := by
        change _ = (n x.1 : ℝ)⁻¹ * ∑ μ, nsq (H x.1 x.2 μ - idealF V β C (samp x.2 μ))
        congr 1; exact Finset.sum_congr rfl fun μ _ => Real.sq_sqrt (nsq_nonneg _)
      rw [e2]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      change _ ≤ 3 * ((n x.1 : ℝ)⁻¹ * ∑ μ, ψ (samp x.2 μ).1 ^ 2) + 9 * ((n x.1 : ℝ)⁻¹ * ∑ μ, nsq (idealF V β C (samp x.2 μ))) +
        6 * ((n x.1 : ℝ)⁻¹ * ∑ μ, nsq (H x.1 x.2 μ - idealF V β C (samp x.2 μ)))
      have e3 : ∀ μ, A μ ^ 2 ≤ 3 * ψ (samp x.2 μ).1 ^ 2 + 9 * nsq (idealF V β C (samp x.2 μ)) + 6 * nsq (H x.1 x.2 μ - idealF V β C (samp x.2 μ)) := fun μ => by
        have s1 := Real.sq_sqrt (nsq_nonneg (H x.1 x.2 μ))
        have s2 := Real.sq_sqrt (nsq_nonneg (idealF V β C (samp x.2 μ)))
        have s3 := nsq_le (H x.1 x.2 μ) (idealF V β C (samp x.2 μ))
        have s4 : (samp x.2 μ).1 = x.2.1 μ := rfl
        rw [s4]
        simp only [hA]
        nlinarith [sq_nonneg (ψ (x.2.1 μ) - √(nsq (H x.1 x.2 μ))), sq_nonneg (ψ (x.2.1 μ) - √(nsq (idealF V β C (samp x.2 μ)))),
          sq_nonneg (√(nsq (H x.1 x.2 μ)) - √(nsq (idealF V β C (samp x.2 μ))))]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => e3 μ) hn0).trans (le_of_eq ?_)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have := hdiff.add (hst 2)
    simp only [sub_add_cancel, zero_add] at this
    exact this
  -- conclusion
  intro ε hε
  have hP1 : ∀ j, IsProbabilityMeasure (bigLaw ζ (n j) L (p j) J) := fun j => inferInstance
  rw [ProbTo1, Metric.tendsto_atTop]
  intro δ hδ
  have k1 := convProb_iff_le.1 hconv (ε / 2) (by positivity) (δ / 6) (by positivity)
  have k2 := convProb_iff_le.1 h4 (ε / 2) (by positivity) (δ / 6) (by positivity)
  have k3 := convProb_iff_le.1 hR (ε / 2) (by positivity) (δ / 6) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (k1.and (k2.and k3))
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨q1, q2, q3⟩ := hN j hj
  set T : Set ((Fin (n j) → 𝒵) × ((Fin (n j) × Fin L) × Fin (p j) → ℝ)) := {y | ∃ R : Fin (p j) → Fin K → ℝ,
        (n j : ℝ)⁻¹ * ∑ μ, φ' j (y.1 μ) (fun l b => ∑ k, y.2 ((μ, l), k) * R k b) ≤
          ∫ ω, φ ω.1 (idealF V β C ω) ∂sampLaw ζ L J + ε ∧ ∑ k, ∑ b, R k b ^ 2 ≤ ∑ b, ∑ j, C b j ^ 2 + ε} with hT
  set B1 := {x : Big 𝒵 (n j) L (p j) J | ε / 2 < |(n j : ℝ)⁻¹ * ∑ μ, φ (x.1 μ) (H j x μ) - ∫ ω, φ ω.1 (idealF V β C ω) ∂sampLaw ζ L J|}
  set B2 := {x : Big 𝒵 (n j) L (p j) J | ε / 2 < |(n j : ℝ)⁻¹ * ∑ μ, D j (x.1 μ) - 0|}
  set B3 := {x : Big 𝒵 (n j) L (p j) J | ε / 2 < |∑ k, ∑ b, Rw C x.2.1 k b ^ 2 - ∑ b, ∑ j, C b j ^ 2|}
  have hsub : ((fun x : Big 𝒵 (n j) L (p j) J => (x.1, Φ j x)) ⁻¹' T)ᶜ ⊆ B1 ∪ B2 ∪ B3 := fun x hx => by
    by_contra hcon
    simp only [Set.mem_union, not_or, B1, B2, B3, Set.mem_ofPred_eq, not_lt] at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    refine hx ⟨Rw C x.2.1, ?_, ?_⟩
    · have : (n j : ℝ)⁻¹ * ∑ μ, φ' j (x.1 μ) (H j x μ) ≤ (n j : ℝ)⁻¹ * ∑ μ, φ (x.1 μ) (H j x μ) + (n j : ℝ)⁻¹ * ∑ μ, D j (x.1 μ) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => hD j _ _) (by positivity)
      have a1 := (abs_le.1 c1).2
      have a2 := (abs_le.1 c2).2
      change (n j : ℝ)⁻¹ * ∑ μ, φ' j (x.1 μ) (H j x μ) ≤ _
      linarith
    · have a3 := (abs_le.1 c3).2
      change ∑ k, ∑ b, Rw C x.2.1 k b ^ 2 ≤ _
      linarith
  have hge : (bigLaw ζ (n j) L (p j) J).real ((fun x : Big 𝒵 (n j) L (p j) J => (x.1, Φ j x)) ⁻¹' T) ≤
      ((Measure.pi fun _ : Fin (n j) => ζ).prod (gaussV (E := (Fin (n j) × Fin L) × Fin (p j)) 1)).real T := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have := Measure.le_map_apply (μ := bigLaw ζ (n j) L (p j) J) (hΦ j).measurable.aemeasurable T
    rwa [(hΦ j).map_eq] at this
  have h1le : 1 ≤ (bigLaw ζ (n j) L (p j) J).real ((fun x : Big 𝒵 (n j) L (p j) J => (x.1, Φ j x)) ⁻¹' T) +
      (bigLaw ζ (n j) L (p j) J).real ((fun x : Big 𝒵 (n j) L (p j) J => (x.1, Φ j x)) ⁻¹' T)ᶜ := by
    have := measureReal_union_le (μ := bigLaw ζ (n j) L (p j) J) ((fun x : Big 𝒵 (n j) L (p j) J => (x.1, Φ j x)) ⁻¹' T)
      ((fun x : Big 𝒵 (n j) L (p j) J => (x.1, Φ j x)) ⁻¹' T)ᶜ
    rwa [Set.union_compl_self, probReal_univ] at this
  have hbad := (measureReal_mono hsub (measure_ne_top (bigLaw ζ (n j) L (p j) J) _)).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  have hle1 : ((Measure.pi fun _ : Fin (n j) => ζ).prod (gaussV (E := (Fin (n j) × Fin L) × Fin (p j)) 1)).real T ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end Main

/-! ### The data -/

/-- **The data split.** If `(E, E')` is an orthogonal `d × (s + p)` matrix then `σ(z E^⊤ + G E'^⊤)` has i.i.d. `N(0, σ²)` entries. -/
lemma mp_data {n d s p : ℕ} {A : Type} [Fintype A] (σ : ℝ) (e : A ≃ Fin L × Fin s) (E : Matrix (Fin d) (Fin s) ℝ)
    (E' : Matrix (Fin d) (Fin p) ℝ) (hE : E * Eᵀ + E' * E'ᵀ = 1) :
    MeasurePreserving (fun (y : (Fin n → A → ℝ) × ((Fin n × Fin L) × Fin p → ℝ)) (μ : Fin n) (l : Fin L) (i : Fin d) =>
        σ * (∑ a, y.1 μ (e.symm (l, a)) * E i a + ∑ k, y.2 ((μ, l), k) * E' i k))
      ((Measure.pi fun _ : Fin n => gaussV (E := A) 1).prod (gaussV (E := (Fin n × Fin L) × Fin p) 1))
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by
  classical
  let I := (Fin n × Fin L) × Fin d
  let T : Matrix I (((Fin n × Fin L) × Fin s) ⊕ ((Fin n × Fin L) × Fin p)) ℝ := fun x y =>
    Sum.elim (fun y => if x.1 = y.1 then E x.2 y.2 else 0) (fun y => if x.1 = y.1 then E' x.2 y.2 else 0) y
  have hT : T * Tᵀ = 1 := by
    ext x y
    have hxy := congrFun (congrFun hE x.2) y.2
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at hxy
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change ∑ a : (Fin n × Fin L) × Fin s, (if x.1 = a.1 then E x.2 a.2 else 0) * (if y.1 = a.1 then E y.2 a.2 else 0) +
      ∑ a : (Fin n × Fin L) × Fin p, (if x.1 = a.1 then E' x.2 a.2 else 0) * (if y.1 = a.1 then E' y.2 a.2 else 0) = _
    rw [Matrix.one_apply]
    by_cases h : x.1 = y.1
    · have h1 : ∀ (q : ℕ) (F : Matrix (Fin d) (Fin q) ℝ), ∑ a : (Fin n × Fin L) × Fin q, (if x.1 = a.1 then F x.2 a.2 else 0) * (if y.1 = a.1 then F y.2 a.2 else 0) =
          ∑ k, F x.2 k * F y.2 k := fun q F => by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y.1]
        · simp [h]
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h1]
      simp only [Matrix.transpose_apply] at hxy
      rw [hxy, Matrix.one_apply]
      congr 1; rw [Prod.ext_iff]; simp [h]
    · have h1 : ∀ (q : ℕ) (F : Matrix (Fin d) (Fin q) ℝ), ∑ a : (Fin n × Fin L) × Fin q, (if x.1 = a.1 then F x.2 a.2 else 0) * (if y.1 = a.1 then F y.2 a.2 else 0) = 0 := fun q F => by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : x.1 = a.1
        · rw [if_neg (fun h' : y.1 = a.1 => h (ha.trans h'.symm)), mul_zero]
        · rw [if_neg ha, zero_mul]
      rw [h1, h1, if_neg (fun h' => h (by rw [h'])), add_zero]
  -- the Gaussian vector `(z, G)`
  have m1 : MeasurePreserving (fun (z : Fin n → A → ℝ) (x : (Fin n × Fin L) × Fin s) => z x.1.1 (e.symm (x.1.2, x.2)))
      (Measure.pi fun _ : Fin n => gaussV (E := A) 1) (gaussV (E := (Fin n × Fin L) × Fin s) 1) :=
    (mp_relabel (A := Fin n × A) (B := (Fin n × Fin L) × Fin s)
      ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) e.symm))).comp mp_uncurry
  have m2 := (measurePreserving_lin T hT).comp ((measurePreserving_sumPiEquivProdPi_symm
    (fun _ : ((Fin n × Fin L) × Fin s) ⊕ ((Fin n × Fin L) × Fin p) => gaussianReal 0 1)).comp (m1.prod (MeasurePreserving.id (gaussV (E := (Fin n × Fin L) × Fin p) 1))))
  have m3 : MeasurePreserving (fun (f : I → ℝ) (μ : Fin n) (l : Fin L) (i : Fin d) => f ((μ, l), i)) (gaussV (E := I) 1)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin L => gaussV (E := Fin d) 1) :=
    ((measurePreserving_pi (fun _ : Fin n => gaussV (E := Fin L × Fin d) 1) _ fun _ => mp_curry (A := Fin L) (B := Fin d)).comp
      (mp_curry (A := Fin n) (B := Fin L × Fin d))).comp (mp_relabel (Equiv.prodAssoc (Fin n) (Fin L) (Fin d)).symm)
  have m4 : MeasurePreserving (fun (f : Fin n → Fin L → Fin d → ℝ) (μ : Fin n) (l : Fin L) (i : Fin d) => σ * f μ l i)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin L => gaussV (E := Fin d) 1)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by
    refine measurePreserving_pi _ _ fun _ => measurePreserving_pi _ _ fun _ => measurePreserving_pi _ _ fun _ => ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]
  convert m4.comp (m3.comp m2) using 1
  funext y μ l i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, T, Sum.elim_inl, Sum.elim_inr]
  congr 1
  have e1 : ∀ x : (Fin n × Fin L) × Fin s, (MeasurableEquiv.sumPiEquivProdPi fun _ : ((Fin n × Fin L) × Fin s) ⊕ ((Fin n × Fin L) × Fin p) => ℝ).symm
      (Prod.map (fun (z : Fin n → A → ℝ) (x : (Fin n × Fin L) × Fin s) => z x.1.1 (e.symm (x.1.2, x.2))) id y) (Sum.inl x) = y.1 x.1.1 (e.symm (x.1.2, x.2)) := fun x => rfl
  have e2 : ∀ x : (Fin n × Fin L) × Fin p, (MeasurableEquiv.sumPiEquivProdPi fun _ : ((Fin n × Fin L) × Fin s) ⊕ ((Fin n × Fin L) × Fin p) => ℝ).symm
      (Prod.map (fun (z : Fin n → A → ℝ) (x : (Fin n × Fin L) × Fin s) => z x.1.1 (e.symm (x.1.2, x.2))) id y) (Sum.inr x) = y.2 x := fun x => rfl
  simp only [e1, e2]
  have h1 : ∀ (q : ℕ) (F : Matrix (Fin d) (Fin q) ℝ) (v : (Fin n × Fin L) × Fin q → ℝ),
      ∑ x : (Fin n × Fin L) × Fin q, (if (μ, l) = x.1 then F i x.2 else 0) * v x = ∑ k, v ((μ, l), k) * F i k := fun q F v => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (μ, l)]
    · simp [mul_comm]
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1 s E (fun x => y.1 x.1.1 (e.symm (x.1.2, x.2))), h1 p E' y.2]

end Explore

end GaussianComparison.Attention
