import GaussianComparison.Attention.OffShellU
open Finset Real MeasureTheory Matrix Filter Topology
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Static GaussianComparison.Gauss

theorem exact_shell_u {k : ℕ} {α : ℝ} (hα : 0 < α) {n p m : ℕ → ℕ}
    (hpos : ∀ j, 0 < n j ∧ 0 < p j) (hn : Tendsto n atTop atTop)
    (hnp : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α))
    {KL KR : Set (Matrix (Fin k) (Fin k) ℝ)} (hKL : IsCompact KL) (hKR : IsCompact KR)
    (hKLpd : ∀ Q ∈ KL, Q.PosDef) (hKRpd : ∀ Q ∈ KR, Q.PosDef)
    {SL : ∀ j, Set (Mat (n j) k)} {SRu : ∀ j, Set (Mat (p j) k × (Fin (m j) → ℝ))}
    (hcL : ∀ j, IsCompact (X := Matrix (Fin (n j)) (Fin k) ℝ) (SL j))
    (hcR : ∀ j, IsCompact (X := Matrix (Fin (p j)) (Fin k) ℝ × (Fin (m j) → ℝ)) (SRu j))
    (hL0 : ∀ j, (SL j).Nonempty) (hR0 : ∀ j, (SRu j).Nonempty)
    (hGL : ∀ j, ∀ L ∈ SL j, cg (n j : ℝ) L L ∈ KL) (hGR : ∀ j, ∀ Ru ∈ SRu j, cg (p j : ℝ) Ru.1 Ru.1 ∈ KR)
    {Cm : ℝ} (hm : ∀ j, (m j : ℝ) ≤ Cm * n j) (hu : ∀ j, ∀ Ru ∈ SRu j, √(∑ i, Ru.2 i ^ 2) ≤ Cm * √(n j : ℝ))
    {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ) {f : ∀ j, Mat (n j) k → Mat (p j) k × (Fin (m j) → ℝ) → ℝ}
    (hf : ∀ j, ModContU ϖ (SL j) (SRu j) (f j))
    (Q : ℕ → Matrix (Fin k) (Fin k) ℝ) (hex : ∀ j, ∀ L ∈ SL j, cg (n j : ℝ) L L = Q j) :
    ∀ ε > 0, ∀ᶠ j in atTop, -ε ≤
      (EV1u (SL j) (SRu j) (f j) - EVauxu (SL j) (SRu j) (f j) (Q j) 0) / n j := by
  obtain ⟨C,hC,h⟩ := lem_offshell_u hα hpos hn hnp hKL hKR hKLpd hKRpd hcL hcR hL0 hR0 hGL hGR hm hu hϖ hf
  intro ε hε
  have ht : Tendsto (fun δ => C * (δ + ϖ (C * δ))) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hc : Tendsto (fun δ : ℝ => C * δ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using hid.const_mul C
      · exact Eventually.mono eventually_mem_nhdsWithin fun δ hd => mul_pos hC hd
    simpa using (hid |>.add (hϖ.tendsto.comp hc)).const_mul C
  obtain ⟨δ,hd,he⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  filter_upwards [h δ hd (ε/2) (half_pos hε)] with j hj
  obtain ⟨L,hL⟩ := hL0 j
  have hs : ∀ r : ℝ, 0 ≤ r → sliceL (SL j) (Q j) r = SL j := by
    intro r hr
    ext x
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun w => ?_⟩⟩
    rw [hex j x hx, sub_self, zero_mulVec, dotProduct_zero, abs_zero]
    exact mul_nonneg hr (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
  specialize hj (Q j) (hex j L hL ▸ hGL j L hL) (by rw [hs δ (le_of_lt hd)]; exact hL0 j)
  unfold EVauxu at *
  rw [hs δ (le_of_lt hd)] at hj
  rw [hs 0 le_rfl]
  linarith
end GaussianComparison.Attention
