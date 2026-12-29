import GaussianComparison.Static.Near

open MeasureTheory Finset Matrix
open scoped BoundedContinuousFunction

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Static

section Scalar

variable {Ω : Type} [MeasurableSpace Ω]

/-- The off-diagonal entries of `r` scalar arrays among the first `s` replicas (diagonal set to `0`). -/
def resArrs {r : ℕ} (Λ : Fin r → ℕ → ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) : Fin r → Fin s → Fin s → ℝ :=
  fun j i i' => if i = i' then 0 else Λ j i i' ω

/-- The hypotheses of `fact:sync` for a family `Λ¹, …, Λʳ` of scalar arrays: measurable, symmetric, jointly
exchangeable (transpositions of two replicas), each array with positive semi-definite finite sections and a positive
constant diagonal (needed to rescale to Panchenko's diagonal `1`), and the GG identities for all bounded measurable test functions `φ(Λ¹_{ℓℓ'}, …, Λʳ_{ℓℓ'})` and all bounded
measurable `Φ` of the off-diagonal entries of the first `s` replicas. -/
structure ScalarGG (P : Measure Ω) {r : ℕ} (Λ : Fin r → ℕ → ℕ → Ω → ℝ) : Prop where
  meas : ∀ j i i', Measurable (Λ j i i')
  symm : ∀ j i i' ω, Λ j i i' ω = Λ j i' i ω
  exch : ∀ a b : ℕ, P.map (fun ω j i i' => Λ j (Equiv.swap a b i) (Equiv.swap a b i') ω) =
    P.map (fun ω j i i' => Λ j i i' ω)
  psd : ∀ j (M : ℕ) ω, (Matrix.of fun i i' : Fin M => Λ j i i' ω).PosSemidef
  diag : ∀ j, ∃ c, 0 < c ∧ ∀ i ω, Λ j i i ω = c
  gg : ∀ s, 2 ≤ s → ∀ Φ : (Fin r → Fin s → Fin s → ℝ) → ℝ, Measurable Φ → (∃ C, ∀ w, |Φ w| ≤ C) →
    ∀ φ : (Fin r → ℝ) → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      ∫ ω, Φ (resArrs Λ s ω) * φ (fun j => Λ j 0 s ω) ∂P =
        1 / s * (∫ ω, Φ (resArrs Λ s ω) ∂P) * (∫ ω, φ (fun j => Λ j 0 1 ω) ∂P) +
          1 / s * ∑ ℓ ∈ Ico 1 s, ∫ ω, Φ (resArrs Λ s ω) * φ (fun j => Λ j 0 ℓ ω) ∂P

end Scalar

/-- **`fact:sync`** (Panchenko's synchronization theorem, proved in `Static.Synchronization` following `panchenko2015`, Theorem 4, in the
general form of `panchenko2018potts`, Lemma 10 (ii)). For jointly exchangeable scalar arrays
`Λ¹, …, Λʳ` with the GG identities for all joint test functions, there are non-decreasing `1`-Lipschitz `𝖫_j` with
`Λʲ_{ℓℓ'} = 𝖫_j(Σ_i Λⁱ_{ℓℓ'})` a.s. for `ℓ ≠ ℓ'`. -/
def SyncFact : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (r : ℕ)
    (Λ : Fin r → ℕ → ℕ → Ω → ℝ), ScalarGG P Λ →
    ∃ Lf : Fin r → ℝ → ℝ, (∀ j, Monotone (Lf j) ∧ LipschitzWith 1 (Lf j)) ∧
      ∀ j (ℓ ℓ' : ℕ), ℓ ≠ ℓ' → ∀ᵐ ω ∂P, Λ j ℓ ℓ' ω = Lf j (∑ i, Λ i ℓ ℓ' ω)

end GaussianComparison.Static
