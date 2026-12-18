/-
Paper IV, `app:lbk`: `lem:offshell-u`, the off-shell matrix Gordon inequality of Paper II (`thm:offshell`,
`Static/OffShell.lean`) with outer variables that do not meet the Gaussian matrix.

**Status: stub.** `lem_offshell_u` has proof `sorry`. Like `thm_offshell`, it assumes Panchenko's synchronization
theorem (`SyncFact`).

Formulation. The outer variable is a pair `(R, u)` in a compact set `SRu ⊆ ℝ^{p×k} × ℝ^{m}`, with `m ≤ C n` and
`|u| ≤ C√n`. The landscape `f(L, R, u)` is continuous with modulus `ϖ` in the distance `d(L,L',R,R') + |u − u'|/√n`
(`ModContU`). The variable `u` enters neither `tr(LᵀXR)` nor `Ψ_Gor`. The conclusion has the form of `thm_offshell`.
The paper normalises by `N`; here by `n`, which changes only the constant `C` since `n/p → α > 0`. The paper's
"in particular" (exact inner shells) is not stated separately.
-/
import FrozenCGMT.Static.OffShell
import FrozenCGMT.Attention.Model

open Finset Real MeasureTheory Matrix Filter Topology
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Attention

open FrozenCGMT.Static

/-- The landscape condition with an extra outer variable `u`:
`|f(L,R,u) − f(L',R',u')| ≤ n ϖ(d(L,L',R,R') + |u − u'|/√n)`. -/
def ModContU {n p k m : ℕ} (ϖ : ℝ → ℝ) (SL : Set (Mat n k)) (SRu : Set (Mat p k × (Fin m → ℝ)))
    (f : Mat n k → Mat p k × (Fin m → ℝ) → ℝ) : Prop :=
  ∀ L ∈ SL, ∀ L' ∈ SL, ∀ Ru ∈ SRu, ∀ Ru' ∈ SRu,
    |f L Ru - f L' Ru'| ≤ n * ϖ (dLR L L' Ru.1 Ru'.1 + √(∑ i, (Ru.2 i - Ru'.2 i) ^ 2) / √(n : ℝ))

/-- `E V₁ = E min_{(R,u)} max_L [tr(LᵀXR) + f(L,R,u)]`. -/
def EV1u {n p k m : ℕ} (SL : Set (Mat n k)) (SRu : Set (Mat p k × (Fin m → ℝ)))
    (f : Mat n k → Mat p k × (Fin m → ℝ) → ℝ) : ℝ :=
  ∫ ω, mmSet SL SRu (fun L Ru => Zc L Ru.1 ω + f L Ru) ∂(gaussV 1)

/-- `E V_aux^{Q,δ} = E min_{(R,u)} max_{L ∈ I_L^{Q,δ}} [Ψ_Gor(L,R) + f(L,R,u)]`. -/
def EVauxu {n p k m : ℕ} (SL : Set (Mat n k)) (SRu : Set (Mat p k × (Fin m → ℝ)))
    (f : Mat n k → Mat p k × (Fin m → ℝ) → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (δ : ℝ) : ℝ :=
  ∫ ω, mmSet (sliceL SL Q δ) SRu (fun L Ru => PsiGor L Ru.1 ω + f L Ru) ∂(gaussV 1)

/-- **`lem:offshell-u`** (outer variables that do not meet `X`). The conclusion of `thm:offshell` holds when the outer
variable is a pair `(R, u)` ranging over a compact set, with `m ≤ C n`, `|u| ≤ C√n`, `Γ_R ∈ 𝒦_R`, and `f`
continuous in the distance `d + |Δu|/√n`. -/
theorem lem_offshell_u (hsync : SyncFact) {k : ℕ} {α : ℝ} (hα : 0 < α) {n p m : ℕ → ℕ}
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
    (hf : ∀ j, ModContU ϖ (SL j) (SRu j) (f j)) :
    ∃ C > 0, ∀ δ > 0, ∀ ε > 0, ∀ᶠ j in atTop, ∀ Q ∈ KL, (sliceL (SL j) Q δ).Nonempty →
      -(C * (δ + ϖ (C * δ))) - ε ≤ (EV1u (SL j) (SRu j) (f j) - EVauxu (SL j) (SRu j) (f j) Q δ) / n j := by
  sorry

end FrozenCGMT.Attention
