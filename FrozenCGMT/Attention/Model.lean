/-
Paper IV, `sec:setting`: tied rank-one dot-product attention with two Gaussian tokens (`def:model`), the per-sample
field loss `g` and the field form of the risk (`lem:gram`).

**Status: stub.** The definitions are complete; `lem_gram` has proof `sorry`.

Formulation.
* A data set of `n` samples in dimension `d` is `x : Fin n → Matrix (Fin 2) (Fin d) ℝ` (`Data n d`), of law
  `dataLaw σ n d`: all entries i.i.d. `N(0, σ²)`.
* The positional direction `u` and the teacher `Q*` are deterministic sequences. The model takes them orthogonal
  (`AttnSeq.orth`). The paper reduces to this case (`sec:split`): the reduction changes `m` by `O(d^{-1/2})` when
  `u·Q*/|Q*| = O(d^{-1/2})`, which holds for a random teacher; for a fixed teacher this is an assumption.
* Minima over `Q ∈ ℝ^d` are infima (`sInf` of the range); the risk is bounded below by `0`.
* Asymptotics use `Sizes α n d` of `Limit/Setting.lean` (`d → ∞`, `n/d → α`).
-/
import FrozenCGMT.Limit.Setting

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Attention

/-- The fixed parameters: token variance `σ² > 0`, mixing `ω ∈ [0,1]`, a stochastic `2 × 2` matrix `A`, ridge
`λ > 0`. -/
structure Params where
  σ : ℝ
  ω : ℝ
  A : Matrix (Fin 2) (Fin 2) ℝ
  lam : ℝ
  hσ : 0 < σ
  hω : ω ∈ Set.Icc (0 : ℝ) 1
  hA : (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1
  hlam : 0 < lam

/-- The signs `π = (+1, −1)`. -/
def piS (l : Fin 2) : ℝ := if l = 0 then 1 else -1

/-- `logit(z) = 1/(1 + e^{−z})`. -/
def logit (z : ℝ) : ℝ := 1 / (1 + exp (-z))

/-- `s₁(h) = logit(h₁(h₁ − h₂))`. -/
def s1 (h : Fin 2 → ℝ) : ℝ := logit (h 0 * (h 0 - h 1))

/-- `s₂(h) = logit(h₂(h₂ − h₁))`. -/
def s2 (h : Fin 2 → ℝ) : ℝ := logit (h 1 * (h 1 - h 0))

/-- The attention matrix `S(h)`, the row-wise softmax of the scores `h_lh_{l'}`. -/
def Sm (h : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![s1 h, 1 - s1 h; 1 - s2 h, s2 h]

/-- The target attention matrix `T(h*) = (1 − ω)S(h*) + ωA`. -/
def Tm (P : Params) (hs : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (1 - P.ω) • Sm hs + P.ω • P.A

/-- The squared Frobenius norm. -/
def fro2 {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- The per-sample field loss `g(h,h*) = σ²[(T₁₁(h*) − s₁(h))² + (T₂₂(h*) − s₂(h))²]` (`eq:g`). -/
def gLoss (P : Params) (h hs : Fin 2 → ℝ) : ℝ :=
  P.σ ^ 2 * ((Tm P hs 0 0 - s1 h) ^ 2 + (Tm P hs 1 1 - s2 h) ^ 2)

/-- A data set: `n` samples of two tokens in `ℝ^d`. -/
abbrev Data (n d : ℕ) := Fin n → Matrix (Fin 2) (Fin d) ℝ

/-- The law of the data: all entries i.i.d. `N(0, σ²)`. -/
def dataLaw (σ : ℝ) (n d : ℕ) : Measure (Data n d) :=
  Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 (Real.toNNReal (σ ^ 2))

/-- The positional overlap `m(Q) = u·Q/√d`. -/
def mOv {d : ℕ} (u Q : Fin d → ℝ) : ℝ := u ⬝ᵥ Q / √(d : ℝ)

/-- The semantic overlap `θ'(Q) = Q·Q*/d`. -/
def thOv {d : ℕ} (Qs Q : Fin d → ℝ) : ℝ := Q ⬝ᵥ Qs / d

/-- The student's token fields `h_l = x_l·Q/√d + π_l m(Q)` (`eq:fields`). -/
def fields {d : ℕ} (u Q : Fin d → ℝ) (x : Matrix (Fin 2) (Fin d) ℝ) : Fin 2 → ℝ :=
  fun l => x l ⬝ᵥ Q / √(d : ℝ) + piS l * mOv u Q

/-- The teacher's token fields `h*_l = x_l·Q*/√d`. -/
def tfields {d : ℕ} (Qs : Fin d → ℝ) (x : Matrix (Fin 2) (Fin d) ℝ) : Fin 2 → ℝ :=
  fun l => x l ⬝ᵥ Qs / √(d : ℝ)

/-- The ERM objective `𝓛_n(Q) = n⁻¹[Σ_μ (2d)⁻¹|T(h*_μ)x_μ − S(h_μ)x_μ|_F² + (λ/2)|Q|²]` (`eq:risk`). -/
def risk (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (x : Data n d) (Q : Fin d → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ μ, (2 * d : ℝ)⁻¹ * fro2 (Tm P (tfields Qs (x μ)) * x μ - Sm (fields u Q (x μ)) * x μ) +
    P.lam / 2 * (Q ⬝ᵥ Q))

/-- The field form of the risk `𝓛̃_n(Q) = n⁻¹[Σ_μ g(h_μ, h*_μ) + (λ/2)|Q|²]`. -/
def riskF (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (x : Data n d) (Q : Fin d → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ μ, gLoss P (fields u Q (x μ)) (tfields Qs (x μ)) + P.lam / 2 * (Q ⬝ᵥ Q))

/-- `min_Q 𝓛_n(Q)` over a set of weights (`Set.univ` for the global minimum). -/
def minRisk (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (x : Data n d) (S : Set (Fin d → ℝ)) : ℝ :=
  sInf (risk P u Qs x '' S)

/-- The weights whose overlaps `(θ'(Q), m(Q))` lie in `C`. -/
def ovSet {d : ℕ} (u Qs : Fin d → ℝ) (C : Set (ℝ × ℝ)) : Set (Fin d → ℝ) := {Q | (thOv Qs Q, mOv u Q) ∈ C}

/-- A sequence of problems: sizes `n_j`, `d_j` with `n/d → α`, unit positional directions `u_j`, teachers `Q*_j`
with `|Q*|²/d → 1`, `u ⊥ Q*`. -/
structure AttnSeq (α : ℝ) (n d : ℕ → ℕ) (u Qs : ∀ j, Fin (d j) → ℝ) : Prop where
  sizes : FrozenCGMT.Limit.Sizes α n d
  unit : ∀ j, u j ⬝ᵥ u j = 1
  teacher : Tendsto (fun j => Qs j ⬝ᵥ Qs j / d j) atTop (𝓝 1)
  orth : ∀ j, u j ⬝ᵥ Qs j = 0

/-- **`lem:gram`** (reduction to the fields, uniformly in `Q`). There is `C = C(σ, α)` such that, for all large `j`,
with probability at least `1 − n^{-2}`, `sup_Q |𝓛_n(Q) − 𝓛̃_n(Q)| ≤ C√(log n/d)`. -/
theorem lem_gram (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs) :
    ∃ C > 0, ∀ᶠ j in atTop,
      1 - ((n j : ℝ) ^ 2)⁻¹ ≤ (dataLaw P.σ (n j) (d j)).real {x | ∀ Q,
        |risk P (u j) (Qs j) x Q - riskF P (u j) (Qs j) x Q| ≤ C * √(log (n j) / d j)} := by
  sorry

end FrozenCGMT.Attention
