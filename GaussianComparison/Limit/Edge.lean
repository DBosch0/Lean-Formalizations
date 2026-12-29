/-
Paper III, `sec:edge` (end of `sec:spectral`): upper bounds by edge conditioning (`thm:edgeub`, `prop:plantedub`).

**Status:** definitions only; `thm:edgeub` and `prop:plantedub` are proved in `Limit/Planted.lean`.

Formulation.
* `thm:edgeub` is stated for the pure random code `PureCode` of `Codes.lean`.
* `prop:plantedub`: the fixed directions `ê ∈ 𝕊^{p−1}`, `f̂ ∈ 𝕊^{n−1}` are taken to be the first basis vectors. For
  deterministic codes this is no loss of generality (rotate the code; the law of the residual `P^⊥X'P^⊥` is
  invariant). The planted matrix is `X̂ = √(w'₋n/p) f̂êᵀ + P_{f̂}^⊥X'P_{ê}^⊥`, so that
  `|X̂R|²/n = w'₋(R·ê)²/p + |P^⊥X'P^⊥R|²/n` (the two parts are orthogonal). The residual code
  `{√(p−1)û_i : i ∈ S}` lives on the last `p − 1` coordinates and is indexed by `Fin |S|`.
-/
import GaussianComparison.Limit.Hier

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/- `thm:edgeub` is stated and proved in `Limit/Planted.lean` (it needs `thm_hiersupinf_lim`, whose file imports this one). -/

/-- The first basis vector of `ℝ^m` as a column. -/
def e0 (m : ℕ) : Mat m 1 := theta0 m

/-- The projection `P^⊥ = 1 − e₀e₀ᵀ`. -/
def Pperp (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := 1 - e0 m * (e0 m)ᵀ

/-- The planted matrix `X̂ = √(w'₋n/p) e₀e₀ᵀ + P^⊥X'P^⊥` with `X' = Xc ω`. -/
def Xhat (α : ℝ) {n p : ℕ} (ω : Noise n p 1 → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  √(wm α * n / p) • (e0 n * (e0 p)ᵀ) + Pperp n * Xc ω * Pperp p

/-- `V₁(X̂) = min_i max_{L ∈ 𝕊_L} L·X̂R_i`. -/
def V1hat (α : ℝ) {n p M : ℕ} (code : Fin M → Mat p 1) (ω : Noise n p 1 → ℝ) : ℝ :=
  mmSet (shell n one1) (Set.range code) fun L R => frob L (Xhat α ω * R)

/-- The shell `S = {i : (R_i·ê)²/p ∈ [m − δ, m + δ]}`. -/
def edgeShell {p M : ℕ} (code : Fin M → Mat p 1) (m δ : ℝ) : Finset (Fin M) :=
  univ.filter fun i => frob (code i) (e0 p) ^ 2 / p ∈ Set.Icc (m - δ) (m + δ)

/-- The residual code `√(p−1) û_i`, `i ∈ S`, on the last `p − 1` coordinates, indexed by `Fin |S|`. -/
def residCode {p M : ℕ} (code : Fin M → Mat p 1) (m δ : ℝ) :
    Fin (edgeShell code m δ).card → Mat (p - 1) 1 := fun i =>
  let R := code ((edgeShell code m δ).equivFin.symm i)
  let r : Mat (p - 1) 1 := Matrix.of fun a _ => R ⟨a + 1, by omega⟩ 0
  (√((p : ℝ) - 1) / √(sqn r)) • r

/- `prop:plantedub` is stated and proved in `Limit/Planted.lean`. -/

end GaussianComparison.Limit
