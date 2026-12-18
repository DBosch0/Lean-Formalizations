/-
Paper IV, `sec:lb`: the Gordon potential (`def:potential`) and the lower bound (`thm:lb`).

**Status: stub.** The definitions are complete; `thm_lb` has proof `sorry`.

Formulation.
* `z = (z_{il})_{i,l ∈ {1,2}}` is standard Gaussian on `Fin 2 × Fin 2 → ℝ` (`z (0, l) = z_{1l}`,
  `z (1, l) = z_{2l}`).
* `min_h`, `max_β`, `inf_Λ` are `sInf`/`sSup` of ranges.
* `E min{𝓛_n(Q) : (θ'(Q), m(Q)) ∈ C}` is the integral of `minRisk` over the data. In Lean an infimum over the
  empty set is `0`, so `C` is asked to be non-empty; every `(θ', m)` is realised by some `Q` (take
  `Q = √d(θ'' e₁ + m e₂)` with `θ''` adjusted to the norm of `Q*`), so the restricted set of weights is not empty.
-/
import FrozenCGMT.Attention.Model

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Attention

/-- The law of `z`. -/
abbrev zLaw : Measure (Fin 2 × Fin 2 → ℝ) := gaussV (E := Fin 2 × Fin 2) 1

/-- `θ = σ²θ'`. -/
def thC (P : Params) (th : ℝ) : ℝ := P.σ ^ 2 * th

/-- `q = σ²(θ'² + m²) + Q_w`. -/
def qC (P : Params) (th m Qw : ℝ) : ℝ := P.σ ^ 2 * (th ^ 2 + m ^ 2) + Qw

/-- `h*_l = σ z_{1l}`. -/
def hstar (P : Params) (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ := fun l => P.σ * z (0, l)

/-- `w_l = π_l m + (θ/σ) z_{1l} + √(q − θ²/σ²) z_{2l}`. -/
def wvec (P : Params) (th m Qw : ℝ) (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ := fun l =>
  piS l * m + thC P th / P.σ * z (0, l) + √(qC P th m Qw - thC P th ^ 2 / P.σ ^ 2) * z (1, l)

/-- The Moreau envelope `M_Λ(θ',m,Q_w) = E min_{h∈ℝ²} [g(h,h*) + Λ|h − w|²]`. -/
def Menv (P : Params) (Λ th m Qw : ℝ) : ℝ :=
  ∫ z, sInf (Set.range fun h : Fin 2 → ℝ =>
    gLoss P h (hstar P z) + Λ * ∑ l, (h l - wvec P th m Qw z l) ^ 2) ∂zLaw

/-- **`def:potential`**: the Gordon potential
`e(θ',m,Q_w) = max_{β≥0} {−β√(2Q_w/α) + inf_{Λ>0} [β²/(2Λ) + M_Λ]} + (λ/(2α))(θ'² + m² + Q_w/σ²)`. -/
def ePot (P : Params) (α th m Qw : ℝ) : ℝ :=
  sSup ((fun β => -β * √(2 * Qw / α) +
      sInf ((fun Λ => β ^ 2 / (2 * Λ) + Menv P Λ th m Qw) '' Set.Ioi 0)) '' Set.Ici 0) +
    P.lam / (2 * α) * (th ^ 2 + m ^ 2 + Qw / P.σ ^ 2)

/-- `e_C = inf {e(θ',m,Q_w) : (θ',m) ∈ C, Q_w ≥ 0}`. -/
def eC (P : Params) (α : ℝ) (C : Set (ℝ × ℝ)) : ℝ :=
  sInf {v | ∃ th m Qw : ℝ, (th, m) ∈ C ∧ 0 ≤ Qw ∧ v = ePot P α th m Qw}

/-- `e_* = inf e`. -/
def eStar (P : Params) (α : ℝ) : ℝ := eC P α Set.univ

/-- **`thm:lb`** (lower bound). For every non-empty closed set `C ⊆ ℝ²` of overlaps,
`liminf_d E min{𝓛_n(Q) : (θ'(Q), m(Q)) ∈ C} ≥ inf{e(θ',m,Q_w) : (θ',m) ∈ C, Q_w ≥ 0}`; in particular
`liminf_d E min_Q 𝓛_n(Q) ≥ e_*`. -/
theorem thm_lb (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {C : Set (ℝ × ℝ)} (hC : IsClosed C) (hne : C.Nonempty) :
    FrozenCGMT.Limit.LiminfGe
      (fun j => ∫ x, minRisk P (u j) (Qs j) x (ovSet (u j) (Qs j) C) ∂dataLaw P.σ (n j) (d j)) (eC P α C) ∧
    FrozenCGMT.Limit.LiminfGe
      (fun j => ∫ x, minRisk P (u j) (Qs j) x Set.univ ∂dataLaw P.σ (n j) (d j)) (eStar P α) := by
  sorry

end FrozenCGMT.Attention
