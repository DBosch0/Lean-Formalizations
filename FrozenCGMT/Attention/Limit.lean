/-
Paper IV, `sec:limit`: the branch hypothesis (`hyp:branch`), two-time convergence at the minimiser (`hyp:conv`) and the
limit (`thm:limit`).

**Status: definitions.** The statements are proved, with no `sorry`: `thm_limit_a`, `thm_limit` in `LimitThm.lean`, and
`cor_uncond_full`, `cor_localise_pos`, `cor_localise_sem` in `Uncond.lean`.

`hyp:branch` and `hyp:conv` are hypotheses of the paper (`hyp:branch` is checked numerically there; `hyp:conv` fails
at every computed `α`, on both branches, by `cor_noconv`). They are the definitions `HypBranch` and `HypConv`, not
theorems. `thm:limit` (a) assumes `HypConv`; (b) and (c) assume both, at the same point `(θ'⋆, m⋆, Q_{w⋆})`.

`cor:localise` replaces `hyp:branch` in the localisation of `thm:limit` (b) at the computed `α`: it is `cor:uncond` with
`Ū = min(inf U_lin, inf U_amp)` (`UbarFull`, `cor_uncond_full`) applied to the three closed sets outside a box around the
branch optimum. The inequalities `e_C > Ū` are numerical in the paper and are hypotheses here.
-/
import FrozenCGMT.Attention.Amp

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Attention

open FrozenCGMT.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

/-- The positional branch value `e_pos = inf_{m, Q_w} e(0, m, Q_w)`. -/
def ePos (P : Params) (α : ℝ) : ℝ := eC P α {x | x.1 = 0}

/-- The semantic branch value `e_sem = inf_{θ', Q_w} e(θ', 0, Q_w)`. -/
def eSem (P : Params) (α : ℝ) : ℝ := eC P α {x | x.2 = 0}

/-- **`hyp:branch`** (the infimum lies on a branch), at the minimiser `(θ'⋆, m⋆, Q_{w⋆})`: `e_* = min(e_pos, e_sem)`,
`e(θ'⋆, m⋆, Q_{w⋆}) = e_*`, and every minimiser of `e` equals `(θ'⋆, m⋆, Q_{w⋆})` up to the signs of `θ'` and `m`. -/
def HypBranch (P : Params) (α th m Qw : ℝ) : Prop :=
  eStar P α = min (ePos P α) (eSem P α) ∧ 0 ≤ Qw ∧ ePot P α th m Qw = eStar P α ∧
    ∀ th' m' Qw' : ℝ, 0 ≤ Qw' → ePot P α th' m' Qw' = eStar P α → |th'| = |th| ∧ |m'| = |m| ∧ Qw' = Qw

/-- **`hyp:conv`** (two-time convergence at the minimiser). `e` attains `e_*` at `(θ'⋆, m⋆, Q_{w⋆})`, `Q_{w⋆} > 0`,
with optimal `(β⋆, Λ⋆)` (`β⋆ ≥ 0`, `Λ⋆ > 0`) at which `Φ` is stationary; and for a measurable selection `ĥ`, some
admissible `s₀` and some `τ_t, a_t > 0` tending to `τ⋆ = 1/(2Λ⋆)`, the unsmoothed recursion of `prop:amp` at
`(θ'⋆, m⋆)` converges in the two-time sense to `Q_{w⋆}`. By `cor_noconv` (`Attention/Jump.lean`) this fails
whenever `Λ⋆ < σ² a_max`, for every schedule, which covers every computed `α`. -/
def HypConv (P : Params) (α th m Qw : ℝ) : Prop :=
  ePot P α th m Qw = eStar P α ∧ 0 < Qw ∧
  ∃ β Λ : ℝ, 0 ≤ β ∧ 0 < Λ ∧
    IsGreatest ((fun b => sInf ((fun L => eBracket P α th m Qw b L) '' Set.Ioi 0)) '' Set.Ici 0)
      (eBracket P α th m Qw β Λ) ∧
    IsLeast ((fun L => eBracket P α th m Qw β L) '' Set.Ioi 0) (eBracket P α th m Qw β Λ) ∧
    HasFDerivAt (PhiFn P α th m) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) (β, Λ, Qw) ∧
    ∃ hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ), ProxSel P hhat ∧
    ∃ s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ), AdmOut s0 ∧
    ∃ τs as : ℕ → ℝ, (∀ t, 0 < τs t) ∧ (∀ t, 0 < as t) ∧
      Tendsto τs atTop (𝓝 (1 / (2 * Λ))) ∧ Tendsto as atTop (𝓝 (1 / (2 * Λ))) ∧
      ∃ K : ℕ → ℕ → ℝ, TwoTimeConv P α th m hhat s0 τs as K Qw

/-- The value set of `prop:ampub`: `U_amp` over all `θ', m`, `T ≥ 1`, coefficients `a_t`, admissible output maps `s_t`
(`t < T`) and the corresponding state-evolution arrays `K`. -/
def UampSet (P : Params) (α : ℝ) : Set ℝ :=
  {v | ∃ th m : ℝ, ∃ T : ℕ, ∃ hT : 0 < T, ∃ a : ℕ → ℝ, ∃ s : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ),
    (∀ t < T, AdmOut (s t)) ∧ ∃ K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ, IsSE α T K a s ∧ v = Uamp P α th m T hT K a s}

/-- The paper's `Ū(α) = min(inf U_lin, inf U_amp)` (`Ubar` of `Upper.lean` is the first term only). -/
def UbarFull (P : Params) (α : ℝ) : ℝ := min (Ubar P α) (sInf (UampSet P α))

end FrozenCGMT.Attention
