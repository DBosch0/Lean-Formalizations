/-
Paper IV, `sec:limit`: the branch hypothesis (`hyp:branch`), two-time convergence at the minimiser (`hyp:conv`) and the
limit (`thm:limit`).

**Status: definitions.** The statements are proved, with no `sorry`: `thm_limit_a`, `thm_limit` in `LimitThm.lean`, and
`cor_uncond_full`, `cor_localise_pos`, `cor_localise_sem` in `Uncond.lean`.

The branch and dynamical conditions are model hypotheses. Sampled optima do not certify them.

`cor:localise` replaces `hyp:branch` in the localisation of `thm:limit` (b) at the computed `α`: it is `cor:uncond` with
`Ū = min(inf U_lin, inf U_amp)` (`UbarFull`, `cor_uncond_full`) applied to the three closed sets outside a box around the
branch optimum. The inequalities `e_C > Ū` are numerical in the paper and are hypotheses here.
-/
import GaussianComparison.Attention.Amp

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

/-- The positional branch value `e_pos = inf_{m, Q_w} e(0, m, Q_w)`. -/
def ePos (P : Params) (α : ℝ) : ℝ := eC P α {x | x.1 = 0}

/-- The semantic branch value `e_sem = inf_{θ', Q_w} e(θ', 0, Q_w)`. -/
def eSem (P : Params) (α : ℝ) : ℝ := eC P α {x | x.2 = 0}

/-- All potential minimisers have the same absolute overlaps. -/
def ProjectedUnique (P : Params) (α th m : ℝ) : Prop :=
  ∀ a b q : ℝ, 0 ≤ q → ePot P α a b q = eStar P α → |a| = |th| ∧ |b| = |m|

def HypBranch (P : Params) (α th m : ℝ) : Prop :=
  eStar P α = min (ePos P α) (eSem P α) ∧ ProjectedUnique P α th m

/-- Two-time convergence with a bracket certificate. -/
def HypConv (P : Params) (α th m Qw : ℝ) : Prop :=
  0 < Qw ∧ ∃ β Λ : ℝ, 0 ≤ β ∧ 0 < Λ ∧ PhiFn P α th m (β, Λ, Qw) ≤ eStar P α ∧
    ∃ hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ), ProxSel P hhat ∧
    ∃ s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ), AdmOut s0 ∧
    ∃ τs as : ℕ → ℝ, (∀ t, 0 < τs t) ∧ (∀ t, 0 < as t) ∧
      Tendsto τs atTop (𝓝 (1 / (2 * Λ))) ∧ Tendsto as atTop (𝓝 (1 / (2 * Λ))) ∧
      ∃ K : ℕ → ℕ → ℝ, TwoTimeConv P α th m hhat s0 τs as K Qw

/-- The value set of `prop:ampub`: `U_amp` over all `θ', m`, `T ≥ 1`, coefficients `a_t`, bounded measurable output maps `s_t`
(`t < T`) and the corresponding state-evolution arrays `K`. -/
def UampSet (P : Params) (α : ℝ) : Set ℝ :=
  {v | ∃ th m : ℝ, ∃ T : ℕ, ∃ hT : 0 < T, ∃ a : ℕ → ℝ, ∃ s : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ),
    (∀ t < T, Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => s t q.1 q.2) ∧
      ∃ B, ∀ p z l, |s t p z l| ≤ B) ∧ ∃ K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ, IsSE α T K a s ∧ v = Uamp P α th m T hT K a s}

/-- The paper's `Ū(α) = min(inf U_lin, inf U_amp)` (`Ubar` of `Upper.lean` is the first term only). -/
def UbarFull (P : Params) (α : ℝ) : ℝ := min (Ubar P α) (sInf (UampSet P α))

end GaussianComparison.Attention
