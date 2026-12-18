/-
Paper IV, `sec:limit`: the branch hypothesis (`hyp:branch`), two-time convergence at the minimiser (`hyp:conv`) and the
limit (`thm:limit`).

**Status: stub.** Every statement has proof `sorry`.

`hyp:branch` and `hyp:conv` are hypotheses of the paper (checked numerically there; `hyp:conv` holds on the semantic
branch at `α ≥ 1.5` and fails on the positional branch). They are the definitions `HypBranch` and `HypConv`, not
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

/-- **`thm:limit`** (a). Under `hyp:conv`, `min_Q 𝓛_n(Q) → e_*` in probability. -/
theorem thm_limit_a (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {th m Qw : ℝ} (hconv : HypConv P α th m Qw) :
    ConvProb (fun j => dataLaw P.σ (n j) (d j)) (fun j x => minRisk P (u j) (Qs j) x Set.univ) (eStar P α) := by
  sorry

/-- **`thm:limit`** (the limit and the transition). Assume `hyp:conv` and `hyp:branch` at `(θ'⋆, m⋆, Q_{w⋆})`. Then
(a) `min_Q 𝓛_n(Q) → e_*` in probability; (b) for every `δ > 0` there is `η > 0` such that, with probability tending
to one, every `Q` with `𝓛_n(Q) ≤ e_* + η` has `(|θ'(Q)|, |m(Q)|)` within `δ` of `(|θ'⋆|, |m⋆|)`; (c) the minimiser
is positional (`θ'⋆ = 0`) when `e_pos < e_sem` and semantic (`m⋆ = 0`) when `e_sem < e_pos`. -/
theorem thm_limit (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {th m Qw : ℝ} (hconv : HypConv P α th m Qw) (hhyp : HypBranch P α th m Qw) :
    ConvProb (fun j => dataLaw P.σ (n j) (d j)) (fun j x => minRisk P (u j) (Qs j) x Set.univ) (eStar P α) ∧
    (∀ δ > 0, ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q,
      risk P (u j) (Qs j) x Q ≤ eStar P α + η →
        abs (|thOv (Qs j) Q| - |th|) ≤ δ ∧ abs (|mOv (u j) Q| - |m|) ≤ δ}) ∧
    (ePos P α < eSem P α → th = 0) ∧ (eSem P α < ePos P α → m = 0) := by
  sorry

/-- The value set of `prop:ampub`: `U_amp` over all `θ', m`, `T ≥ 1`, coefficients `a_t`, admissible output maps `s_t`
(`t < T`) and the corresponding state-evolution arrays `K`. -/
def UampSet (P : Params) (α : ℝ) : Set ℝ :=
  {v | ∃ th m : ℝ, ∃ T : ℕ, ∃ hT : 0 < T, ∃ a : ℕ → ℝ, ∃ s : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ),
    (∀ t < T, AdmOut (s t)) ∧ ∃ K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ, IsSE α T K a s ∧ v = Uamp P α th m T hT K a s}

/-- The paper's `Ū(α) = min(inf U_lin, inf U_amp)` (`Ubar` of `Upper.lean` is the first term only). -/
def UbarFull (P : Params) (α : ℝ) : ℝ := min (Ubar P α) (sInf (UampSet P α))

/-- **`cor:uncond`** with the paper's `Ū = min(inf U_lin, inf U_amp)` (uses `prop:ampub` besides `prop:linub`):
`ℙ(min 𝓛_n ≤ Ū + ε) → 1`, and every closed nonempty `C` with `e_C > Ū` is avoided by the near-minimisers. -/
theorem cor_uncond_full (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs) :
    (∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ UbarFull P α + ε}) ∧
    ∀ C : Set (ℝ × ℝ), IsClosed C → C.Nonempty → UbarFull P α < eC P α C →
      ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => AvoidC P (u j) (Qs j) C η := by
  sorry

/-- **`cor:localise`** (localisation without `hyp:branch`), positional form. If the restricted infima of `e` over
`{|θ'| ≥ δ'}`, `{|m| ≤ m₀ − δ}` and `{|m| ≥ m₀ + δ}` all exceed `Ū`, then there is `η > 0` such that, with probability
tending to one, every `Q` with `𝓛_n(Q) ≤ min 𝓛_n + η` has `|θ'(Q)| < δ'` and `||m(Q)| − m₀| < δ`. (Applied in the
paper at `α ≤ 1` with `m₀` the positional branch optimum; that the three inequalities hold there is numerical.) -/
theorem cor_localise_pos (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {m0 δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (h1 : UbarFull P α < eC P α {x | δ' ≤ |x.1|}) (h2 : UbarFull P α < eC P α {x | |x.2| ≤ m0 - δ})
    (h3 : UbarFull P α < eC P α {x | m0 + δ ≤ |x.2|}) :
    ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q,
      risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        |thOv (Qs j) Q| < δ' ∧ |(|mOv (u j) Q| - m0)| < δ} := by
  sorry

/-- **`cor:localise`**, semantic form: the same with the roles of `θ'` and `m` exchanged (`|m(Q)| < δ'` and
`||θ'(Q)| − θ'₀| < δ`). Applied in the paper at `α ≥ 1.5` with `θ'₀` the semantic branch optimum. -/
theorem cor_localise_sem (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {th0 δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (h1 : UbarFull P α < eC P α {x | δ' ≤ |x.2|}) (h2 : UbarFull P α < eC P α {x | |x.1| ≤ th0 - δ})
    (h3 : UbarFull P α < eC P α {x | th0 + δ ≤ |x.1|}) :
    ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q,
      risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        |mOv (u j) Q| < δ' ∧ |(|thOv (Qs j) Q| - th0)| < δ} := by
  sorry

end FrozenCGMT.Attention
