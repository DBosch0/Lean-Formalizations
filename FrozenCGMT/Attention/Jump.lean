/-
Paper IV, `sec:ub`: jumps of the unsmoothed proximal map (`lem:jump`) and the failure of two-time convergence for a
recursion with any schedule `τ_t, a_t → τ` (`prop:noconv`, `cor:noconv`).

**Status: stub.** Every statement has proof `sorry`.

Formulation.
* `aMax = ½ − ω + (ω/2)(A₁₁ + A₂₂)`; the paper's condition `Λ < σ² a_max` (equivalently `τ > 1/(2σ² a_max)`).
* `minSet P Λ h*` is the set of minimisers of `h ↦ g(h,h*) + Λ|h|²` (the proximal objective at `w = 0`).
* `lem:jump`(c) is stated in the `w`-plane with a unit vector `e`, its rotation `e⊥ = (−e₂, e₁)`, and a graph
  `x_e = f(x_⊥)`; "every minimiser" is `IsMinOn (proxObj P Λ w (hstar P z)) univ h`.
* `prop:noconv` (a) is `¬ TwoTimeConv` for every schedule `τ_t, a_t → τ`, plus `v_t > 0` (`vRes`); (b) is the
  stationary constant-step case (`IsSE` at every horizon, `sSched`, `τ_t = τ`, `a_0` free, `a_t = τ` for `t ≥ 1`;
  `D_t = 2(Q − K_{t,t−1})`).
* `cor:noconv` is `¬ HypConv` when every optimal `Λ` is below `σ² a_max`.
-/
import FrozenCGMT.Attention.Limit

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Attention

/-- `a_max = ½ − ω + (ω/2)(A₁₁ + A₂₂)`. -/
def aMax (P : Params) : ℝ := 1 / 2 - P.ω + P.ω / 2 * (P.A 0 0 + P.A 1 1)

/-- The minimisers of `h ↦ g(h,h*) + Λ|h|²`. -/
def minSet (P : Params) (Λ : ℝ) (hs : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {h | IsMinOn (fun h' => gLoss P h' hs + Λ * ∑ l, h' l ^ 2) Set.univ h}

/-- `⟨h, e⟩` on `ℝ²`. -/
def dot2 (h e : Fin 2 → ℝ) : ℝ := ∑ l, h l * e l

/-- The rotation `e⊥ = (−e₂, e₁)`. -/
def perp2 (e : Fin 2 → ℝ) : Fin 2 → ℝ := ![-e 1, e 0]

/-- **`lem:jump`** (a): for Lebesgue-a.e. `h*`, the minimiser set at `w = 0` is `{0}` or a pair `{h₀, −h₀}`, `h₀ ≠ 0`. -/
theorem lem_jump_a (P : Params) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∀ᵐ hs ∂(volume : Measure (Fin 2 → ℝ)),
      minSet P Λ hs = {0} ∨ ∃ h0 : Fin 2 → ℝ, h0 ≠ 0 ∧ minSet P Λ hs = {h0, -h0} := by
  sorry

/-- **`lem:jump`** (b): if `0 < Λ < σ² a_max`, the set of `h*` with `T₁₁ + T₂₂ > 1 + 2Λ/σ²` is open and non-empty, and
for a.e. such `h*` the minimiser set is a pair `{±h₀}` with `h₀ ≠ 0`. -/
theorem lem_jump_b (P : Params) {Λ : ℝ} (hΛ : 0 < Λ) (hΛm : Λ < P.σ ^ 2 * aMax P) :
    let S := {hs : Fin 2 → ℝ | 1 + 2 * Λ / P.σ ^ 2 < Tm P hs 0 0 + Tm P hs 1 1}
    IsOpen S ∧ S.Nonempty ∧
      ∀ᵐ hs ∂(volume : Measure (Fin 2 → ℝ)), hs ∈ S →
        ∃ h0 : Fin 2 → ℝ, h0 ≠ 0 ∧ minSet P Λ hs = {h0, -h0} := by
  sorry

/-- **`lem:jump`** (c): a jump across a Lipschitz graph near `w = 0`, uniformly on a set of `z` of positive probability
and uniformly in `Λ'` near `Λ`, with a direction `e` that does not depend on `Λ'`. Any Lipschitz constant `L ∈ (0,1]`. -/
theorem lem_jump_c (P : Params) {Λ : ℝ} (hΛ : 0 < Λ) (hΛm : Λ < P.σ ^ 2 * aMax P) (th m : ℝ)
    {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    ∃ η > 0, ∃ Z0 : Set (Fin 2 × Fin 2 → ℝ), MeasurableSet Z0 ∧ 0 < zLaw Z0 ∧
    ∃ J r B : ℝ, 0 < J ∧ 0 < r ∧ 0 < B ∧ ∀ z ∈ Z0,
      (∑ l, bvec P th m z l ^ 2) ≤ B ^ 2 ∧
      ∃ e : Fin 2 → ℝ, dot2 e e = 1 ∧ ∀ Λ', |Λ' - Λ| ≤ η → ∃ f : ℝ → ℝ, f 0 = 0 ∧
        LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc (-r) r) ∧ Set.MapsTo f (Set.Icc (-r) r) (Set.Icc (-r) r) ∧
        ∀ xe xp : ℝ, |xp| ≤ r → |xe| ≤ 2 * r →
          let w : Fin 2 → ℝ := fun l => xe * e l + xp * perp2 e l
          ∀ h, IsMinOn (proxObj P Λ' w (hstar P z)) Set.univ h →
            (f xp < xe → J / 2 ≤ dot2 h e) ∧ (xe < f xp → dot2 h e ≤ -(J / 2)) := by
  sorry

/-- **`lem:jump`** (d): for every `Λ' > 0` and `h*`, no measurable selection of minimisers has `ĥ(w) − w` a.e. constant. -/
theorem lem_jump_d (P : Params) {Λ' : ℝ} (hΛ : 0 < Λ') (hs : Fin 2 → ℝ) {hh : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hmeas : Measurable hh) (hmin : ∀ w, IsMinOn (proxObj P Λ' w hs) Set.univ (hh w)) :
    ¬ ∃ c : Fin 2 → ℝ, ∀ᵐ w ∂(volume : Measure (Fin 2 → ℝ)), hh w - w = c := by
  sorry

/-- `v_t = K_{t,t} − K_{t,t−1}² / K_{t−1,t−1}`: the per-coordinate variance of the part of `P^t` not proportional to `P^{t−1}`. -/
def vRes (K : ℕ → ℕ → ℝ) (t : ℕ) : ℝ := K t t - K t (t - 1) ^ 2 / K (t - 1) (t - 1)

/-- **`prop:noconv`** (a) (no two-time convergence, any schedule). Fix `θ', m` and `τ > 1/(2σ² a_max)`. For any measurable
selection `ĥ`, admissible `s₀`, and `τ_t, a_t > 0` with `τ_t, a_t → τ`, run the unsmoothed recursion with `K_{t,t} > 0`
(`t ≥ 1`). Then `v_t > 0` for all `t ≥ 2`, and the recursion does not converge in the two-time sense to any `Q > 0`. -/
theorem prop_noconv_a (P : Params) {α : ℝ} (hα : 0 < α) (th m τ : ℝ) (hτ : 1 / (2 * P.σ ^ 2 * aMax P) < τ)
    (haM : 0 < aMax P) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat)
    {s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)} (hs0 : AdmOut s0) {τs as : ℕ → ℝ}
    (hτs : ∀ t, 0 < τs t) (has : ∀ t, 0 < as t) (hτl : Tendsto τs atTop (𝓝 τ)) (hal : Tendsto as atTop (𝓝 τ))
    {K : ℕ → ℕ → ℝ} (hK : ∀ T, IsSE α T (Kfin K T) as (sSched P hhat th m s0 τs)) (hpos : ∀ t, 1 ≤ t → 0 < K t t) :
    (∀ t, 2 ≤ t → 0 < vRes K t) ∧ ∀ Q : ℝ, 0 < Q → ¬ TwoTimeConv P α th m hhat s0 τs as K Q := by
  sorry

/-- **`prop:noconv`** (b) (stationary constant step). Fix `θ', m` and `τ > 1/(2σ² a_max)`, let `Q > 0` solve
`Q = ατ²E|s^hard_τ(P;z)|²` (`P ∼ N(0, Q I₂)`), and run the recursion with `τ_t = τ`, `a_t = τ` for `t ≥ 1` and
`K_{1,1} = Q`. Then `K_{t,t} = Q` for `t ≥ 1`, and with `D_t = 2(Q − K_{t,t−1})` there are `c, D₀ > 0` with
`D_{t+1} ≥ c√D_t` whenever `D_t ≤ D₀` (`t ≥ 2`). -/
theorem prop_noconv_b (P : Params) {α : ℝ} (hα : 0 < α) (th m τ : ℝ) (hτ : 1 / (2 * P.σ ^ 2 * aMax P) < τ)
    (haM : 0 < aMax P) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat)
    {Q : ℝ} (hQ : 0 < Q)
    (hfix : Q = α * τ ^ 2 * ∫ ω, ∑ l, sHard P hhat th m τ ω.2 ω.1 l ^ 2 ∂zPLaw Q)
    {s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)} (hs0 : AdmOut s0) (a0 : ℝ)
    {K : ℕ → ℕ → ℝ}
    (hK : ∀ T, IsSE α T (Kfin K T) (fun t => if t = 0 then a0 else τ) (sSched P hhat th m s0 fun _ => τ))
    (hK11 : K 1 1 = Q) :
    (∀ t, 1 ≤ t → K t t = Q) ∧
    (∃ c D0 : ℝ, 0 < c ∧ 0 < D0 ∧ ∀ t, 2 ≤ t → 2 * (Q - K t (t - 1)) ≤ D0 →
      c * √(2 * (Q - K t (t - 1))) ≤ 2 * (Q - K (t + 1) t)) := by
  sorry

/-- **`cor:noconv`** (`hyp:conv` fails). If every optimal `Λ` of the inner infimum at `(θ'⋆, m⋆, Q_{w⋆})` satisfies
`Λ < σ² a_max`, then `hyp:conv` does not hold there. (The paper's numerics give `Λ⋆ ≤ 0.081 < 0.095`.) -/
theorem cor_noconv (P : Params) {α : ℝ} (hα : 0 < α) (th m Qw : ℝ) (haM : 0 < aMax P)
    (hsmall : ∀ β Λ : ℝ, 0 < Λ →
      IsLeast ((fun L => eBracket P α th m Qw β L) '' Set.Ioi 0) (eBracket P α th m Qw β Λ) →
        Λ < P.σ ^ 2 * aMax P) :
    ¬ HypConv P α th m Qw := by
  sorry

end FrozenCGMT.Attention
