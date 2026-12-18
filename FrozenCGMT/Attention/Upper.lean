/-
Paper IV, `sec:ub`: explicit upper bounds (`prop:explicit`), the linear-estimator bound (`lem:rotinv`,
`prop:linub`) and the unconditional phase statements (`cor:uncond`).

**Status: stub.** Every statement has proof `sorry`.

Formulation.
* *Almost surely* (`prop:explicit`): the data sets for different `j` live on one probability space `(Ω, ℙ)` through
  random variables `X j : Ω → Data` of law `dataLaw`, with any coupling.
* *Marchenko–Pastur law with ratio `γ` and unit mean* (`mpRatio`): the density
  `√((b − x)(x − a))/(2πγx)` on `[a, b]`, `a, b = (1 ∓ √γ)²`, plus an atom `(1 − 1/γ)₊` at `0`.
* *Spectral convergence* in `lem:rotinv` is stated through moments, `N⁻¹ tr Pᵏ → ∫ xᵏ dρ` in probability for every
  `k`; for `‖P‖ ≤ C` and compactly supported `ρ` this is equivalent to weak convergence in probability.
* *Conditional uniformity* in `lem:rotinv`: for every measurable choice `R(v) ∈ O(N)` fixing `v`, the joint law of
  `(v, a, ‖ξ‖, R(v)ξ)` equals that of `(v, a, ‖ξ‖, ξ)`.
* The phase statements (a)–(c) of `cor:uncond` are the general statement with
  `C = {|θ'| ≤ δ}`, `{|θ'| ≥ δ}`, `{|m| ≤ δ}`; they are stated separately.
-/
import FrozenCGMT.Attention.Potential

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Attention

open FrozenCGMT.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

/-- The fields of `prop:explicit`: `h_l = σ(az_{1l} + bz_{2l}) + π_l b`. -/
def hExpl (P : Params) (a b : ℝ) (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun l => P.σ * (a * z (0, l) + b * z (1, l)) + piS l * b

/-- `U(a,b) = E g(h,h*) + (λ/(2α))(a² + b²)`. -/
def Uexpl (P : Params) (α a b : ℝ) : ℝ :=
  ∫ z, gLoss P (hExpl P a b z) (hstar P z) ∂zLaw + P.lam / (2 * α) * (a ^ 2 + b ^ 2)

/-- **`prop:explicit`** (explicit upper bound). For every `(a,b)`, `limsup_d min_Q 𝓛_n(Q) ≤ U(a,b)` almost surely. -/
theorem prop_explicit (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {Ω : Type*} [MeasurableSpace Ω] (PP : Measure Ω) [IsProbabilityMeasure PP] (X : ∀ j, Ω → Data (n j) (d j))
    (hX : ∀ j, Measurable (X j) ∧ PP.map (X j) = dataLaw P.σ (n j) (d j)) (a b : ℝ) :
    ∀ᵐ ω ∂PP, ∀ ε > 0, ∀ᶠ j in atTop, minRisk P (u j) (Qs j) (X j ω) Set.univ ≤ Uexpl P α a b + ε := by
  sorry

/-- **`lem:rotinv`** (rotation-invariant matrices acting on an independent vector). For each `N`, `P_N` is a random
symmetric `N × N` matrix whose law is invariant under conjugation by `O(N)`, with `‖P_N‖ ≤ C` (as
`|⟨x, Px⟩| ≤ C|x|²`), whose moments converge in probability to those of a compactly supported law `ρ`; `v_N` is
independent of `P_N` with `|v|²/N → D_v² > 0` in probability. With `a = ⟨v, Pv⟩/|v|²` and `ξ = Pv − av` (so `ξ ⊥ v`):
`a → ∫x dρ`, `|ξ|²/N → D_v²(∫x² dρ − (∫x dρ)²)` in probability, and the direction of `ξ` is conditionally uniform
on `v^⊥` given `(v, a, |ξ|)`. -/
theorem lem_rotinv {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (PP : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (PP N)] (Pm : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ) (v : ∀ N, Ω N → (Fin N → ℝ))
    (hmeas : ∀ N, Measurable (Pm N) ∧ Measurable (v N)) (hsymm : ∀ N ω, (Pm N ω).IsSymm)
    (hinv : ∀ N, ∀ R ∈ Matrix.orthogonalGroup (Fin N) ℝ,
      (PP N).map (fun ω => R * Pm N ω * Rᵀ) = (PP N).map (Pm N))
    {C : ℝ} (hC : ∀ N ω x, |x ⬝ᵥ (Pm N ω *ᵥ x)| ≤ C * (x ⬝ᵥ x)) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : ∃ K, ρ (Set.Icc (-K) K)ᶜ = 0)
    (hmom : ∀ k : ℕ, ConvProb PP (fun N ω => ((N : ℝ))⁻¹ * ((Pm N ω) ^ k).trace) (∫ x, x ^ k ∂ρ))
    (hind : ∀ N, IndepFun (Pm N) (v N) (PP N)) {Dv : ℝ} (hDv : 0 < Dv)
    (hv : ConvProb PP (fun N ω => v N ω ⬝ᵥ v N ω / N) (Dv ^ 2)) :
    let a := fun N ω => v N ω ⬝ᵥ (Pm N ω *ᵥ v N ω) / (v N ω ⬝ᵥ v N ω)
    let ξ := fun N ω => Pm N ω *ᵥ v N ω - a N ω • v N ω
    (∀ N ω, ξ N ω ⬝ᵥ v N ω = 0) ∧
    ConvProb PP a (∫ x, x ∂ρ) ∧
    ConvProb PP (fun N ω => ξ N ω ⬝ᵥ ξ N ω / N) (Dv ^ 2 * ((∫ x, x ^ 2 ∂ρ) - (∫ x, x ∂ρ) ^ 2)) ∧
    ∀ N (R : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ), Measurable R →
      (∀ y, R y ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧ R y *ᵥ y = y) →
      (PP N).map (fun ω => (v N ω, a N ω, √(ξ N ω ⬝ᵥ ξ N ω), R (v N ω) *ᵥ ξ N ω)) =
        (PP N).map (fun ω => (v N ω, a N ω, √(ξ N ω ⬝ᵥ ξ N ω), ξ N ω)) := by
  sorry

/-- The Marchenko–Pastur law with ratio `γ` and unit mean. -/
def mpRatio (γ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (if (1 - √γ) ^ 2 < x ∧ x < (1 + √γ) ^ 2 then
    √(((1 + √γ) ^ 2 - x) * (x - (1 - √γ) ^ 2)) / (2 * π * γ * x) else 0)) +
  ENNReal.ofReal (max (1 - 1 / γ) 0) • Measure.dirac 0

/-- `m₁ = γ ∫ ν/(ν + c) dμ_γ`. -/
def mp1 (γ c : ℝ) : ℝ := γ * ∫ ν, ν / (ν + c) ∂mpRatio γ

/-- `m₂ = γ ∫ ν²/(ν + c)² dμ_γ`. -/
def mp2 (γ c : ℝ) : ℝ := γ * ∫ ν, ν ^ 2 / (ν + c) ^ 2 ∂mpRatio γ

/-- `k = γ ∫ ν/(ν + c)² dμ_γ`. -/
def mpk (γ c : ℝ) : ℝ := γ * ∫ ν, ν / (ν + c) ^ 2 ∂mpRatio γ

/-- `κ_s(c) = (m₂ − m₁²)/m₁²`. -/
def kapS (γ c : ℝ) : ℝ := (mp2 γ c - mp1 γ c ^ 2) / mp1 γ c ^ 2

/-- `κ_Q(c) = k/m₁²`. -/
def kapQ (γ c : ℝ) : ℝ := mpk γ c / mp1 γ c ^ 2

/-- The law of `(z, Z)`, `Z ∼ N(0, I₂)` independent of `z`. -/
abbrev zZLaw : Measure ((Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ)) := zLaw.prod (gaussV (E := Fin 2) 1)

/-- `b_l(z) = σ(θ'z_{1l} + mz_{2l}) + π_l m`. -/
def bvec (P : Params) (th m : ℝ) (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ := hExpl P th m z

/-- `D² = ½ E|δ(z)|²`. -/
def D2 (δ : (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ := (1 / 2) * ∫ z, ∑ l, δ z l ^ 2 ∂zLaw

/-- `U_lin(θ',m,c,δ) = E g(b(z) + δ(z) + sZ, h*) + (λ/(2α))(θ'² + m² + Q_w/σ²)`, `s² = κ_s(c)D²`,
`Q_w = κ_Q(c)D²`, `γ = 1/(2α)`. -/
def Ulin (P : Params) (α th m c : ℝ) (δ : (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ :=
  let γ := 1 / (2 * α)
  let s := √(kapS γ c * D2 δ)
  let Qw := kapQ γ c * D2 δ
  ∫ zZ, gLoss P (fun l => bvec P th m zZ.1 l + δ zZ.1 l + s * zZ.2 l) (hstar P zZ.1) ∂zZLaw +
    P.lam / (2 * α) * (th ^ 2 + m ^ 2 + Qw / P.σ ^ 2)

/-- The admissible displacements: measurable with `E|δ(z)|² < ∞`. -/
def AdmDelta (δ : (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  Measurable δ ∧ Integrable (fun z => ∑ l, δ z l ^ 2) zLaw

/-- **`prop:linub`** (upper bound from a linear estimator). For `θ', m ∈ ℝ`, `c > 0` and admissible `δ`:
`ℙ(min_Q 𝓛_n(Q) ≤ U_lin + ε) → 1` for every `ε > 0`. -/
theorem prop_linub (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    (th m c : ℝ) (hc : 0 < c) {δ : (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)} (hδ : AdmDelta δ) :
    ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ Ulin P α th m c δ + ε} := by
  sorry

/-- `Ū(α) = inf U_lin` over `(θ', m, c > 0, δ)`. -/
def Ubar (P : Params) (α : ℝ) : ℝ :=
  sInf {v | ∃ th m c : ℝ, ∃ δ, 0 < c ∧ AdmDelta δ ∧ v = Ulin P α th m c δ}

/-- The near-minimisers avoid `C`: every `Q` with `𝓛_n(Q) ≤ min 𝓛_n + η` has overlaps outside `C`. -/
def AvoidC (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (C : Set (ℝ × ℝ)) (η : ℝ) : Set (Data n d) :=
  {x | ∀ Q, risk P u Qs x Q ≤ minRisk P u Qs x Set.univ + η → (thOv Qs Q, mOv u Q) ∉ C}

/-- **`cor:uncond`** (phase statements). `liminf E min 𝓛_n ≥ e_*`, `ℙ(min 𝓛_n ≤ Ū + ε) → 1`, and for every closed
`C` with `e_C > Ū` there is `η > 0` such that, with probability tending to one, every `Q` with
`𝓛_n(Q) ≤ min 𝓛_n + η` has overlaps outside `C`. -/
theorem cor_uncond (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs) :
    LiminfGe (fun j => ∫ x, minRisk P (u j) (Qs j) x Set.univ ∂dataLaw P.σ (n j) (d j)) (eStar P α) ∧
    (∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ Ubar P α + ε}) ∧
    ∀ C : Set (ℝ × ℝ), IsClosed C → C.Nonempty → Ubar P α < eC P α C →
      ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => AvoidC P (u j) (Qs j) C η := by
  sorry

/-- **`cor:uncond`** (a)–(c). For `δ > 0`:
(a) if `inf{e : |θ'| ≤ δ} > Ū`, near-minimisers have `|θ'(Q)| > δ`;
(b) if `inf{e : |θ'| ≥ δ} > Ū`, near-minimisers have `|θ'(Q)| < δ`;
(c) if `inf{e : |m| ≤ δ} > Ū`, near-minimisers have `|m(Q)| > δ`. -/
theorem cor_uncond_abc (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ}
    (hS : AttnSeq α n d u Qs) {δ : ℝ} (hδ : 0 < δ) :
    (Ubar P α < eC P α {x | |x.1| ≤ δ} → ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | ∀ Q, risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        δ < |thOv (Qs j) Q|}) ∧
    (Ubar P α < eC P α {x | δ ≤ |x.1|} → ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | ∀ Q, risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        |thOv (Qs j) Q| < δ}) ∧
    (Ubar P α < eC P α {x | |x.2| ≤ δ} → ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | ∀ Q, risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        δ < |mOv (u j) Q|}) := by
  sorry

end FrozenCGMT.Attention
