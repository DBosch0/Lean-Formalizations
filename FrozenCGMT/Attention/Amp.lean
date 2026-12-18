/-
Paper IV, `sec:ub` and `sec:limit`: the GAMP upper bound (`def:softprox`, `prop:ampub`), stationary points of the Gordon
bracket as fixed points of state evolution (`lem:se-fixed`), and achievability under two-time convergence (`prop:amp`).

**Status: stub.** Every statement has proof `sorry`.

Formulation.
* *State evolution.* The array `K` of `prop:ampub` is defined in the paper by a recursion in which `K_{t+1,·}` involves
  only `P⁰, …, Pᵗ`. Here `K` is any matrix satisfying the recursion (`IsSE`); by induction on `t` there is exactly one.
  The law of `(z, P)` is `seLaw`: `z ∼ zLaw`, and, independently, the two coordinates of `(P⁰, …, P^T)` are independent
  centred Gaussian vectors of covariance `K` (`multivariateGaussian`). Output maps and step sizes are sequences
  indexed by `ℕ`; only `t < T` is used.
* *Measurable selection of the proximal map* (`lem:se-fixed`, `prop:amp`): a measurable `hhat` with
  `hhat Λ w h*` a minimiser of `h ↦ g(h,h*) + Λ|h − w|²`, for every `Λ > 0`. A minimiser exists since `g` is continuous
  and bounded.
* *The infinite recursion* of `prop:amp` is a function `K : ℕ → ℕ → ℝ` whose restriction to `{0,…,T}²` satisfies
  `IsSE` for every `T`.
* `lem:se-fixed`: `Φ(β,Λ,Q)` is `PhiFn`; stationarity is `HasFDerivAt Φ 0`. The paper's identification of
  `(eq:se-fixed)` with the state-evolution fixed point (with `τ_r = −Q/(αE⟨s,P⟩)`) is the last conjunct.
-/
import FrozenCGMT.Attention.Upper
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Attention

open FrozenCGMT.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

/-- `e` as a function of `(θ', m, Q_w)`. -/
def ePot3 (P : Params) (α : ℝ) (v : ℝ × ℝ × ℝ) : ℝ := ePot P α v.1 v.2.1 v.2.2

/-- The bracket of `eq:potential` at `(β, Λ)`: `−β√(2Q_w/α) + β²/(2Λ) + M_Λ`. -/
def eBracket (P : Params) (α th m Qw β Λ : ℝ) : ℝ := -β * √(2 * Qw / α) + β ^ 2 / (2 * Λ) + Menv P Λ th m Qw

/-- The ridge term `(λ/(2α))(θ'² + m² + Q/σ²)`. -/
def ridgeT (P : Params) (α th m Q : ℝ) : ℝ := P.lam / (2 * α) * (th ^ 2 + m ^ 2 + Q / P.σ ^ 2)

/-- `Φ(β,Λ,Q)` of `sec:limit`: the bracket plus the ridge term, at fixed `(θ', m)`. -/
def PhiFn (P : Params) (α th m : ℝ) (v : ℝ × ℝ × ℝ) : ℝ :=
  eBracket P α th m v.2.2 v.1 v.2.1 + ridgeT P α th m v.2.2

/-- The objective of the proximal map: `h ↦ g(h,h*) + Λ|h − w|²`. -/
def proxObj (P : Params) (Λ : ℝ) (w hs : Fin 2 → ℝ) (h : Fin 2 → ℝ) : ℝ :=
  gLoss P h hs + Λ * ∑ l, (h l - w l) ^ 2

/-- A measurable selection of minimisers of the proximal objective, for every `Λ > 0`. -/
structure ProxSel (P : Params) (hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop where
  meas : ∀ Λ, Measurable fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) => hhat Λ y.1 y.2
  isMin : ∀ Λ > 0, ∀ w hs, IsMinOn (proxObj P Λ w hs) Set.univ (hhat Λ w hs)

/-! ### `def:softprox` -/

/-- The unnormalised Gibbs density of `μ_p`: `exp(−β[g(b(z) + h, h*(z)) + |h − p|²/(2τ)])`. -/
def gibbsD (P : Params) (th m β τ : ℝ) (p : Fin 2 → ℝ) (z : Fin 2 × Fin 2 → ℝ) (h : Fin 2 → ℝ) : ℝ :=
  exp (-β * (gLoss P (fun l => bvec P th m z l + h l) (hstar P z) + (∑ l, (h l - p l) ^ 2) / (2 * τ)))

/-- **`def:softprox`**: `F_τ(p;z) = ∫ h μ_p(dh)`. -/
def softF (P : Params) (th m β τ : ℝ) (p : Fin 2 → ℝ) (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ := fun l =>
  (∫ h, h l * gibbsD P th m β τ p z h) / ∫ h, gibbsD P th m β τ p z h

/-- **`def:softprox`**: `s_τ(p;z) = (F_τ(p;z) − p)/τ`. -/
def softProx (P : Params) (th m β τ : ℝ) (p : Fin 2 → ℝ) (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun l => (softF P th m β τ p z l - p l) / τ

/-! ### State evolution -/

/-- The law of `(z, P)`: `z` standard on `ℝ⁴`, and the two coordinates of `(P⁰,…,P^T)` independent `N(0, K)`. -/
def seLaw (T : ℕ) (K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) :
    Measure ((Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1)))) :=
  zLaw.prod (Measure.pi fun _ => multivariateGaussian 0 K)

/-- `Pᵗ ∈ ℝ²`. -/
def Pat {T : ℕ} (Pv : Fin 2 → EuclideanSpace ℝ (Fin (T + 1))) (t : Fin (T + 1)) : Fin 2 → ℝ := fun l => Pv l t

/-- `K` satisfies the state-evolution recursion of `prop:ampub` up to time `T`: `K_{0,r} = K_{t,0} = 0` and
`K_{t+1,r+1} = α a_t a_r E⟨s_t(Pᵗ;z), s_r(Pʳ;z)⟩` for `t, r < T`. -/
def IsSE (α : ℝ) (T : ℕ) (K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) (a : ℕ → ℝ)
    (s : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  (∀ t, K 0 t = 0 ∧ K t 0 = 0) ∧
  ∀ t r : Fin T, K t.succ r.succ = α * a t * a r *
    ∫ ω, ∑ l, s t (Pat ω.2 t.castSucc) ω.1 l * s r (Pat ω.2 r.castSucc) ω.1 l ∂seLaw T K

/-- Admissible output maps: jointly measurable, bounded, Lipschitz in the first argument uniformly in the second. -/
def AdmOut (s : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => s q.1 q.2) ∧
  (∃ B, ∀ p z l, |s p z l| ≤ B) ∧ ∃ Lc, ∀ z, LipschitzWith Lc fun p => s p z

/-- `U_amp = E g(b(z) + P^T + a_{T−1} s_{T−1}(P^{T−1};z), h*(z)) + (λ/(2α))(θ'² + m² + K_{T,T}/σ²)`. -/
def Uamp (P : Params) (α th m : ℝ) (T : ℕ) (hT : 0 < T) (K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ)
    (a : ℕ → ℝ) (s : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ :=
  (∫ ω, gLoss P (fun l => bvec P th m ω.1 l + Pat ω.2 (Fin.last T) l +
      a (T - 1) * s (T - 1) (Pat ω.2 ⟨T - 1, by omega⟩) ω.1 l) (hstar P ω.1) ∂seLaw T K) +
    ridgeT P α th m (K (Fin.last T) (Fin.last T))

/-- **`prop:ampub`** (upper bound from finitely many GAMP steps). For `θ', m`, `T ≥ 1`, coefficients `a_t` and
admissible output maps `s_t` (`t < T`), with `K` the state-evolution array:
`ℙ(min_Q 𝓛_n(Q) ≤ U_amp + ε) → 1` for every `ε > 0`. -/
theorem prop_ampub (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    (th m : ℝ) (T : ℕ) (hT : 0 < T) (a : ℕ → ℝ) (s : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hs : ∀ t < T, AdmOut (s t)) (K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) (hK : IsSE α T K a s) :
    ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ Uamp P α th m T hT K a s + ε} := by
  sorry

/-- The smoothed maps of `def:softprox` are admissible for `β, τ > 0` (`app:ampub`, Step 1). -/
theorem softProx_adm (P : Params) (th m β τ : ℝ) (hβ : 0 < β) (hτ : 0 < τ) :
    AdmOut (softProx P th m β τ) := by
  sorry

/-! ### `lem:se-fixed` -/

/-- The law of `(z, P)` with `P ∼ N(0, Q I₂)` independent of `z`. -/
def zPLaw (Q : ℝ) : Measure ((Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ)) := zLaw.prod (gaussV (E := Fin 2) Q.toNNReal)

/-- `w = b(z) + P`. -/
def wOf (P : Params) (th m : ℝ) (ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  fun l => bvec P th m ω.1 l + ω.2 l

/-- The unsmoothed output map `s^hard_τ(p;z) = (ĥ_{1/(2τ)}(b(z) + p, h*(z)) − b(z) − p)/τ`. -/
def sHard (P : Params) (hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (th m τ : ℝ) (p : Fin 2 → ℝ)
    (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun l => (hhat (1 / (2 * τ)) (fun l' => bvec P th m z l' + p l') (hstar P z) l - bvec P th m z l - p l) / τ

/-- **`lem:se-fixed`** (fixed points of state evolution are stationary points of `e`). Fix `θ', m`, `Q, τ > 0`,
`Λ = 1/(2τ)`, `κ = λ/σ²`, and a measurable selection `ĥ`. Then (i) the minimiser `ĥ(w, h*)` is a.s. unique;
(ii) `Φ` is differentiable at `(β, Λ, Q)` for every `β`; (iii) with `β = Λ√(2Q/α)`, `∇Φ = 0` iff
`Q = αE|ĥ − w|²` and `αE⟨w − ĥ, P⟩ = Q(1 − κτ)`; (iv) these equations are the GAMP state-evolution fixed-point
equations `Q = ατ²E|s^hard_τ|²`, `τ = τ_r/(1 + κτ_r)`, `τ_r = −Q/(αE⟨s^hard_τ, P⟩)`; (v) at such a point
`Φ = E g(ĥ, h*) + (λ/(2α))(θ'² + m² + Q/σ²)`. -/
theorem lem_se_fixed (P : Params) {α : ℝ} (hα : 0 < α) (th m Q τ : ℝ) (hQ : 0 < Q) (hτ : 0 < τ)
    {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat) :
    let Λ := 1 / (2 * τ)
    let κ := P.lam / P.σ ^ 2
    let hh := fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => hhat Λ (wOf P th m ω) (hstar P ω.1)
    let eq1 := Q = α * ∫ ω, ∑ l, (hh ω l - wOf P th m ω l) ^ 2 ∂zPLaw Q
    let eq2 := α * (∫ ω, ∑ l, (wOf P th m ω l - hh ω l) * ω.2 l ∂zPLaw Q) = Q * (1 - κ * τ)
    let β := Λ * √(2 * Q / α)
    (∀ᵐ ω ∂zPLaw Q, ∀ h, IsMinOn (proxObj P Λ (wOf P th m ω) (hstar P ω.1)) Set.univ h → h = hh ω) ∧
    (∀ b, DifferentiableAt ℝ (PhiFn P α th m) (b, Λ, Q)) ∧
    (HasFDerivAt (PhiFn P α th m) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) (β, Λ, Q) ↔ eq1 ∧ eq2) ∧
    (eq1 ∧ eq2 ↔
      Q = α * τ ^ 2 * (∫ ω, ∑ l, sHard P hhat th m τ ω.2 ω.1 l ^ 2 ∂zPLaw Q) ∧
      let τr := -Q / (α * ∫ ω, ∑ l, sHard P hhat th m τ ω.2 ω.1 l * ω.2 l ∂zPLaw Q)
      τ = τr / (1 + κ * τr)) ∧
    (eq1 ∧ eq2 → PhiFn P α th m (β, Λ, Q) = (∫ ω, gLoss P (hh ω) (hstar P ω.1) ∂zPLaw Q) + ridgeT P α th m Q) := by
  sorry

/-! ### `prop:amp` -/

/-- The restriction of `K : ℕ → ℕ → ℝ` to `{0,…,T}²`. -/
def Kfin (K : ℕ → ℕ → ℝ) (T : ℕ) : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ := fun i j => K i j

/-- The unsmoothed recursion of `prop:amp`: output map `s₀` at `t = 0` and `s^hard_{τ_t}` for `t ≥ 1`. -/
def sSched (P : Params) (hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (th m : ℝ)
    (s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) (τs : ℕ → ℝ) :
    ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)
  | 0 => s0
  | t + 1 => sHard P hhat th m (τs (t + 1))

/-- Two-time convergence of the unsmoothed recursion: `K` solves it at every horizon, `K_{t,t} > 0` for `t ≥ 1`,
and `K_{t,t}, K_{t,t−1} → Q`. -/
def TwoTimeConv (P : Params) (α th m : ℝ) (hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) (τs as : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (Q : ℝ) : Prop :=
  (∀ T, IsSE α T (Kfin K T) as (sSched P hhat th m s0 τs)) ∧ (∀ t, 1 ≤ t → 0 < K t t) ∧
  Tendsto (fun t => K t t) atTop (𝓝 Q) ∧ Tendsto (fun t => K (t + 1) t) atTop (𝓝 Q)

/-- **`prop:amp`** (achievability). Fix `θ', m`, `τ > 0`, a bounded Lipschitz `s₀`, and `τ_t, a_t > 0` with
`τ_t, a_t → τ`. If the unsmoothed recursion converges in the two-time sense to `Q > 0`, then, with
`Λ = 1/(2τ)`, `limsup_d min_Q 𝓛_n(Q) ≤ E g(ĥ_Λ(w,h*), h*) + (λ/(2α))(θ'² + m² + Q/σ²)` in probability, and `(Q, τ)`
satisfies the first equation of `eq:se-fixed`. -/
theorem prop_amp (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    (th m τ : ℝ) (hτ : 0 < τ) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat)
    {s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)} (hs0 : AdmOut s0) {τs as : ℕ → ℝ}
    (hτs : ∀ t, 0 < τs t) (has : ∀ t, 0 < as t) (hτl : Tendsto τs atTop (𝓝 τ)) (hal : Tendsto as atTop (𝓝 τ))
    {K : ℕ → ℕ → ℝ} {Q : ℝ} (hQ : 0 < Q) (hconv : TwoTimeConv P α th m hhat s0 τs as K Q) :
    let Λ := 1 / (2 * τ)
    let hh := fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => hhat Λ (wOf P th m ω) (hstar P ω.1)
    (∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤
      (∫ ω, gLoss P (hh ω) (hstar P ω.1) ∂zPLaw Q) + ridgeT P α th m Q + ε}) ∧
    Q = α * ∫ ω, ∑ l, (hh ω l - wOf P th m ω l) ^ 2 ∂zPLaw Q := by
  sorry

end FrozenCGMT.Attention
