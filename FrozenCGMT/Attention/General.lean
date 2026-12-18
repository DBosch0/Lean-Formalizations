/-
Paper IV, `sec:general`: attention layers with `k` columns (`def:general`), the matrix Gordon potential
(`def:potentialk`), the lower bound `thm:lbk`, and the `k`-column upper bounds (`lem:rotinvk`, `prop:linubk`,
`def:softproxk`, `prop:ampubk`).

**Status: stub.** The definitions are complete; every statement has proof `sorry`. `thm_lbk` assumes Panchenko's
synchronization theorem (`SyncFact`), as in the paper.

Formulation.
* *Model* (`GenModel`): `L` tokens, `k` trainable columns, `k*` teacher columns, `s` fixed directions. The loss
  `g : ℝ^{L×k} × ℝ^{L×k*} → [0, G]` is measurable and satisfies `eq:glip` (`glip`).
* *Directions.* `E_j ∈ ℝ^{d×s}` has orthonormal columns; the teacher is `W* = √d E Θ*`, so its columns lie in the span
  of `E` and `E^⊤W*/√d = Θ*`. Hence `H*_l = x_l^⊤W*/√d = x_l^⊤EΘ*`. The positional encodings are `p_l = √d E a_l`.
* *Fields* (`fieldsK`): `H = XW/√d + (rows a_l^⊤E^⊤W)`. Overlaps `Θ(W) = E^⊤W/√d`.
* `thm:lbk` is stated for each `Ξ ≻ 0` (`∀ Ξ`), which is equivalent to the paper's `sup_Ξ` and avoids `sSup` of a
  possibly unbounded set. The inner infimum is bounded below (`M ≥ 0`, and the ridge term grows faster than the
  square-root term), so `sInf` is the true infimum. `C` is non-empty.
* *State evolution with `k` columns* (`IsSEk`): blocks `K_{t,r} ∈ ℝ^{k×k}`; the rows `l ≤ L` of `(P⁰,…,P^T)` are
  i.i.d. centred Gaussian on `ℝ^{(T+1)×k}` with covariance `((t,a),(r,b)) ↦ (K_{t,r})_{ab}` (`multivariateGaussian`).
* *Regularity of `s_t`* (`AdmOutK`): bounded, and `C¹` in the first argument with Jacobian bounded uniformly in both,
  written on `Fin L → Fin k → ℝ` (sup norm), where Mathlib has a normed structure.
* `lem:rotinvk`: convergence in probability entrywise; conditional uniformity of the frame `Ξ(Ξ^⊤Ξ)^{-1/2}` given
  `(V, A, Ξ^⊤Ξ)` is written, as in `lem_rotinv`, as invariance of the joint law of `(V, A, Ξ^⊤Ξ, Ξ)` under every
  measurable rotation `R(V)` that fixes the columns of `V`.
-/
import FrozenCGMT.Attention.Amp
import FrozenCGMT.Attention.OffShellU

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Attention

open FrozenCGMT.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

/-! ### `def:general` -/

/-- **`def:general`** (attention layers with `k` columns): the fixed data of the model. -/
structure GenModel where
  L : ℕ
  k : ℕ
  ks : ℕ
  s : ℕ
  σ : ℝ
  lam : ℝ
  G : ℝ
  Kc : ℝ
  hσ : 0 < σ
  hlam : 0 < lam
  /-- the positional coefficients `a_l ∈ ℝ^s` -/
  a : Fin L → Fin s → ℝ
  /-- the teacher overlaps `Θ* ∈ ℝ^{s×k*}` -/
  ThS : Matrix (Fin s) (Fin ks) ℝ
  g : Matrix (Fin L) (Fin k) ℝ → Matrix (Fin L) (Fin ks) ℝ → ℝ
  gmeas : Measurable fun q : Matrix (Fin L) (Fin k) ℝ × Matrix (Fin L) (Fin ks) ℝ => g q.1 q.2
  gbd : ∀ H Hs, 0 ≤ g H Hs ∧ g H Hs ≤ G
  /-- `eq:glip` -/
  glip : ∀ H H' Hs, |g H Hs - g H' Hs| ≤ Kc * (1 + √(fro2 H) + √(fro2 H')) * √(fro2 (H - H'))

variable (M : GenModel)

/-- A data set: `n` samples of `L` tokens in `ℝ^d`. -/
abbrev DataK (n d : ℕ) := Fin n → Matrix (Fin M.L) (Fin d) ℝ

/-- All token entries i.i.d. `N(0, σ²)`. -/
def dataLawK (n d : ℕ) : Measure (DataK M n d) :=
  Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 (Real.toNNReal (M.σ ^ 2))

/-- The fields `H_l = (x_l + √d E a_l)^⊤W/√d`. -/
def fieldsK {d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) (W : Matrix (Fin d) (Fin M.k) ℝ)
    (x : Matrix (Fin M.L) (Fin d) ℝ) : Matrix (Fin M.L) (Fin M.k) ℝ :=
  (√(d : ℝ))⁻¹ • (x * W) + Matrix.of fun l c => ((E *ᵥ M.a l) ᵥ* W) c

/-- The teacher fields `H*_l = x_l^⊤W*/√d = x_l^⊤EΘ*`. -/
def tfieldsK {d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) (x : Matrix (Fin M.L) (Fin d) ℝ) :
    Matrix (Fin M.L) (Fin M.ks) ℝ := x * E * M.ThS

/-- The field form of the risk `𝓛̃_n(W) = n⁻¹[Σ_μ g(H_μ, H*_μ) + (λ/2)|W|_F²]`. -/
def riskK {n d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) (x : DataK M n d) (W : Matrix (Fin d) (Fin M.k) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ μ, M.g (fieldsK M E W (x μ)) (tfieldsK M E (x μ)) + M.lam / 2 * fro2 W)

/-- The overlaps `Θ(W) = E^⊤W/√d`. -/
def ThOvK {d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) (W : Matrix (Fin d) (Fin M.k) ℝ) : Matrix (Fin M.s) (Fin M.k) ℝ :=
  (√(d : ℝ))⁻¹ • (Eᵀ * W)

/-- `min 𝓛̃_n` over a set of weights. -/
def minRiskK {n d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) (x : DataK M n d) (S : Set (Matrix (Fin d) (Fin M.k) ℝ)) :
    ℝ := sInf (riskK M E x '' S)

/-- A sequence of problems: `n/d → α`, and `E_j` with orthonormal columns. -/
structure GenSeq (α : ℝ) (n d : ℕ → ℕ) (E : ∀ j, Matrix (Fin (d j)) (Fin M.s) ℝ) : Prop where
  sizes : Sizes α n d
  orth : ∀ j, (E j)ᵀ * E j = 1

/-! ### `def:potentialk` -/

/-- The law of `(z, ζ)`: `z_l ∈ ℝ^s`, `ζ_l ∈ ℝ^k`, all entries i.i.d. standard. -/
abbrev zkLaw : Measure ((Fin M.L × Fin M.s → ℝ) × (Fin M.L × Fin M.k → ℝ)) :=
  (gaussV (E := Fin M.L × Fin M.s) 1).prod (gaussV (E := Fin M.L × Fin M.k) 1)

/-- `C(z;Θ)`: rows `(σz_l + a_l)^⊤Θ`. -/
def Cz (z : Fin M.L × Fin M.s → ℝ) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) : Matrix (Fin M.L) (Fin M.k) ℝ :=
  Matrix.of fun l c => ∑ i, (M.σ * z (l, i) + M.a l i) * Θ i c

/-- `H*(z)`: rows `σz_l^⊤Θ*`. -/
def HsK (z : Fin M.L × Fin M.s → ℝ) : Matrix (Fin M.L) (Fin M.ks) ℝ :=
  Matrix.of fun l c => ∑ i, M.σ * z (l, i) * M.ThS i c

/-- `W̄_l = (σz_l + a_l)^⊤Θ + ζ_l Q_w^{1/2}`. -/
def Wbar (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (Qw : Matrix (Fin M.k) (Fin M.k) ℝ) (z : Fin M.L × Fin M.s → ℝ)
    (ζ : Fin M.L × Fin M.k → ℝ) : Matrix (Fin M.L) (Fin M.k) ℝ :=
  Cz M z Θ + Matrix.of (fun l b => ζ (l, b)) * CFC.sqrt Qw

/-- `M^{(k)}_Λ(Θ,Q_w) = E min_H [g(H,H*) + tr((H − W̄)Λ(H − W̄)^⊤)]`. -/
def MenvK (Λ : Matrix (Fin M.k) (Fin M.k) ℝ) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ)
    (Qw : Matrix (Fin M.k) (Fin M.k) ℝ) : ℝ :=
  ∫ zζ, sInf (Set.range fun H : Matrix (Fin M.L) (Fin M.k) ℝ =>
    M.g H (HsK M zζ.1) + trace ((H - Wbar M Θ Qw zζ.1 zζ.2) * Λ * (H - Wbar M Θ Qw zζ.1 zζ.2)ᵀ)) ∂zkLaw M

/-- **`def:potentialk`**: `e_k(Ξ;Θ,Q_w) = −√(L/α) tr((Q_w^{1/2}ΞQ_w^{1/2})^{1/2})
+ inf_{Λ≻0}[(L/4) tr(ΞΛ^{-1}) + M^{(k)}_Λ] + (λ/(2α))(|Θ|_F² + tr Q_w/σ²)`. -/
def ePotK (α : ℝ) (Ξ : Matrix (Fin M.k) (Fin M.k) ℝ) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ)
    (Qw : Matrix (Fin M.k) (Fin M.k) ℝ) : ℝ :=
  -√((M.L : ℝ) / α) * trace (CFC.sqrt (CFC.sqrt Qw * Ξ * CFC.sqrt Qw)) +
    sInf ((fun Λ => (M.L : ℝ) / 4 * trace (Ξ * Λ⁻¹) + MenvK M Λ Θ Qw) '' {Λ | Λ.PosDef}) +
    M.lam / (2 * α) * (fro2 Θ + trace Qw / M.σ ^ 2)

/-- `inf {e_k(Ξ;Θ,Q_w) : Θ ∈ C, Q_w ⪰ 0}`. -/
def eKC (α : ℝ) (Ξ : Matrix (Fin M.k) (Fin M.k) ℝ) (C : Set (Matrix (Fin M.s) (Fin M.k) ℝ)) : ℝ :=
  sInf {v | ∃ Θ Qw, Θ ∈ C ∧ Qw.PosSemidef ∧ v = ePotK M α Ξ Θ Qw}

/-- **`thm:lbk`** (lower bound for `k` columns; modulo synchronization). For every non-empty closed `C` and every
`Ξ ≻ 0`, `liminf_d E min{𝓛̃_n(W) : Θ(W) ∈ C} ≥ inf{e_k(Ξ;Θ,Q_w) : Θ ∈ C, Q_w ⪰ 0}`. -/
theorem thm_lbk (hsync : FrozenCGMT.Static.SyncFact) {α : ℝ} {n d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (d j)) (Fin M.s) ℝ}
    (hS : GenSeq M α n d E) {C : Set (Matrix (Fin M.s) (Fin M.k) ℝ)} (hC : IsClosed C) (hne : C.Nonempty)
    (Ξ : Matrix (Fin M.k) (Fin M.k) ℝ) (hΞ : Ξ.PosDef) :
    LiminfGe (fun j => ∫ x, minRiskK M (E j) x {W | ThOvK M (E j) W ∈ C} ∂dataLawK M (n j) (d j)) (eKC M α Ξ C) := by
  sorry

/-! ### `lem:rotinvk` -/

/-- **`lem:rotinvk`** (rotation-invariant matrices acting on independent frames). `P_N` is as in `lem:rotinv`;
`V_N ∈ ℝ^{N×k}` is independent of `P_N` with `V^⊤V/N → Σ_V ≻ 0` in probability. With `A = (V^⊤V)^{-1}V^⊤PV` and
`Ξ = PV − VA`: `V^⊤Ξ = 0`, `A → m̄₁ I`, `Ξ^⊤Ξ/N → (m̄₂ − m̄₁²)Σ_V` in probability, and the law of `Ξ` given
`(V, A, Ξ^⊤Ξ)` is invariant under every rotation fixing the columns of `V`. -/
theorem lem_rotinvk {k : ℕ} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (PP : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (PP N)] (Pm : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ)
    (V : ∀ N, Ω N → Matrix (Fin N) (Fin k) ℝ)
    (hmeas : ∀ N, Measurable (Pm N) ∧ Measurable (V N)) (hsymm : ∀ N ω, (Pm N ω).IsSymm)
    (hinv : ∀ N, ∀ R ∈ Matrix.orthogonalGroup (Fin N) ℝ,
      (PP N).map (fun ω => R * Pm N ω * Rᵀ) = (PP N).map (Pm N))
    {Cb : ℝ} (hC : ∀ N ω x, |x ⬝ᵥ (Pm N ω *ᵥ x)| ≤ Cb * (x ⬝ᵥ x)) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : ∃ K, ρ (Set.Icc (-K) K)ᶜ = 0)
    (hmom : ∀ j : ℕ, ConvProb PP (fun N ω => ((N : ℝ))⁻¹ * ((Pm N ω) ^ j).trace) (∫ x, x ^ j ∂ρ))
    (hind : ∀ N, IndepFun (Pm N) (V N) (PP N)) {SigV : Matrix (Fin k) (Fin k) ℝ} (hSig : SigV.PosDef)
    (hV : ∀ a b, ConvProb PP (fun N ω => ((N : ℝ))⁻¹ * ((V N ω)ᵀ * V N ω) a b) (SigV a b)) :
    let A := fun N ω => ((V N ω)ᵀ * V N ω)⁻¹ * ((V N ω)ᵀ * Pm N ω * V N ω)
    let Ξ := fun N ω => Pm N ω * V N ω - V N ω * A N ω
    let m1 := ∫ x, x ∂ρ
    let m2 := ∫ x, x ^ 2 ∂ρ
    (∀ᶠ N in atTop, ∀ ω, ((V N ω)ᵀ * V N ω).det ≠ 0 → (V N ω)ᵀ * Ξ N ω = 0) ∧
    (∀ a b, ConvProb PP (fun N ω => A N ω a b) ((m1 • (1 : Matrix (Fin k) (Fin k) ℝ)) a b)) ∧
    (∀ a b, ConvProb PP (fun N ω => ((N : ℝ))⁻¹ * ((Ξ N ω)ᵀ * Ξ N ω) a b) ((m2 - m1 ^ 2) * SigV a b)) ∧
    ∀ N (R : Matrix (Fin N) (Fin k) ℝ → Matrix (Fin N) (Fin N) ℝ), Measurable R →
      (∀ Y, R Y ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧ R Y * Y = Y) →
      (PP N).map (fun ω => (V N ω, A N ω, (Ξ N ω)ᵀ * Ξ N ω, R (V N ω) * Ξ N ω)) =
        (PP N).map (fun ω => (V N ω, A N ω, (Ξ N ω)ᵀ * Ξ N ω, Ξ N ω)) := by
  sorry

/-! ### `prop:linubk` -/

/-- `Σ_Δ = (1/L) E[Δ(z)^⊤Δ(z)]`. -/
def SigDelta (Δ : (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ) : Matrix (Fin M.k) (Fin M.k) ℝ :=
  fun a b => (M.L : ℝ)⁻¹ * ∫ z, ((Δ z)ᵀ * Δ z) a b ∂(gaussV (E := Fin M.L × Fin M.s) 1)

/-- Admissible displacements: measurable with `E|Δ(z)|_F² < ∞`. -/
def AdmDeltaK (Δ : (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ) : Prop :=
  Measurable (fun z => fun l b => Δ z l b) ∧
    Integrable (fun z => fro2 (Δ z)) (gaussV (E := Fin M.L × Fin M.s) 1)

/-- `U^{(k)}_lin = E g(C(z;Θ) + Δ(z) + ζ(κ_sΣ_Δ)^{1/2}, H*(z)) + (λ/(2α))(|Θ|_F² + κ_Q tr Σ_Δ/σ²)`,
`γ = 1/(Lα)`. -/
def UlinK (α : ℝ) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (c : ℝ)
    (Δ : (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ) : ℝ :=
  let γ := 1 / (M.L * α)
  let S := SigDelta M Δ
  (∫ zζ, M.g (Cz M zζ.1 Θ + Δ zζ.1 + Matrix.of (fun l b => zζ.2 (l, b)) * CFC.sqrt (kapS γ c • S))
      (HsK M zζ.1) ∂zkLaw M) +
    M.lam / (2 * α) * (fro2 Θ + kapQ γ c * trace S / M.σ ^ 2)

/-- **`prop:linubk`** (upper bound from ridge regression, `k` columns). For `Θ`, `c > 0` and admissible `Δ`,
`ℙ(min_W 𝓛̃_n(W) ≤ U^{(k)}_lin + ε) → 1` for every `ε > 0`. -/
theorem prop_linubk {α : ℝ} {n d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (d j)) (Fin M.s) ℝ} (hS : GenSeq M α n d E)
    (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (c : ℝ) (hc : 0 < c)
    {Δ : (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ} (hΔ : AdmDeltaK M Δ) :
    ∀ ε > 0, ProbTo1 (fun j => dataLawK M (n j) (d j))
      fun j => {x | minRiskK M (E j) x Set.univ ≤ UlinK M α Θ c Δ + ε} := by
  sorry

/-! ### `def:softproxk` and `prop:ampubk` -/

/-- The unnormalised Gibbs density of `μ_P` (`def:softproxk`). -/
def gibbsDK (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (β τ : ℝ) (Pm : Matrix (Fin M.L) (Fin M.k) ℝ)
    (z : Fin M.L × Fin M.s → ℝ) (H : Fin M.L → Fin M.k → ℝ) : ℝ :=
  exp (-β * (M.g (Cz M z Θ + Matrix.of H) (HsK M z) + fro2 (Matrix.of H - Pm) / (2 * τ)))

/-- **`def:softproxk`**: `s_τ(P;z) = (F_τ(P;z) − P)/τ`, `F_τ(P;z) = ∫ H μ_P(dH)`. -/
def softProxK (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (β τ : ℝ) (Pm : Matrix (Fin M.L) (Fin M.k) ℝ)
    (z : Fin M.L × Fin M.s → ℝ) : Matrix (Fin M.L) (Fin M.k) ℝ :=
  Matrix.of fun l b =>
    ((∫ H, H l b * gibbsDK M Θ β τ Pm z H) / (∫ H, gibbsDK M Θ β τ Pm z H) - Pm l b) / τ

/-- Admissible `k`-column output maps: jointly measurable, bounded, `C¹` in the first argument with Jacobian
bounded uniformly in both arguments. -/
def AdmOutK (s : Matrix (Fin M.L) (Fin M.k) ℝ → (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ) : Prop :=
  Measurable (fun q : (Fin M.L → Fin M.k → ℝ) × (Fin M.L × Fin M.s → ℝ) =>
    fun l b => s (Matrix.of q.1) q.2 l b) ∧
  ∃ B, (∀ Pm z l b, |s Pm z l b| ≤ B) ∧ ∀ z,
    ContDiff ℝ 1 (fun Pm : Fin M.L → Fin M.k → ℝ => fun l b => s (Matrix.of Pm) z l b) ∧
    ∀ Pm, ‖fderiv ℝ (fun Pm : Fin M.L → Fin M.k → ℝ => fun l b => s (Matrix.of Pm) z l b) Pm‖ ≤ B

/-- The covariance of one row of `(P⁰,…,P^T)`: `((t,a),(r,b)) ↦ (K_{t,r})_{ab}`. -/
def bigCov {k T : ℕ} (K : Fin (T + 1) → Fin (T + 1) → Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (T + 1) × Fin k) (Fin (T + 1) × Fin k) ℝ := fun i j => K i.1 j.1 i.2 j.2

/-- The law of `(z, P)`: `z` standard, and, independently, the rows `l ≤ L` of `(P⁰,…,P^T)` i.i.d. `N(0, bigCov K)`. -/
def seLawK (T : ℕ) (K : Fin (T + 1) → Fin (T + 1) → Matrix (Fin M.k) (Fin M.k) ℝ) :
    Measure ((Fin M.L × Fin M.s → ℝ) × (Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k))) :=
  (gaussV (E := Fin M.L × Fin M.s) 1).prod (Measure.pi fun _ => multivariateGaussian 0 (bigCov K))

/-- `Pᵗ ∈ ℝ^{L×k}`. -/
def PatK {T : ℕ} (Pv : Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k)) (t : Fin (T + 1)) :
    Matrix (Fin M.L) (Fin M.k) ℝ := Matrix.of fun l b => Pv l (t, b)

/-- The state-evolution recursion of `prop:ampubk` up to time `T`: `K_{0,r} = K_{t,0} = 0` and
`K_{t+1,r+1} = α a_t^⊤ E[s_t(Pᵗ;z)^⊤ s_r(Pʳ;z)] a_r` for `t, r < T`. -/
def IsSEk (α : ℝ) (T : ℕ) (K : Fin (T + 1) → Fin (T + 1) → Matrix (Fin M.k) (Fin M.k) ℝ)
    (a : ℕ → Matrix (Fin M.k) (Fin M.k) ℝ)
    (s : ℕ → Matrix (Fin M.L) (Fin M.k) ℝ → (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ) : Prop :=
  (∀ t, K 0 t = 0 ∧ K t 0 = 0) ∧
  ∀ t r : Fin T, K t.succ r.succ = α • ((a t)ᵀ * Matrix.of (fun i j => ∫ ω,
      ((s t (PatK M ω.2 t.castSucc) ω.1)ᵀ * s r (PatK M ω.2 r.castSucc) ω.1) i j ∂seLawK M T K) * a r)

/-- `U^{(k)}_amp = E g(C(z;Θ) + P^T + s_{T−1}(P^{T−1};z) a_{T−1}, H*(z)) + (λ/(2α))(|Θ|_F² + tr K_{T,T}/σ²)`. -/
def UampK (α : ℝ) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (T : ℕ) (hT : 0 < T)
    (K : Fin (T + 1) → Fin (T + 1) → Matrix (Fin M.k) (Fin M.k) ℝ) (a : ℕ → Matrix (Fin M.k) (Fin M.k) ℝ)
    (s : ℕ → Matrix (Fin M.L) (Fin M.k) ℝ → (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ) : ℝ :=
  (∫ ω, M.g (Cz M ω.1 Θ + PatK M ω.2 (Fin.last T) +
      s (T - 1) (PatK M ω.2 ⟨T - 1, by omega⟩) ω.1 * a (T - 1)) (HsK M ω.1) ∂seLawK M T K) +
    M.lam / (2 * α) * (fro2 Θ + trace (K (Fin.last T) (Fin.last T)) / M.σ ^ 2)

/-- **`prop:ampubk`** (upper bound from finitely many GAMP steps, `k` columns). For `Θ`, `T ≥ 1`, `a_t ∈ ℝ^{k×k}` and
admissible `s_t`, with `K` the state-evolution array, `ℙ(min_W 𝓛̃_n(W) ≤ U^{(k)}_amp + ε) → 1` for every `ε > 0`.
The paper's proof uses the matrix-valued state evolution of Gerbelot–Berthier (Lemma 2 of arXiv:2109.11905v1). -/
theorem prop_ampubk {α : ℝ} {n d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (d j)) (Fin M.s) ℝ} (hS : GenSeq M α n d E)
    (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (T : ℕ) (hT : 0 < T) (a : ℕ → Matrix (Fin M.k) (Fin M.k) ℝ)
    (s : ℕ → Matrix (Fin M.L) (Fin M.k) ℝ → (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ)
    (hs : ∀ t < T, AdmOutK M (s t)) (K : Fin (T + 1) → Fin (T + 1) → Matrix (Fin M.k) (Fin M.k) ℝ)
    (hK : IsSEk M α T K a s) :
    ∀ ε > 0, ProbTo1 (fun j => dataLawK M (n j) (d j))
      fun j => {x | minRiskK M (E j) x Set.univ ≤ UampK M α Θ T hT K a s + ε} := by
  sorry

/-- The smoothed maps of `def:softproxk` are admissible for `β, τ > 0` (`app:ubk`, Step 1). -/
theorem softProxK_adm (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (β τ : ℝ) (hβ : 0 < β) (hτ : 0 < τ) :
    AdmOutK M (softProxK M Θ β τ) := by
  sorry

end FrozenCGMT.Attention
