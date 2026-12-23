/-
Paper V, `sec:statbound`, `sec:ctype_k`, `sec:nucred`: product sets at every temperature (`thm:matrix_typeall`,
`cor:statbound`, `hyp:Ctype_k`, `lem:twopoint_k`, `cor:matrix_compact`, `lem:nuc_red`, `lem:tinquad_k`,
`cor:matrix_gramshell`).

**Status: statements only.** Every theorem in this file is a stub (`sorry`). See `docs/paper5.md`.

Formulation.
* *Stationary pairs.* `StatPair α lam V μ ℓ ν C A B` says that `∂g_ν(λ²αA/2) = B` almost everywhere, with the constraints of
  part (b) of the theorem: `B ∈ 𝒬_{⪯Q_ν}`, and `A ⪯ Q_L` for a Lipschitz loss, `A ⪯ C I` for a quadratic one. The constant
  `C = C_{α,H}` comes from `thm_matrix_typeall_b`, before `Λ`, `μ`, `ν` and `λ`. `SstatNu` is `𝒮^ν_stat(λ)`.
* *Hypotheses of the paper.* `HypCtype V μ` is `hyp:Ctype_k`. It is a hypothesis, not a claim.
* *Cited input.* `BMConvFact` is the convexity of `g_m` for the set `{±1}` (Boursier–Mourrat, Prop. 6.10). It is a
  hypothesis of the statements on two-point sets.
* *Ground states.* `gsV` is `min_{R ∈ Λ^p} [Φ(XR) + pG(ν̂(R))]` for a finite `Λ`, and `gsK` the infimum over `Λ^p` for
  a compact `Λ`.
* *Limits.* A statement "`lim_n a_n = lim_{λ→∞} b(λ)`" is written `∃ L : ℝ`, `b(λ) → L`, and `a_n → L` along every
  sequence of sizes; so it includes the existence of both limits.
-/
import FrozenCGMT.Cascade.Types

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Static FrozenCGMT.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Cascade

variable {n p k r m : ℕ}

/-! ### The main theorem -/

/-- The bound on the outer path in `thm:matrix_typeall` (b). -/
def Loss.bd : Loss k → ℝ → Set (ℝ → KM k)
  | .lip _ QL, _ => QLe QL
  | .quad _, C => QLe (C • (1 : KM k))

/-- A pair satisfying the stationarity equation `eq:stationary` and the constraints of `thm:matrix_typeall` (b). -/
structure StatPair (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) (ν : Fin m → ℝ) (C : ℝ)
    (A B : ℝ → KM k) : Prop where
  hA : A ∈ ℓ.bd C
  hB : B ∈ QLe (Qty V ν)
  stat : ∀ᵐ s ∂volume.restrict (Set.Ico (0 : ℝ) 1), dgnu V μ ν ((lam ^ 2 * α / 2) • A) s = B s

/-- `𝒮^ν_stat(λ)`: the supremum of `𝒫^ν` over the stationary pairs. -/
def SstatNu (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) (ν : Fin m → ℝ) (C : ℝ) : EReal :=
  ⨆ A, ⨆ B, ⨆ _ : StatPair α lam V μ ℓ ν C A B, ((Pnu α lam V μ ℓ ν A B : ℝ) : EReal)

section Main

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {α : ℝ}

/-- **`thm:matrix_typeall` (a)** (product sets at every temperature, lower bound), modulo synchronization:
`liminf_n min_{ν ∈ 𝒫_p(Λ)} (F_{n,ν}(λ) − 𝒮^ν(λ)) ≥ 0`. -/
theorem thm_matrix_typeall_a (hsync : SyncPos) (hV : FinSet V μ) (hU : UnitV V) (hα : 0 < α) {ℓ : Loss k}
    (hℓ : ℓ.OK) {lam : ℝ} (hlam : 0 < lam) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ ν, IsType (p j) ν →
      Snu α lam V μ ℓ ν ≤ ((Fnu (n j) (p j) lam V μ ℓ.u ν + ε : ℝ) : EReal) := by
  sorry

/-- **`thm:matrix_typeall` (b)** (upper bound at a stationary pair), modulo synchronization. For `ν` in the relative
interior and types `ν_p → ν` there is a pair `(A_*,B_*)` satisfying `eq:stationary` with
`limsup F_{n,ν_p}(λ) ≤ 𝒫^ν(A_*,B_*)`; `A_* ⪯ Q_L` for Lipschitz `u`, `A_* ⪯ C_{α,H} I` for quadratic `u`. -/
theorem thm_matrix_typeall_b (hsync : SyncPos) (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) :
    ∃ C : ℝ, ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → UnitV V → ∀ {lam : ℝ}, 0 < lam →
      ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ {ν : Fin m → ℝ}, IntType ν → ∀ {νp : ℕ → Fin m → ℝ},
      (∀ j, IsType (p j) (νp j)) → Tendsto νp atTop (𝓝 ν) →
      ∃ A B : ℝ → KM k, StatPair α lam V μ ℓ ν C A B ∧
        LimsupLe (fun j => Fnu (n j) (p j) lam V μ ℓ.u (νp j)) (Pnu α lam V μ ℓ ν A B) := by
  sorry

/-- `eq:hyperplane`: the critical point `A_*` of `A ↦ 𝒫^ν(A,B_*)` is a global minimiser. -/
def Hyperplane (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) (ν : Fin m → ℝ)
    (As Bs : ℝ → KM k) : Prop :=
  ∀ A ∈ ℓ.𝒜, lam / 2 * ipP Bs (A - As) ≤ ToutNu α lam V μ ν A - ToutNu α lam V μ ν As

/-- **`thm:matrix_typeall` (c)**, modulo synchronization: if a pair as in (b) satisfies `eq:hyperplane`, then
`lim F_{n,ν_p}(λ) = 𝒮^ν(λ)`. -/
theorem thm_matrix_typeall_c (hsync : SyncPos) (hV : FinSet V μ) (hU : UnitV V) (hα : 0 < α) {ℓ : Loss k}
    (hℓ : ℓ.OK) {lam : ℝ} (hlam : 0 < lam) {n p : ℕ → ℕ} (hs : Sizes α n p) {ν : Fin m → ℝ} (hν : IntType ν)
    {νp : ℕ → Fin m → ℝ} (hνp : ∀ j, IsType (p j) (νp j)) (hlim : Tendsto νp atTop (𝓝 ν)) {C : ℝ} {As Bs : ℝ → KM k}
    (hst : StatPair α lam V μ ℓ ν C As Bs)
    (hub : LimsupLe (fun j => Fnu (n j) (p j) lam V μ ℓ.u (νp j)) (Pnu α lam V μ ℓ ν As Bs))
    (hhyp : Hyperplane α lam V μ ℓ ν As Bs) :
    Tendsto (fun j => ((Fnu (n j) (p j) lam V μ ℓ.u (νp j) : ℝ) : EReal)) atTop (𝓝 (Snu α lam V μ ℓ ν)) := by
  sorry

/-! ### Ground states, and the stationary upper bound -/

/-- `min_{R ∈ Λ^p} [Φ(XR) + pG(ν̂(R))]` for `Λ = {V x}`. -/
def gsV (n p : ℕ) (V : Fin m → Fin k → ℝ) (u : (Fin k → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) (ω : Noise n p k → ℝ) : ℝ :=
  sInf (Set.range fun c : Fin p → Fin m => sepPhi n u (Xc ω * rowsV V c) + p * G (typ c))

/-- `n⁻¹ E min_{R ∈ Λ^p} [Φ(XR) + pG(ν̂(R))]`. -/
def EgsV (n p : ℕ) (V : Fin m → Fin k → ℝ) (u : (Fin k → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) : ℝ :=
  (∫ ω, gsV n p V u G ω ∂gam n p k) / n

/-- **`cor:statbound`** (stationary upper bound), modulo synchronization: for every `λ > 0` and `ν` in the relative
interior, `limsup n⁻¹E min_{Λ^p} Φ(XR) ≤ limsup F_n^μ(λ) ≤ 𝒮^ν_stat(λ)`. -/
theorem cor_statbound (hsync : SyncPos) (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) :
    ∃ C : ℝ, ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → UnitV V → ∀ {lam : ℝ}, 0 < lam →
      ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ {ν : Fin m → ℝ}, IntType ν →
      limsup (fun j => ((EgsV (n j) (p j) V ℓ.u 0 : ℝ) : EReal)) atTop ≤
          limsup (fun j => ((Fmu (n j) (p j) lam V μ ℓ.u : ℝ) : EReal)) atTop ∧
        limsup (fun j => ((Fmu (n j) (p j) lam V μ ℓ.u : ℝ) : EReal)) atTop ≤ SstatNu α lam V μ ℓ ν C := by
  sorry

end Main

/-! ### Convexity at fixed type -/

/-- **`hyp:Ctype_k`** (convexity at fixed type): for every `ν` in the relative interior, `g_ν` is convex on `𝒬`. A
hypothesis of the paper, not a claim. -/
def HypCtype (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) : Prop := ∀ ν, IntType ν → ConvexOn ℝ (QP k) (gnu V μ ν)

/-- The set `{±1} ⊂ ℝ`, with `−1` first. -/
def Vpm : Fin 2 → Fin 1 → ℝ := ![fun _ => -1, fun _ => 1]

/-- The uniform probability on `{±1}`. -/
def mupm : Fin 2 → ℝ := fun _ => 1 / 2

/-- The type on `{±1}` with mean `m`. -/
def numean (m : ℝ) : Fin 2 → ℝ := ![(1 - m) / 2, (1 + m) / 2]

/-- Convexity of `g_m` for `{±1}` at every mean `m ∈ (−1,1)` (Boursier–Mourrat, Prop. 6.10). Cited, not proved; used only
as a hypothesis. -/
def BMConvFact : Prop := HypCtype Vpm mupm

/-- **`lem:twopoint_k`** (two-point sets), the formula: with `c = ½(x₊+x₋)`, `d = ½(x₊−x₋)`, `m = ν_{x₊} − ν_{x₋}`,
`g_ν(q) = g_m(dᵀqd) + ∫₀¹(cᵀqc + 2m cᵀqd) ds − Σ_x ν_x log(2μ(x))`. Here `x₋ = V 0`, `x₊ = V 1`. -/
theorem lem_twopoint_k {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ) (hU : UnitV V) {ν : Fin 2 → ℝ}
    (hν : ν ∈ stdSimplex ℝ (Fin 2)) {q : ℝ → KM k} (hq : q ∈ QP k) :
    let c : Fin k → ℝ := (1 / 2 : ℝ) • (V 1 + V 0)
    let d : Fin k → ℝ := (1 / 2 : ℝ) • (V 1 - V 0)
    gnu V μ ν q = gnu Vpm mupm (numean (ν 1 - ν 0)) (fun s => Matrix.of fun _ _ => d ⬝ᵥ (q s *ᵥ d)) +
      (∫ s in (0 : ℝ)..1, (c ⬝ᵥ (q s *ᵥ c) + 2 * (ν 1 - ν 0) * (c ⬝ᵥ (q s *ᵥ d)))) -
      ∑ x, ν x * log (2 * μ x) := by
  sorry

/-- **`lem:twopoint_k`**, the consequence: `hyp:Ctype_k` holds for every two-point set, given the cited convexity
of `g_m`. -/
theorem lem_twopoint_k_cvx (hBM : BMConvFact) {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ)
    (hU : UnitV V) : HypCtype V μ := by
  sorry

/-- The measure `μ^{⊗p}(R) e^{−λpG(ν̂(R))}` on `Λ^p`; with it, `𝔽_n(λ)` is the soft minimum of `Φ(XR) + pG(ν̂(R))`. -/
def prodMG (p : ℕ) (lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (G : (Fin m → ℝ) → ℝ) : Measure (Mat p k) :=
  ∑ c : Fin p → Fin m, ENNReal.ofReal ((∏ i, μ (c i)) * exp (-lam * p * G (typ c))) • Measure.dirac (rowsV V c)

/-- The value `inf_ν [𝒮^ν(λ) + G(ν)/α]`. -/
def infS (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) (G : (Fin m → ℝ) → ℝ) : EReal :=
  ⨅ ν ∈ stdSimplex ℝ (Fin m), Snu α lam V μ ℓ ν + ((G ν / α : ℝ) : EReal)

section Compact

variable {α : ℝ}

/-- **`cor:matrix_compact` (a), (b)** (limits on product sets), modulo synchronization. Let `Λ` satisfy `hyp:Ctype_k`
and let `G` be continuous on `𝒫(Λ)`. The soft minimum of `Φ(XR) + pG(ν̂(R))` converges to `inf_ν [𝒮^ν(λ) + G(ν)/α]`, and
`n⁻¹E min` converges to the limit of this value as `λ → ∞`. Part (a) is `G = 0`. -/
theorem cor_matrix_compact_ab (hsync : SyncPos) {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ)
    (hU : UnitV V) (hC : HypCtype V μ) (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) {G : (Fin m → ℝ) → ℝ}
    (hG : ContinuousOn G (stdSimplex ℝ (Fin m))) :
    (∀ lam > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => (((Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF : ℝ) : EReal)) atTop
        (𝓝 (infS α lam V μ ℓ G))) ∧
    ∃ L : ℝ, Tendsto (fun lam => infS α lam V μ ℓ G) atTop (𝓝 (L : EReal)) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) V ℓ.u G) atTop (𝓝 L) := by
  sorry

/-- **`cor:matrix_compact` (a)**, last claim: it holds for every two-point set, modulo synchronization and the cited
convexity of `g_m`. -/
theorem cor_matrix_compact_two (hsync : SyncPos) (hBM : BMConvFact) {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ}
    (hV : FinSet V μ) (hU : UnitV V) (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) :
    (∀ lam > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => ((Fmu (n j) (p j) lam V μ ℓ.u : ℝ) : EReal)) atTop (𝓝 (infS α lam V μ ℓ 0))) ∧
    ∃ L : ℝ, Tendsto (fun lam => infS α lam V μ ℓ 0) atTop (𝓝 (L : EReal)) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) V ℓ.u 0) atTop (𝓝 L) := by
  sorry

/-- `Λ^p` for a set `Λ ⊂ ℝ^k`: the matrices with rows in `Λ`. -/
def rowSet (p : ℕ) (Λs : Set (Fin k → ℝ)) : Set (Mat p k) := {R | ∀ i, R i ∈ Λs}

/-- `n⁻¹ E min_{R ∈ Λ^p} Φ(XR)`. -/
def EgsK (n p : ℕ) (Λs : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : ℝ :=
  (∫ ω, groundV (rowSet p Λs) (fun _ => sepPhi n u) ω ∂gam n p k) / n

/-- `Λ_κ = {V x}` is a finite `κ`-net of `Λ` in the Euclidean norm, with points in `Λ`. -/
def IsNetV (Λs : Set (Fin k → ℝ)) (κ : ℝ) (V : Fin m → Fin k → ℝ) : Prop :=
  (∀ x, V x ∈ Λs) ∧ ∀ y ∈ Λs, ∃ x, √((y - V x) ⬝ᵥ (y - V x)) ≤ κ

/-- **`cor:matrix_compact` (c)**, upper bound, modulo synchronization: for compact `Λ` and a finite net `Λ_κ ⊂ Λ`,
`limsup n⁻¹E min_{Λ^p} Φ(XR)` is at most the bound `eq:statbound` for `(Λ_κ,μ_κ)`. No convexity hypothesis. -/
theorem cor_matrix_compact_c_ub (hsync : SyncPos) (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) :
    ∃ C : ℝ, ∀ {Λs : Set (Fin k → ℝ)}, IsCompact Λs → (∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) → ∀ {κ : ℝ}, 0 < κ →
      ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → IsNetV Λs κ V → ∀ {lam : ℝ}, 0 < lam →
      ∀ {ν : Fin m → ℝ}, IntType ν → ∀ {n p : ℕ → ℕ}, Sizes α n p →
        limsup (fun j => ((EgsK (n j) (p j) Λs ℓ.u : ℝ) : EReal)) atTop ≤ SstatNu α lam V μ ℓ ν C := by
  sorry

/-- **`cor:matrix_compact` (c)**, the limit, modulo synchronization: if `hyp:Ctype_k` holds for nets `Λ_{κ_i}`, `κ_i → 0`,
then `n⁻¹E min_{Λ^p} Φ(XR)` converges, to the limit of the values in (a) for the nets. -/
theorem cor_matrix_compact_c_lim (hsync : SyncPos) (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) {Λs : Set (Fin k → ℝ)}
    (hc : IsCompact Λs) (hne : Λs.Nonempty) (hunit : ∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) {κ : ℕ → ℝ} (hκ : ∀ i, 0 < κ i)
    (hκ0 : Tendsto κ atTop (𝓝 0)) {mm : ℕ → ℕ} {V : ∀ i, Fin (mm i) → Fin k → ℝ} {μ : ∀ i, Fin (mm i) → ℝ}
    (hV : ∀ i, FinSet (V i) (μ i)) (hnet : ∀ i, IsNetV Λs (κ i) (V i)) (hC : ∀ i, HypCtype (V i) (μ i)) :
    ∃ (Lκ : ℕ → ℝ) (L : ℝ),
      (∀ i, Tendsto (fun lam => infS α lam (V i) (μ i) ℓ 0) atTop (𝓝 ((Lκ i : ℝ) : EReal))) ∧
      Tendsto Lκ atTop (𝓝 L) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsK (n j) (p j) Λs ℓ.u) atTop (𝓝 L) := by
  sorry

end Compact

/-! ### The inner maximisation over a Gram shell -/

/-- `H_M = Q_L^{1/2} M Q_L^{1/2}`. -/
def HM (QL M : KM k) : KM k := msq QL * M * msq QL

/-- **`lem:nuc_red` (a)** (nuclear-norm reduction): for `n ≥ k` and `Q_L ≻ 0`,
`n⁻¹ max_{L ∈ 𝕊_L(Q_L)} tr(LᵀY) = tr((Q_L^{1/2} (YᵀY/n) Q_L^{1/2})^{1/2}) = inf_{M ≻ 0} {½tr(M⁻¹) + Φ_M(Y)/n}`. -/
theorem lem_nuc_red_a (hn : 0 < n) (hnk : k ≤ n) {QL : KM k} (hQL : QL.PosDef) (Y : Mat n k) :
    IsGreatest ((fun L : Mat n k => (n : ℝ)⁻¹ * trace (Lᵀ * Y)) '' shell n QL)
        (trace (msq (msq QL * ((n : ℝ)⁻¹ • (Yᵀ * Y)) * msq QL))) ∧
      IsGLB ((fun M : KM k => 1 / 2 * trace M⁻¹ + (n : ℝ)⁻¹ * sepPhi n (quadU (HM QL M)) Y) '' {M | M.PosDef})
        (trace (msq (msq QL * ((n : ℝ)⁻¹ • (Yᵀ * Y)) * msq QL))) := by
  sorry

/-- `n⁻¹ E V₁` for `I_L = 𝕊_L(Q_L)` and `f = 0`: `V₁ = min_{R ∈ I_R} max_{L ∈ 𝕊_L(Q_L)} tr(LᵀXR)`. -/
def EVsh (n p : ℕ) (QL : KM k) (SR : Set (Mat p k)) : ℝ := EV1 (n := n) (shell n QL) SR (fun _ _ => 0) / n

/-- The value `½tr(M⁻¹) + n⁻¹ E min_{R ∈ I_R} Φ_M(XR)`. -/
def nucVal (n p : ℕ) (QL : KM k) (SR : Set (Mat p k)) (M : KM k) : ℝ :=
  1 / 2 * trace M⁻¹ + (∫ ω, groundV SR (fun _ => sepPhi n (quadU (HM QL M))) ω ∂gam n p k) / n

/-- **`lem:nuc_red` (b)**: `E V₁/n = inf_{M ≻ 0} {½tr(M⁻¹) + n⁻¹E min_R Φ_M(XR)} + o(1)`, and `≤` holds at every `n`. -/
theorem lem_nuc_red_b {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) (hnk : ∀ j, k ≤ n j) {QL : KM k}
    (hQL : QL.PosDef) {CR : ℝ} {SR : ∀ j, Set (Mat (p j) k)} (hc : ∀ j, IsCompact (SR j)) (hne : ∀ j, (SR j).Nonempty)
    (hbd : ∀ j, ∀ R ∈ SR j, frob R R ≤ p j * CR) :
    (∀ j, ∀ M : KM k, M.PosDef →
      EVsh (n j) (p j) QL (SR j) ≤ nucVal (n j) (p j) QL (SR j) M) ∧
    Tendsto (fun j => EVsh (n j) (p j) QL (SR j) -
      sInf (nucVal (n j) (p j) QL (SR j) '' {M | M.PosDef})) atTop (𝓝 0) := by
  sorry

/-- `Σ_B(s) = (λH)⁻¹ + Q − sB(s) − ∫_s^1 B(x) dx`. -/
def SigB (lam : ℝ) (H Q : KM k) (B : ℝ → KM k) (s : ℝ) : KM k :=
  (lam • H)⁻¹ + Q - s • B s - Matrix.of fun i j => ∫ x in s..1, B x i j

/-- **`lem:tinquad_k`** (inner term for quadratic losses), `eq:tinquad_k`. -/
theorem lem_tinquad_k {lam : ℝ} (hlam : 0 < lam) {H Q : KM k} (hH : H.PosDef) (hQ : Q.PosSemidef) {B : ℝ → KM k}
    (hB : B ∈ QLe Q) :
    TinQ lam (quadU H) Q B = 1 / (2 * lam) * (trace ((SigB lam H Q B 0)⁻¹ * B 0) +
      log ((SigB lam H Q B 0).det / ((lam • H)⁻¹).det) +
      ∫ s in (0 : ℝ)..1, 1 / s ^ 2 * log ((SigB lam H Q B 0).det / (SigB lam H Q B s).det)) := by
  sorry

/-- **`lem:tinquad_k`**, the scalar case `eq:tinquad`: for `k = 1`, `H = 1`, `Q = 1`,
`𝖳_in^1[B] = ½ ∫₀¹ dx/(1 + λD_B(x))`, `D_B(x) = ∫₀¹(1 − max(x,B(s))) ds`. -/
theorem lem_tinquad_scalar {lam : ℝ} (hlam : 0 < lam) {B : ℝ → KM 1} (hB : B ∈ QLe (1 : KM 1)) :
    TinQ lam (quadU (1 : KM 1)) 1 B =
      1 / 2 * ∫ x in (0 : ℝ)..1, (1 + lam * ∫ s in (0 : ℝ)..1, (1 - max x (B s 0 0)))⁻¹ := by
  sorry

/-- **`cor:matrix_gramshell`** (the Gram-shell problem), upper bound, modulo synchronization: for `I_L = 𝕊_L(Q_L)`, `f = 0`
and `I_R = Λ^p`, `limsup E V₁/n ≤ inf_{M,λ,ν} {½tr(M⁻¹) + 𝒮^ν_{stat,M}(λ)}`. -/
theorem cor_matrix_gramshell_ub (hsync : SyncPos) {α : ℝ} (hα : 0 < α) {QL : KM k} (hQL : QL.PosDef) :
    ∃ C : KM k → ℝ, ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → UnitV V →
      ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ M : KM k, M.PosDef → ∀ lam > 0, ∀ ν : Fin m → ℝ, IntType ν →
        limsup (fun j => ((EVsh (n j) (p j) QL (Set.range (rowsV V)) : ℝ) : EReal)) atTop ≤
          ((1 / 2 * trace M⁻¹ : ℝ) : EReal) + SstatNu α lam V μ (.quad (HM QL M)) ν (C M) := by
  sorry

/-- **`cor:matrix_gramshell`**, the limit, modulo synchronization: if `Λ` satisfies `hyp:Ctype_k` (for instance `|Λ| = 2`,
by `lem_twopoint_k_cvx`), then `lim E V₁/n = inf_{M ≻ 0} {½tr(M⁻¹) + lim_{λ→∞} inf_ν 𝒮^ν_M(λ)}`. -/
theorem cor_matrix_gramshell_lim (hsync : SyncPos) {α : ℝ} (hα : 0 < α) {QL : KM k} (hQL : QL.PosDef)
    {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (hC : HypCtype V μ) :
    ∃ L : KM k → ℝ,
      (∀ M : KM k, M.PosDef →
        Tendsto (fun lam => infS α lam V μ (.quad (HM QL M)) 0) atTop (𝓝 ((L M : ℝ) : EReal))) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p →
        Tendsto (fun j => EVsh (n j) (p j) QL (Set.range (rowsV V))) atTop
          (𝓝 (sInf ((fun M : KM k => 1 / 2 * trace M⁻¹ + L M) '' {M | M.PosDef}))) := by
  sorry

end FrozenCGMT.Cascade
