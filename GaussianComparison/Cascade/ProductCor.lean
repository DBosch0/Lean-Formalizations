/-
Paper V, `sec:statbound` and `sec:ctype_k`: the final statements that combine `thm:matrix_typeall` (a) (`TypeAllA.lean`) and (b) with
the conditional forms `*_of` proved in `TypeAllC.lean`, `StatBound.lean`, `CompactAB.lean` and `GramShell.lean`.
-/
import GaussianComparison.Cascade.TwoPointConvex
import GaussianComparison.Cascade.TypeAllA
import GaussianComparison.Cascade.TypeAllB
import GaussianComparison.Cascade.GramShell

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r m : ℕ}

section

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {α lam : ℝ} {ℓ : Loss k} {ν : Fin m → ℝ}

/-- **`thm:matrix_typeall` (c)**: if a pair as in (b) satisfies `eq:hyperplane`, then
`lim F_{n,ν_p}(λ) = 𝒮^ν(λ)`. Proved from (a), `lem:usc` and `lem:huber`. -/
theorem thm_matrix_typeall_c (hV : FinSet V μ) (hU : UnitV V) (hα : 0 < α) {ℓ : Loss k}
    (hℓ : ℓ.OK) {lam : ℝ} (hlam : 0 < lam) {n p : ℕ → ℕ} (hs : Sizes α n p) {ν : Fin m → ℝ} (hν : IntType ν)
    {νp : ℕ → Fin m → ℝ} (hνp : ∀ j, IsType (p j) (νp j)) (hlim : Tendsto νp atTop (𝓝 ν)) {C : ℝ} {As Bs : ℝ → KM k}
    (hst : StatPair α lam V μ ℓ ν C As Bs)
    (hub : LimsupLe (fun j => Fnu (n j) (p j) lam V μ ℓ.u (νp j)) (Pnu α lam V μ ℓ ν As Bs))
    (hhyp : Hyperplane α lam V μ ℓ ν As Bs) :
    Tendsto (fun j => ((Fnu (n j) (p j) lam V μ ℓ.u (νp j) : ℝ) : EReal)) atTop (𝓝 (Snu α lam V μ ℓ ν)) :=
  thm_matrix_typeall_c_of hV hU hs (fun _ h => thm_matrix_typeall_a hV hU hα h hlam hs)
    (fun _ h => lem_usc hV hU hα hlam h) (fun _ hH => lem_huber hH hlam) hℓ hν hνp hlim hst hub hhyp

end

/-- **`cor:statbound`** (stationary upper bound): for every `λ > 0` and `ν` in the relative
interior, `limsup n⁻¹E min_{Λ^p} Φ(XR) ≤ limsup F_n^μ(λ) ≤ 𝒮^ν_stat(λ)`. Proved from `thm:matrix_typeall` (b). -/
theorem cor_statbound {α : ℝ} (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) :
    ∃ C : ℝ, ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → UnitV V → ∀ {lam : ℝ}, 0 < lam →
      ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ {ν : Fin m → ℝ}, IntType ν →
      limsup (fun j => ((EgsV (n j) (p j) V ℓ.u 0 : ℝ) : EReal)) atTop ≤
          limsup (fun j => ((Fmu (n j) (p j) lam V μ ℓ.u : ℝ) : EReal)) atTop ∧
        limsup (fun j => ((Fmu (n j) (p j) lam V μ ℓ.u : ℝ) : EReal)) atTop ≤ SstatNu α lam V μ ℓ ν C := by
  obtain ⟨C, hC⟩ := thm_matrix_typeall_b hα hℓ
  exact ⟨C, fun hV hU lam hlam n p hs ν hν => cor_statbound_of hℓ (fun {m V μ} => hC) hV hU hlam hs hν⟩

/-- **`cor:matrix_compact` (c)**, upper bound: for compact `Λ` and a finite net `Λ_κ ⊂ Λ`,
`limsup n⁻¹E min_{Λ^p} Φ(XR)` is at most the bound `eq:statbound` for `(Λ_κ,μ_κ)`. No convexity hypothesis. Proved
from `thm:matrix_typeall` (b). -/
theorem cor_matrix_compact_c_ub {α : ℝ} (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) :
    ∃ C : ℝ, ∀ {Λs : Set (Fin k → ℝ)}, IsCompact Λs → (∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) → ∀ {κ : ℝ}, 0 < κ →
      ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → IsNetV Λs κ V → ∀ {lam : ℝ}, 0 < lam →
      ∀ {ν : Fin m → ℝ}, IntType ν → ∀ {n p : ℕ → ℕ}, Sizes α n p →
        limsup (fun j => ((EgsK (n j) (p j) Λs ℓ.u : ℝ) : EReal)) atTop ≤ SstatNu α lam V μ ℓ ν C := by
  obtain ⟨C, hC⟩ := thm_matrix_typeall_b hα hℓ
  exact ⟨C, fun hc hunit κ hκ m V μ hV hnet lam hlam ν hν n p hs =>
    cor_matrix_compact_c_ub_of hℓ (fun {m V μ} => hC) hc hunit hκ hV hnet hlam hν hs⟩

/-- **`cor:matrix_compact` (a), (b)** (limits on product sets). Let `Λ` satisfy `hyp:Ctype_k`
and let `G` be continuous on `𝒫(Λ)`. The soft minimum of `Φ(XR) + pG(ν̂(R))` converges to `inf_ν [𝒮^ν(λ) + G(ν)/α]`, and
`n⁻¹E min` converges to the limit of this value as `λ → ∞`. Part (a) is `G = 0`. Proved from `thm:matrix_typeall` (a), (b), `lem:usc`, `lem:huber` and `lem:gtype` (c). -/
theorem cor_matrix_compact_ab {α : ℝ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ)
    (hU : UnitV V) (hC : HypCtype V μ) (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) {G : (Fin m → ℝ) → ℝ}
    (hG : ContinuousOn G (stdSimplex ℝ (Fin m))) :
    (∀ lam > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => (((Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF : ℝ) : EReal)) atTop
        (𝓝 (infS α lam V μ ℓ G))) ∧
    ∃ L : ℝ, Tendsto (fun lam => infS α lam V μ ℓ G) atTop (𝓝 (L : EReal)) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) V ℓ.u G) atTop (𝓝 L) := by
  have hI : CompactInputs α V μ ℓ :=
    ⟨fun lam hlam ℓ' h n p hs => thm_matrix_typeall_a hV hU hα h hlam hs,
      fun lam hlam ℓ' h => lem_usc hV hU hα hlam h, fun lam hlam H hH => lem_huber hH hlam,
      by obtain ⟨C, hC⟩ := thm_matrix_typeall_b hα hℓ; exact ⟨C, fun {m V μ} => hC⟩,
      fun ν hν => gder_of_gtype hV hU hν⟩
  exact cor_matrix_compact_ab_of hV hU hC hα hℓ hG hI

/-- **`cor:matrix_compact` (a)**, last claim (proved from (a) and `lem_twopoint_k_cvx`): it holds for every two-point set. -/
theorem cor_matrix_compact_two {α : ℝ} {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ}
    (hV : FinSet V μ) (hU : UnitV V) (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) :
    (∀ lam > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => ((Fmu (n j) (p j) lam V μ ℓ.u : ℝ) : EReal)) atTop (𝓝 (infS α lam V μ ℓ 0))) ∧
    ∃ L : ℝ, Tendsto (fun lam => infS α lam V μ ℓ 0) atTop (𝓝 (L : EReal)) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) V ℓ.u 0) atTop (𝓝 L) := by
  have hab := cor_matrix_compact_ab hV hU (lem_twopoint_k_cvx hV hU) hα hℓ (G := 0) continuousOn_const
  have e : ∀ p lam, prodMG p lam V μ 0 = prodM p V μ := fun p lam => by
    simp [prodMG, prodM]
  refine ⟨fun lam hlam n p hs => ?_, hab.2⟩
  have := hab.1 lam hlam hs
  simpa only [Fmu, e] using this

/-- **`cor:matrix_compact` (c)**, the limit: if `hyp:Ctype_k` holds for nets `Λ_{κ_i}`, `κ_i → 0`,
then `n⁻¹E min_{Λ^p} Φ(XR)` converges, to the limit of the values in (a) for the nets. Proved from (a). -/
theorem cor_matrix_compact_c_lim {α : ℝ} (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK)
    {Λs : Set (Fin k → ℝ)} (hc : IsCompact Λs) (hne : Λs.Nonempty) (hunit : ∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) {κ : ℕ → ℝ}
    (hκ : ∀ i, 0 < κ i) (hκ0 : Tendsto κ atTop (𝓝 0)) {mm : ℕ → ℕ} {V : ∀ i, Fin (mm i) → Fin k → ℝ}
    {μ : ∀ i, Fin (mm i) → ℝ} (hV : ∀ i, FinSet (V i) (μ i)) (hnet : ∀ i, IsNetV Λs (κ i) (V i))
    (hC : ∀ i, HypCtype (V i) (μ i)) :
    ∃ (Lκ : ℕ → ℝ) (L : ℝ),
      (∀ i, Tendsto (fun lam => infS α lam (V i) (μ i) ℓ 0) atTop (𝓝 ((Lκ i : ℝ) : EReal))) ∧
      Tendsto Lκ atTop (𝓝 L) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsK (n j) (p j) Λs ℓ.u) atTop (𝓝 L) :=
  cor_matrix_compact_c_lim_of hα hℓ hc hunit hκ hκ0 hV hnet fun i =>
    (cor_matrix_compact_ab (hV i) (fun x => hunit _ ((hnet i).1 x)) (hC i) hα hℓ
      (G := 0) continuousOn_const).2

/-- **`cor:matrix_gramshell`** (the Gram-shell problem), upper bound: for `I_L = 𝕊_L(Q_L)`, `f = 0`
and `I_R = Λ^p`, `limsup E V₁/n ≤ inf_{M,λ,ν} {½tr(M⁻¹) + 𝒮^ν_{stat,M}(λ)}`. Proved from `lem:nuc_red` (b) and
`thm:matrix_typeall` (b). -/
theorem cor_matrix_gramshell_ub {α : ℝ} (hα : 0 < α) {QL : KM k} (hQL : QL.PosDef) :
    ∃ C : KM k → ℝ, ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → UnitV V →
      ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ M : KM k, M.PosDef → ∀ lam > 0, ∀ ν : Fin m → ℝ, IntType ν →
        limsup (fun j => ((EVsh (n j) (p j) QL (Set.range (rowsV V)) : ℝ) : EReal)) atTop ≤
          ((1 / 2 * trace M⁻¹ : ℝ) : EReal) + SstatNu α lam V μ (.quad (HM QL M)) ν (C M) := by
  have hex : ∀ M : KM k, ∃ C : ℝ, M.PosDef → TypeAllB α (.quad (HM QL M)) C := fun M => by
    by_cases hM : M.PosDef
    · obtain ⟨C, hC⟩ := thm_matrix_typeall_b hα (ℓ := .quad (HM QL M)) (HM_posDef hQL hM)
      exact ⟨C, fun _ => fun {m V μ} => hC⟩
    · exact ⟨0, fun h => absurd h hM⟩
  choose C hC using hex
  exact ⟨C, fun hV hU n p hs M hM lam hlam ν hν =>
    cor_matrix_gramshell_ub_of hα hQL (fun M hM => hC M hM) hV hU hs M hM hlam hν⟩

/-- **`cor:matrix_gramshell`**, the limit: if `Λ` satisfies `hyp:Ctype_k`, then
`E V₁/n → inf_M {½tr(M⁻¹) + lim_λ inf_ν 𝒮^ν_M(λ)}`. Proved from `cor:matrix_compact` (a) and the finite net of
`lem:nuc_red` (b) (`nuc_net`). -/
theorem cor_matrix_gramshell_lim {α : ℝ} (hα : 0 < α) {QL : KM k} (hQL : QL.PosDef)
    {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (hC : HypCtype V μ) :
    ∃ L : KM k → ℝ,
      (∀ M : KM k, M.PosDef →
        Tendsto (fun lam => infS α lam V μ (.quad (HM QL M)) 0) atTop (𝓝 ((L M : ℝ) : EReal))) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p →
        Tendsto (fun j => EVsh (n j) (p j) QL (Set.range (rowsV V))) atTop
          (𝓝 (sInf ((fun M : KM k => 1 / 2 * trace M⁻¹ + L M) '' {M | M.PosDef}))) :=
  cor_matrix_gramshell_lim_of hα hQL hV hU fun M hM =>
    (cor_matrix_compact_ab hV hU hC hα (ℓ := .quad (HM QL M)) (HM_posDef hQL hM) (G := 0)
      continuousOn_const).2

end GaussianComparison.Cascade
