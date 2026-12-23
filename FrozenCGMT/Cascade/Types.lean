/-
Paper V, `sec:type_k`: one-body functionals on paths, and the functional at fixed type (`eq:onebody`, `lem:functionals`,
`eq:gnu`, `lem:gtype`, `eq:Snu`, `lem:usc`).

**Status: statements only.** Every theorem in this file is a stub (`sorry`). See `docs/paper5.md`.

Formulation.
* *Paths.* `𝒬` is `QP k`: functions `q : ℝ → KM k` that on `[0,1)` are positive semi-definite, non-decreasing,
  right-continuous and bounded. Values outside `[0,1)` play no role. `QLe Q` is `𝒬_{⪯Q}`, and `L1d` the `L¹` distance.
  `stp r q` is the step path of a tuple, `smp r q` the tuple of samples `q(lδ)` of a path.
* *Extension to paths.* A functional of tuples is extended to `𝒬` as the limit over `r` of its values on the samples
  (`psiF`, `TinQ`, `nuStar`). `lem_functionals_a` says that the limit exists and that on step paths it is the original value,
  whatever the depth.
* *Gradients.* `∂ψ_f(q)` is the `L¹` limit in `𝒬_{⪯I}` of the level averages `E⟨x¹(x²)ᵀ⟩_l` on the samples (`IsDPsi`,
  `dpsiF`), and `∂g_ν(q) = ∂ψ_{f*}(q)` for a maximiser `f*` (`dgnu`). These paths are chosen with `Classical.epsilon`;
  the lemmas say that they exist.
* *Losses.* `Loss k` has the two cases of the paper: `lip u Q_L` (Lipschitz, `∇u∇uᵀ ⪯ Q_L` almost everywhere) and
  `quad H` (`u(y) = ½yᵀHy`). `Loss.𝒜` is the set over which `A` runs.
* *Extended reals.* `𝒮^ν(λ)` is `EReal`-valued. For quadratic losses `inf_A 𝒫^ν(A,B)` runs over the unbounded set `𝒬`,
  and it can be `−∞` (for `Λ = {±1}` and `B ≡ 1`). A real-valued infimum would be `0` there.
* The normalisation `|x| ≤ 1` on `Λ` is the hypothesis `UnitV V`.
-/
import FrozenCGMT.Cascade.Lower

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Static FrozenCGMT.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Cascade

variable {n p k r m : ℕ}

/-! ### Paths -/

/-- `𝒬`: bounded right-continuous paths `[0,1) → 𝕊_k^+`, non-decreasing in the Loewner order. -/
def QP (k : ℕ) : Set (ℝ → KM k) :=
  {q | (∀ s ∈ Set.Ico (0 : ℝ) 1, (q s).PosSemidef) ∧
    (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1, s ≤ t → (q t - q s).PosSemidef) ∧
    (∀ s ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt q (Set.Ici s) s) ∧
    ∃ M : ℝ, ∀ s ∈ Set.Ico (0 : ℝ) 1, (M • (1 : KM k) - q s).PosSemidef}

/-- `𝒬_{⪯Q}`. -/
def QLe (Q : KM k) : Set (ℝ → KM k) := {q | q ∈ QP k ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1, (Q - q s).PosSemidef}

/-- `∫₀¹ ‖q(s) − q'(s)‖_F ds`. -/
def L1d (q q' : ℝ → KM k) : ℝ := ∫ s in (0 : ℝ)..1, nF (q s - q' s)

/-- `∫₀¹ ⟨q(s), q'(s)⟩_F ds`. -/
def ipP (q q' : ℝ → KM k) : ℝ := ∫ s in (0 : ℝ)..1, frob (q s) (q' s)

/-- The step path of depth `r` with values `q_l` on `[lδ, (l+1)δ)`. -/
def stp (r : ℕ) (q : ℕ → KM k) (s : ℝ) : KM k := q ⌊s * (r + 1)⌋₊

/-- The samples `q(lδ)` of a path. -/
def smp (r : ℕ) (q : ℝ → KM k) (l : ℕ) : KM k := q (zt r l)

/-! ### One-body functionals -/

/-- The points of `Λ` lie in the unit ball. -/
def UnitV (V : Fin m → Fin k → ℝ) : Prop := ∀ x, V x ⬝ᵥ V x ≤ 1

/-- Standard Gaussian marks in `ℝ^k`. -/
abbrev gK (k : ℕ) : ℕ → Measure (Fin k → ℝ) := fun _ => gaussV (E := Fin k) 1

/-- The cascade field `w^q_γ ∈ ℝ^k` with covariance `q_{γ∧γ'}`. -/
def wq (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) : Fin k → ℝ := ∑ l : Fin (r + 1), msq (q l - prevM q l) *ᵥ ω l

/-- `μ` as a measure on the labels of `Λ`. -/
def muM (μ : Fin m → ℝ) : Measure (Fin m) := ∑ x, ENNReal.ofReal (μ x) • Measure.dirac x

/-- The exponent `√2 w^q_γ·x − xᵀq_r x + f(x)`. -/
def Hq (V : Fin m → Fin k → ℝ) (f : Fin m → ℝ) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) (x : Fin m) : ℝ :=
  √2 * (wq q ω ⬝ᵥ V x) - V x ⬝ᵥ (q r *ᵥ V x) + f x

/-- `ψ_f(q)` for a step path of depth `r` (`eq:onebody`). -/
def psiStep (V : Fin m → Fin k → ℝ) (μ f : Fin m → ℝ) (r : ℕ) (q : ℕ → KM k) : ℝ :=
  -casc (r := r) (gK k) (lfE (muM μ) (Hq V f q))

/-- `𝖳_in^Q[q]` for a step path of depth `r` (`eq:onebody`). -/
def TinStep (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (Q : KM k) (r : ℕ) (q : ℕ → KM k) : ℝ :=
  -lam⁻¹ * casc (r := r) (gK k)
    (lfE (gaussV (E := Fin k) 1) fun ω ξ => -lam * u (wq q ω + msq (Q - q r) *ᵥ ξ))

/-- `ψ_f` on `𝒬`. -/
def psiF (V : Fin m → Fin k → ℝ) (μ f : Fin m → ℝ) (q : ℝ → KM k) : ℝ :=
  limUnder atTop fun r => psiStep V μ f r (smp r q)

/-- `𝖳_in^Q` on `𝒬_{⪯Q}`. -/
def TinQ (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (Q : KM k) (q : ℝ → KM k) : ℝ :=
  limUnder atTop fun r => TinStep lam u Q r (smp r q)

/-- `E⟨x¹(x²)ᵀ⟩_{q,f,l}` for a step path. -/
def dpsiStep (V : Fin m → Fin k → ℝ) (μ f : Fin m → ℝ) (r : ℕ) (q : ℕ → KM k) (l : ℕ) : KM k :=
  Matrix.of fun i j => lev (r := r) (gK k) (muM μ) (Hq V f q) l fun x y => V x.2 i * V y.2 j

/-- `D = ∂ψ_f(q)`: `D ∈ 𝒬_{⪯I}` is the `L¹` limit of the level averages on the samples of `q`. -/
def IsDPsi (V : Fin m → Fin k → ℝ) (μ f : Fin m → ℝ) (q D : ℝ → KM k) : Prop :=
  D ∈ QLe (1 : KM k) ∧ Tendsto (fun r => L1d (stp r (dpsiStep V μ f r (smp r q))) D) atTop (𝓝 0)

/-- `∂ψ_f(q)`. -/
def dpsiF (V : Fin m → Fin k → ℝ) (μ f : Fin m → ℝ) (q : ℝ → KM k) : ℝ → KM k :=
  Classical.epsilon (IsDPsi V μ f q)

/-- `u` is Lipschitz, or `u(y) = ½yᵀHy` with `H ≻ 0`. -/
def LipOrQuad (u : (Fin k → ℝ) → ℝ) : Prop := (∃ c, LipschitzWith c u) ∨ ∃ H : KM k, H.PosDef ∧ u = quadU H

/-- **`lem:functionals` (a)**, for `ψ_f`: on step paths the value does not depend on the depth, the extension to `𝒬` is
well defined, and it is `1`-Lipschitz in `∫‖·‖_F`. -/
theorem lem_functionals_a_psi {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V)
    (f : Fin m → ℝ) :
    (∀ (r : ℕ) (q : ℕ → KM k), MonoT r q → psiF V μ f (stp r q) = psiStep V μ f r q) ∧
    (∀ q ∈ QP k, Tendsto (fun r => psiStep V μ f r (smp r q)) atTop (𝓝 (psiF V μ f q))) ∧
    ∀ q ∈ QP k, ∀ q' ∈ QP k, |psiF V μ f q - psiF V μ f q'| ≤ L1d q q' := by
  sorry

/-- **`lem:functionals` (a)**, for `𝖳_in^Q`: the same with a constant depending on `(λ,u,Q)`, and continuity in
`(Q,q)`. -/
theorem lem_functionals_a_in {lam : ℝ} (hlam : 0 < lam) {u : (Fin k → ℝ) → ℝ} (hu : LipOrQuad u) :
    (∀ Q : KM k, Q.PosSemidef →
      (∀ (r : ℕ) (q : ℕ → KM k), MonoT r q → (Q - q r).PosSemidef →
        TinQ lam u Q (stp r q) = TinStep lam u Q r q) ∧
      (∀ q ∈ QLe Q, Tendsto (fun r => TinStep lam u Q r (smp r q)) atTop (𝓝 (TinQ lam u Q q))) ∧
      ∃ C, ∀ q ∈ QLe Q, ∀ q' ∈ QLe Q, |TinQ lam u Q q - TinQ lam u Q q'| ≤ C * L1d q q') ∧
    ∀ (Q : ℕ → KM k) (Q₀ : KM k) (q : ℕ → ℝ → KM k) (q₀ : ℝ → KM k), (∀ j, (Q j).PosSemidef) → Q₀.PosSemidef →
      (∀ j, q j ∈ QLe (Q j)) → q₀ ∈ QLe Q₀ → Tendsto Q atTop (𝓝 Q₀) → Tendsto (fun j => L1d (q j) q₀) atTop (𝓝 0) →
        Tendsto (fun j => TinQ lam u (Q j) (q j)) atTop (𝓝 (TinQ lam u Q₀ q₀)) := by
  sorry

/-- **`lem:functionals` (b)**: averages `E⟨φ⟩_{q,f}` of bounded functions of `s` replicas `x¹,…,x^s` and their tree
overlaps are Lipschitz in `q`, with a constant `C_s‖φ‖_∞` that does not depend on the depth. The extension to `𝒬` follows
from this bound; it is used only through `lem_functionals_c` and `nuStar`. -/
theorem lem_functionals_b (k : ℕ) : ∃ C : ℕ → ℝ, ∀ {m r s : ℕ} {V : Fin m → Fin k → ℝ} {μ f : Fin m → ℝ},
    FinSet V μ → UnitV V → 1 ≤ r → ∀ (φ : (Fin s → Fin m) → (Fin s → Fin s → ℕ) → ℝ) (M : ℝ), (∀ x j, |φ x j| ≤ M) →
    ∀ q q' : ℕ → KM k, MonoT r q → MonoT r q' →
      let av := fun q : ℕ → KM k => repE (treeLaw (gK k)) (gibbsT (r := r) (muM μ) (Hq V f q)) s fun _ c =>
        φ (fun i => (c i).2) fun i j => meet (c i).1 (c j).1
      |av q - av q'| ≤ C s * M * (dl r * ∑ l ∈ range (r + 1), nF (q l - q' l)) := by
  sorry

/-- **`lem:functionals` (c)**: `d/dθ ψ_f(q + θ(q'−q))|_{θ=0⁺} = ∫₀¹⟨q'(s) − q(s), ∂ψ_f(q)(s)⟩ ds`, where
`∂ψ_f(q) ∈ 𝒬_{⪯I}` exists, and for a step path has the values `E⟨x¹(x²)ᵀ⟩_{q,f,l}`. -/
theorem lem_functionals_c {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) :
    (∀ q ∈ QP k, IsDPsi V μ f q (dpsiF V μ f q)) ∧
    (∀ (r : ℕ) (q : ℕ → KM k), MonoT r q → IsDPsi V μ f (stp r q) (stp r (dpsiStep V μ f r q))) ∧
    ∀ q ∈ QP k, ∀ q' ∈ QP k, HasDerivWithinAt (fun θ : ℝ => psiF V μ f (q + θ • (q' - q)))
      (ipP (q' - q) (dpsiF V μ f q)) (Set.Ici 0) 0 := by
  sorry

/-! ### Fixing the type -/

/-- `g_ν(q) = sup_f {ψ_f(q) + Σ_x ν_x f(x)}` (`eq:gnu`). -/
def gnu (V : Fin m → Fin k → ℝ) (μ ν : Fin m → ℝ) (q : ℝ → KM k) : ℝ :=
  sSup (Set.range fun f : Fin m → ℝ => psiF V μ f q + ∑ x, ν x * f x)

/-- `f` attains the supremum in `g_ν(q)`. -/
def IsFstar (V : Fin m → Fin k → ℝ) (μ ν : Fin m → ℝ) (q : ℝ → KM k) (f : Fin m → ℝ) : Prop :=
  IsMaxOn (fun f : Fin m → ℝ => psiF V μ f q + ∑ x, ν x * f x) Set.univ f

/-- `∂g_ν(q) = ∂ψ_{f*}(q)` for a maximiser `f*`. -/
def dgnu (V : Fin m → Fin k → ℝ) (μ ν : Fin m → ℝ) (q : ℝ → KM k) : ℝ → KM k :=
  dpsiF V μ (Classical.epsilon (IsFstar V μ ν q)) q

/-- `ν*(q,f)`, the law of `x` under `E⟨·⟩_{q,f}`. -/
def nuStar (V : Fin m → Fin k → ℝ) (μ f : Fin m → ℝ) (q : ℝ → KM k) (x₀ : Fin m) : ℝ :=
  limUnder atTop fun r => oneB (r := r) (gK k) (muM μ) (Hq V f (smp r q)) fun x => if x.2 = x₀ then 1 else 0

/-- `ν` is in the relative interior of the simplex `𝒫(Λ)`. -/
def IntType (ν : Fin m → ℝ) : Prop := ν ∈ stdSimplex ℝ (Fin m) ∧ ∀ x, 0 < ν x

/-- **`lem:gtype` (a)**: `g_ν(0) = KL(ν|μ)`, `g_ν` is `1`-Lipschitz, and `(ν,q) ↦ g_ν(q)` is continuous on `𝒫(Λ) × 𝒬`. -/
theorem lem_gtype_a {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) :
    (∀ ν ∈ stdSimplex ℝ (Fin m), gnu V μ ν 0 = ∑ x, ν x * log (ν x / μ x) ∧
      (∀ q ∈ QP k, BddAbove (Set.range fun f : Fin m → ℝ => psiF V μ f q + ∑ x, ν x * f x)) ∧
      ∀ q ∈ QP k, ∀ q' ∈ QP k, |gnu V μ ν q - gnu V μ ν q'| ≤ L1d q q') ∧
    ∀ (ν : ℕ → Fin m → ℝ) (ν₀ : Fin m → ℝ) (q : ℕ → ℝ → KM k) (q₀ : ℝ → KM k),
      (∀ j, ν j ∈ stdSimplex ℝ (Fin m)) → (∀ j, q j ∈ QP k) → q₀ ∈ QP k → Tendsto ν atTop (𝓝 ν₀) →
      Tendsto (fun j => L1d (q j) q₀) atTop (𝓝 0) →
        Tendsto (fun j => gnu V μ (ν j) (q j)) atTop (𝓝 (gnu V μ ν₀ q₀)) := by
  sorry

/-- **`lem:gtype` (b)**: `ψ_f(q) = min_ν {g_ν(q) − Σ_x ν_x f(x)}`, and the unique minimiser is `ν*(q,f)`. -/
theorem lem_gtype_b {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
    {q : ℝ → KM k} (hq : q ∈ QP k) :
    nuStar V μ f q ∈ stdSimplex ℝ (Fin m) ∧
    ∀ ν ∈ stdSimplex ℝ (Fin m), psiF V μ f q ≤ gnu V μ ν q - ∑ x, ν x * f x ∧
      (psiF V μ f q = gnu V μ ν q - ∑ x, ν x * f x ↔ ν = nuStar V μ f q) := by
  sorry

/-- **`lem:gtype` (c)**: for `ν` in the relative interior the supremum in `g_ν(q)` is attained, uniquely up to an additive
constant; `g_ν` has the directional derivative `∫₀¹⟨q' − q, ∂g_ν(q)⟩`; and `∂g_ν(q)` is weakly continuous in `(ν,q)`. -/
theorem lem_gtype_c {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {ν : Fin m → ℝ}
    (hν : IntType ν) {q : ℝ → KM k} (hq : q ∈ QP k) :
    (∃ f, IsFstar V μ ν q f) ∧
    (∀ f f' : Fin m → ℝ, IsFstar V μ ν q f → IsFstar V μ ν q f' → ∃ c, ∀ x, f' x = f x + c) ∧
    (∀ q' ∈ QP k, HasDerivWithinAt (fun θ : ℝ => gnu V μ ν (q + θ • (q' - q)))
      (ipP (q' - q) (dgnu V μ ν q)) (Set.Ici 0) 0) ∧
    ∀ (νs : ℕ → Fin m → ℝ) (qs : ℕ → ℝ → KM k), (∀ j, νs j ∈ stdSimplex ℝ (Fin m)) → (∀ j, qs j ∈ QP k) →
      (∃ M : ℝ, ∀ j, qs j ∈ QLe (M • (1 : KM k))) → Tendsto νs atTop (𝓝 ν) →
      Tendsto (fun j => L1d (qs j) q) atTop (𝓝 0) →
      ∀ h : ℝ → KM k, (∀ a b, MemLp (fun s => h s a b) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) →
        Tendsto (fun j => ipP h (dgnu V μ (νs j) (qs j))) atTop (𝓝 (ipP h (dgnu V μ ν q))) := by
  sorry

/-! ### The formula at fixed type -/

/-- The row losses of `sec:product`: `lip u Q_L` and `quad H`. -/
inductive Loss (k : ℕ) where
  /-- a Lipschitz loss `u` with `∇u∇uᵀ ⪯ Q_L` almost everywhere -/
  | lip (u : (Fin k → ℝ) → ℝ) (QL : KM k)
  /-- the quadratic loss `½yᵀHy` -/
  | quad (H : KM k)

/-- The function `u`. -/
def Loss.u : Loss k → (Fin k → ℝ) → ℝ
  | .lip u _ => u
  | .quad H => quadU H

/-- The hypotheses on the loss. -/
def Loss.OK : Loss k → Prop
  | .lip u QL => (∃ c, LipschitzWith c u) ∧ QL.PosSemidef ∧
      ∀ᵐ y ∂gaussV (E := Fin k) 1, (QL - vecMulVec (gradU u y) (gradU u y)).PosSemidef
  | .quad H => H.PosDef

/-- The set `𝒜` of outer paths: `𝒬_{⪯Q_L}` for Lipschitz losses, `𝒬` for quadratic ones. -/
def Loss.𝒜 : Loss k → Set (ℝ → KM k)
  | .lip _ QL => QLe QL
  | .quad _ => QP k

/-- `T̂_out^ν[A] = g_ν(λ²αA/2)/(αλ)` (`eq:gnu`). -/
def ToutNu (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ ν : Fin m → ℝ) (A : ℝ → KM k) : ℝ :=
  (α * lam)⁻¹ * gnu V μ ν ((lam ^ 2 * α / 2) • A)

/-- `𝒫^ν(A,B) = T̂_out^ν[A] − (λ/2)∫⟨A,B⟩ + 𝖳_in^{Q_ν}[B]` (`eq:Snu`). -/
def Pnu (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) (ν : Fin m → ℝ) (A B : ℝ → KM k) : ℝ :=
  ToutNu α lam V μ ν A - lam / 2 * ipP A B + TinQ lam ℓ.u (Qty V ν) B

/-- `𝒮^ν(λ) = sup_{B ∈ 𝒬_{⪯Q_ν}} inf_{A ∈ 𝒜} 𝒫^ν(A,B)` (`eq:Snu`), in the extended reals. -/
def Snu (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) (ν : Fin m → ℝ) : EReal :=
  ⨆ B ∈ QLe (Qty V ν), ⨅ A ∈ ℓ.𝒜, ((Pnu α lam V μ ℓ ν A B : ℝ) : EReal)

/-- **`lem:usc`** (dependence on the type): `𝒮^ν(λ)` is finite, `ν ↦ 𝒮^ν(λ)` is upper semicontinuous on `𝒫(Λ)`, and for Lipschitz `u` it is
continuous at every `ν` in the relative interior. -/
theorem lem_usc {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) {ℓ : Loss k} (hℓ : ℓ.OK) :
    (∀ ν ∈ stdSimplex ℝ (Fin m), Snu α lam V μ ℓ ν ≠ ⊤ ∧ Snu α lam V μ ℓ ν ≠ ⊥) ∧
    UpperSemicontinuousOn (Snu α lam V μ ℓ) (stdSimplex ℝ (Fin m)) ∧
    ∀ (u : (Fin k → ℝ) → ℝ) (QL : KM k), ℓ = .lip u QL → ∀ ν, IntType ν →
      ContinuousWithinAt (Snu α lam V μ ℓ) (stdSimplex ℝ (Fin m)) ν := by
  sorry

end FrozenCGMT.Cascade
