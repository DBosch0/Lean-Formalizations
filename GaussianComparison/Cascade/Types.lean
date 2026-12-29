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
import GaussianComparison.Cascade.Lower

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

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

-- `lem_functionals_a_psi` (`lem:functionals` (a) for `ψ_f`) is proved in `PsiExt.lean`.

-- `lem_functionals_a_in` (`lem:functionals` (a) for `𝖳_in^Q`) is proved in `TinQuadLip.lean` (Lipschitz losses in
-- `TinExt.lean`, quadratic losses in `TinQuadLip.lean`).

-- `lem_functionals_b` (`lem:functionals` (b)) is proved in `FunctionalsB.lean`.

-- `lem_functionals_c` (`lem:functionals` (c)) is proved in `FunctionalsC.lean`.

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

-- `lem_gtype_a` (`lem:gtype` (a)) is proved in `GType.lean`.

-- `lem_gtype_b` (`lem:gtype` (b)) is proved in `GTypeB.lean`.

-- `lem_gtype_c` (`lem:gtype` (c)) is proved in `GTypeC.lean`.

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

-- `lem_usc` (`lem:usc`) is proved in `Usc.lean` (Helly's selection theorem for paths in `Helly.lean`).

end GaussianComparison.Cascade
