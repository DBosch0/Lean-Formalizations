/-
Paper V, `sec:nosync` and `app:shells`: matrix comparison without synchronization (`lem:compact_shells`,
`thm:sympath_nosync`, `cor:gordon_nosync`, `cor:kbounds_nosync`).

**Status.** This file holds the definitions. `lem:compact_shells` (a) and (b) are proved in `Shells.lean`,
`thm:sympath_nosync` in `SymPathNS.lean`; `cor:gordon_nosync` and `cor:kbounds_nosync` are stated in `NoSyncCor.lean`.
See `docs/paper5.md`.

These are Paper II's `thm_mgordon` and Paper III's `thm_sympath`, `cor_kbounds`, with a rate and without the hypothesis
`SyncFact`.

Formulation.
* *Non-asymptotic constants.* The paper lets `n/p → α` and has constants depending on `α`. Here they depend on a
  number `ab` with `n/p ≤ ab` and `p/n ≤ ab`, and the bounds hold for every such `n, p > 0`. This implies the paper's
  form.
* `EV1` is `E V₁`, and `EVc Âₜ B̂ S_L S_R f 0` is `E V₀^A` with `ÂₜÂₜᵀ = A`, `B̂B̂ᵀ = Q_R` (Paper II). The set-up asks only
  for `Q_L, Q_R ⪰ 0`.
* `ϖ` is a `Modulus` (Paper II): non-negative, tending to `0` at `0`, and non-decreasing, as in the paper.
* A net is a finite family of points; `MinNet` is a net with the smallest number of points.
* In `lem_compact_shells_b` the outer points have `k` more rows and the matrix has `k` more columns, still with entries
  of variance `1/p`. Paper II's `Zc` would give them variance `1/(p+k)`, hence the factor `√((p+k)/p)`.
-/
import GaussianComparison.Cascade.SkewTheta
import GaussianComparison.Static.OffShell

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### Nets, the soft maximum, and shells -/

/-- A net with the smallest number of points. -/
def MinNet {m k a : ℕ} (c : ℝ) (S : Set (Mat m k)) (N : Fin a → Mat m k) (η : ℝ) : Prop :=
  IsNet c S N η ∧ ∀ (b : ℕ) (N' : Fin b → Mat m k), IsNet c S N' η → a ≤ b

/-- `Φ_{R,β}(Y) = β⁻¹ log(|𝒩|⁻¹ Σ_{L ∈ 𝒩} e^{β[tr(LᵀY) + f(L,R)]})`, the soft maximum over a net. -/
def PhiB {a : ℕ} (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) (β : ℝ) (R : Mat p k) (Y : Mat n k) : ℝ :=
  β⁻¹ * log ((a : ℝ)⁻¹ * ∑ i, exp (β * (trace ((NL i)ᵀ * Y) + f (NL i) R)))

/-- The uniform probability on the points of a net. -/
def unifNet {b : ℕ} (NR : Fin b → Mat p k) : Measure (Mat p k) := (b : ENNReal)⁻¹ • ∑ i, Measure.dirac (NR i)

/-- The first `p` rows. -/
def topB (R : Mat (p + k) k) : Mat p k := R.submatrix (Fin.castAdd k) id

/-- `E V₁` for an outer set in `ℝ^{(p+k)×k}` and an `n × (p+k)` matrix with entries of variance `1/p`, where `f` sees
the first `p` rows. -/
def EV1ext (SL : Set (Mat n k)) (SR : Set (Mat (p + k) k)) (f : Mat n k → Mat p k → ℝ) : ℝ :=
  ∫ ω, mmSet SL SR (fun L R => √(((p + k : ℕ) : ℝ) / p) * Zc L R ω + f L (topB R)) ∂gam n (p + k) k

/-- The hypotheses of `lem:compact_shells`: compact non-empty index sets in balls, and a modulus of continuity. -/
structure BallSets (n p k : ℕ) (CL CR : ℝ) (SL : Set (Mat n k)) (SR : Set (Mat p k)) (ϖ : ℝ → ℝ)
    (f : Mat n k → Mat p k → ℝ) : Prop where
  hn : 0 < n
  hp : 0 < p
  cptL : IsCompact SL
  cptR : IsCompact SR
  neL : SL.Nonempty
  neR : SR.Nonempty
  bdL : ∀ L ∈ SL, frob L L ≤ n * CL
  bdR : ∀ R ∈ SR, frob R R ≤ p * CR
  modu : Modulus ϖ
  cont : ModCont ϖ SL SR f

/-! `lem:compact_shells` (a) is `lem_compact_shells_a` in `GaussianComparison/Cascade/Shells.lean`. -/

/-! `lem:compact_shells` (b) is `lem_compact_shells_b` in `GaussianComparison/Cascade/Shells.lean`. -/

/-! ### The transport identity and its consequences -/

/-- The set-up of `sec:nosync`: compact non-empty index sets on Gram shells and a modulus of continuity. -/
structure ShellSets (n p : ℕ) (QL QR : KM k) (SL : Set (Mat n k)) (SR : Set (Mat p k)) (ϖ : ℝ → ℝ)
    (f : Mat n k → Mat p k → ℝ) : Prop where
  hn : 0 < n
  hp : 0 < p
  hQL : QL.PosSemidef
  hQR : QR.PosSemidef
  cptL : IsCompact SL
  cptR : IsCompact SR
  neL : SL.Nonempty
  neR : SR.Nonempty
  shL : ∀ L ∈ SL, OnShell (n : ℝ) QL L
  shR : ∀ R ∈ SR, OnShell (p : ℝ) QR R
  modu : Modulus ϖ
  cont : ModCont ϖ SL SR f

/-- The states `eq:transportpath`: `a_l(t) = ε(1 + lδ)I + ∫_{1−t}^1 Λ`, `b_l(t) = tQ_R`. -/
def trSt (r : ℕ) (Λ : ℝ → KM k) (QR : KM k) (ε t : ℝ) : State k :=
  (t, fun l => (ε * (1 + l * dl r)) • (1 : KM k) + Apath Λ (1 - t), fun _ => t • QR)

/-! `thm:sympath_nosync` is proved in `SymPathNS.lean`; `cor:gordon_nosync` and `cor:kbounds_nosync` are stated in
`NoSyncCor.lean`. -/

end GaussianComparison.Cascade
