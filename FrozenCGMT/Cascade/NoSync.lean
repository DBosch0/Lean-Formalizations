/-
Paper V, `sec:nosync` and `app:shells`: matrix comparison without synchronization (`lem:compact_shells`,
`thm:sympath_nosync`, `cor:gordon_nosync`, `cor:kbounds_nosync`).

**Status: statements only.** Every theorem in this file is a stub (`sorry`). See `docs/paper5.md`.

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
import FrozenCGMT.Cascade.Interp
import FrozenCGMT.Static.OffShell

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Static FrozenCGMT.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Cascade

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

/-- **`lem:compact_shells` (a)** (nets and smoothing). -/
theorem lem_compact_shells_a (k : ℕ) (ab CL CR : ℝ) : ∃ C > 0, ∀ (n p : ℕ) (SL : Set (Mat n k)) (SR : Set (Mat p k))
    (ϖ : ℝ → ℝ) (f : Mat n k → Mat p k → ℝ), BallSets n p k CL CR SL SR ϖ f →
    (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab → ∀ η ∈ Set.Ioc (0 : ℝ) 1,
    ∀ (a b : ℕ) (NL : Fin a → Mat n k) (NR : Fin b → Mat p k), MinNet n SL NL η → MinNet p SR NR η →
      log b ≤ p * k * log (1 + 2 * √CR / η) ∧ log a ≤ n * k * log (1 + 2 * √CL / η) ∧
      ∀ β > 0,
        (∀ R, ConvexOn ℝ Set.univ (PhiB NL f β R) ∧ ContDiff ℝ (⊤ : ℕ∞) (PhiB NL f β R)) ∧
        (∀ QL : KM k, SL ⊆ shell n QL →
          ∀ R Y, ((n : ℝ) • QL - (gradM (PhiB NL f β R) Y)ᵀ * gradM (PhiB NL f β R) Y).PosSemidef) ∧
        |(∫ ω, sInf (Set.range fun i => PhiB NL f β (NR i) (Xc ω * NR i)) ∂gam n p k) / n - EV1 SL SR f / n| ≤
          C * (η + ϖ η + 1 / β * log (C / η)) := by
  sorry

/-- **`lem:compact_shells` (b)** (reduction to shells). Up to `C√η + ϖ(η) + o(1)`, `E V₁/n` is the minimum of at most
`(C/η)^{k(k+1)/2}` values of the same problem, each with a finite outer set on an exact Gram shell in
`ℝ^{(p+k)×k}`, whose points have their first `p` rows in `I_R`. -/
theorem lem_compact_shells_b (k : ℕ) {α : ℝ} (hα : 0 < α) (CL CR : ℝ) : ∃ C > 0, ∀ (n p : ℕ → ℕ),
    Sizes α n p → ∀ (SL : ∀ j, Set (Mat (n j) k)) (SR : ∀ j, Set (Mat (p j) k)) (ϖ : ℝ → ℝ)
    (f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ), (∀ j, BallSets (n j) (p j) k CL CR (SL j) (SR j) ϖ (f j)) →
    ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧ ∀ j,
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ (C / η) ^ ((k : ℝ) * (k + 1) / 2) ∧
        ∃ (Q : Fin m → KM k) (SR' : Fin m → Set (Mat (p j + k) k)),
          (∀ i, (Q i).PosSemidef ∧ (SR' i).Finite ∧ (SR' i).Nonempty ∧
            ∀ R ∈ SR' i, OnShell (p j : ℝ) (Q i) R ∧ topB R ∈ SR j) ∧
          |EV1 (SL j) (SR j) (f j) / n j - sInf (Set.range fun i => EV1ext (SL j) (SR' i) (f j) / n j)| ≤
            C * √η + ϖ η + ρ j := by
  sorry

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

/-- **`thm:sympath_nosync`** (transport identity, `eq:sympath_nosync`). For `Λ : [0,1] → 𝕊_k` measurable with
`‖Λ‖_op ≤ λ₀` and `A(t) = ∫_t^1 Λ ⪰ 0`, the difference `(E V₁ − E V₀^{A(0)})/n` is
`(λ/2) ∫₀¹ E⟨⟨sym Γ_L¹² − Λ(1−t), sym Γ_R¹² − Q_R⟩_F⟩_t dt` up to an explicit error. No synchronization is used. -/
theorem thm_sympath_nosync {k : ℕ} (ab lam0 : ℝ) (QL QR : KM k) : ∃ C > 0, ∀ (n p : ℕ) (SL : Set (Mat n k))
    (SR : Set (Mat p k)) (ϖ : ℝ → ℝ) (f : Mat n k → Mat p k → ℝ), ShellSets n p QL QR SL SR ϖ f →
    (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab →
    ∀ (Λ : ℝ → KM k), PathLam Λ →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (lam0 • (1 : KM k) - Λ t).PosSemidef ∧ (lam0 • (1 : KM k) + Λ t).PosSemidef) →
    ∀ (Ah0 Bh : KM k), Ah0 * Ah0ᵀ = Apath Λ 0 → Bh * Bhᵀ = QR →
    ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ β ≥ (1 : ℝ), ∀ lam ≥ (1 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ r ≥ 1,
    ∀ (a b : ℕ) (NL : Fin a → Mat n k) (NR : Fin b → Mat p k), MinNet n SL NL η → MinNet p SR NR η →
      |(EV1 SL SR f - EVc Ah0 Bh SL SR f 0) / n -
        lam / 2 * ∫ t in (0 : ℝ)..1, pairB (r := r) (mkL n p k) (unifNet NR)
          ((Sys.mk lam (unifNet NR) (PhiB NL f β)).H (trSt r Λ QR ε t)) fun _ x y =>
            frob (symPart ((Sys.mk lam (unifNet NR) (PhiB NL f β)).ovLL (trSt r Λ QR ε t) x y) - Λ (1 - t))
              (symPart (ovRR x y) - QR)| ≤
        C * (η + ϖ η + (1 / β + 1 / lam) * log (C / η) + lam * ε +
          lam * ((lam ^ 2 * ε * p) ^ (-(1 / 6) : ℝ) + ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ))) := by
  sorry

/-- **`cor:gordon_nosync`** (matrix Gordon inequality with a rate): for every `k` and all `p ≥ 2`,
`(E V₁ − E V₀^{Q_L})/n ≥ −C(p^{−1/12} log p + ϖ(C p^{−1/12}))`, without synchronization. -/
theorem cor_gordon_nosync {k : ℕ} (hk : 1 ≤ k) (ab : ℝ) (QL QR : KM k) : ∃ C > 0, ∀ (n p : ℕ)
    (SL : Set (Mat n k)) (SR : Set (Mat p k)) (ϖ : ℝ → ℝ) (f : Mat n k → Mat p k → ℝ),
    ShellSets n p QL QR SL SR ϖ f → (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab → 2 ≤ p →
    ∀ (Ah Bh : KM k), Ah * Ahᵀ = QL → Bh * Bhᵀ = QR →
      -(C * ((p : ℝ) ^ (-(1 / 12) : ℝ) * log p + ϖ (C * (p : ℝ) ^ (-(1 / 12) : ℝ)))) ≤
        (EV1 SL SR f - EVc Ah Bh SL SR f 0) / n := by
  sorry

/-- The inner solution `σ_R = ∇Φ_{R,β}(√(1−t) XR + √t hQ_R^{1/2})` of an outer net point, for a realisation of the
field. -/
def sigN {a : ℕ} (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) (β : ℝ) (QR : KM k) (t : ℝ)
    (ω : Noise n p k → ℝ) (R : Mat p k) : Mat n k :=
  gradM (PhiB NL f β R) (√(1 - t) • (Xc ω * R) + √t • (hc ω * msq QR))

/-- **`cor:kbounds_nosync`** (upper bound under inner positivity), without synchronization. If for all large `n`, all
`β ≥ 1`, `η ∈ (0,1)`, `t ∈ [0,1]`, every realisation of the field and all `R ≠ R'` in a minimal net,
`sym(σ_Rᵀσ_{R'})/n ⪰ Λ(1−t)`, then `limsup (E V₁ − E V₀^{A(0)})/n ≤ 0`. -/
theorem cor_kbounds_nosync {α : ℝ} (hα : 0 < α) {QL QR : KM k} {n p : ℕ → ℕ} (hs : Sizes α n p)
    {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)} {ϖ : ℝ → ℝ}
    {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hS : ∀ j, ShellSets (n j) (p j) QL QR (SL j) (SR j) ϖ (f j))
    {Λ : ℝ → KM k} (hΛ : PathLam Λ) {Ah0 Bh : KM k} (hA : Ah0 * Ah0ᵀ = Apath Λ 0) (hB : Bh * Bhᵀ = QR)
    (hpos : ∀ᶠ j in atTop, ∀ β ≥ (1 : ℝ), ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ (a b : ℕ) (NL : Fin a → Mat (n j) k) (NR : Fin b → Mat (p j) k), MinNet (n j) (SL j) NL η →
        MinNet (p j) (SR j) NR η → ∀ (ω : Noise (n j) (p j) k → ℝ) (i i' : Fin b), i ≠ i' →
          ((n j : ℝ)⁻¹ • symPart ((sigN NL (f j) β QR t ω (NR i))ᵀ * sigN NL (f j) β QR t ω (NR i')) -
            Λ (1 - t)).PosSemidef) :
    LimsupLe (fun j => (EV1 (SL j) (SR j) (f j) - EVc Ah0 Bh (SL j) (SR j) (f j) 0) / n j) 0 := by
  sorry

/-- **`cor:kbounds_nosync`**, last claim: `Λ ≡ 0` is allowed if `sym(LᵀL')/n ⪰ 0` for all `L, L'` in the convex hull of
`I_L`. -/
theorem cor_kbounds_nosync_hull {α : ℝ} (hα : 0 < α) {QL QR : KM k} {n p : ℕ → ℕ} (hs : Sizes α n p)
    {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)} {ϖ : ℝ → ℝ}
    {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hS : ∀ j, ShellSets (n j) (p j) QL QR (SL j) (SR j) ϖ (f j))
    {Bh : KM k} (hB : Bh * Bhᵀ = QR)
    (hpos : ∀ j, ∀ L ∈ convexHull ℝ (SL j), ∀ L' ∈ convexHull ℝ (SL j), (symPart (Lᵀ * L')).PosSemidef) :
    LimsupLe (fun j => (EV1 (SL j) (SR j) (f j) - EVc 0 Bh (SL j) (SR j) (f j) 0) / n j) 0 := by
  sorry

end FrozenCGMT.Cascade
