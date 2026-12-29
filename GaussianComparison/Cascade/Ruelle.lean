/-
Paper V (`paper5.tex`, "Upper bounds for non-convex Gaussian min–max problems"): Ruelle cascades and Gibbs averages
over them (`sec:functional`, `sec:sumrule`, `sec:app-gg`): `eq:ruelle`, `lem:cascade` (i)–(ii), `lem:logZ`, and the
statement of `fact:sync`.

**Status: statements only.** Every theorem in this file is a stub (`sorry`). See `docs/paper5.md`.

Formulation. There are two descriptions of a cascade average, and this file links them.

* *Recursive* (used for every functional of the paper). A `Branch M r` is one mark in `M` per depth `0, …, r`; the
  marks at depth `l` have law `P l`. With `ζ_l = l/(r+1)` (`zt`), `Xrec` is the recursion `eq:ruelle`,
  `X_{l−1} = ζ_l⁻¹ log E_l e^{ζ_l X_l}`, and `casc P leaf = E X₀`. The tilted law of a branch has density
  `∏_l W_l`, `W_l = e^{ζ_l(X_l − X_{l−1})}` (`Wt`). The two-replica average given `J = l` is `lev`, and the conditional
  averages given `𝒢_l` are `condB` (one replica) and `condPair` (two replicas).
* *Genuine* (needed for more than two replicas, i.e. for the Ghirlanda–Guerra identities, and for the fluctuations of
  the random free energy). The vertices of the tree are lists of naturals. The children of a vertex `u` at depth
  `l − 1` carry the points `Γ_i^{−1/ζ_l}` of a Poisson process of intensity `ζ_l x^{−1−ζ_l}dx`, where
  `Γ_0 < Γ_1 < ⋯` are partial sums of i.i.d. `Exp(1)` variables (`arr`); `rawW` is the product along the branch and
  `rpcW` the normalised weight `v_γ`. The Gibbs measure on pairs `(γ, s)` is `gibbsT`, a `Measure.tilted`.

`ruelle_log` (`eq:ruelle`), `lem_cascade_i` and `lem_cascade_ii` say that the two agree. They are classical
(Bolthausen–Sznitman; Panchenko's book, Ch. 2) and the paper cites them; Paper III's Lean files took the recursive form
as the definition.

`s` replicas from a random measure `G : Ω → Measure C` are averaged by `repE P G s F = E ∫ F dG^{⊗s}`.
-/
import GaussianComparison.Limit.Hier

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### The recursion -/

section Rec

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S]

/-- The marks along one root-to-leaf branch: one per depth `0, …, r`. -/
abbrev Branch (M : Type*) (r : ℕ) := Fin (r + 1) → M

/-- `δ = 1/(r+1)`. -/
def dl (r : ℕ) : ℝ := ((r : ℝ) + 1)⁻¹

/-- `ζ_l = lδ`. -/
def zt (r l : ℕ) : ℝ := l * dl r

/-- Breakpoints of a finite cascade. Values beyond r+1 are immaterial.
The increasing extension keeps the positivity lemmas independent of index bounds. -/
class Grid (r : ℕ) where
  level : ℕ → ℝ
  zero : level 0 = 0
  last : level (r+1) = 1
  mono : StrictMono level

/-- Paper V uses the equal mesh. Other grids are supplied locally. -/
instance (priority := low) uniformGrid (r : ℕ) : Grid r where
  level := zt r
  zero := by simp [zt]
  last := by
    simp only [zt,dl,Nat.cast_add,Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)
  mono := fun _ _ h => mul_lt_mul_of_pos_right (by exact_mod_cast h) (show 0 < dl r by unfold dl; positivity)

abbrev gridZ (r : ℕ) [Grid r] := Grid.level (r := r)

def splitMass (r : ℕ) [Grid r] (l : ℕ) := gridZ r (l+1) - gridZ r l

lemma uniform_splitMass (r l : ℕ) : splitMass r l = dl r := by
  change zt r (l+1) - zt r l = dl r
  simp [zt,add_mul]

lemma gridZ_lt_one (r : ℕ) [Grid r] {l : ℕ} (h : l ≤ r) : gridZ r l < 1 :=
  (Grid.mono (r := r) (Nat.lt_succ_of_le h)).trans_eq Grid.last

variable {r : ℕ} [Grid r]

/-- The law of the marks along one branch: independent, with law `P l` at depth `l`. -/
def brLaw (P : ℕ → Measure M) (r : ℕ) : Measure (Branch M r) := Measure.pi fun l : Fin (r + 1) => P l

/-- The recursion `eq:ruelle`, `X_r = leaf`, `X_{l−1} = ζ_l⁻¹ log E_l e^{ζ_l X_l}`: `Xrec P leaf m` is `X_{r−m}`
(`m ≤ r`). It depends on the marks of depth at most `r − m` only. -/
def Xrec (P : ℕ → Measure M) (leaf : Branch M r → ℝ) : ℕ → Branch M r → ℝ
  | 0 => leaf
  | m + 1 => fun ω => (gridZ r (r - m))⁻¹ * log (∫ z, exp (gridZ r (r - m) *
      Xrec P leaf m (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z)) ∂P (r - m))

/-- `E log Σ_γ v_γ e^{X_γ} = E X₀`, by `eq:ruelle` (`ruelle_log` below). -/
def casc (P : ℕ → Measure M) (leaf : Branch M r → ℝ) : ℝ := ∫ ω, Xrec P leaf r ω ∂brLaw P r

/-- `W_l = e^{ζ_l(X_l − X_{l−1})}`; `∏_{l=1}^r W_l` is the density of the tilted law of a branch. -/
def Wt (P : ℕ → Measure M) (leaf : Branch M r → ℝ) (l : ℕ) (ω : Branch M r) : ℝ :=
  exp (gridZ r l * (Xrec P leaf (r - l) ω - Xrec P leaf (r - l + 1) ω))

/-- The branch equal to `ω` up to depth `l`, and to `ω'` below. -/
def spl (ω ω' : Branch M r) (l : ℕ) : Branch M r := fun i => if (i : ℕ) ≤ l then ω i else ω' i

/-! ### Gibbs averages in the recursive form -/

/-- The leaf value `log ∫ e^{H(ω,s)} π(ds)` of a Gibbs measure on pairs `(γ, s)` with weights `v_γ π(ds) e^{H_γ(s)}`. -/
def lfE (π₀ : Measure S) (H : Branch M r → S → ℝ) (ω : Branch M r) : ℝ := log (∫ s, exp (H ω s) ∂π₀)

/-- The recursion of the partition function is finite: `e^{H}` is integrable, and so are the exponentials in
`eq:ruelle` at each level, and `X₀` is integrable. -/
structure RecFin (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) : Prop where
  leaf : ∀ᵐ ω ∂brLaw P r, Integrable (fun s => exp (H ω s)) π₀
  step : ∀ m < r, ∀ᵐ ω ∂brLaw P r, Integrable (fun z => exp (gridZ r (r - m) *
    Xrec P (lfE π₀ H) m (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z))) (P (r - m))
  root : Integrable (Xrec P (lfE π₀ H) r) (brLaw P r)

/-- `Ẽ[f | 𝒢_l]`, as a function of the marks up to depth `l`: one replica `x = (branch, s)`. -/
def condB (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ) (f : Branch M r × S → ℝ)
    (ω : Branch M r) : ℝ :=
  ∫ ω', (∏ i ∈ Ioc l r, Wt P (lfE π₀ H) i (spl ω ω' l)) * ∫ s, f (spl ω ω' l, s) ∂π₀.tilted (H (spl ω ω' l))
    ∂brLaw P r

/-- `Ẽ[F(x¹,x²) | 𝒢_l]` for two draws that are conditionally independent and identically distributed given `𝒢_l`. -/
def condPair (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ)
    (F : Branch M r × S → Branch M r × S → ℝ) (ω : Branch M r) : ℝ :=
  condB P π₀ H l (fun x => condB P π₀ H l (F x) ω) ω

/-- One replica: `E⟨f⟩ = Ẽ f`. -/
def oneB (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (f : Branch M r × S → ℝ) : ℝ :=
  ∫ ω, (∏ i ∈ Icc 1 r, Wt P (lfE π₀ H) i ω) * ∫ s, f (ω, s) ∂π₀.tilted (H ω) ∂brLaw P r

/-- `E⟨F⟩_l = δ⁻¹ E⟨F 1{J = l}⟩`, the average over two replicas whose branches split at depth `l` (`l = r`: the same
leaf), by `lem:cascade` (ii). -/
def lev (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ)
    (F : Branch M r × S → Branch M r × S → ℝ) : ℝ :=
  ∫ ω, (∏ i ∈ Icc 1 r, Wt P (lfE π₀ H) i ω) * condPair P π₀ H l F ω ∂brLaw P r

/-- `E⟨F(J, x¹, x²)⟩ = δ Σ_{l=0}^r E⟨F(l,·,·)⟩_l`. -/
def pairB (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ)
    (F : ℕ → Branch M r × S → Branch M r × S → ℝ) : ℝ :=
  dl r * ∑ l ∈ range (r + 1), lev P π₀ H l (F l)

/-- The recursive pair law for general breakpoints. -/
def gridPair (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ)
    (F : ℕ → Branch M r × S → Branch M r × S → ℝ) : ℝ :=
  ∑ l ∈ range (r + 1), splitMass r l * lev P π₀ H l (F l)

end Rec

/-! ### Genuine Ruelle cascades -/

section Genuine

/-- The leaves of the tree: `γ ∈ ℕ^r`. -/
abbrev Leaf (r : ℕ) := Fin r → ℕ

variable {r : ℕ} [Grid r]

/-- `γ|l`, the ancestor of `γ` at depth `l`. Vertices are lists of naturals; the root is `[]`. -/
def anc (γ : Leaf r) (l : ℕ) : List ℕ := (List.ofFn γ).take l

/-- `γ ∧ γ'`, the depth of the last common ancestor (`γ ∧ γ = r`). -/
def meet (γ γ' : Leaf r) : ℕ := Nat.findGreatest (fun l => anc γ l = anc γ' l) r

/-- The `i`-th arrival time `Γ_i = Σ_{j≤i} e_{u,j}` below the vertex `u`. -/
def arr (e : List ℕ → ℝ) (u : List ℕ) (i : ℕ) : ℝ := ∑ j ∈ range (i + 1), e (u ++ [j])

/-- The unnormalised weight `u_γ = ∏_{l=1}^r Γ_{γ|l}^{−1/ζ_l}`. -/
def rawW (e : List ℕ → ℝ) (γ : Leaf r) : ℝ := ∏ l : Fin r, arr e (anc γ l) (γ l) ^ (-(gridZ r (l + 1))⁻¹)

/-- The Ruelle probability cascade `v_γ = u_γ / Σ_γ' u_γ'` with parameters `ζ_1 < ⋯ < ζ_r`. -/
def rpcW (e : List ℕ → ℝ) (γ : Leaf r) : ℝ := rawW e γ / ∑' γ' : Leaf r, rawW e γ'

/-- The law of the i.i.d. `Exp(1)` variables on the vertices. -/
def expLaw : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ => ProbabilityTheory.expMeasure 1

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S]

/-- The law of independent marks on the vertices, with law `P l` at depth `l`. -/
def markLaw (P : ℕ → Measure M) : Measure (List ℕ → M) := Measure.infinitePi fun u => P u.length

/-- The marks along the branch of `γ`. -/
def br (m : List ℕ → M) (γ : Leaf r) : Branch M r := fun l => m (anc γ l)

/-- The law of the cascade and the marks. -/
def treeLaw (P : ℕ → Measure M) : Measure ((List ℕ → ℝ) × (List ℕ → M)) := expLaw.prod (markLaw P)

/-- The reference measure `Σ_γ v_γ δ_γ ⊗ π` on pairs `(γ, s)`. -/
def treeMeas (r : ℕ) [Grid r] (e : List ℕ → ℝ) (π₀ : Measure S) : Measure (Leaf r × S) :=
  (Measure.sum fun γ : Leaf r => ENNReal.ofReal (rpcW e γ) • Measure.dirac γ).prod π₀

/-- The Gibbs measure on pairs `(γ, s)`, with weights proportional to `v_γ π(ds) e^{H_γ(s)}`. -/
def gibbsT (π₀ : Measure S) (H : Branch M r → S → ℝ) (x : (List ℕ → ℝ) × (List ℕ → M)) : Measure (Leaf r × S) :=
  (treeMeas r x.1 π₀).tilted fun c => H (br x.2 c.1) c.2

/-- The random free energy `log Σ_γ v_γ ∫ e^{H_γ(s)} π(ds)`. -/
def logZT (π₀ : Measure S) (H : Branch M r → S → ℝ) (x : (List ℕ → ℝ) × (List ℕ → M)) : ℝ :=
  log (∫ c, exp (H (br x.2 c.1) c.2) ∂treeMeas r x.1 π₀)

/-- `E⟨F(x¹,…,x^s)⟩` for `s` replicas from a random measure `G`. -/
def repE {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C] (P : Measure Ω) (G : Ω → Measure C) (s : ℕ)
    (F : Ω → (Fin s → C) → ℝ) : ℝ :=
  ∫ ω, ∫ x, F ω x ∂(Measure.pi fun _ : Fin s => G ω) ∂P

end Genuine

/-! ### The two descriptions agree -/

section Agree

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} [Grid r]

-- `eq:ruelle` (`ruelle_log`) is proved in `RuelleProof.lean`.
-- `lem:logZ` (`lem_logZ`) is proved in `LogZ.lean`.
-- `lem:cascade` (i)–(ii) (`lem_cascade_i`, `lem_cascade_ii`) are proved in `CascadeLaw.lean`.

end Agree

/-! ### `fact:sync` -/

/-- Talagrand's positivity principle (Panchenko's book, Thm 2.16): the off-diagonal entries of a scalar array with the
Ghirlanda–Guerra identities are non-negative. Proved as `posFact` in `Cascade.Positivity`. -/
def PosFact : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
    (Λ : Fin d → ℕ → ℕ → Ω → ℝ), ScalarGG P Λ → ∀ j (ℓ ℓ' : ℕ), ℓ ≠ ℓ' → ∀ᵐ ω ∂P, 0 ≤ Λ j ℓ ℓ' ω

/-- **`fact:sync`** (positivity and synchronization; Talagrand, Panchenko). Proved as `syncPos` in `Cascade.Positivity`. The second part is Paper II's `SyncFact`. -/
def SyncPos : Prop := PosFact ∧ SyncFact

end GaussianComparison.Cascade
