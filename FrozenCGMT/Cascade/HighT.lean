/-
Paper V, `sec:highT` and `app:conc`: high temperature (`hyp:Cjoint`, `thm:upper_brouwer`, `thm:conc_k`, `lem:logconc`,
`eq:cubeTout`, `prop:stiefel_cvx`, `thm:highT`, `lem:typemod`, `thm:matrix_hj_slice`).

**Status: statements only.** Every theorem in this file is a stub (`sorry`). See `docs/paper5.md`.

Formulation.
* `λK‖Q_R‖_op ≤ 1` is written `I − λK Q_R ⪰ 0` (with `K ≥ 0` and `Q_R ⪰ 0` this is the same). `D²Φ ⪯ K I` is `HessLe`.
* *Cited input.* The convexity of the one-body functional `ψ` of the hypercube (Chen–Issa–Mourrat, Props. 2.2 and 2.4;
  Ho, Thm 1.8) is the definition `CubeConvFact`. It is a hypothesis of `thm_highT_a`, not proved here.
* *The uniform measure on a Stiefel manifold* `{RᵀR = pQ}` is built as the law of `√p G(GᵀG)^{−1/2} Q^{1/2}`, `G` standard
  Gaussian (`stiefM`). For `p < k` it is a junk value; the statements that use it are asymptotic in `p`.
* `lem:logconc`: `∇²U_τ ⪰ δ Σ_l ∇²F̂_l` is stated as convexity of `U_τ − δ Σ_l F̂_l`, without second derivatives.
* *Finite outer sets.* `Λ = {V x : x ∈ Fin m}` for an injective `V : Fin m → ℝ^k`, and a point of `Λ^p` is an assignment
  `c : Fin p → Fin m`. `typ c` is its type, `typeM` and `prodM` are the measures `μ^{⊗p}` on a type class and on `Λ^p`.
  The simplex `𝒫(Λ)` is Mathlib's `stdSimplex`.
* The limit function `φ_λ` in `thm:matrix_hj_slice` is the same for all sequences `n/p → α` (`TypeLim`).
-/
import FrozenCGMT.Cascade.NoSync
import FrozenCGMT.Limit.Spectral

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Static FrozenCGMT.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Cascade

variable {n p k r : ℕ}

/-! ### Bounds from concentration -/

/-- **`hyp:Cjoint`** (outer convexity): for every `B ∈ 𝒦_B`, `A ↦ 𝖳[A,B]` is convex on `𝒦_A`. A hypothesis of the
paper, not a claim. -/
def HypCjoint (S : Sys n p k) (r : ℕ) (QL QR : KM k) : Prop :=
  ∀ B ∈ KB r QR, ConvexOn ℝ (KA r QL) fun A => S.T r A B

/-- `err = λε tr Q_R + (λ/2) tr Q_L (√(ω + θ_p) + δ tr Q_R)`. -/
def errB (n p r : ℕ) (QL QR : KM k) (lam ε om : ℝ) : ℝ :=
  lam * ε * trace QR + lam / 2 * trace QL * (√(om + thetaP n p r QR lam ε) + dl r * trace QR)

section Brouwer

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} {ε om : ℝ}

/-- **`thm:upper_brouwer` (a)**: if `W_br ≤ ω` on `𝔖_ε`, then `𝔽_n(λ) ≥ 𝒮_{n,r}(λ) − err`. -/
theorem thm_upper_brouwer_a (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hW : ∀ s : State k, SEps r QL QR ε s → S.Wbr r s ≤ om) :
    S.Snr r QL QR - errB n p r QL QR S.lam ε om ≤ S.FF := by
  sorry

/-- **`thm:upper_brouwer` (b)**: `𝔽_n(λ) ≤ min{inf_A sup_B 𝒫, inf_B sup_A 𝒫} + err`. -/
theorem thm_upper_brouwer_b (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hW : ∀ s : State k, SEps r QL QR ε s → S.Wbr r s ≤ om) :
    S.FF ≤ min (sInf ((fun A => sSup ((fun B => S.P r QR A B) '' KB r QR)) '' KA r QL))
        (sInf ((fun B => sSup ((fun A => S.P r QR A B) '' KA r QL)) '' KB r QR)) +
      errB n p r QL QR S.lam ε om := by
  sorry

/-- **`thm:upper_brouwer` (c)**: under `hyp:Cjoint`, `𝔽_n(λ) ≤ 𝒮_{n,r}(λ) + err`. -/
theorem thm_upper_brouwer_c (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hW : ∀ s : State k, SEps r QL QR ε s → S.Wbr r s ≤ om) (hC : HypCjoint S r QL QR) :
    S.FF ≤ S.Snr r QL QR + errB n p r QL QR S.lam ε om := by
  sorry

end Brouwer

/-! ### Concentration of the branch overlaps -/

/-- A group of orthogonal matrices acting on the outer set, preserving `π`, and transitive. -/
structure SymSet (SR : Set (Mat p k)) (π₀ : Measure (Mat p k)) (𝒪 : Subgroup (Matrix.orthogonalGroup (Fin p) ℝ)) :
    Prop where
  acts : ∀ O ∈ 𝒪, ∀ R ∈ SR, (O : Matrix (Fin p) (Fin p) ℝ) * R ∈ SR
  inv : ∀ O ∈ 𝒪, π₀.map (fun R => (O : Matrix (Fin p) (Fin p) ℝ) * R) = π₀
  trans : ∀ R ∈ SR, ∀ R' ∈ SR, ∃ O ∈ 𝒪, (O : Matrix (Fin p) (Fin p) ℝ) * R = R'

/-- **`thm:conc_k`** (overlap concentration at high temperature): `Φ` convex and independent of `R`, `D²Φ ⪯ K`,
`λK‖Q_R‖_op ≤ 1`, and a transitive orthogonal group preserving `π`. Then on `𝔖_ε`
`W_br ≤ W ≤ C_k (tr Q_R)² [(λ²αεp tr Q_R)^{−1/3} + δ^{1/3}]`, `α = n/p`. -/
theorem thm_conc_k (k : ℕ) : ∃ C > 0, ∀ {n p r : ℕ} {QL QR : KM k} {SR : Set (Mat p k)} {lam K ε : ℝ}
    {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ} {𝒪 : Subgroup (Matrix.orthogonalGroup (Fin p) ℝ)},
    (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR → 1 ≤ r → ε ∈ Set.Ioc (0 : ℝ) 1 → ConvexOn ℝ Set.univ Φ → 0 ≤ K →
    HessLe K Φ → (1 - (lam * K) • QR).PosSemidef → SymSet SR π₀ 𝒪 → ∀ s : State k, SEps r QL QR ε s →
      (Sys.mk lam π₀ fun _ => Φ).Wbr r s ≤ (Sys.mk lam π₀ fun _ => Φ).W r s ∧
      (Sys.mk lam π₀ fun _ => Φ).W r s ≤ C * trace QR ^ 2 *
        ((lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ)) := by
  sorry

section LogConc

/-- `𝖫_R(G,η) = √((1−t)/p) GR + Σ_l η_l (b_l − b_{l−1})^{1/2}`. -/
def LL (t : ℝ) (b : ℕ → KM k) (R : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) : Mat n k :=
  √((1 - t) / p) • (G * R) + ∑ l : Fin (r + 1), η l * msq (b l - prevM b l)

/-- `D_l = λ²α(a_l − a_{l−1})`, the row covariance of the increment of `−λ√α g` at level `l`. -/
def Dinc (n p : ℕ) (lam : ℝ) (a : ℕ → KM k) (l : ℕ) : KM k := (lam ^ 2 * ((n : ℝ) / p)) • (a l - prevM a l)

/-- The free energies `F_l(y;G,η)` of `app:conc`: `Frec m` is `F_{r−m}`, defined downwards from the leaf value
`F_r = log E_R exp{−λΦ(𝖫_R(G,η)) + tr(yᵀR)}` by `eq:ruelle`, integrating over `η_l` and the increment of `y`. -/
def Frec (lam : ℝ) (π₀ : Measure (Mat p k)) (Φ : Mat n k → ℝ) (s : State k) :
    ℕ → Mat p k → Matrix (Fin n) (Fin p) ℝ → (Fin (r + 1) → Mat n k) → ℝ
  | 0 => fun y G η => log (∫ R, exp (-lam * Φ (LL s.1 s.2.2 R G η) + trace (yᵀ * R)) ∂π₀)
  | m + 1 => fun y G η => (zt r (r - m))⁻¹ * log (∫ e : (Fin n × Fin k → ℝ) × (Fin p × Fin k → ℝ),
      exp (zt r (r - m) * Frec lam π₀ Φ s m (y + Xof e.2 * msq (Dinc n p lam s.2.1 (r - m))) G
        (Function.update η ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ (Xof e.1)))
      ∂(gaussV (E := Fin n × Fin k) 1).prod (gaussV (E := Fin p × Fin k) 1))

/-- `χ_l = (c/2)(‖G‖² + Σ_{m≤l} ‖η_m‖²)`. -/
def chiL (c : ℝ) (l : ℕ) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) : ℝ :=
  c / 2 * (frob G G + ∑ m : Fin (r + 1), if (m : ℕ) ≤ l then frob (η m) (η m) else 0)

/-- `F̂_l = F_l + χ_l`. -/
def Fhat (lam : ℝ) (π₀ : Measure (Mat p k)) (Φ : Mat n k → ℝ) (s : State k) (c : ℝ) (l : ℕ) (y : Mat p k)
    (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) : ℝ :=
  Frec lam π₀ Φ s (r - l) y G η + chiL c l G η

/-- The disorder `Γ = (G, η_0, …, η_r, y_0, …, y_r)` along a branch. -/
abbrev Dis (n p k r : ℕ) := Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k) × (Fin (r + 1) → Mat p k)

/-- `V_ref = ½‖G‖² + ½Σ_l‖η_l‖² + V_f(y)`, with `V_f(y) = ½ Σ_l tr[(y_l − y_{l−1}) D_l⁻¹ (y_l − y_{l−1})ᵀ]`. -/
def Vref (lam : ℝ) (s : State k) (x : Dis n p k r) : ℝ :=
  1 / 2 * frob x.1 x.1 + 1 / 2 * ∑ l, frob (x.2.1 l) (x.2.1 l) +
    1 / 2 * ∑ l : Fin (r + 1), let d := x.2.2 l - if h : (l : ℕ) = 0 then 0 else x.2.2 ⟨l - 1, by omega⟩
      trace (d * (Dinc n p lam s.2.1 l)⁻¹ * dᵀ)

/-- The potential `U_τ` (`eq:pot`): the law of the disorder given `R = τ` has density `∝ e^{−U_τ}`. -/
def Upot (lam : ℝ) (π₀ : Measure (Mat p k)) (Φ : Mat n k → ℝ) (s : State k) (τ : Mat p k) (x : Dis n p k r) : ℝ :=
  Vref lam s x + lam * Φ (LL s.1 s.2.2 τ x.1 x.2.1) - trace ((x.2.2 (Fin.last r))ᵀ * τ) +
    dl r * ∑ l : Fin (r + 1), Frec lam π₀ Φ s (r - l) (x.2.2 l) x.1 x.2.1

/-- **`lem:logconc`** (log-concavity): if `λK‖Q_R‖_op ≤ c ≤ 1`, then each `F̂_l` is jointly convex in `(y,G,η)`, and
`∇²U_τ ⪰ δ Σ_l ∇²F̂_l ⪰ 0` for `τ ∈ I_R`. -/
theorem lem_logconc {QL QR : KM k} {SR : Set (Mat p k)} {lam K ε c : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ}
    (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hΦ : ConvexOn ℝ Set.univ Φ) (hK : 0 ≤ K) (hH : HessLe K Φ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : (c • (1 : KM k) - (lam * K) • QR).PosSemidef) {s : State k} (hs : SEps r QL QR ε s) :
    (∀ l ≤ r, ConvexOn ℝ Set.univ fun x : Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k) =>
      Fhat lam π₀ Φ s c l x.1 x.2.1 x.2.2) ∧
    ∀ τ ∈ SR, ConvexOn ℝ Set.univ fun x : Dis n p k r => Upot lam π₀ Φ s τ x -
      dl r * ∑ l : Fin (r + 1), Fhat lam π₀ Φ s c l (x.2.2 l) x.1 x.2.1 := by
  sorry

end LogConc

/-! ### The hypercube and Stiefel manifolds -/

/-- The scalar cascade field with covariance `q_{γ∧γ'}`. -/
def zF (q : ℕ → ℝ) (ω : Branch ℝ r) : ℝ := ∑ l : Fin (r + 1), √(q l - if (l : ℕ) = 0 then 0 else q (l - 1)) * ω l

/-- Standard Gaussian marks in `ℝ`. -/
abbrev g1 : ℕ → Measure ℝ := fun _ => ProbabilityTheory.gaussianReal 0 1

/-- `ψ(q) = q_r − E log Σ_γ v_γ cosh(z_γ)`, `z` a scalar cascade field with covariance `2q_{γ∧γ'}` (`eq:cubeTout`). -/
def psiCube (r : ℕ) (q : ℕ → ℝ) : ℝ := q r - casc (r := r) g1 fun ω => log (cosh (zF (fun l => 2 * q l) ω))

/-- Non-decreasing non-negative scalar tuples. -/
def Mono1 (r : ℕ) : Set (ℕ → ℝ) := {q | 0 ≤ q 0 ∧ ∀ l < r, q l ≤ q (l + 1)}

/-- Convexity of `ψ` on non-decreasing `q` (Chen–Issa–Mourrat, Props. 2.2 and 2.4; Ho, Thm 1.8). Cited, not proved; used
only as a hypothesis. -/
def CubeConvFact : Prop := ∀ r ≥ 1, ConvexOn ℝ (Mono1 r) (psiCube r)

/-- The uniform probability on the hypercube. -/
def cubeM (p : ℕ) : Measure (Mat p 1) := unifNet (cubeCode p)

/-- **`eq:cubeTout`**: on the hypercube `𝖳_out[A] + (λ/2)A_r = ψ(q)/(αλ)`, `q = λ²αA/2`, `α = n/p`. -/
theorem eq_cubeTout (hn : 0 < n) (hp : 0 < p) (hr : 1 ≤ r) {lam : ℝ} (hlam : 0 < lam) {A : ℕ → KM 1}
    (hA : MonoT r A) :
    Tout n lam (cubeM p) r A + lam / 2 * A r 0 0 =
      ((n : ℝ) / p * lam)⁻¹ * psiCube r fun l => lam ^ 2 * ((n : ℝ) / p) / 2 * A l 0 0 := by
  sorry

/-- The uniform probability on the Stiefel manifold `{R ∈ ℝ^{p×k} : RᵀR = pQ}`: the law of `√p G(GᵀG)^{−1/2} Q^{1/2}`. -/
def stiefM (p : ℕ) (Q : KM k) : Measure (Mat p k) :=
  (gaussV (E := Fin p × Fin k) 1).map fun x => √(p : ℝ) • (Xof x * msq ((Xof x)ᵀ * Xof x)⁻¹ * msq Q)

/-- The cascade field `w_γ ∈ ℝ^{p×k}` with i.i.d. rows of covariance `q_{γ∧γ'}`. -/
def wF (q : ℕ → KM k) (ω : Branch (Fin p × Fin k → ℝ) r) : Mat p k :=
  ∑ l : Fin (r + 1), Xof (ω l) * msq (q l - prevM q l)

/-- Standard Gaussian marks in `ℝ^{p×k}`. -/
abbrev gPK (p k : ℕ) : ℕ → Measure (Fin p × Fin k → ℝ) := fun _ => gaussV (E := Fin p × Fin k) 1

/-- `G_p(q) = p⁻¹ E log Σ_γ v_γ ∫ e^{tr(w_γᵀR)} σ_p(dR)`, `w` with row covariance `2q_{γ∧γ'}`. -/
def GpSt (p r : ℕ) (q : ℕ → KM k) : ℝ :=
  (p : ℝ)⁻¹ * casc (r := r) (gPK p k)
    (lfE (stiefM p (1 : KM k)) fun ω R => trace ((wF (fun l => (2 : ℝ) • q l) ω)ᵀ * R))

/-- `C_l`: `C_1 = L`, `C_{l+1} = C_l + ζ_l D_l`, `D_l = 2(q_l − q_{l−1})`. -/
def Cst (r : ℕ) (q : ℕ → KM k) (L : KM k) (l : ℕ) : KM k :=
  L + ∑ i ∈ Ico 1 l, (2 * zt r i) • (q i - q (i - 1))

/-- `I(q,L)` (`eq:stiefelI`). -/
def Ist (r : ℕ) (q : ℕ → KM k) (L : KM k) : ℝ :=
  1 / 2 * (trace L + (∑ l ∈ Icc 1 r, zt r l * trace ((2 : ℝ) • (q l - q (l - 1)))) - k + 2 * trace (L⁻¹ * q 0) -
    1 / zt r 1 * log (Cst r q L 1).det +
    (∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l) * log (Cst r q L l).det) +
    (1 / zt r r - 1) * log (Cst r q L (r + 1)).det)

/-- `G(q) = min_{L ≻ 0} I(q,L)`. -/
def Gst (r : ℕ) (q : ℕ → KM k) : ℝ := sInf (Ist r q '' {L | L.PosDef})

/-- `ψ^St(q) = tr q_r − G(q)`. -/
def psiSt (r : ℕ) (q : ℕ → KM k) : ℝ := trace (q r) - Gst r q

/-- **`prop:stiefel_cvx` (a)** (matrix Crisanti–Sommers formula): the minimum in `G(q)` is attained, and `G_p → G`
uniformly on bounded sets of monotone `q`. -/
theorem prop_stiefel_cvx_a (hr : 1 ≤ r) :
    (∀ q : ℕ → KM k, MonoT r q → ∃ L : KM k, L.PosDef ∧ Ist r q L = Gst r q) ∧
    ∀ M : ℝ, ∀ ε > 0, ∀ᶠ p in atTop, ∀ q : ℕ → KM k, MonoT r q → (M • (1 : KM k) - q r).PosSemidef →
      |GpSt p r q - Gst r q| ≤ ε := by
  sorry

/-- **`prop:stiefel_cvx` (b)**: `ψ^St(q) = tr q_r − G(q)` is convex on monotone tuples. -/
theorem prop_stiefel_cvx_b (hr : 1 ≤ r) : ConvexOn ℝ {q : ℕ → KM k | MonoT r q} (psiSt r) := by
  sorry

/-- The landscapes of `thm:highT`: `Φ` convex and `C²`, with `eq:H1_k`, `D²Φ ⪯ K`, `K ≥ 0`. -/
structure HighPhi (QL : KM k) (K : ℝ) (Φ : Mat n k → ℝ) : Prop where
  hK : 0 ≤ K
  conv : ConvexOn ℝ Set.univ Φ
  smooth : ContDiff ℝ 2 Φ
  hess : HessLe K Φ
  grad : ∀ Y, ((n : ℝ) • QL - (gradM Φ Y)ᵀ * gradM Φ Y).PosSemidef

/-- `limsup |𝔽_n(λ) − 𝒮_{n,r}(λ)| ≤ C λ tr Q_L tr Q_R (r+1)^{−1/6}`, the conclusion of `thm:highT`. -/
def HighTConcl (C : ℝ) (r : ℕ) (QL QR : KM k) (lam : ℝ) {n p : ℕ → ℕ} (π₀ : ∀ j, Measure (Mat (p j) k))
    (Φ : ∀ j, Mat (n j) k → ℝ) : Prop :=
  LimsupLe (fun j => |(Sys.mk lam (π₀ j) fun _ => Φ j).FF - (Sys.mk lam (π₀ j) fun _ => Φ j).Snr r QL QR|)
    (C * lam * trace QL * trace QR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ))

/-- **`thm:highT` (a)** (shared-cascade formula at high temperature, hypercube), given the cited convexity of `ψ`. -/
theorem thm_highT_a (hcube : CubeConvFact) : ∃ C > 0, ∀ {α lam K : ℝ} {QL : KM 1} {n p : ℕ → ℕ}
    {Φ : ∀ j, Mat (n j) 1 → ℝ}, 0 < α → Sizes α n p → 0 < lam → QL.PosSemidef → (∀ j, HighPhi QL K (Φ j)) →
    lam * K ≤ 1 → ∀ r ≥ 1, HighTConcl C r QL 1 lam (fun j => cubeM (p j)) Φ := by
  sorry

/-- **`thm:highT` (b)** (Stiefel manifolds, any `k`), with no unproved input, and the outer term
`𝖳_out[A] + (λ/2)⟨A_r,Q_R⟩ = ψ^St(q)/(αλ) + o(1)` uniformly on `𝒦_A`, `q_l = (λ²α/2) Q_R^{1/2} A_l Q_R^{1/2}`. -/
theorem thm_highT_b (hk : 1 ≤ k) : ∃ C > 0, ∀ {α lam K : ℝ} {QL QR : KM k} {n p : ℕ → ℕ}
    {Φ : ∀ j, Mat (n j) k → ℝ}, 0 < α → Sizes α n p → 0 < lam → QL.PosSemidef → QR.PosSemidef →
    (∀ j, HighPhi QL K (Φ j)) → (1 - (lam * K) • QR).PosSemidef → ∀ r ≥ 1,
      HighTConcl C r QL QR lam (fun j => stiefM (p j) QR) Φ ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ A ∈ KA r QL,
        |Tout (n j) lam (stiefM (p j) QR) r A + lam / 2 * frob (A r) QR -
          (α * lam)⁻¹ * psiSt r fun l => (lam ^ 2 * α / 2) • (msq QR * A l * msq QR)| ≤ ε := by
  sorry

/-! ### Product sets: types -/

section Types

variable {m : ℕ}

/-- The point of `Λ^p` with rows `V (c i)`. -/
def rowsV (V : Fin m → Fin k → ℝ) (c : Fin p → Fin m) : Mat p k := Matrix.of fun i => V (c i)

/-- The type (empirical distribution of the rows) of an assignment. -/
def typ (c : Fin p → Fin m) (x : Fin m) : ℝ := ((univ.filter fun i => c i = x).card : ℝ) / p

/-- `ν ∈ 𝒫_p(Λ)`: `ν` is the type of some point of `Λ^p`. -/
def IsType (p : ℕ) (ν : Fin m → ℝ) : Prop := ∃ c : Fin p → Fin m, typ c = ν

/-- `Q_ν = Σ_x ν_x x xᵀ`. -/
def Qty (V : Fin m → Fin k → ℝ) (ν : Fin m → ℝ) : KM k := ∑ x, ν x • vecMulVec (V x) (V x)

open Classical in
/-- The measure `μ^{⊗p}` restricted to the type class `T_{p,ν}`. -/
def typeM (p : ℕ) (V : Fin m → Fin k → ℝ) (μ ν : Fin m → ℝ) : Measure (Mat p k) :=
  ∑ c : Fin p → Fin m, if typ c = ν then ENNReal.ofReal (∏ i, μ (c i)) • Measure.dirac (rowsV V c) else 0

/-- The measure `μ^{⊗p}` on `Λ^p`. -/
def prodM (p : ℕ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) : Measure (Mat p k) :=
  ∑ c : Fin p → Fin m, ENNReal.ofReal (∏ i, μ (c i)) • Measure.dirac (rowsV V c)

/-- The separable landscape `Φ(Y) = Σ_i u(Y_i)`. -/
def sepPhi (n : ℕ) (u : (Fin k → ℝ) → ℝ) (Y : Mat n k) : ℝ := ∑ i, u (Y i)

/-- `F_{n,ν}(λ)` (`eq:Fnu`). -/
def Fnu (n p : ℕ) (lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (u : (Fin k → ℝ) → ℝ) (ν : Fin m → ℝ) : ℝ :=
  (Sys.mk lam (typeM p V μ ν) fun _ => sepPhi n u).FF

/-- `F_n^μ(λ)` (`eq:Fnu`). -/
def Fmu (n p : ℕ) (lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (u : (Fin k → ℝ) → ℝ) : ℝ :=
  (Sys.mk lam (prodM p V μ) fun _ => sepPhi n u).FF

/-- `Λ = {V x}` finite and non-empty, `μ` a probability on it with full support. -/
structure FinSet (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) : Prop where
  ne : 0 < m
  inj : Function.Injective V
  pos : ∀ x, 0 < μ x
  sum : ∑ x, μ x = 1

/-- `u(y) = ½ yᵀHy`. -/
def quadU (H : KM k) (y : Fin k → ℝ) : ℝ := 1 / 2 * (y ⬝ᵥ (H *ᵥ y))

/-- The gradient of a row loss, as a vector. -/
def gradU (u : (Fin k → ℝ) → ℝ) (y : Fin k → ℝ) : Fin k → ℝ := fun a => fderiv ℝ u y (Pi.single a 1)

/-- **`lem:typemod`** (continuity in the type): for `u` Lipschitz or quadratic,
`|F_{n,ν} − F_{n,ν'}| ≤ C(√θ + θ log(e/θ)) + o(1)`, `θ = ½‖ν − ν'‖₁`, uniformly over types. -/
theorem lem_typemod {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) {u : (Fin k → ℝ) → ℝ}
    (hu : (∃ c, LipschitzWith c u) ∨ ∃ H : KM k, H.IsSymm ∧ u = quadU H) :
    ∃ C > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p → ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧
      ∀ j, ∀ ν ν' : Fin m → ℝ, IsType (p j) ν → IsType (p j) ν' → ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
        |Fnu (n j) (p j) lam V μ u ν - Fnu (n j) (p j) lam V μ u ν'| ≤
          C * (√θ + θ * log (exp 1 / θ)) + κ j := by
  sorry

/-- `φ` is the limit of `F_{n,ν}(λ)`, uniformly over types, along every sequence with `n/p → α`. -/
def TypeLim (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (u : (Fin k → ℝ) → ℝ) (φ : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ ε > 0, ∀ᶠ j in atTop, ∀ ν, IsType (p j) ν →
    |Fnu (n j) (p j) lam V μ u ν - φ ν| ≤ ε

/-- The losses of `thm:matrix_hj_slice`: `u` convex and `C²`, `∇u∇uᵀ ⪯ Q_L`, `D²u ⪯ K I`. -/
structure HJLoss (QL : KM k) (K : ℝ) (u : (Fin k → ℝ) → ℝ) : Prop where
  hK : 0 ≤ K
  conv : ConvexOn ℝ Set.univ u
  smooth : ContDiff ℝ 2 u
  grad : ∀ y, (QL - vecMulVec (gradU u y) (gradU u y)).PosSemidef
  hess : ConvexOn ℝ Set.univ fun y => K / 2 * (y ⬝ᵥ y) - u y

/-- **`thm:matrix_hj_slice` (a)** (limits on product sets at high temperature): for `λK r_Λ² ≤ 1` there is a continuous
`φ_λ` on `𝒫(Λ)` with `max_ν |F_{n,ν}(λ) − φ_λ(ν)| → 0`, and `lim F_n^μ(λ) = min_ν φ_λ(ν)`. No convexity in the path. -/
theorem thm_matrix_hj_slice_a {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) {α lam K : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) {QL : KM k} {u : (Fin k → ℝ) → ℝ} (hu : HJLoss QL K u)
    (hT : ∀ x, lam * K * (V x ⬝ᵥ V x) ≤ 1) :
    ∃ φ : (Fin m → ℝ) → ℝ, ContinuousOn φ (stdSimplex ℝ (Fin m)) ∧ TypeLim α lam V μ u φ ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p →
        Tendsto (fun j => Fmu (n j) (p j) lam V μ u) atTop (𝓝 (sInf (φ '' stdSimplex ℝ (Fin m)))) := by
  sorry

/-- **`thm:matrix_hj_slice` (b)**: `φ_λ(ν) ≥ 𝒮^ν_{n,r} − C(r+1)^{−1/6} − o(1)` for `ν ∈ 𝒫_p(Λ)`, with equality up to the
same error if the outer terms are convex on `𝒦_A` up to `o(1)`. -/
theorem thm_matrix_hj_slice_b {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) {α lam K : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) {QL : KM k} (hQL : QL.PosSemidef) {u : (Fin k → ℝ) → ℝ} (hu : HJLoss QL K u)
    (hT : ∀ x, lam * K * (V x ⬝ᵥ V x) ≤ 1) {φ : (Fin m → ℝ) → ℝ} (hφc : ContinuousOn φ (stdSimplex ℝ (Fin m)))
    (hφ : TypeLim α lam V μ u φ) :
    ∃ C > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ r ≥ 1,
      (∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ ∀ j ν, IsType (p j) ν →
        (Sys.mk lam (typeM (p j) V μ ν) fun _ => sepPhi (n j) u).Snr r QL (Qty V ν) -
          C * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) - κ j ≤ φ ν) ∧
      ∀ (That : ℕ → (Fin m → ℝ) → (ℕ → KM k) → ℝ) (κ' : ℕ → ℝ), Tendsto κ' atTop (𝓝 0) →
        (∀ j ν, IsType (p j) ν → ConvexOn ℝ (KA r QL) (That j ν) ∧
          ∀ A ∈ KA r QL, |Tout (n j) lam (typeM (p j) V μ ν) r A - That j ν A| ≤ κ' j) →
        ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ ∀ j ν, IsType (p j) ν →
          φ ν ≤ (Sys.mk lam (typeM (p j) V μ ν) fun _ => sepPhi (n j) u).Snr r QL (Qty V ν) +
            C * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) + κ j := by
  sorry

end Types

end FrozenCGMT.Cascade
