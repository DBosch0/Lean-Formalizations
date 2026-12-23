/-
Paper V, `sec:lower` and `app:contact`: the lower bound at every temperature (`lem:finsync`, `lem:ggibp`,
`lem:contactgg`, `thm:lowerall_k`).

**Status: statements only.** Every theorem in this file is a stub (`sorry`). See `docs/paper5.md`.

Formulation.
* *Random Gibbs measures.* A random probability `G : Ω → Measure C`, with replica averages `repE` (`Ruelle.lean`).
  `gDef P G s φ κ` is the Ghirlanda–Guerra defect `Δ(φ,s,κ)`, with `s + 1` replicas numbered from `0`.
* *The enumeration of the defects.* The paper fixes an enumeration `(φ_j, s_j, 𝗄_j)` and uses the first `M` defects.
  Here `lem_finsync` gives a finite set of indices `DIdx` (number of replicas, exponents of the monomial `φ`, exponents
  `a₀, b₀` of the kernel `𝖪^{a₀}Ĵ^{b₀}`). This is the same statement without a choice of enumeration.
* *Perturbation fields.* `PertK` is a finite family of kernels `𝖪_v^{a₀}Ĵ^{b₀}`. The fields are built from marks as the
  paper says: at each vertex a Gaussian tensor with `a₀` indices, contracted with `(Rv)^{⊗a₀}`, and with increments that
  give the covariance `Ĵ^{b₀}` along the tree (`Yk`).
* *Contact points.* Part (c) of `lem_contactgg` is stated for every `s ≥ 2` and every measurable `φ` of the replicas with
  `|φ| ≤ 1`, which contains the monomials of the paper.
* In `thm_lowerall_k` the condition `eq:H1_k` for almost every `Y` is stated with a Gaussian matrix `Y`, which has the same
  null sets as Lebesgue measure.
-/
import FrozenCGMT.Cascade.HighT

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Static FrozenCGMT.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Cascade

variable {n p k r : ℕ}

/-! ### Ghirlanda–Guerra defects -/

/-- `Ĵ(γ,γ') = (γ∧γ' + 1)δ`. -/
def Jhat (γ γ' : Leaf r) : ℝ := ((meet γ γ' : ℝ) + 1) * dl r

/-- A Gram kernel with unit diagonal: symmetric, positive semi-definite, and `1` on the diagonal. -/
structure GramK {S : Type*} (K : S → S → ℝ) : Prop where
  symm : ∀ x y, K x y = K y x
  psd : ∀ (N : ℕ) (x : Fin N → S) (c : Fin N → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * K (x i) (x j)
  diag : ∀ x, K x x = 1

section GG

variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]

/-- The defect `Δ(φ,s,κ) = |E⟨φ κ^{1,s+1}⟩ − s⁻¹E⟨φ⟩E⟨κ^{12}⟩ − s⁻¹ Σ_{ℓ=2}^s E⟨φ κ^{1ℓ}⟩|`. -/
def gDef (P : Measure Ω) (G : Ω → Measure C) (s : ℕ) (φ : Ω → (Fin s → C) → ℝ) (κ : Ω → C → C → ℝ) : ℝ :=
  |repE P G (s + 1) (fun ω x => φ ω (fun i => x i.castSucc) * κ ω (x 0) (x (Fin.last s))) -
    (s : ℝ)⁻¹ * (repE P G s φ * repE P G 2 fun ω x => κ ω (x 0) (x 1)) -
    (s : ℝ)⁻¹ * ∑ i : Fin s, if (i : ℕ) = 0 then 0 else
      repE P G (s + 1) fun ω x => φ ω (fun i => x i.castSucc) * κ ω (x 0) (x i.castSucc)|

/-- **`lem:ggibp`** (from fluctuations to GG identities). `Y` is a centred Gaussian field with covariance `κ` (unit
diagonal), independent of the rest of the energy given the disorder `ω`; the energy contains the term `τxY`. Then
`Δ(φ,s,κ) ≤ (τxs)⁻¹ E⟨|Y − E⟨Y⟩|⟩` for `|φ| ≤ 1`. -/
theorem lem_ggibp {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω')
    [IsProbabilityMeasure P'] {m : Ω → Measure C} (hm : Measurable m) {H : Ω → C → ℝ}
    (hH : Measurable (Function.uncurry H))
    (hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (m ω) ∧ m ω ≠ 0 ∧ Integrable (fun c => exp (H ω c)) (m ω))
    {κ : Ω → C → C → ℝ} (hκm : Measurable fun x : Ω × C × C => κ x.1 x.2.1 x.2.2) (hκ : ∀ ω, GramK (κ ω))
    {Y : Ω × Ω' → C → ℝ} (hY : Measurable (Function.uncurry Y))
    (hYg : ∀ ω (N : ℕ) (c : Fin N → C),
      P'.map (fun ω' i => Y (ω, ω') (c i)) = gaussCov (Matrix.of fun i j => κ ω (c i) (c j)))
    {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) {s : ℕ} (hs : 2 ≤ s) {φ : Ω → (Fin s → C) → ℝ}
    (hφ : Measurable (Function.uncurry φ)) (hφ1 : ∀ ω c, |φ ω c| ≤ 1) :
    let G : Ω × Ω' → Measure C := fun ω => (m ω.1).tilted fun c => H ω.1 c + τ * x * Y ω c
    gDef (P.prod P') G s (fun ω => φ ω.1) (fun ω => κ ω.1) ≤
      (τ * x * s)⁻¹ * repE (P.prod P') G 1 fun ω c => |Y ω (c 0) - repE (P.prod P') G 1 fun ω c => Y ω (c 0)| := by
  sorry

end GG

/-- The index of a defect: `s` replicas, the monomial `φ = ∏_{ℓℓ'} (𝖪^{ℓℓ'})^{e₁}(Ĵ^{ℓℓ'})^{e₂}`, and the kernel
`𝖪^{a₀}Ĵ^{b₀}`. -/
structure DIdx where
  /-- the number of replicas -/
  s : ℕ
  /-- the exponents of the monomial -/
  e : Fin s → Fin s → ℕ × ℕ
  /-- the exponent of `𝖪` -/
  a0 : ℕ
  /-- the exponent of `Ĵ` -/
  b0 : ℕ

section Finsync

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]

/-- The monomial of a defect index. -/
def DIdx.phi (i : DIdx) (K : Ω → S → S → ℝ) (ω : Ω) (x : Fin i.s → Leaf r × S) : ℝ :=
  ∏ a, ∏ b, K ω (x a).2 (x b).2 ^ (i.e a b).1 * Jhat (x a).1 (x b).1 ^ (i.e a b).2

/-- The kernel `𝖪^{a₀}Ĵ^{b₀}` on pairs `(γ, R)`. -/
def kerKJ (K : Ω → S → S → ℝ) (a0 b0 : ℕ) (ω : Ω) (x y : Leaf r × S) : ℝ := K ω x.2 y.2 ^ a0 * Jhat x.1 y.1 ^ b0

/-- `Var(𝖪¹² | J = l)`. -/
def condVarK (P : Measure Ω) (G : Ω → Measure (Leaf r × S)) (K : Ω → S → S → ℝ) (l : ℕ) : ℝ :=
  let q := repE P G 2 fun _ x => if meet (x 0).1 (x 1).1 = l then 1 else 0
  (repE P G 2 fun ω x => if meet (x 0).1 (x 1).1 = l then K ω (x 0).2 (x 1).2 ^ 2 else 0) / q -
    ((repE P G 2 fun ω x => if meet (x 0).1 (x 1).1 = l then K ω (x 0).2 (x 1).2 else 0) / q) ^ 2

/-- **`lem:finsync`** (approximate synchronization at finite depth), modulo synchronization. For every `r` and `η > 0`
there are finitely many defects and `ε₀ > 0`, depending on `(r,η)` only, such that for every random Gibbs measure on
pairs `(γ, R)` with `E⟨1{J=l}⟩ = δ` whose defects sum to at most `ε₀`,
`δ Σ_l Var(𝖪¹² | J = l) ≤ δ/4 + η`. -/
theorem lem_finsync (hsync : SyncPos) {r : ℕ} (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ T : Finset DIdx, (∀ i ∈ T, 2 ≤ i.s) ∧ ∃ ε₀ > 0, ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
      (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → Measure (Leaf r × S)), Measurable G →
      (∀ ω, IsProbabilityMeasure (G ω)) → ∀ K : Ω → S → S → ℝ,
      (Measurable fun x : Ω × S × S => K x.1 x.2.1 x.2.2) → (∀ ω, GramK (K ω)) →
      (∀ l ≤ r, repE P G 2 (fun _ x => if meet (x 0).1 (x 1).1 = l then 1 else 0) = dl r) →
      ∑ i ∈ T, gDef P G i.s (i.phi K) (kerKJ K i.a0 i.b0) ≤ ε₀ →
      dl r * ∑ l ∈ range (r + 1), condVarK P G K l ≤ dl r / 4 + η := by
  sorry

end Finsync

/-! ### The perturbed pressure and contact points -/

section Contact

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A finite family of kernels `𝖪_v^{a₀}Ĵ^{b₀}`. -/
structure PertK (k : ℕ) (ι : Type) where
  /-- the direction `v` -/
  v : ι → Fin k → ℝ
  /-- the exponent of `𝖪_v` -/
  a0 : ι → ℕ
  /-- the exponent of `Ĵ` -/
  b0 : ι → ℕ

/-- `d_v = vᵀQ_R v`. -/
def dvQ (QR : KM k) (v : Fin k → ℝ) : ℝ := v ⬝ᵥ (QR *ᵥ v)

/-- `𝖪_v(R,R') = (Rv)·(R'v)/(p d_v)`. -/
def Kv (QR : KM k) (v : Fin k → ℝ) (R R' : Mat p k) : ℝ := ((R *ᵥ v) ⬝ᵥ (R' *ᵥ v)) / (p * dvQ QR v)

/-- The marks of the perturbed system: the mark of `Setting.lean`, and one Gaussian tensor for each kernel. -/
abbrev PMark (n p k : ℕ) (κ : PertK k ι) :=
  (Noise n p k → ℝ) × ((Σ m : ι, Fin (κ.a0 m) → Fin p) → ℝ)

/-- The law of these marks. -/
def pLaw (n p k : ℕ) (κ : PertK k ι) : ℕ → Measure (PMark n p k κ) := fun _ =>
  (gam n p k).prod (gaussV (E := Σ m : ι, Fin (κ.a0 m) → Fin p) 1)

/-- The increment at depth `l` of `l ↦ ((l+1)δ)^b`. -/
def Jinc (r b l : ℕ) : ℝ := (((l : ℝ) + 1) * dl r) ^ b - if l = 0 then 0 else ((l : ℝ) * dl r) ^ b

/-- The field `Y_m(R,γ)`, centred Gaussian with covariance `𝖪_v^{a₀}Ĵ^{b₀}`. -/
def Yk (QR : KM k) (κ : PertK k ι) (m : ι) (ω : Branch (PMark n p k κ) r) (R : Mat p k) : ℝ :=
  ∑ l : Fin (r + 1), √(Jinc r (κ.b0 m) l) * ∑ i : Fin (κ.a0 m) → Fin p,
    (∏ j, (R *ᵥ κ.v m) (i j) / √(p * dvQ QR (κ.v m))) * (ω l).2 ⟨m, i⟩

/-- The perturbed exponent `−λ[Φ_R(Y_γ(R)) + √α tr(g_γᵀR)] + n^{3/8} Σ_m x_m Y_m(R,γ)`. -/
def Sys.Hx (S : Sys n p k) (QR : KM k) (κ : PertK k ι) (s : State k) (x : ι → ℝ) (ω : Branch (PMark n p k κ) r)
    (R : Mat p k) : ℝ :=
  S.H s (fun l => (ω l).1) R + (n : ℝ) ^ (3 / 8 : ℝ) * ∑ m, x m * Yk QR κ m ω R

/-- The perturbed pressure `P_n(𝗌;x)`. -/
def Sys.Pn (S : Sys n p k) (r : ℕ) (QR : KM k) (κ : PertK k ι) (s : State k) (x : ι → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * casc (r := r) (pLaw n p k κ) (lfE S.π₀ (S.Hx QR κ s x))

/-- `Ψ_𝗌(x) = P_n(𝗌;x) − ½n^{−1/8}|x − 𝟏|²`. -/
def Sys.Psn (S : Sys n p k) (r : ℕ) (QR : KM k) (κ : PertK k ι) (s : State k) (x : ι → ℝ) : ℝ :=
  S.Pn r QR κ s x - 1 / 2 * (n : ℝ) ^ (-(1 / 8) : ℝ) * ∑ m, (x m - 1) ^ 2

/-- The kernel `𝖪_v^{a₀}Ĵ^{b₀}` of the index `m`, on pairs `(γ, R)`. -/
def kerM (QR : KM k) (κ : PertK k ι) (m : ι) (x y : Leaf r × Mat p k) : ℝ :=
  Kv QR (κ.v m) x.2 y.2 ^ κ.a0 m * Jhat x.1 y.1 ^ κ.b0 m

/-- At `x = 0` the perturbed pressure is `−λF(t;a,b)`. -/
theorem Pn_zero {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) (hr : 1 ≤ r)
    (κ : PertK k ι) {s : State k} (hs : IsState r s) : S.Pn r QR κ s 0 = -S.lam * S.F r s := by
  sorry

/-- **`lem:contactgg`** (contact points). For `n ≥ n₀`, uniformly over `𝔖_ε`:
(a) `x ↦ P_n(𝗌;x)` is convex, `0 ≤ P_n(𝗌;x) − P_n(𝗌;0) ≤ n^{−1/4}|x|²`, `|∂_{x_m}P_n| ≤ 2n^{−1/4}|x_m|`;
(b) `Ψ_𝗌` attains its maximum, and every maximiser lies in `[½,2]^{M'}`;
(c) at every maximiser the defects of the kernels are at most `Cn^{−1/16}`. No synchronization is used. -/
theorem lem_contactgg (r : ℕ) (hr : 1 ≤ r) (QL QR : KM k) (κ : PertK k ι) (hκ : ∀ m, 0 < dvQ QR (κ.v m))
    {lam ab ε : ℝ} (hlam : 0 < lam) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (C : ℝ) (n0 : ℕ), 0 < C ∧ ∀ {n p : ℕ} {S : Sys n p k} {SR : Set (Mat p k)}, S.Good QL QR SR → S.lam = lam →
      (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab → n0 ≤ n → ∀ s : State k, SEps r QL QR ε s →
      (ConvexOn ℝ Set.univ (S.Pn r QR κ s) ∧
        (∀ x, 0 ≤ S.Pn r QR κ s x - S.Pn r QR κ s 0 ∧
          S.Pn r QR κ s x - S.Pn r QR κ s 0 ≤ (n : ℝ) ^ (-(1 / 4) : ℝ) * ∑ m, x m ^ 2) ∧
        Differentiable ℝ (S.Pn r QR κ s) ∧
        ∀ x m, |fderiv ℝ (S.Pn r QR κ s) x (Pi.single m 1)| ≤ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) * |x m|) ∧
      ((∃ x, IsMaxOn (S.Psn r QR κ s) Set.univ x) ∧
        ∀ x, IsMaxOn (S.Psn r QR κ s) Set.univ x → ∀ m, x m ∈ Set.Icc (1 / 2 : ℝ) 2) ∧
      ∀ x, IsMaxOn (S.Psn r QR κ s) Set.univ x → ∀ m, ∀ s' ≥ 2, ∀ φ : (Fin s' → Leaf r × Mat p k) → ℝ,
        Measurable φ → (∀ c, |φ c| ≤ 1) →
          gDef (treeLaw (pLaw n p k κ)) (gibbsT S.π₀ (S.Hx QR κ s x)) s' (fun _ => φ) (fun _ => kerM QR κ m) ≤
            C * (n : ℝ) ^ (-(1 / 16) : ℝ) := by
  sorry

end Contact

/-! ### The theorem -/

/-- The landscapes of `thm:lowerall_k`: measurable in `(R,Y)`, locally Lipschitz in `Y`, with `eq:H1_k` for almost
every `Y`, and `Φ_R(0)` bounded over the outer set. -/
structure RoughLand (QL : KM k) (SR : Set (Mat p k)) (Φ : Mat p k → Mat n k → ℝ) : Prop where
  meas : Measurable (Function.uncurry Φ)
  lip : ∀ R ∈ SR, LocallyLipschitz (Φ R)
  bdd0 : ∃ C, ∀ R ∈ SR, |Φ R 0| ≤ C
  grad : ∀ R ∈ SR, ∀ᵐ x ∂gaussV (E := Fin n × Fin k) 1,
    ((n : ℝ) • QL - (gradM (Φ R) (Xof x))ᵀ * gradM (Φ R) (Xof x)).PosSemidef

/-- **`thm:lowerall_k`** (lower bound at every temperature), modulo synchronization: for compact outer sets on the shell
of `Q_R` with a Borel probability `π`, every `λ > 0` and `r ≥ 1`,
`liminf (𝔽_n(λ) − 𝒮_{n,r}(λ)) ≥ −C_k λ tr Q_L tr Q_R (r+1)^{−1/6}`. No convexity is assumed. -/
theorem thm_lowerall_k (hsync : SyncPos) (k : ℕ) : ∃ C > 0, ∀ {α lam : ℝ} {QL QR : KM k} {n p : ℕ → ℕ}
    {SR : ∀ j, Set (Mat (p j) k)} {π₀ : ∀ j, Measure (Mat (p j) k)} {Φ : ∀ j, Mat (p j) k → Mat (n j) k → ℝ},
    0 < α → Sizes α n p → 0 < lam → QL.PosSemidef → QR.PosSemidef → (∀ j, Outer QR (SR j) (π₀ j)) →
    (∀ j, IsProbabilityMeasure (π₀ j)) → (∀ j, RoughLand QL (SR j) (Φ j)) → ∀ r ≥ 1,
      LiminfGe (fun j => (Sys.mk lam (π₀ j) (Φ j)).FF - (Sys.mk lam (π₀ j) (Φ j)).Snr r QL QR)
        (-(C * lam * trace QL * trace QR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ))) := by
  sorry

end FrozenCGMT.Cascade
