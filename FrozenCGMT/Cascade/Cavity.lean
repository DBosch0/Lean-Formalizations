/-
Paper V, `app:cavity`: the cavity argument (`lem:huber`, `lem:cavconc`, `lem:cavoverlap`, `lem:cavinc`, `lem:cavfun`,
`lem:cavcons`).

**Status: statements only.** Every theorem in this file is a stub (`sorry`). See `docs/paper5.md`. The paper asks for an
independent check of this argument, so these are the statements whose formalisation matters most.

Formulation.
* *Data.* `CavB` holds the data that the constants `C_*` may depend on: `(α, λ, c, ϰ, C_S, Λ, μ, ν, u)`. The depth `r` and
  the finite list `T` of defect indices are separate arguments, because `C_*` must not depend on them. One constant
  `CK` serves as `C_S` for all kernels.
* *Configurations.* A configuration of size `p` is a leaf `γ ∈ ℕ^r` and an assignment `c : Fin p → Fin m`, with rows
  `V (c j)`. All systems use genuine cascades (`treeLaw`, `gibbsT`), since the Ghirlanda–Guerra identities need more than
  two replicas.
* *Disorder.* `n_p ~ Poisson(αp)`, an infinite array `g` of standard Gaussians, and the tree with i.i.d. standard Gaussian
  marks, countably many at each vertex (`CIdx`): the rows of `w`, the rows of `w'`, and the tensors for the fields `Y_m`.
  The size `p`, the size `p + 1` and the reference system are functions of the same disorder; only expectations of each
  system enter the statements.
* *Scale.* `EL B r T s p z` is `E log Z` with `y_i(R) = s Σ_{m<p} g_{im} R_m`. So `s = p^{−1/2}` gives `Z_p`, and
  `s = (p+1)^{−1/2}` gives the reference system `Z°_p`.
* *Perturbation kernels.* `Dir k` lists the kernels `𝖪_{v,S}`: `S = R` or `S = D(R)`, and `v = e_a` or `v = e_a + e_b`. The
  added coordinate `√(C_S − q¹¹)` is the index `none` of the feature vector `feat`.
* *`o(1)` uniformly in `z`* is a sequence `κ_p → 0` that does not depend on `z ∈ [1,2]^{…}`.
-/
import FrozenCGMT.Cascade.Product

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Static FrozenCGMT.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Cascade

variable {k m : ℕ}

/-! ### Truncation of quadratic losses -/

/-- `h_T(s) = s²/2` for `s ≤ T`, and `Ts − T²/2` for `s > T`. -/
def hTr (T s : ℝ) : ℝ := if s ≤ T then s ^ 2 / 2 else T * s - T ^ 2 / 2

/-- `u_T(y) = h_T(|H^{1/2}y|)`. -/
def uTr (H : KM k) (T : ℝ) (y : Fin k → ℝ) : ℝ := hTr T √(y ⬝ᵥ (H *ᵥ y))

/-- **`lem:huber`** (truncation of quadratic losses): `u_T` is Lipschitz, `u_T ≤ u`, and the free energies and the inner
functionals change by at most `ε(T) → 0`, with `ε` depending on `λ, H, k` only. -/
theorem lem_huber {H : KM k} (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (∀ T ≥ (1 : ℝ), (∃ c, LipschitzWith c (uTr H T)) ∧ ∀ y, uTr H T y ≤ quadU H y) ∧
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ T ≥ (1 : ℝ), ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ},
      FinSet V μ → UnitV V → ∀ n p : ℕ, 0 < n → 0 < p → ∀ ν, IsType p ν →
        (0 ≤ Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ∧
          Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ≤ ε T) ∧
        ∀ B ∈ QLe (Qty V ν),
          0 ≤ TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ∧
          TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ≤ ε T := by
  sorry

/-! ### The perturbed systems -/

/-- The data of the cavity systems that the constants `C_*` may depend on. -/
structure CavB (k m : ℕ) where
  /-- the ratio `α` -/
  α : ℝ
  /-- the inverse temperature -/
  lam : ℝ
  /-- the strength `c` of the retained outer field -/
  c : ℝ
  /-- the strength `ϰ` of the potential that holds the type -/
  vk : ℝ
  /-- the constant `C_S` of the kernels -/
  CK : ℝ
  /-- the points of `Λ` -/
  V : Fin m → Fin k → ℝ
  /-- the measure on `Λ` -/
  μ : Fin m → ℝ
  /-- the target type -/
  ν : Fin m → ℝ
  /-- the row loss -/
  u : (Fin k → ℝ) → ℝ

/-- The standing assumptions of `sec:cav-sys`: `u` is smooth with bounded derivatives, `ν` is in the relative interior,
`c ∈ (0,1]`, `ϰ ≥ 1`, and `C_S` is at least twice the largest value of `q¹¹` (for `v = e_a` and `v = e_a + e_b`). -/
structure CavB.OK (B : CavB k m) : Prop where
  hα : 0 < B.α
  hlam : 0 < B.lam
  hc : B.c ∈ Set.Ioc (0 : ℝ) 1
  hvk : 1 ≤ B.vk
  hV : FinSet B.V B.μ
  hU : UnitV B.V
  hν : IntType B.ν
  smooth : ContDiff ℝ (⊤ : ℕ∞) B.u
  bdd : ∀ i ≥ 1, ∃ C, ∀ y, ‖iteratedFDeriv ℝ i B.u y‖ ≤ C
  CK0 : 0 < B.CK
  CKR : ∀ x a b, 2 * (B.V x ⬝ᵥ (Pi.single a 1 + if a = b then 0 else Pi.single b 1)) ^ 2 ≤ B.CK
  CKD : ∀ y a b, 2 * (gradU B.u y ⬝ᵥ (Pi.single a 1 + if a = b then 0 else Pi.single b 1)) ^ 2 ≤ B.CK

/-- The kernels `𝖪_{v,S}`: `S = R` (`false`) or `S = D(R)` (`true`), and a pair `(a,b)` giving `v`. -/
abbrev Dir (k : ℕ) := Bool × Fin k × Fin k

/-- `v = e_a` if `a = b`, and `v = e_a + e_b` otherwise. -/
def dirV (d : Dir k) : Fin k → ℝ := Pi.single d.2.1 1 + if d.2.1 = d.2.2 then 0 else Pi.single d.2.2 1

/-- The indices of the marks at a vertex: rows of `w`, rows of `w'`, and the tensors of the fields `Y_m`. -/
abbrev CIdx (k t : ℕ) := (ℕ × Fin k) ⊕ (ℕ × Fin k) ⊕ ((Dir k × Fin t) × List (Option ℕ))

/-- The marks at a vertex. -/
abbrev CMark (k t : ℕ) := CIdx k t → ℝ

/-- An infinite family of independent standard Gaussians. -/
def gInf (ι : Type) : Measure (ι → ℝ) := Measure.infinitePi fun _ => ProbabilityTheory.gaussianReal 0 1

/-- The disorder: `n_p`, the array `(g_{im})`, and the cascade with its marks. -/
abbrev CDis (k t : ℕ) := ℕ × (ℕ × ℕ → ℝ) × ((List ℕ → ℝ) × (List ℕ → CMark k t))

/-- The law of the disorder. -/
def CavB.law (B : CavB k m) (t p : ℕ) : Measure (CDis k t) :=
  (ProbabilityTheory.poissonMeasure (B.α * p).toNNReal).prod ((gInf (ℕ × ℕ)).prod (treeLaw fun _ => gInf (CIdx k t)))

/-- `y_i(R) = s Σ_{m<p} g_{im} R_m`. -/
def CavB.y (B : CavB k m) (s : ℝ) {p : ℕ} (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) (i : ℕ) : Fin k → ℝ :=
  s • ∑ j : Fin p, g (i, j) • B.V (c j)

/-- The row `i` of `D(R)`: `∇u(y_i(R))`. -/
def CavB.D (B : CavB k m) (s : ℝ) {p : ℕ} (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) (i : ℕ) : Fin k → ℝ :=
  gradU B.u (B.y s g c i)

/-- `D²u(y)`. -/
def hessU (u : (Fin k → ℝ) → ℝ) (y : Fin k → ℝ) : KM k :=
  Matrix.of fun a b => iteratedFDeriv ℝ 2 u y ![Pi.single a 1, Pi.single b 1]

/-- `Υ(ν') = ϰ|ν' − ν|²`. -/
def CavB.Ups (B : CavB k m) (ν' : Fin m → ℝ) : ℝ := B.vk * ∑ x, (ν' x - B.ν x) ^ 2

/-- `∇Υ(ν')`. -/
def CavB.dUps (B : CavB k m) (ν' : Fin m → ℝ) (x : Fin m) : ℝ := 2 * B.vk * (ν' x - B.ν x)

/-- `a_l = c(1 + lδ)I`. -/
def CavB.a (B : CavB k m) (r l : ℕ) : KM k := (B.c * (1 + l * dl r)) • 1

/-- The index of the bounded functions `φ_j`: coordinates of `ν̂(R)`, entries of `DᵀD/N`, entries of `Σ_i D²u/N`. -/
abbrev PhiI (k m : ℕ) := Fin m ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k)

/-- The functions `φ_j(R)`, with `N = n_p ∨ 1`. -/
def CavB.phi (B : CavB k m) (s : ℝ) {p : ℕ} (np : ℕ) (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) : PhiI k m → ℝ
  | .inl x => typ c x
  | .inr (.inl (a, b)) => ((max np 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range np, B.D s g c i a * B.D s g c i b
  | .inr (.inr (a, b)) => ((max np 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range np, hessU B.u (B.y s g c i) a b

/-- The number of rows of `S`: `p` for `S = R`, `n_p` for `S = D(R)`. -/
def dimS (d : Dir k) (p np : ℕ) : ℕ := if d.1 then np else p

/-- The feature vector of `𝖪_{v,S}`: the coordinates `(S(R)v)_i/√(N_S C_S)`, and the added coordinate
`√(1 − q¹¹/C_S)` at `none`. -/
def CavB.feat (B : CavB k m) (d : Dir k) (s : ℝ) {p : ℕ} (np : ℕ) (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) :
    Option (Fin (dimS d p np)) → ℝ :=
  let Sv : ℕ → ℝ := fun i => if d.1 then B.D s g c i ⬝ᵥ dirV d else
    if h : i < p then B.V (c ⟨i, h⟩) ⬝ᵥ dirV d else 0
  let N : ℝ := ((max (dimS d p np) 1 : ℕ) : ℝ)
  fun
  | some i => Sv i / √(N * B.CK)
  | none => √(1 - (N⁻¹ * ∑ i ∈ range (dimS d p np), Sv i ^ 2) / B.CK)

/-- The kernel `𝖪_{v,S}(R¹,R²) = C_S⁻¹[q¹² + √(C_S − q¹¹)√(C_S − q²²)]`, as the Gram kernel of the feature vectors. -/
def CavB.K (B : CavB k m) (d : Dir k) (s : ℝ) {p : ℕ} (np : ℕ) (g : ℕ × ℕ → ℝ) (c c' : Fin p → Fin m) : ℝ :=
  ∑ i, B.feat d s np g c i * B.feat d s np g c' i

variable {t : ℕ}

/-- The row `j` of the cascade field `w_γ`, with covariance `a_{γ∧γ'}`. -/
def CavB.w (B : CavB k m) {r : ℕ} (ω : Branch (CMark k t) r) (j : ℕ) : Fin k → ℝ :=
  ∑ l : Fin (r + 1), msq (B.a r l - prevM (B.a r) l) *ᵥ fun a => ω l (.inl (j, a))

/-- The row `i` of the cascade field `w'_γ`, with covariance `(1 + (γ∧γ')δ)I`. -/
def wpr {r : ℕ} (ω : Branch (CMark k t) r) (i : ℕ) : Fin k → ℝ :=
  let b : ℕ → KM k := fun l => ((1 : ℝ) + l * dl r) • 1
  ∑ l : Fin (r + 1), msq (b l - prevM b l) *ᵥ fun a => ω l (.inr (.inl (i, a)))

/-- The Gaussian field `Y_m(R,γ)` with covariance `𝖪_{v,S}^{a₀}Ĵ^{b₀}`. -/
def CavB.Ym (B : CavB k m) {r : ℕ} (T : Fin t → DIdx) (e : Dir k × Fin t) (s : ℝ) {p : ℕ} (np : ℕ) (g : ℕ × ℕ → ℝ)
    (ω : Branch (CMark k t) r) (c : Fin p → Fin m) : ℝ :=
  ∑ l : Fin (r + 1), √(Jinc r (T e.2).b0 l) * ∑ i : Fin (T e.2).a0 → Option (Fin (dimS e.1 p np)),
    (∏ j, B.feat e.1 s np g c (i j)) * ω l (.inr (.inr (e, List.ofFn fun j => (i j).map Fin.val)))

/-- The perturbation parameters `z = (z_j, z'_m)`. -/
abbrev ZPar (k m t : ℕ) := (PhiI k m ⊕ (Dir k × Fin t)) → ℝ

/-- `z ∈ [1,2]^{…}`. -/
def ZOK (z : ZPar k m t) : Prop := ∀ i, z i ∈ Set.Icc (1 : ℝ) 2

/-- The exponent `H_p(R,γ)` (`eq:cavH`), at scale `s`. -/
def CavB.H (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (s : ℝ) (p : ℕ) (z : ZPar k m t) (np : ℕ) (g : ℕ × ℕ → ℝ)
    (ω : Branch (CMark k t) r) (c : Fin p → Fin m) : ℝ :=
  -B.lam * ∑ i ∈ range np, B.u (B.y s g c i) - B.lam * √B.α * ∑ j : Fin p, B.w ω j ⬝ᵥ B.V (c j) -
    B.lam ^ 2 * B.α / 2 * frob (B.a r r) ((rowsV B.V c)ᵀ * rowsV B.V c) - p * B.Ups (typ c) +
    (p : ℝ) ^ (3 / 4 : ℝ) * ∑ j, z (.inl j) * B.phi s np g c j +
    (p : ℝ) ^ (3 / 8 : ℝ) * ∑ e, z (.inr e) * B.Ym T e s np g ω c +
    (p : ℝ) ^ (-(1 / 8) : ℝ) * ∑ i ∈ range np, wpr ω i ⬝ᵥ B.D s g c i

/-- `μ^{⊗p}` on assignments. -/
def muP (p : ℕ) (μ : Fin m → ℝ) : Measure (Fin p → Fin m) := Measure.pi fun _ => muM μ

/-- `E log Z` at scale `s`. -/
def CavB.EL (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (s : ℝ) (p : ℕ) (z : ZPar k m t) : ℝ :=
  ∫ x, logZT (muP p B.μ) (B.H r T s p z x.1 x.2.1) x.2.2 ∂B.law t p

/-- The random Gibbs measure at scale `s`. -/
def CavB.G (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (s : ℝ) (p : ℕ) (z : ZPar k m t) (x : CDis k t) :
    Measure (Leaf r × (Fin p → Fin m)) :=
  gibbsT (muP p B.μ) (B.H r T s p z x.1 x.2.1) x.2.2

/-- The scale `p^{−1/2}` of the system of size `p`. -/
def scP (p : ℕ) : ℝ := (√(p : ℝ))⁻¹

/-- The scale `(p+1)^{−1/2}` of the reference system. -/
def scR (p : ℕ) : ℝ := (√((p : ℝ) + 1))⁻¹

/-! ### Means under the reference system -/

section Means

variable (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (p : ℕ) (z : ZPar k m t)

/-- `E⟨F⟩°` for `s'` replicas of the reference system. -/
def CavB.av (s' : ℕ) (F : CDis k t → (Fin s' → Leaf r × (Fin p → Fin m)) → ℝ) : ℝ :=
  repE (B.law t p) (B.G r T (scR p) p z) s' F

/-- `Γ_R¹² = (R¹)ᵀR²/p`. -/
def CavB.GR {p : ℕ} (c c' : Fin p → Fin m) : KM k := cg (p : ℝ) (rowsV B.V c) (rowsV B.V c')

/-- `Γ_L¹² = D(R¹)ᵀD(R²)/(αp)`, for the reference system. -/
def CavB.GL {p : ℕ} (x : CDis k t) (c c' : Fin p → Fin m) : KM k :=
  (B.α * p)⁻¹ • ∑ i ∈ range x.1, vecMulVec (B.D (scR p) x.2.1 c i) (B.D (scR p) x.2.1 c' i)

/-- `Ω(R) = (2(p+1))⁻¹ Σ_{i≤n_p} D²u(y°_i(R))`. -/
def CavB.Om {p : ℕ} (x : CDis k t) (c : Fin p → Fin m) : KM k :=
  (2 * ((p : ℝ) + 1))⁻¹ • ∑ i ∈ range x.1, hessU B.u (B.y (scR p) x.2.1 c i)

/-- `ρ_l = E⟨Γ_R¹²⟩°_l`. -/
def CavB.rho (l : ℕ) : KM k := Matrix.of fun i j =>
  (dl r)⁻¹ * B.av r T p z 2 fun _ y => if meet (y 0).1 (y 1).1 = l then B.GR (y 0).2 (y 1).2 i j else 0

/-- `ℓ_l = E⟨Γ_L¹²⟩°_l`. -/
def CavB.ell (l : ℕ) : KM k := Matrix.of fun i j =>
  (dl r)⁻¹ * B.av r T p z 2 fun x y => if meet (y 0).1 (y 1).1 = l then B.GL x (y 0).2 (y 1).2 i j else 0

/-- `ν̄ = E⟨ν̂(R)⟩°`. -/
def CavB.nub (x₀ : Fin m) : ℝ := B.av r T p z 1 fun _ y => typ (y 0).2 x₀

/-- `Σ̄ = E⟨Γ_L¹¹⟩°`. -/
def CavB.Sgb : KM k := Matrix.of fun i j => B.av r T p z 1 fun x y => B.GL x (y 0).2 (y 0).2 i j

/-- `Ω̄ = E⟨Ω(R)⟩°`. -/
def CavB.Omb : KM k := Matrix.of fun i j => B.av r T p z 1 fun x y => B.Om x (y 0).2 i j

/-- `ε_p²` of `lem:cavoverlap`. -/
def CavB.eps2 : ℝ :=
  let N : KM k → ℝ := fun A => frob A A
  (B.av r T p z 2 fun x y => N (B.GR (y 0).2 (y 1).2 - B.rho r T p z (meet (y 0).1 (y 1).1))) +
  (B.av r T p z 2 fun x y => N (B.GL x (y 0).2 (y 1).2 - B.ell r T p z (meet (y 0).1 (y 1).1))) +
  B.av r T p z 1 fun x y => (∑ x₀, (typ (y 0).2 x₀ - B.nub r T p z x₀) ^ 2) +
    N (B.GL x (y 0).2 (y 0).2 - B.Sgb r T p z) + N (B.Om x (y 0).2 - B.Omb r T p z)

/-- The bracket of `lem:cavconc`: the fluctuations of the `φ_j`, plus the defects of the kernels in `eq:cavH`. -/
def CavB.brk : ℝ :=
  (∑ j, B.av r T p z 1 fun x y => |B.phi (scR p) x.1 x.2.1 (y 0).2 j -
    B.av r T p z 1 fun x y => B.phi (scR p) x.1 x.2.1 (y 0).2 j|) +
  ∑ e : Dir k × Fin t, gDef (B.law t p) (B.G r T (scR p) p z) (T e.2).s
    ((T e.2).phi fun x => B.K e.1 (scR p) x.1 x.2.1) (kerKJ (fun x => B.K e.1 (scR p) x.1 x.2.1) (T e.2).a0 (T e.2).b0)

end Means

/-- **`lem:cavconc`** (fluctuations): `E_z[bracket] → 0` as `p → ∞`, for `z` uniform on `[1,2]^{…}`. No synchronization is
used. -/
theorem lem_cavconc {B : CavB k m} (hB : B.OK) {r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (hT : ∀ i, 2 ≤ (T i).s) :
    Tendsto (fun p => ∫ z, B.brk r T p z ∂Measure.pi fun _ : PhiI k m ⊕ (Dir k × Fin t) =>
      volume.restrict (Set.Icc (1 : ℝ) 2)) atTop (𝓝 0) := by
  sorry

/-- **`lem:cavoverlap`** (overlaps follow the tree), modulo synchronization: for every `r` the defects can be chosen such
that `limsup ε_p² ≤ C_* δ^{1/3}` along every sequence `p → ∞`, `z = z_p` for which the bracket of `lem_cavconc` tends to
`0`. `C_*` does not depend on `r`. -/
theorem lem_cavoverlap (hsync : SyncPos) {B : CavB k m} (hB : B.OK) :
    ∃ C > 0, ∀ r ≥ 1, ∃ (t : ℕ) (T : Fin t → DIdx), (∀ i, 2 ≤ (T i).s) ∧
      ∀ (p : ℕ → ℕ) (z : ℕ → ZPar k m t), Tendsto p atTop atTop → (∀ i, ZOK (z i)) →
        Tendsto (fun i => B.brk r T (p i) (z i)) atTop (𝓝 0) →
        LimsupLe (fun i => B.eps2 r T (p i) (z i)) (C * dl r ^ (1 / 3 : ℝ)) := by
  sorry

/-! ### Adding a row -/

/-- The additional disorder: `ℓ_p ~ Poisson(α)` and an independent Gaussian array `g'`. -/
abbrev XDis (k t : ℕ) := CDis k t × ℕ × (ℕ × ℕ → ℝ)

/-- Its law, together with the disorder of size `p`. -/
def CavB.xlaw (B : CavB k m) (t p : ℕ) : Measure (XDis k t) :=
  (B.law t p).prod ((ProbabilityTheory.poissonMeasure B.α.toNNReal).prod (gInf (ℕ × ℕ)))

/-- The approximate exponent `W^new(R,x,γ)`. The new column of `g` has index `p`, the new rows have indices `n_p + j`, and
`w^new` is the row `p` of the field `w`. -/
def CavB.Wnew (B : CavB k m) (r p : ℕ) (x : XDis k t) (γ : Leaf r) (c : Fin p → Fin m) (x₀ : Fin m) : ℝ :=
  let g := x.1.2.1
  let v := B.V x₀;
  (-B.lam) * ∑ i ∈ range x.1.1, scR p * g (i, p) * (v ⬝ᵥ B.D (scR p) g c i) - B.lam * (v ⬝ᵥ (B.Om x.1 c *ᵥ v)) -
    B.lam * ∑ j ∈ range x.2.1, B.u (B.y (scR p) g c (x.1.1 + j)) -
    B.lam * √B.α * (B.w (br x.1.2.2.2 γ) p ⬝ᵥ v) - B.lam ^ 2 * B.α / 2 * (v ⬝ᵥ (B.a r r *ᵥ v)) - B.Ups (typ c) -
    ∑ x', B.dUps (typ c) x' * ((if x' = x₀ then 1 else 0) - typ c x')

/-- The approximate exponent `W^old(R,γ)`, with `δ_i = (p(p+1))^{−1/2} Σ_m g'_{im}R_m`. -/
def CavB.Wold (B : CavB k m) (p : ℕ) (x : XDis k t) (c : Fin p → Fin m) : ℝ :=
  -B.lam * ∑ i ∈ range x.1.1, B.y (scP p * scR p) x.2.2 c i ⬝ᵥ B.D (scR p) x.1.2.1 c i -
    B.lam * frob (B.Om x.1 c) (Qty B.V (typ c))

/-- The measure `∝ e^{W^new} d⟨·⟩° μ(dx)` on triples `((γ,R),x)`. -/
def CavB.Gnew (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (p : ℕ) (z : ZPar k m t) (x : XDis k t) :
    Measure ((Leaf r × (Fin p → Fin m)) × Fin m) :=
  ((B.G r T (scR p) p z x.1).prod (muM B.μ)).tilted fun y => B.Wnew r p x y.1.1 y.1.2 y.2

/-- A configuration of size `p + 1` as a triple `((γ,R),x)`, where `x` is the last row. -/
def splitC {r p : ℕ} (y : Leaf r × (Fin (p + 1) → Fin m)) : (Leaf r × (Fin p → Fin m)) × Fin m :=
  ((y.1, fun j => y.2 j.castSucc), y.2 (Fin.last p))

/-- **`lem:cavinc`** (increments): uniformly in `z`,
`E log Z_{p+1} − E log Z°_p = E log⟨∫e^{W^new}μ(dx)⟩° + o(1)`, `E log Z_p − E log Z°_p = E log⟨e^{W^old}⟩° + o(1)`, and for
functions `φ` of two replicas with `|φ| ≤ 1`, `E⟨φ⟩_{p+1}` is the average for `∝ e^{W^new}d⟨·⟩°μ(dx)` up to `o(1)`. -/
theorem lem_cavinc {B : CavB k m} (hB : B.OK) {r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (hT : ∀ i, 2 ≤ (T i).s) :
    ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ ∀ p ≥ 1, ∀ z : ZPar k m t, ZOK z →
      |B.EL r T (scP (p + 1)) (p + 1) z - B.EL r T (scR p) p z -
        ∫ x, log (∫ y, ∑ x₀, B.μ x₀ * exp (B.Wnew r p x y.1 y.2 x₀) ∂B.G r T (scR p) p z x.1) ∂B.xlaw t p| ≤ κ p ∧
      |B.EL r T (scP p) p z - B.EL r T (scR p) p z -
        ∫ x, log (∫ y, exp (B.Wold p x y.2) ∂B.G r T (scR p) p z x.1) ∂B.xlaw t p| ≤ κ p ∧
      ∀ φ : (Fin 2 → (Leaf r × (Fin p → Fin m)) × Fin m) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
        |repE (B.law t (p + 1)) (B.G r T (scP (p + 1)) (p + 1) z) 2 (fun _ y => φ fun i => splitC (y i)) -
          repE (B.xlaw t p) (B.Gnew r T p z) 2 fun _ y => φ y| ≤ κ p := by
  sorry

/-! ### The increment in terms of the functional -/

section Fun

variable (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (p : ℕ) (z : ZPar k m t)

/-- `q = (λ²α/2)(a + ℓ)` (`eq:cavqf`). -/
def CavB.qc (l : ℕ) : KM k := (B.lam ^ 2 * B.α / 2) • (B.a r l + B.ell r T p z l)

/-- `f(x) = −∂_xΥ(ν̄) + (λ²α/2)xᵀΣ̄x − λxᵀΩ̄x` (`eq:cavqf`). -/
def CavB.fc (x : Fin m) : ℝ :=
  -B.dUps (B.nub r T p z) x + B.lam ^ 2 * B.α / 2 * (B.V x ⬝ᵥ (B.Sgb r T p z *ᵥ B.V x)) -
    B.lam * (B.V x ⬝ᵥ (B.Omb r T p z *ᵥ B.V x))

/-- `E⟨φ(x¹,x²,J)⟩_{q,f}` for the one-body problem. -/
def oneAv (V : Fin m → Fin k → ℝ) (μ f : Fin m → ℝ) (r : ℕ) (q : ℕ → KM k) (φ : Fin m → Fin m → ℕ → ℝ) : ℝ :=
  repE (treeLaw (gK k)) (gibbsT (r := r) (muM μ) (Hq V f q)) 2 fun _ c =>
    φ (c 0).2 (c 1).2 (meet (c 0).1 (c 1).1)

end Fun

/-- **`lem:cavfun`** (cavity functional), `eq:cavV`: up to `O(C_* ε_p) + o(1)`, the increment
`−(λα)⁻¹(E log Z_{p+1} − E log Z_p)` is
`(αλ)⁻¹[ψ_f(q) + Σ_x ν̄_x f(x) + Υ(ν̄)] − (λ/2)δΣ_l⟨ℓ_l,ρ_l⟩ + 𝖳_in^{Q_ν̄}[ρ]`, and for `|φ| ≤ 1` the averages of
`φ(x¹,x²,J)` over the new row are those of the one-body problem. `C_*` does not depend on `r` or on the kernels. -/
theorem lem_cavfun {B : CavB k m} (hB : B.OK) : ∃ C > 0, ∀ r ≥ 1, ∀ {t : ℕ} (T : Fin t → DIdx), (∀ i, 2 ≤ (T i).s) →
    ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ ∀ p ≥ 1, ∀ z : ZPar k m t, ZOK z →
      |-(B.lam * B.α)⁻¹ * (B.EL r T (scP (p + 1)) (p + 1) z - B.EL r T (scP p) p z) -
        ((B.α * B.lam)⁻¹ * (psiStep B.V B.μ (B.fc r T p z) r (B.qc r T p z) +
            ∑ x, B.nub r T p z x * B.fc r T p z x + B.Ups (B.nub r T p z)) -
          B.lam / 2 * (dl r * ∑ l ∈ range (r + 1), frob (B.ell r T p z l) (B.rho r T p z l)) +
          TinStep B.lam B.u (Qty B.V (B.nub r T p z)) r (B.rho r T p z))| ≤ C * √(B.eps2 r T p z) + κ p ∧
      ∀ φ : Fin m → Fin m → ℕ → ℝ, (∀ x y l, |φ x y l| ≤ 1) →
        |repE (B.law t (p + 1)) (B.G r T (scP (p + 1)) (p + 1) z) 2 (fun _ y =>
            φ ((y 0).2 (Fin.last p)) ((y 1).2 (Fin.last p)) (meet (y 0).1 (y 1).1)) -
          oneAv B.V B.μ (B.fc r T p z) r (B.qc r T p z) φ| ≤ C * √(B.eps2 r T p z) + κ p := by
  sorry

/-- **`lem:cavcons`** (consistency): with `ν*(q,f)` the law of `x` under `E⟨·⟩_{q,f}` and `χ_l = E⟨x¹(x²)ᵀ⟩_{q,f,l}`,
`|ν*(q,f) − ν̄| + δ Σ_l ‖χ_l − ρ_l‖_F ≤ C_* ε_p + o(1)`. -/
theorem lem_cavcons {B : CavB k m} (hB : B.OK) : ∃ C > 0, ∀ r ≥ 1, ∀ {t : ℕ} (T : Fin t → DIdx), (∀ i, 2 ≤ (T i).s) →
    ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ ∀ p ≥ 1, ∀ z : ZPar k m t, ZOK z →
      √(∑ x, (oneB (r := r) (gK k) (muM B.μ) (Hq B.V (B.fc r T p z) (B.qc r T p z))
          (fun y => if y.2 = x then 1 else 0) - B.nub r T p z x) ^ 2) +
        dl r * ∑ l ∈ range (r + 1),
          nF (dpsiStep B.V B.μ (B.fc r T p z) r (B.qc r T p z) l - B.rho r T p z l) ≤
        C * √(B.eps2 r T p z) + κ p := by
  sorry

end FrozenCGMT.Cascade
