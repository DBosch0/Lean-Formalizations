/-
Paper V, `sec:cube` and `app:amp`: the hypercube problem (`thm:cubelimit`, `lem:ampse`, `prop:ampcube`).

**Status:** `thm_cubelimit` is in `CubeLimThm.lean`; `lem_ampse` and `prop_ampcube` are proved in `AmpSE.lean` and `AmpCube.lean`. See `docs/paper5.md`.

Formulation.
* `Scube α λ` is `𝒮^cube(λ)` (`eq:Scube`), in the extended reals (see `Types.lean`). Scalar paths are paths of `1 × 1`
  matrices, and `ψ°` is `ψ_0` for `{±1}` with the uniform measure.
* *Proved inputs.* `CubeConvFact` (`HighT.lean`), the convexity of `ψ°`, for `thm_cubelimit`. `AmpSEFact`, the state
  evolution of AMP with memory and Lipschitz separable nonlinearities, for `lem_ampse` and `prop_ampcube`. It is stated for
  positive definite state-evolution covariances, which is the case needed here.
* *The chain and the algorithm* are defined once, with a speed function `w` and a truncation `h` of the increments. The
  algorithm of `sec:amp` is `h = id`; the modified one of `lem:ampse` is `h = h_T`.
* *Almost surely, as `p → ∞`.* The matrices of different sizes live on one probability space, with any joint law, and the
  sizes `p` are strictly increasing (`AmpArr`). (With repeated sizes an almost sure statement could fail.)
* Wasserstein-2 convergence of empirical laws is convergence of the averages of continuous functions of at most quadratic
  growth (`W2Conv`), an equivalent form.
-/
import GaussianComparison.Cascade.Cavity
import GaussianComparison.Limit.Cube

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### The limit -/

/-- `𝒮^cube(λ)` (`eq:Scube`). -/
def Scube (α lam : ℝ) : EReal :=
  ⨆ B ∈ QLe (1 : KM 1), ⨅ A ∈ QP 1, (((α * lam)⁻¹ * psiF Vpm mupm 0 ((lam ^ 2 * α / 2) • A) - lam / 2 * ipP A B +
    1 / 2 * ∫ x in (0 : ℝ)..1, (1 + lam * ∫ s in (0 : ℝ)..1, (1 - max x (B s 0 0)))⁻¹ : ℝ) : EReal)

/-- `V₁/n = min_{σ ∈ {±1}^p} |Xσ|/√n`. -/
def vcube {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  sInf (Set.range fun c : Fin p → Bool =>
    √(∑ i, (X *ᵥ fun j => if c j then (1 : ℝ) else -1) i ^ 2) / √(n : ℝ))

-- See CubeLimThm.lean for the proof.

/-! ### The scalar chain and the algorithm -/

/-- The speed `w(m) = (1 − m²)_+^θ`. -/
def wth (θ m : ℝ) : ℝ := max (1 - m ^ 2) 0 ^ θ

/-- The chain: `M_1 = √τ ξ_0`, `M_{j+1} = M_j + w(M_j) h(√τ ξ_j)` for `j ≥ 1` (`M_0 = 0`). For `w = wth θ` a path that
leaves `(−1,1)` stops. -/
def Mch (w h : ℝ → ℝ) (τ : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0 => fun _ => 0
  | 1 => fun ξ => √τ * ξ 0
  | j + 2 => fun ξ => Mch w h τ (j + 1) ξ + w (Mch w h τ (j + 1) ξ) * h (√τ * ξ (j + 1))

/-- `a_0 = τ`, and `a_j = E h(√τξ)² · E w(M_j)²` for `j ≥ 1` (for `h = id` the first factor is `τ`). -/
def ach (w h : ℝ → ℝ) (τ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then τ else (∫ x, h (√τ * x) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) * ∫ ξ, w (Mch w h τ j ξ) ^ 2 ∂gInf ℕ

/-- `χ β_j`, with `β_j = E w(M_j)` and `χ = E h'(√τξ)` (`χ = 1` for `h = id`). -/
def bch (w h : ℝ → ℝ) (τ : ℝ) (j : ℕ) : ℝ :=
  (∫ x, deriv h (√τ * x) ∂ProbabilityTheory.gaussianReal 0 1) * ∫ ξ, w (Mch w h τ j ξ) ∂gInf ℕ

/-- `c_j = (τ/(αa_j))^{1/2}`; `c_0 = α^{−1/2}`. -/
def cch (α : ℝ) (w h : ℝ → ℝ) (τ : ℝ) (j : ℕ) : ℝ := √(τ / (α * ach w h τ j))

/-- `𝓔_K = Σ_{j=0}^{K−2} (1 − β_{j+1}c_j)² a_j + a_{K−1}`. -/
def EK (α : ℝ) (w h : ℝ → ℝ) (τ : ℝ) (K : ℕ) : ℝ :=
  (∑ j ∈ range (K - 1), (1 - bch w h τ (j + 1) * cch α w h τ j) ^ 2 * ach w h τ j) + ach w h τ (K - 1)

/-- The sign, with `sign(0) = 1`. -/
def sg (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- `d_K = (E(sign M_K − M_K)²)^{1/2}`. -/
def dK (w h : ℝ → ℝ) (τ : ℝ) (K : ℕ) : ℝ := √(∫ ξ, (sg (Mch w h τ K ξ) - Mch w h τ K ξ) ^ 2 ∂gInf ℕ)

/-- The variables after step `j`: `f^j`, `m^{j+1}`, `y^j`, `g^j`, `u^{j+1}`, `Δ^{j+1}` and `Σ_{i≤j} c_i f^i`. -/
structure AmpSt (n p : ℕ) where
  /-- `f^j` -/
  f : Fin p → ℝ
  /-- `m^{j+1}` -/
  m : Fin p → ℝ
  /-- `y^j` -/
  y : Fin n → ℝ
  /-- `g^j` -/
  g : Fin n → ℝ
  /-- `u^{j+1}` -/
  u : Fin p → ℝ
  /-- `Δ^{j+1}` -/
  D : Fin p → ℝ
  /-- `Σ_{i≤j} c_i f^i` -/
  S : Fin p → ℝ

/-- The algorithm of `sec:amp` (`h = id`), and its modification in `lem:ampse`. -/
def amp (α : ℝ) (w h : ℝ → ℝ) (τ : ℝ) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (u0 : Fin p → ℝ) : ℕ → AmpSt n p
  | 0 =>
    let f := √τ • u0
    let y := X *ᵥ f
    let g := (-cch α w h τ 0) • y
    let u := Xᵀ *ᵥ g + (α * cch α w h τ 0) • f
    ⟨f, f, y, g, u, u, cch α w h τ 0 • f⟩
  | j + 1 =>
    let s := amp α w h τ X u0 j
    let f : Fin p → ℝ := fun i => w (s.m i) * h (s.D i)
    let y := X *ᵥ f + (bch w h τ (j + 1) * cch α w h τ j) • s.y
    let g := s.g - cch α w h τ (j + 1) • y
    let S := s.S + cch α w h τ (j + 1) • f
    let u := Xᵀ *ᵥ g + α • S
    ⟨f, s.m + f, y, g, u, u - s.u, S⟩

/-! ### State evolution -/

/-- Matrices `X_i` (`n_i × p_i`, entries `N(0,1/p_i)`) and independent standard Gaussian vectors `u⁰_i` on one probability
space, with `n_i/p_i → α` and `p_i` strictly increasing. The joint law over `i` is arbitrary. -/
structure AmpArr {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) (n p : ℕ → ℕ)
    (X : ∀ i, Ω → Matrix (Fin (n i)) (Fin (p i)) ℝ) (u0 : ∀ i, Ω → Fin (p i) → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  hα : 0 < α
  sizes : Sizes α n p
  mono : StrictMono p
  measX : ∀ i, Measurable (X i)
  measu : ∀ i, Measurable (u0 i)
  law : ∀ i, P.map (fun ω => (X i ω, u0 i ω)) = (Xlaw (n i) (p i)).prod (gaussV (E := Fin (p i)) 1)

/-- The empirical laws of the rows `z_i(a) ∈ ℝ^d`, `a < N_i`, converge to `γ` in Wasserstein-2 distance: averages of
continuous functions of at most quadratic growth converge. -/
def W2Conv {d : ℕ} (N : ℕ → ℕ) (z : ∀ i, Fin (N i) → Fin d → ℝ) (γ : Measure (Fin d → ℝ)) : Prop :=
  ∀ φ : (Fin d → ℝ) → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C * (1 + ∑ i, x i ^ 2)) →
    Tendsto (fun i => (N i : ℝ)⁻¹ * ∑ a, φ (z i a)) atTop (𝓝 (∫ x, φ x ∂γ))

/-- The first `j + 1` coordinates of a finite vector. -/
def rs {d : ℕ} (j : ℕ) (x : Fin d → ℝ) : Fin (j + 1) → ℝ := fun s => if h : (s : ℕ) < d then x ⟨s, h⟩ else 0

/-- The law of `(U_0, U_1, …, U_K)`: `U_0 ~ N(0,1)` independent of `(U_1,…,U_K) ~ N(0,C)`. -/
def lawU {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) : Measure (Fin (K + 1) → ℝ) :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (gaussCov C)).map fun x => Fin.cons x.1 x.2

/-- State evolution for AMP with memory and Lipschitz separable nonlinearities (Bayati–Montanari; Javanmard–Montanari;
Berthier–Montanari–Nguyen; Gerbelot–Berthier). Proved as `ampSEFact` in `AMP.StateEvolution`.

The iteration is `f^j = F_j(u⁰,…,u^j)`, `g^j = G_j(y⁰,…,y^j)`, `y^j = Xf^j − Σ_{s=1}^j b_{js} g^{s−1}`,
`u^{j+1} = Xᵀg^j − Σ_{s≤j} c̃_{js} f^s`. If `C_Y, C_U ≻ 0` solve the state-evolution equations and `b, c̃` are the expected
derivatives, then the empirical laws of the rows of `(y^j)_{j<K}` and `(u^j)_{j≤K}` converge to the Gaussian laws. -/
def AmpSEFact : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ} {n p : ℕ → ℕ}
    {X : ∀ i, Ω → Matrix (Fin (n i)) (Fin (p i)) ℝ} {u0 : ∀ i, Ω → Fin (p i) → ℝ}, AmpArr P α n p X u0 →
  ∀ (K : ℕ) (F G : ∀ j : ℕ, (Fin (j + 1) → ℝ) → ℝ),
    (∀ j, ∃ c, LipschitzWith c (F j)) → (∀ j, ∃ c, LipschitzWith c (G j)) →
  ∀ CY CU : Matrix (Fin K) (Fin K) ℝ, CY.PosDef → CU.PosDef →
    (∀ i j : Fin K, CY i j = ∫ x, F i (rs i x) * F j (rs j x) ∂lawU CU) →
    (∀ i j : Fin K, CU i j = α * ∫ x, G i (rs i x) * G j (rs j x) ∂gaussCov CY) →
  ∀ b ct : ℕ → ℕ → ℝ,
    (∀ j < K, ∀ s : Fin (j + 1), b j s = ∫ x, fderiv ℝ (F j) (rs j x) (Pi.single s 1) ∂lawU CU) →
    (∀ j < K, ∀ s : Fin (j + 1), ct j s = α * ∫ x, fderiv ℝ (G j) (rs j x) (Pi.single s 1) ∂gaussCov CY) →
  ∀ (y : ∀ i, ℕ → Ω → Fin (n i) → ℝ) (u : ∀ i, ℕ → Ω → Fin (p i) → ℝ),
    let f : ∀ i, ℕ → Ω → Fin (p i) → ℝ := fun i j ω a => F j fun s => u i s ω a
    let g : ∀ i, ℕ → Ω → Fin (n i) → ℝ := fun i j ω a => G j fun s => y i s ω a
    (∀ i, u i 0 = u0 i) →
    (∀ i, ∀ j < K, ∀ ω, y i j ω = X i ω *ᵥ f i j ω - ∑ s ∈ Icc 1 j, b j s • g i (s - 1) ω) →
    (∀ i, ∀ j < K, ∀ ω, u i (j + 1) ω = (X i ω)ᵀ *ᵥ g i j ω - ∑ s ∈ range (j + 1), ct j s • f i s ω) →
    ∀ᵐ ω ∂P, W2Conv n (fun i a (j : Fin K) => y i j ω a) (gaussCov CY) ∧
      W2Conv p (fun i a (j : Fin (K + 1)) => u i j ω a) (lawU CU)

/-- `h_T(x) = T tanh(x/T)`. -/
def hT (T x : ℝ) : ℝ := T * tanh (x / T)

-- `lem_ampse` (`lem:ampse`) is proved in `AmpSE.lean`.

-- `prop_ampcube` (`prop:ampcube`) is proved in `AmpCube.lean`.

end GaussianComparison.Cascade
