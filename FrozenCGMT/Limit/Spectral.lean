/-
Paper III, `sec:spectral`: conditioning on the spectrum (`lem:qradial`, `prop:remclassq`, `prop:finiterank`,
`thm:spectral`, `cor:spectral`, `prop:allcodes`, `lem:pairangle`, `lem:ranktwo`, `thm:spread`).

**Status: stub.** Every statement has proof `sorry`.

Formulation.
* *Haar measures* enter through the invariance that characterises them: `IsHaarO η` (a probability on `O(n)`
  invariant under left multiplication by `O(n)`) and `IsHaarSO η` (the same for `SO(n)`). The Haar measure on a
  coset `V₀ SO(p)` is the image of `IsHaarSO` under `V ↦ V₀V`. Existence and uniqueness of Haar measure are not
  needed for the statements.
* *Bi-orthogonal invariance* (`thm:spectral`): an abstract probability space carries `U`, `Δ`, `V` with
  `UΔVᵀ` distributed as `X`, `U`, `V` Haar, and `(U,V)`, `Δ` independent (`SVDModel`). The σ-algebra
  `𝔖 = σ(Δ, det U, det V)` is a `comap`, and conditional probabilities given `𝔖` are conditional expectations of
  indicators.
* `thm:spectral` (iii) is stated in the form used afterwards, `P_𝔖(Φ(XR) ≤ x) = E_u ψ(x, uᵀW'u)` for every
  measurable `Φ`; the factorisation `XR = |XR|θ` is not stated separately.
* `‖·‖` on matrices is the operator norm, written `opn` (a supremum over unit vectors).
-/
import FrozenCGMT.Limit.SecMom

open Finset Real MeasureTheory Matrix Filter Topology Set ProbabilityTheory
open FrozenCGMT.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Limit

/-! ### Vocabulary -/

/-- The operator norm `‖A‖ = sup_{|v| = 1} |Av|`. -/
def opn {m l : ℕ} (A : Matrix (Fin m) (Fin l) ℝ) : ℝ :=
  sSup {r | ∃ v : Fin l → ℝ, v ⬝ᵥ v = 1 ∧ r = √((A *ᵥ v) ⬝ᵥ (A *ᵥ v))}

/-- The law of `X` (`n × p`, i.i.d. `N(0, 1/p)`). -/
def Xlaw (n p : ℕ) : Measure (Matrix (Fin n) (Fin p) ℝ) :=
  (gaussV (E := Fin n × Fin p) 1).map fun x => (√(p : ℝ))⁻¹ • Xof x

/-- `η` is the Haar probability on `O(n)`: supported on `O(n)` and left-invariant. -/
structure IsHaarO (n : ℕ) (η : Measure (Matrix (Fin n) (Fin n) ℝ)) : Prop where
  prob : IsProbabilityMeasure η
  supp : ∀ᵐ O ∂η, O ∈ orthogonalGroup (Fin n) ℝ
  inv : ∀ O ∈ orthogonalGroup (Fin n) ℝ, η.map (fun V => O * V) = η

/-- `η` is the Haar probability on `SO(n)`. -/
structure IsHaarSO (n : ℕ) (η : Measure (Matrix (Fin n) (Fin n) ℝ)) : Prop where
  prob : IsProbabilityMeasure η
  supp : ∀ᵐ O ∂η, O ∈ specialOrthogonalGroup (Fin n) ℝ
  inv : ∀ O ∈ specialOrthogonalGroup (Fin n) ℝ, η.map (fun V => O * V) = η

/-- The uniform law on the unit sphere of `ℝ^{p×1}`. -/
def unitUnif (p : ℕ) : Measure (Mat p 1) := (shellUnif p).map fun R => (√(p : ℝ))⁻¹ • R

/-- The quadratic form `uᵀΛu` of a column vector. -/
def quadF {p : ℕ} (Λ : Matrix (Fin p) (Fin p) ℝ) (u : Mat p 1) : ℝ := (uᵀ * Λ * u) 0 0

/-- `W' = XᵀX/α`. -/
def Wprime {n p : ℕ} (α : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ := α⁻¹ • (Xᵀ * X)

/-- The diagonal matrix of eigenvalues of `W'` (`Λ` of `lem:ranktwo`). -/
def specDiag {n p : ℕ} (α : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  diagonal (isHermitian_conjTranspose_mul_self (α ^ (-(1 / 2 : ℝ)) • X)).eigenvalues

/-- The min–max value as a function of `X`: `V₁(X) = min_R max_L [tr(LᵀXR) + f(L,R)]`. -/
def V1X {n p k : ℕ} (SL : Set (Mat n k)) (SR : Set (Mat p k)) (f : Mat n k → Mat p k → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  mmSet SL SR fun L R => trace (Lᵀ * X * R) + f L R

/-! ### Quenched radial large deviations -/

/-- **`lem:qradial`** (quenched radial large deviations, all regimes). For `u` uniform on the unit sphere,
independent of `X`, `r ∈ (w'₋, w'₊)` and `ε > 0`, with probability tending to one over `X`:
(a) `P(uᵀW'u ≤ r | X) ≤ e^{−p(I_q(r) − ε)}` if `r ≤ 1`, and `P(uᵀW'u ≥ r | X) ≤ e^{−p(I_q(r) − ε)}` if `r ≥ 1`;
(b) `P(|uᵀW'u − r| ≤ ε | X) ≥ e^{−p(I_q(r) + ε)}`. -/
theorem lem_qradial {α r ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hr : r ∈ Ioo (wm α) (wp α))
    (hε : 0 < ε) :
    let q := fun j (X : Matrix (Fin (n j)) (Fin (p j)) ℝ) (S : Set ℝ) =>
      (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ S}
    (r ≤ 1 → ProbTo1 (fun j => Xlaw (n j) (p j))
      fun j => {X | q j X (Iic r) ≤ exp (-(p j) * (Iq α r - ε))}) ∧
    (1 ≤ r → ProbTo1 (fun j => Xlaw (n j) (p j))
      fun j => {X | q j X (Ici r) ≤ exp (-(p j) * (Iq α r - ε))}) ∧
    ProbTo1 (fun j => Xlaw (n j) (p j))
      fun j => {X | exp (-(p j) * (Iq α r + ε)) ≤ q j X (Icc (r - ε) (r + ε))} := by
  sorry

/-- `Λ_q^-(x) = inf_{r ∈ (w'₋,w'₊)} [I_q(r) + J⁻(x,r)]`. -/
def LamQm (α : ℝ) {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) (x : ℝ) : EReal :=
  ⨅ r ∈ Ioo (wm α) (wp α), ((Iq α r : ℝ) : EReal) + Jm p ν x r

/-- `Λ_q^+(x) = inf_{r ∈ (w'₋,w'₊)} [I_q(r) + J⁺(x,r)]`. -/
def LamQp (α : ℝ) {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) (x : ℝ) : EReal :=
  ⨅ r ∈ Ioo (wm α) (wp α), ((Iq α r : ℝ) : EReal) + Jp p ν x r

/-- `x_q⁻ = sup {x : Λ_q⁻(x) > γ}`. -/
def xqm (α γ : ℝ) {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) : ℝ :=
  sSup {x | (γ : EReal) < LamQm α p ν x}

/-- `x_q⁺ = inf {x : Λ_q⁺(x) < γ}`. -/
def xqp (α γ : ℝ) {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) : ℝ :=
  sInf {x | LamQp α p ν x < (γ : EReal)}

/-- The pure-code landscape `Φ(y) = √n |y|`. -/
def pureLand (n : ℕ) : Mat n 1 → ℝ := fun y => √(n : ℝ) * √(sqn y)

/-- **`prop:remclassq`** (random codes with invariant landscapes, all regimes). `P(V₁ ≤ xn) → 0` for `x < x_q⁻` and
`P(V₁ > xn) → 0` for `x > x_q⁺`; if `x_q⁻ = x_q⁺ = x_q`, then `V₁/n → x_q` in probability and in `L¹`. For the pure
code (`ν = δ_{√n|·|}`), `x_q⁻ = x_q⁺ = √s_q` for every `γ > 0`. -/
theorem prop_remclassq {α γ Cf : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}
    (h : RemClass α γ Cf n p ν) :
    let V1j := fun j y => RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ)
    (∀ x < xqm α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | V1j j y ≤ x}) ∧
    (∀ x > xqp α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | x < V1j j y}) ∧
    (xqm α γ p ν = xqp α γ p ν →
      ConvProb (remμ γ n p ν) V1j (xqm α γ p ν) ∧ ConvL1 (remμ γ n p ν) V1j (xqm α γ p ν)) ∧
    ((∀ j, ν j = Measure.dirac (pureLand (n j))) →
      xqm α γ p ν = √(sq α γ) ∧ xqp α γ p ν = √(sq α γ)) := by
  sorry

/-- `C(c) = −½ log(1 − |c|²)` on the closed unit ball of `ℝ^m`, `+∞` on the sphere. -/
def Cball {m : ℕ} (c : Fin m → ℝ) : EReal := if c ⬝ᵥ c < 1 then ((-(1 / 2) * log (1 - c ⬝ᵥ c) : ℝ) : EReal) else ⊤

/-- `j(x,r) = α inf {C(c) : c ∈ B̄_m, φ(r,c) ≤ x}` (`inf ∅ = +∞`). -/
def jfr (α : ℝ) {m : ℕ} (φ : ℝ → (Fin m → ℝ) → ℝ) (x r : ℝ) : EReal :=
  (α : EReal) * ⨅ c ∈ {c : Fin m → ℝ | c ⬝ᵥ c ≤ 1 ∧ φ r c ≤ x}, Cball c

/-- **`prop:finiterank`** (finite-rank landscapes). In the setting of `prop:remclass` with `k = 1`, let
`Φ₁(y) = n φ(|y|²/n, U_nᵀO₁y/|y|)` for `y ≠ 0`, with `U_n` deterministic with orthonormal columns, `O₁` Haar on
`O(n)`, and `φ(r, ·)` continuous on `B̄_m`. With `j(x,r) = α inf{C(c) : φ(r,c) ≤ x}`:
(a) `J⁺(x',r) ≤ j(x,r) ≤ J⁻(x,r)` for `r > 0`, `x < x'`;
(b) with `Λ_j(x) = inf_{r ∈ (w'₋,w'₊)} [I_q(r) + j(x,r)]` and its thresholds `x_j^±`:
`x_j⁻ ≤ x_q⁻ ≤ x_q⁺ ≤ x_j⁺`; `x_j⁻ < x_j⁺` only if `Λ_j = γ` on an interval; this happens for at most countably many
`γ`; for every other `γ`, `V₁/n → x_j⁻` in probability and in `L¹`;
(c) the same for `V₀⁰` with `j(·,1)` and the thresholds `x₀₀^±` of `prop:remclass` (ii).
The landscape law does not depend on `γ`; the model at rate `γ` has `M = ⌈e^{γp}⌉` codewords. -/
theorem prop_finiterank {α Cf : ℝ} {m : ℕ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p)
    (hnm : ∀ j, m + 3 ≤ n j) (φ : ℝ → (Fin m → ℝ) → ℝ)
    (hφ : ∀ r > 0, ContinuousOn (φ r) {c | c ⬝ᵥ c ≤ 1})
    (U : ∀ j, Matrix (Fin (n j)) (Fin m) ℝ) (hU : ∀ j, (U j)ᵀ * U j = 1)
    (η : ∀ j, Measure (Matrix (Fin (n j)) (Fin (n j)) ℝ)) (hη : ∀ j, IsHaarO (n j) (η j)) (Φ0 : ℝ)
    (ν : ∀ j, Measure (Mat (n j) 1 → ℝ))
    (hν : ∀ j, ν j = (η j).map fun O y => if y = 0 then Φ0 else
      (n j : ℝ) * φ (sqn y / n j) (fun a => ((U j)ᵀ * O * y) a 0 / √(sqn y)))
    (hinv : ∀ j, InvLaw (n j) 1 one1 Cf (ν j)) :
    let Λj := fun (x : ℝ) => ⨅ r ∈ Set.Ioo (wm α) (wp α), ((Iq α r : ℝ) : EReal) + jfr α φ x r
    let xjm := fun (γ : ℝ) => sSup {x | (γ : EReal) < Λj x}
    let xjp := fun (γ : ℝ) => sInf {x | Λj x < (γ : EReal)}
    let x0m := fun (γ : ℝ) => sSup {x | (γ : EReal) < jfr α φ x 1}
    let x0p := fun (γ : ℝ) => sInf {x | jfr α φ x 1 < (γ : EReal)}
    (∀ r > 0, ∀ x x', x < x' → Jp p ν x' r ≤ jfr α φ x r ∧ jfr α φ x r ≤ Jm p ν x r) ∧
    (∀ γ > 0, xjm γ ≤ xqm α γ p ν ∧ xqm α γ p ν ≤ xqp α γ p ν ∧ xqp α γ p ν ≤ xjp γ) ∧
    (∀ γ > 0, xjm γ < xjp γ → ∃ a b, a < b ∧ ∀ x ∈ Set.Ioo a b, Λj x = (γ : EReal)) ∧
    {γ | 0 < γ ∧ xjm γ ≠ xjp γ}.Countable ∧
    (∀ γ > 0, xjm γ = xjp γ →
      ConvProb (remμ γ n p ν) (fun j y => RotModel.v1 (Mcode_pos γ (p j)) y / n j) (xjm γ) ∧
      ConvL1 (remμ γ n p ν) (fun j y => RotModel.v1 (Mcode_pos γ (p j)) y / n j) (xjm γ)) ∧
    (∀ γ > 0, x0m γ ≤ x00m γ p ν ∧ x00m γ p ν ≤ x00 γ p ν ∧ x00 γ p ν ≤ x0p γ) ∧
    {γ | 0 < γ ∧ x0m γ ≠ x0p γ}.Countable ∧
    (∀ γ > 0, x0m γ = x0p γ →
      ConvProb (remμ γ n p ν) (fun j y => RotModel.v0 (Mcode_pos γ (p j)) one1 y / n j) (x0m γ) ∧
      ConvL1 (remμ γ n p ν) (fun j y => RotModel.v0 (Mcode_pos γ (p j)) one1 y / n j) (x0m γ)) := by
  sorry

/-! ### Conditioning on the spectrum -/

/-- The bi-orthogonal representation `X = UΔVᵀ` on a probability space: `UΔVᵀ` has the law of `X`, `U` and `V` are
Haar, and `(U, V)` is independent of `Δ`. -/
structure SVDModel (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Ω → Matrix (Fin n) (Fin n) ℝ) (Δ : Ω → Matrix (Fin n) (Fin p) ℝ) (V : Ω → Matrix (Fin p) (Fin p) ℝ) :
    Prop where
  prob : IsProbabilityMeasure P
  law : P.map (fun ω => U ω * Δ ω * (V ω)ᵀ) = Xlaw n p
  haarU : IsHaarO n (P.map U)
  haarV : IsHaarO p (P.map V)
  indep : IndepFun (fun ω => (U ω, V ω)) Δ P
  measU : Measurable U
  measΔ : Measurable Δ
  measV : Measurable V

/-- The generator `ω ↦ (Δ, det U, det V)` of `𝔖 = σ(Δ, det U, det V)`. -/
def svdGen {Ω : Type*} {n p : ℕ} (U : Ω → Matrix (Fin n) (Fin n) ℝ) (Δ : Ω → Matrix (Fin n) (Fin p) ℝ)
    (V : Ω → Matrix (Fin p) (Fin p) ℝ) (ω : Ω) : Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ :=
  (Δ ω, (U ω).det, (V ω).det)

/-- `P(A | σ(G))`, a version of the conditional probability given the σ-algebra generated by `G`. -/
def condP {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] (G : Ω → β) (P : Measure Ω) (A : Set Ω) :
    Ω → ℝ :=
  P[A.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap G inferInstance]

/-- `E(Y | σ(G))`. -/
def condE {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] (G : Ω → β) (P : Measure Ω) (Y : Ω → ℝ) :
    Ω → ℝ :=
  P[Y | MeasurableSpace.comap G inferInstance]

/-- `N^𝔖(x) = Σ_R P_𝔖(Φ_R(XR) ≤ x)`. -/
def NS {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {n p k M : ℕ} (G : Ω → β) (P : Measure Ω)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ) (SL : Set (Mat n k)) (Rf : Fin M → Mat p k)
    (f : Mat n k → Mat p k → ℝ) (x : ℝ) : Ω → ℝ :=
  ∑ i, condP G P {ω | PhiR SL f (Rf i) (X ω * Rf i) ≤ x}

/-- `S^𝔖(x) = Σ_{R,R'} P_𝔖(Φ_R(XR) ≤ x, Φ_{R'}(XR') ≤ x)`. -/
def SS {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {n p k M : ℕ} (G : Ω → β) (P : Measure Ω)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ) (SL : Set (Mat n k)) (Rf : Fin M → Mat p k)
    (f : Mat n k → Mat p k → ℝ) (x : ℝ) : Ω → ℝ :=
  ∑ i, ∑ i', condP G P {ω | PhiR SL f (Rf i) (X ω * Rf i) ≤ x ∧ PhiR SL f (Rf i') (X ω * Rf i') ≤ x}

/-- **`thm:spectral`** (spectral first and second moment). In the setting of `thm:secmom`, `p ≥ 3`,
`c = tr Q_L tr Q_R`, `s_max = ‖X‖`. There is an absolute `c₀ > 0` such that for all `n`, `x`, `t ≥ 0`, a.s.:
(i) `P_𝔖(V₁ − E_𝔖V₁ ≥ t)` and `P_𝔖(V₁ − E_𝔖V₁ ≤ −t)` are at most `exp(−c₀t²/(c n s_max²))`;
(ii) `P_𝔖(V₁ ≤ x) ≤ N^𝔖(x)`, and `P_𝔖(V₁ ≤ x) ≥ N^𝔖(x)²/S^𝔖(x)` where `N^𝔖(x) > 0`;
(iii) for `k = 1`, `Q_R = 1` and every measurable `Φ`, `P_𝔖(Φ(XR) ≤ x) = E_u ψ(x, uᵀW'u)` with
`ψ(x,r) = P(Φ(√(rn) θ) ≤ x)`, `θ` and `u` uniform on the unit spheres. -/
theorem thm_spectral : ∃ c₀ > 0, ∀ {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ}, SecMomSetting QL QR SL Rf f → 3 ≤ p →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → Matrix (Fin n) (Fin n) ℝ)
      (Δ : Ω → Matrix (Fin n) (Fin p) ℝ) (V : Ω → Matrix (Fin p) (Fin p) ℝ), SVDModel n p P U Δ V →
    let X := fun ω => U ω * Δ ω * (V ω)ᵀ
    let c := trace QL * trace QR
    let V₁ := fun ω => V1X SL (range Rf) f (X ω)
    (∀ t ≥ 0, ∀ᵐ ω ∂P,
      condP (svdGen U Δ V) P {ω' | t ≤ V₁ ω' - condE (svdGen U Δ V) P V₁ ω'} ω ≤ exp (-c₀ * t ^ 2 / (c * n * opn (X ω) ^ 2)) ∧
      condP (svdGen U Δ V) P {ω' | V₁ ω' - condE (svdGen U Δ V) P V₁ ω' ≤ -t} ω ≤ exp (-c₀ * t ^ 2 / (c * n * opn (X ω) ^ 2))) ∧
    (∀ x, ∀ᵐ ω ∂P, condP (svdGen U Δ V) P {ω' | V₁ ω' ≤ x} ω ≤ NS (svdGen U Δ V) P X SL Rf f x ω ∧
      (0 < NS (svdGen U Δ V) P X SL Rf f x ω →
        NS (svdGen U Δ V) P X SL Rf f x ω ^ 2 / SS (svdGen U Δ V) P X SL Rf f x ω ≤ condP (svdGen U Δ V) P {ω' | V₁ ω' ≤ x} ω)) ∧
    (k = 1 → ∀ (hk : k = 1) (R : Mat p k), R ∈ shell p (1 : Matrix (Fin k) (Fin k) ℝ) →
      ∀ (Φ : Mat n k → ℝ), Measurable Φ → ∀ x, ∀ᵐ ω ∂P,
        condP (svdGen U Δ V) P {ω' | Φ (X ω' * R) ≤ x} ω =
          ∫ u, (unitUnif n).real {θ | Φ (hk ▸ (√(quadF (Wprime ((n : ℝ) / p) (X ω)) u * n) • θ)) ≤ x}
            ∂(unitUnif p)) := by
  sorry

/-- A sequence of spectral models for a sequence of problems as in `thm:secmom`. -/
structure SpecSeq (k : ℕ) (α : ℝ) (QL QR : Matrix (Fin k) (Fin k) ℝ) (n p M : ℕ → ℕ)
    (SL : ∀ j, Set (Mat (n j) k)) (Rf : ∀ j, Fin (M j) → Mat (p j) k) (f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ)
    (Ω : ℕ → Type*) [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j))
    (U : ∀ j, Ω j → Matrix (Fin (n j)) (Fin (n j)) ℝ) (Δ : ∀ j, Ω j → Matrix (Fin (n j)) (Fin (p j)) ℝ)
    (V : ∀ j, Ω j → Matrix (Fin (p j)) (Fin (p j)) ℝ) : Prop where
  seq : SecMomSeq k α QL QR n p M SL Rf f
  p3 : ∀ j, 3 ≤ p j
  svd : ∀ j, SVDModel (n j) (p j) (P j) (U j) (Δ j) (V j)
  Cf : ∃ Cf, ∀ j, ∀ L ∈ SL j, ∀ i, |f j L (Rf j i)| ≤ Cf * n j

/-- **`cor:spectral`** (spectral identification). With `x_q = sup {x : N^𝔖(xn) → 0 in probability}`:
(a) `x_q ≥ x_FM`, `P(V₁ ≤ (x_q − η)n) → 0`, and `liminf E V₁/n ≥ x_q`;
(b) if `P(D_n^𝔖(x) ≤ δ) → 1` for every `x > x_q` and `δ > 0`, then `V₁/n → x_q` in probability and in `L¹`.
(`x_q` and `x_FM` are assumed finite.) -/
theorem cor_spectral {k : ℕ} {α : ℝ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {n p M : ℕ → ℕ}
    {SL : ∀ j, Set (Mat (n j) k)} {Rf : ∀ j, Fin (M j) → Mat (p j) k} {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ}
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)}
    {U : ∀ j, Ω j → Matrix (Fin (n j)) (Fin (n j)) ℝ} {Δ : ∀ j, Ω j → Matrix (Fin (n j)) (Fin (p j)) ℝ}
    {V : ∀ j, Ω j → Matrix (Fin (p j)) (Fin (p j)) ℝ} (h : SpecSeq k α QL QR n p M SL Rf f Ω P U Δ V) :
    let X := fun j ω => U j ω * Δ j ω * (V j ω)ᵀ
    let N := fun j x => NS (svdGen (U j) (Δ j) (V j)) (P j) (X j) (SL j) (Rf j) (f j) (x * n j)
    let S := fun j x => SS (svdGen (U j) (Δ j) (V j)) (P j) (X j) (SL j) (Rf j) (f j) (x * n j)
    let xq := sSup {x | ∀ η > 0, ProbTo0 P fun j => {ω | η < N j x ω}}
    let V₁ := fun j ω => V1X (SL j) (range (Rf j)) (f j) (X j ω) / n j
    BddAbove {x | ∀ η > 0, ProbTo0 P fun j => {ω | η < N j x ω}} →
    {x | ∃ c < 0, ∀ᶠ j in atTop, Nn (SL j) (Rf j) (f j) (x * n j) ≤ exp (c * n j)}.Nonempty →
    (xFMseq SL Rf f ≤ xq ∧ (∀ η > 0, ProbTo0 P fun j => {ω | V₁ j ω ≤ xq - η}) ∧
      LiminfGe (fun j => ∫ ω, V₁ j ω ∂P j) xq) ∧
    ((∀ x > xq, ∀ δ > 0, ProbTo1 P fun j => {ω | 0 < N j x ω ∧ log (S j x ω / N j x ω ^ 2) / n j ≤ δ}) →
      ConvProb P V₁ xq ∧ ConvL1 P V₁ xq) := by
  sorry

/-! ### Spherical codes -/

/-- The hypercube `{±1}^p` as a code. -/
def cubeCode (p : ℕ) : Fin (Fintype.card (Fin p → Bool)) → Mat p 1 := fun i =>
  Matrix.of fun r _ => if (Fintype.equivFin (Fin p → Bool)).symm i r then 1 else -1

/-- **`prop:allcodes`** (a) (all spherical codes, every rate). Let `k = 1`, `Q_L = Q_R = 1`, `f = 0`, `I_L = 𝕊_L`,
`α > 1`. For every sequence of deterministic codes on `𝕊_R` with `(1/p) log M → γ > 0`:
`P(V₁ ≤ (√s_q − η)n) → 0` for every `η > 0`, and `liminf E V₁/n ≥ √s_q`. -/
theorem prop_allcodes_a {α γ : ℝ} {n p M : ℕ → ℕ} {code : ∀ j, Fin (M j) → Mat (p j) 1}
    (h : FixedCodes α γ n p M code) :
    (∀ η > 0, ProbTo0 (fun j => gam (n j) (p j) 1)
      fun j => {ω | V1 (shell (n j) one1) (range (code j)) 0 ω ≤ (√(sq α γ) - η) * n j}) ∧
    LiminfGe (fun j => (∫ ω, V1 (shell (n j) one1) (range (code j)) 0 ω ∂gam (n j) (p j) 1) / n j)
      (√(sq α γ)) := by
  sorry

/-- **`prop:allcodes`** (a) for the hypercube `{±1}^p` (`γ = log 2`). -/
theorem prop_allcodes_cube {α : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) :
    (∀ η > 0, ProbTo0 (fun j => gam (n j) (p j) 1)
      fun j => {ω | V1 (shell (n j) one1) (range (cubeCode (p j))) 0 ω ≤ (√(sq α (log 2)) - η) * n j}) ∧
    LiminfGe (fun j => (∫ ω, V1 (shell (n j) one1) (range (cubeCode (p j))) 0 ω ∂gam (n j) (p j) 1) / n j)
      (√(sq α (log 2))) := by
  sorry

/-- **`prop:allcodes`** (b). If the codes are random, `M = ⌈e^{γp}⌉` i.i.d. uniform codewords for each `p`, then
for almost every realisation of the sequence of codes, `V₁/n → √s_q` in probability and in `L¹`. -/
theorem prop_allcodes_b {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (code : ∀ j, Ω' → Fin (Mcode γ (p j)) → Mat (p j) 1)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j) (Mcode γ (p j))) :
    ∀ᵐ ω' ∂P,
      ConvProb (fun j => gam (n j) (p j) 1)
        (fun j ω => V1 (shell (n j) one1) (range (code j ω')) 0 ω / n j) (√(sq α γ)) ∧
      ConvL1 (fun j => gam (n j) (p j) 1)
        (fun j ω => V1 (shell (n j) one1) (range (code j ω')) 0 ω / n j) (√(sq α γ)) := by
  sorry

/-- The Haar law on the coset `V₀ SO(p)`. -/
def haarCoset {p : ℕ} (η : Measure (Matrix (Fin p) (Fin p) ℝ)) (V₀ : Matrix (Fin p) (Fin p) ℝ) :
    Measure (Matrix (Fin p) (Fin p) ℝ) :=
  η.map fun V => V₀ * V

/-- `κ_p = ∫₀^π sin^{p−2} φ dφ`. -/
def kappaP (p : ℕ) : ℝ := ∫ φ in (0 : ℝ)..π, sin φ ^ (p - 2)

/-- **`lem:pairangle`** (pairs at a fixed angle, given the spectrum). Let `p ≥ 3`, `u₁, u₂` unit vectors at angle
`θ ∈ (0, π)`, `V` Haar on a coset of `SO(p)`, `Λ` symmetric (deterministic: `V` is independent of `Λ`),
`A_y = {v : vᵀΛv ≤ y}` and `q(y) = P(u ∈ A_y)` for `u` uniform. For `δ ∈ (0, π/8)`:
`P(Vᵀu₁ ∈ A_y, Vᵀu₂ ∈ A_y) ≤ (κ_p/δ)(sin θ cos 2δ)^{−(p−2)} q(y + 4‖Λ‖δ)²`. -/
theorem lem_pairangle {p : ℕ} (hp : 3 ≤ p) (u₁ u₂ : Mat p 1) (hu₁ : sqn u₁ = 1) (hu₂ : sqn u₂ = 1) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) (hang : frob u₁ u₂ = cos θ) (η : Measure (Matrix (Fin p) (Fin p) ℝ)) (hη : IsHaarSO p η)
    (V₀ : Matrix (Fin p) (Fin p) ℝ) (hV₀ : V₀ ∈ orthogonalGroup (Fin p) ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ)
    (hΛ : Λ.IsSymm) (y δ : ℝ) (hδ : δ ∈ Ioo 0 (π / 8)) :
    (haarCoset η V₀).real {V | quadF Λ (Vᵀ * u₁) ≤ y ∧ quadF Λ (Vᵀ * u₂) ≤ y} ≤
      kappaP p / δ * (sin θ * cos (2 * δ)) ^ (-((p : ℝ) - 2)) *
        (unitUnif p).real {u | quadF Λ u ≤ y + 4 * opn Λ * δ} ^ 2 := by
  sorry

/-- `R_q(s,q) = inf {I_q(m₊) + I_q(m₋) : m_± ∈ (w'₋,w'₊), (1+q)m₊ + (1−q)m₋ ≤ 2s}`. -/
def Rq (α s q : ℝ) : ℝ :=
  sInf {v | ∃ mp ∈ Ioo (wm α) (wp α), ∃ mm ∈ Ioo (wm α) (wp α),
    (1 + q) * mp + (1 - q) * mm ≤ 2 * s ∧ v = Iq α mp + Iq α mm}

/-- **`lem:ranktwo`** (pairs given the spectrum: a lower bound). Let `u₁ · u₂ = q ∈ (−1,1)`, `V` Haar on a coset of
`SO(p)` independent of the spectrum, `Λ` the diagonal matrix of eigenvalues of `W'`, `A_y = {v : vᵀΛv ≤ y}`. If
`m_± ∈ (w'₋,w'₊)` and `(1+q)m₊ + (1−q)m₋ < 2s`, then for every `ε > 0`, with probability tending to one,
`P(Vᵀu₁ ∈ A_s, Vᵀu₂ ∈ A_s | Λ) ≥ e^{−p(I_q(m₊) + I_q(m₋) + ε)}`. In particular
`liminf (1/p) log P(Vᵀu₁ ∈ A_s, Vᵀu₂ ∈ A_s | Λ) ≥ −R_q(s,q)` in probability, for `s < w'₊`. -/
theorem lem_ranktwo {α q s mp mm : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hq : q ∈ Set.Ioo (-1) 1)
    (u₁ u₂ : ∀ j, Mat (p j) 1) (hu : ∀ j, sqn (u₁ j) = 1 ∧ sqn (u₂ j) = 1 ∧ frob (u₁ j) (u₂ j) = q)
    (η : ∀ j, Measure (Matrix (Fin (p j)) (Fin (p j)) ℝ)) (hη : ∀ j, IsHaarSO (p j) (η j))
    (V₀ : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℝ) (hV₀ : ∀ j, V₀ j ∈ orthogonalGroup (Fin (p j)) ℝ) :
    let Pr := fun j (X : Matrix (Fin (n j)) (Fin (p j)) ℝ) (y : ℝ) => (haarCoset (η j) (V₀ j)).real
      {V | quadF (specDiag α X) (Vᵀ * u₁ j) ≤ y ∧ quadF (specDiag α X) (Vᵀ * u₂ j) ≤ y}
    (mp ∈ Ioo (wm α) (wp α) → mm ∈ Ioo (wm α) (wp α) → (1 + q) * mp + (1 - q) * mm < 2 * s →
      ∀ ε > 0, ProbTo1 (fun j => Xlaw (n j) (p j))
        fun j => {X | exp (-(p j) * (Iq α mp + Iq α mm + ε)) ≤ Pr j X s}) ∧
    (s < wp α → ∀ ε > 0, ProbTo1 (fun j => Xlaw (n j) (p j))
        fun j => {X | -Rq α s q - ε ≤ log (Pr j X s) / p j}) := by
  sorry

/-- `Σ_p = (1/p) log((1/M²) Σ_{i≠j} min{(1 − Γ_ij²)^{−p/2}, M})`, for `M ≥ 2`. -/
def SigmaP {p M : ℕ} (code : Fin M → Mat p 1) : ℝ :=
  log ((1 / (M : ℝ) ^ 2) * ∑ i, ∑ i' ∈ univ.erase i, min ((1 - ovl code i i' ^ 2) ^ (-(p : ℝ) / 2)) (M : ℝ)) / p

/-- `limsup_p Σ_p ≤ 0` (`Σ_p = −∞` when `M = 1`). -/
def SigmaLimsupNonpos {p M : ℕ → ℕ} (code : ∀ j, Fin (M j) → Mat (p j) 1) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop, M j ≤ 1 ∨ SigmaP (code j) ≤ ε

/-- **`thm:spread`** (spread codes, every rate), deterministic part: if `limsup_p Σ_p ≤ 0`, then `V₁/n → √s_q` in
probability and in `L¹`. -/
theorem thm_spread {α γ : ℝ} {n p M : ℕ → ℕ} {code : ∀ j, Fin (M j) → Mat (p j) 1}
    (h : FixedCodes α γ n p M code) (hSig : SigmaLimsupNonpos (p := p) code) :
    ConvProb (fun j => gam (n j) (p j) 1)
        (fun j ω => V1 (shell (n j) one1) (range (code j)) 0 ω / n j) (√(sq α γ)) ∧
      ConvL1 (fun j => gam (n j) (p j) 1)
        (fun j ω => V1 (shell (n j) one1) (range (code j)) 0 ω / n j) (√(sq α γ)) := by
  sorry

/-- **`thm:spread`**, random codes: codes with `M = ⌈e^{γp}⌉` i.i.d. uniform codewords satisfy `limsup Σ_p ≤ 0`
almost surely. -/
theorem thm_spread_random {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (code : ∀ j, Ω' → Fin (Mcode γ (p j)) → Mat (p j) 1)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j) (Mcode γ (p j))) :
    ∀ᵐ ω' ∂P, SigmaLimsupNonpos (p := p) fun j => code j ω' := by
  sorry

end FrozenCGMT.Limit
