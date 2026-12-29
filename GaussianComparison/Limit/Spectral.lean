/-
Paper III, `sec:spectral`: conditioning on the spectrum (`lem:qradial`, `prop:remclassq`, `prop:finiterank`,
`thm:spectral`, `cor:spectral`, `prop:allcodes`, `lem:pairangle`, `lem:ranktwo`, `thm:spread`).

**Status:** `thm_spectral_ii` is proved (from the conditional moment bounds of `Limit/CondMom.lean`).
`thm_spectral_iii` is stated and proved in `Limit/SpectralIII.lean` (for all positive dimensions, using `Limit/Haar.lean`).
`lem_pairangle` is proved in `Limit/PairAngle.lean`. `thm_spread` (deterministic spread codes) is stated and
proved in `Limit/Spread.lean`. `thm_spread_random` (the random-code part of `thm:spread`) is proved, from the overlap law of
`Limit/Overlap.lean`, Markov's inequality and Borel–Cantelli. `lem_qradial` is stated and proved in
`Limit/QRadial.lean` (it needs the spectral law of `Limit/SpecLaw.lean`, which imports this file); likewise
`prop_remclassq` in `Limit/RemClassQ.lean` and `prop_allcodes_a`, `prop_allcodes_cube`, `prop_allcodes_b` in
`Limit/AllCodes.lean`, `prop_finiterank` in `Limit/FiniteRank.lean`, and `lem_ranktwo` in `Limit/RankTwo.lean`. No statement has proof `sorry`.

Formulation.
* *Haar measures* enter through the invariance that characterises them: `IsHaarO η` (a probability on `O(n)`
  invariant under left multiplication by `O(n)`) and `IsHaarSO η` (the same for `SO(n)`). The Haar measure on a
  coset `V₀ SO(p)` is the image of `IsHaarSO` under `V ↦ V₀V`. Existence and uniqueness of Haar measure are not
  needed for the statements; existence is proved in `Limit/Haar.lean` (`exists_isHaarO`, `exists_isHaarSO`).
* *Bi-orthogonal invariance* (`thm:spectral`): an abstract probability space carries `U`, `Δ`, `V` with
  `UΔVᵀ` distributed as `X`, `U`, `V` Haar, and `(U,V)`, `Δ` independent (`SVDModel`). The σ-algebra
  `𝔖 = σ(Δ, det U, det V)` is a `comap`, and conditional probabilities given `𝔖` are conditional expectations of
  indicators.
* `thm:spectral` (iii) is stated in the form used afterwards, `P_𝔖(Φ(XR) ≤ x) = E_u ψ(x, uᵀW'u)` for every
  measurable `Φ`; the factorisation `XR = |XR|θ` is not stated separately.
* `thm:spectral` is split into `thm_spectral_i` (concentration; it carries the constant `c₀`), `thm_spectral_ii`
  (conditional first and second moment) and `thm_spectral_iii` (the conditional law of `XR`).
* `‖·‖` on matrices is the operator norm, written `opn` (a supremum over unit vectors).
* *Random codes, one for each `p`* (`thm_spread_random`, `prop_allcodes_b`): the sizes `p_j` are assumed distinct
  (`Function.Injective p`), as in the paper, where the codes are indexed by `p`. Without this the a.s. statements are
  false: `Sizes` lets each value of `p` repeat any finite number of times, and with independent codes and fast enough
  repetition a fixed-`p` bad event (all codewords in one cap) occurs infinitely often. The maps `code j` are assumed
  a.e.-measurable: in Mathlib the image of a non-measurable map is a Dirac mass, so `P.map (code j) = codeMeas …`
  alone does not make `code j` a random variable.
-/
import GaussianComparison.Limit.CondMom

open Finset Real MeasureTheory Matrix Filter Topology Set ProbabilityTheory
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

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

-- `lem:qradial` is proved in `GaussianComparison/Limit/QRadial.lean` (theorem `lem_qradial`), which needs the
-- spectral law of `W'` (`SpecLaw.lean`) and so cannot be imported here.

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

-- `prop:remclassq` is proved in `GaussianComparison/Limit/RemClassQ.lean` (theorem `prop_remclassq`).

/-- `C(c) = −½ log(1 − |c|²)` on the closed unit ball of `ℝ^m`, `+∞` on the sphere. -/
def Cball {m : ℕ} (c : Fin m → ℝ) : EReal := if c ⬝ᵥ c < 1 then ((-(1 / 2) * log (1 - c ⬝ᵥ c) : ℝ) : EReal) else ⊤

/-- `j(x,r) = α inf {C(c) : c ∈ B̄_m, φ(r,c) ≤ x}` (`inf ∅ = +∞`). -/
def jfr (α : ℝ) {m : ℕ} (φ : ℝ → (Fin m → ℝ) → ℝ) (x r : ℝ) : EReal :=
  (α : EReal) * ⨅ c ∈ {c : Fin m → ℝ | c ⬝ᵥ c ≤ 1 ∧ φ r c ≤ x}, Cball c

-- `prop:finiterank` is proved in `GaussianComparison/Limit/FiniteRank.lean` (theorem `prop_finiterank`).

/-! ### Conditioning on the spectrum -/

/-- The bi-orthogonal representation `X = UΔVᵀ` on a probability space: `UΔVᵀ` has the law of `X`, `U` and `V` are
Haar, `(U, V)` is independent of `Δ`, and `U` is independent of `(V, Δ)`. The two independence fields together say
that `U`, `V`, `Δ` are mutually independent, as in the paper. -/
structure SVDModel (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Ω → Matrix (Fin n) (Fin n) ℝ) (Δ : Ω → Matrix (Fin n) (Fin p) ℝ) (V : Ω → Matrix (Fin p) (Fin p) ℝ) :
    Prop where
  prob : IsProbabilityMeasure P
  law : P.map (fun ω => U ω * Δ ω * (V ω)ᵀ) = Xlaw n p
  haarU : IsHaarO n (P.map U)
  haarV : IsHaarO p (P.map V)
  indep : IndepFun (fun ω => (U ω, V ω)) Δ P
  indepU : IndepFun U (fun ω => (V ω, Δ ω)) P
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

/- **`thm:spectral`** (spectral first and second moment), split into its three parts. In the setting of
`thm:secmom`, `p ≥ 3`, `c = tr Q_L tr Q_R`, `s_max = ‖X‖`.
(i) (`thm_spectral_i`) There is an absolute `c₀ > 0` such that for all `n`, `t ≥ 0`, a.s.
`P_𝔖(V₁ − E_𝔖V₁ ≥ t)` and `P_𝔖(V₁ − E_𝔖V₁ ≤ −t)` are at most `exp(−c₀t²/(c n s_max²))`.
`thm_spectral_i` is stated (with `n + p` in place of `n`; the paper's form is false for `n ≪ p`) and proved in
`Limit/SpectralI.lean`. -/

/-- `Φ_R` is lower semicontinuous, hence measurable. -/
lemma measurable_PhiR {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f) (i : Fin M) :
    Measurable (PhiR SL f (Rf i)) := by
  obtain ⟨C, hC⟩ := h.bdd
  have hPhi_lsc : LowerSemicontinuous (PhiR SL f (Rf i)) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    have hpre : PhiR SL f (Rf i) ⁻¹' Set.Ioi a =
        ⋃ L ∈ SL, {y : Mat n k | a < trace (Lᵀ * y) + f L (Rf i)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq, PhiR]
      rw [lt_csSup_iff (bddAbove_inner_shell h.sub (fun L hL => hC L hL i) y) (h.ne.image _)]
      constructor
      · rintro ⟨_, ⟨L, hL, rfl⟩, ha⟩; exact ⟨L, hL, ha⟩
      · rintro ⟨L, hL, ha⟩; exact ⟨trace (Lᵀ * y) + f L (Rf i), ⟨L, hL, rfl⟩, ha⟩
    rw [hpre]
    refine isOpen_biUnion fun L _ => ?_
    have hcont : Continuous (fun y : Mat n k => trace (Lᵀ * y) + f L (Rf i)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
    exact isOpen_lt continuous_const hcont
  exact hPhi_lsc.measurable

/-- `V₁(X) ≤ x` iff `Φ_R(XR) ≤ x` for some codeword. -/
lemma V1X_le_iff {n p k M : ℕ} {SL : Set (Mat n k)} {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ}
    (hM : 0 < M) (X : Matrix (Fin n) (Fin p) ℝ) (x : ℝ) :
    V1X SL (range Rf) f X ≤ x ↔ ∃ i, PhiR SL f (Rf i) (X * Rf i) ≤ x := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have heq : V1X SL (range Rf) f X = sInf (range fun i : Fin M => PhiR SL f (Rf i) (X * Rf i)) := by
    simp only [V1X, mmSet]
    congr 1
    rw [← Set.range_comp]
    congr 1; funext i
    simp only [Function.comp_apply, supSet, PhiR, Matrix.mul_assoc]
  rw [heq]
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin M => PhiR SL f (Rf i) (X * Rf i)) Finset.univ_nonempty
    exact ⟨i, (le_csInf (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hi j (Finset.mem_univ j))).trans hx⟩
  · rintro ⟨i, hi⟩
    exact (csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩).trans hi

/-- **`thm:spectral` (ii)**: a.s. `P_𝔖(V₁ ≤ x) ≤ N^𝔖(x)`, and `P_𝔖(V₁ ≤ x) ≥ N^𝔖(x)²/S^𝔖(x)` where `N^𝔖(x) > 0`.
(This part holds for any σ-algebra: it is the union bound and the conditional Paley–Zygmund inequality.) -/
theorem thm_spectral_ii {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f) (hp3 : 3 ≤ p)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Δ : Ω → Matrix (Fin n) (Fin p) ℝ) (V : Ω → Matrix (Fin p) (Fin p) ℝ) (hsvd : SVDModel n p P U Δ V) :
    let X := fun ω => U ω * Δ ω * (V ω)ᵀ
    let V₁ := fun ω => V1X SL (range Rf) f (X ω)
    ∀ x, ∀ᵐ ω ∂P, condP (svdGen U Δ V) P {ω' | V₁ ω' ≤ x} ω ≤ NS (svdGen U Δ V) P X SL Rf f x ω ∧
      (0 < NS (svdGen U Δ V) P X SL Rf f x ω →
        NS (svdGen U Δ V) P X SL Rf f x ω ^ 2 / SS (svdGen U Δ V) P X SL Rf f x ω ≤
          condP (svdGen U Δ V) P {ω' | V₁ ω' ≤ x} ω) := by
  intro X V₁ x
  have := hsvd.prob
  have hX : Measurable X := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    simp only [X, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun l _ => (Finset.measurable_sum _ fun k _ =>
      ((measurable_mat_entry i k).comp hsvd.measU).mul ((measurable_mat_entry k l).comp hsvd.measΔ)).mul
        ((measurable_mat_entry j l).comp hsvd.measV)
  set A : Fin M → Set Ω := fun i => {ω | PhiR SL f (Rf i) (X ω * Rf i) ≤ x}
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    measurableSet_le ((measurable_PhiR h i).comp
      ((continuous_id.matrix_mul continuous_const).measurable.comp hX)) measurable_const
  have hE : {ω' | V₁ ω' ≤ x} = ⋃ i, A i := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, V₁]; exact V1X_le_iff h.hM (X ω) x
  have key := condP_union_bounds (P := P) (svdGen U Δ V) A hA
  simp only [condP, NS, SS, hE, Finset.sum_apply]
  exact key

/- `thm:spectral` (iii) is stated and proved in `Limit/SpectralIII.lean` (using the Haar
   lemmas of `Limit/Haar.lean`). -/

/-- A sequence of spectral models for a sequence of problems as in `thm:secmom`. -/
structure SpecSeq (k : ℕ) (α : ℝ) (QL QR : Matrix (Fin k) (Fin k) ℝ) (n p M : ℕ → ℕ)
    (SL : ∀ j, Set (Mat (n j) k)) (Rf : ∀ j, Fin (M j) → Mat (p j) k) (f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ)
    (Ω : ℕ → Type*) [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j))
    (U : ∀ j, Ω j → Matrix (Fin (n j)) (Fin (n j)) ℝ) (Δ : ∀ j, Ω j → Matrix (Fin (n j)) (Fin (p j)) ℝ)
    (V : ∀ j, Ω j → Matrix (Fin (p j)) (Fin (p j)) ℝ) : Prop where
  seq : SecMomSeq k α QL QR n p M SL Rf f
  p3 : ∀ j, 3 ≤ p j
  svd : ∀ j, SVDModel (n j) (p j) (P j) (U j) (Δ j) (V j)

/- `cor:spectral` is stated and proved in `Limit/CorSpectral.lean` (it uses `thm:spectral`(i)). -/

/-! ### Spherical codes -/

/-- The hypercube `{±1}^p` as a code. -/
def cubeCode (p : ℕ) : Fin (Fintype.card (Fin p → Bool)) → Mat p 1 := fun i =>
  Matrix.of fun r _ => if (Fintype.equivFin (Fin p → Bool)).symm i r then 1 else -1

-- `prop:allcodes` (a) and its hypercube case are proved in `GaussianComparison/Limit/AllCodes.lean`
-- (theorems `prop_allcodes_a`, `prop_allcodes_cube`).

-- `prop:allcodes` (b) is proved in `GaussianComparison/Limit/AllCodes.lean` (theorem `prop_allcodes_b`).

/-- The Haar law on the coset `V₀ SO(p)`. -/
def haarCoset {p : ℕ} (η : Measure (Matrix (Fin p) (Fin p) ℝ)) (V₀ : Matrix (Fin p) (Fin p) ℝ) :
    Measure (Matrix (Fin p) (Fin p) ℝ) :=
  η.map fun V => V₀ * V

/-- `κ_p = ∫₀^π sin^{p−2} φ dφ`. -/
def kappaP (p : ℕ) : ℝ := ∫ φ in (0 : ℝ)..π, sin φ ^ (p - 2)

/- `lem:pairangle` is stated and proved in `Limit/PairAngle.lean`. -/

/-- `R_q(s,q) = inf {I_q(m₊) + I_q(m₋) : m_± ∈ (w'₋,w'₊), (1+q)m₊ + (1−q)m₋ ≤ 2s}`. -/
def Rq (α s q : ℝ) : ℝ :=
  sInf {v | ∃ mp ∈ Ioo (wm α) (wp α), ∃ mm ∈ Ioo (wm α) (wp α),
    (1 + q) * mp + (1 - q) * mm ≤ 2 * s ∧ v = Iq α mp + Iq α mm}

/- `lem:ranktwo` is stated and proved in `Limit/RankTwo.lean`. -/

/-- The capped pair weight `min{(1 − Γ²)^{−p/2}, M}`, with value `M` at `Γ = ±1` (where `(1 − Γ²)^{−p/2} = +∞`;
Lean's `0 ^ (−p/2) = 0` would otherwise give `0`). -/
def sigW (p M : ℕ) (q : ℝ) : ℝ := if q ^ 2 < 1 then min ((1 - q ^ 2) ^ (-(p : ℝ) / 2)) (M : ℝ) else M

/-- `Σ_p = (1/p) log((1/M²) Σ_{i≠j} min{(1 − Γ_ij²)^{−p/2}, M})`, for `M ≥ 2`. -/
def SigmaP {p M : ℕ} (code : Fin M → Mat p 1) : ℝ :=
  log ((1 / (M : ℝ) ^ 2) * ∑ i, ∑ i' ∈ univ.erase i, sigW p M (ovl code i i')) / p

/-- `limsup_p Σ_p ≤ 0` (`Σ_p = −∞` when `M = 1`). -/
def SigmaLimsupNonpos {p M : ℕ → ℕ} (code : ∀ j, Fin (M j) → Mat (p j) 1) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop, M j ≤ 1 ∨ SigmaP (code j) ≤ ε

/- `thm:spread` (deterministic part) is stated and proved in `Limit/Spread.lean`. -/

/-- **`thm:spread`**, random codes: codes with `M = ⌈e^{γp}⌉` i.i.d. uniform codewords satisfy `limsup Σ_p ≤ 0`
almost surely. -/
theorem thm_spread_random {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hp_inj : Function.Injective p)
    {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (code : ∀ j, Ω' → Fin (Mcode γ (p j)) → Mat (p j) 1)
    (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j) (Mcode γ (p j))) :
    ∀ᵐ ω' ∂P, SigmaLimsupNonpos (p := p) fun j => code j ω' := by
  refine ae_forall_pos_eventually
    (fun ε j ω' => Mcode γ (p j) ≤ 1 ∨ SigmaP (code j ω') ≤ ε) ?_
    (fun ε ε' j ω hle h => h.imp id fun h' => h'.trans hle)
  intro ε hε
  have hev_p : ∀ᶠ j in atTop, 2 ≤ p j := hs.tend.eventually_ge_atTop 2
  let G : ℕ → ℝ → ℝ := fun j q => sigW (p j) (Mcode γ (p j)) q
  let B : ∀ j, Set (Fin (Mcode γ (p j)) → Mat (p j) 1) := fun j =>
    {c | ¬ (∀ i, sqn (c i) = p j) ∨ exp (ε * p j) * (Mcode γ (p j) : ℝ) ^ 2 ≤
      ∑ i, ∑ i' ∈ univ.erase i, G j (frob (c i) (c i') / p j)}
  have hB : ∀ᶠ j in atTop, codeMeas (p j) (Mcode γ (p j)) (B j) ≤
      ENNReal.ofReal (π * (4 * exp (2 * γ)) * p j * exp (-ε * p j)) := by
    filter_upwards [hev_p] with j hp2
    have hp0 : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
    set M : ℝ := (Mcode γ (p j) : ℝ)
    have hM1 : 1 ≤ M := by simp only [M]; exact_mod_cast Mcode_pos γ (p j)
    have hE1 : 1 ≤ exp (γ * p j) := one_le_exp (by positivity)
    have hMle : M ≤ 2 * exp (γ * p j) := by
      have := (Nat.ceil_lt_add_one (exp_pos (γ * p j)).le).le
      simp only [M, Mcode]; linarith
    have hb : M ^ (2 / (p j : ℝ)) ≤ 4 * exp (2 * γ) := by
      calc M ^ (2 / (p j : ℝ)) ≤ (2 * exp (γ * p j)) ^ (2 / (p j : ℝ)) :=
            Real.rpow_le_rpow (by linarith) hMle (by positivity)
        _ = 2 ^ (2 / (p j : ℝ)) * exp (2 * γ) := by
            rw [Real.mul_rpow (by norm_num) (exp_pos _).le, ← exp_mul]; congr 2; field_simp
        _ ≤ 4 * exp (2 * γ) := by
            gcongr
            calc (2 : ℝ) ^ (2 / (p j : ℝ)) ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (by rw [div_le_iff₀ hp0]; have : (2 : ℝ) ≤ p j := by exact_mod_cast hp2
                      nlinarith)
              _ = 4 := by norm_num
    have hGm : Measurable (G j) := by
      simp only [G, sigW]
      exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
    refine (code_pairsum_markov hp2 (Mcode_pos γ _) (G j) hGm ?_ (b := 4 * exp (2 * γ))
      (by positivity) ?_ (exp_pos (ε * p j))).trans ?_
    · intro q hq
      simp only [G, sigW]
      split_ifs with h1
      · exact le_min (Real.rpow_nonneg (by linarith) _) (by linarith)
      · linarith
    · intro θ hθ
      have hc : cos θ ^ 2 < 1 := by
        have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        nlinarith [sin_sq_add_cos_sq θ]
      simp only [G, sigW, if_pos hc]
      exact (Sigma_integrand_le hp2 hM1 hθ).trans hb
    · refine ENNReal.ofReal_le_ofReal ?_
      have hsq : √(p j : ℝ) ≤ p j := by
        have : (1 : ℝ) ≤ p j := by exact_mod_cast (show 1 ≤ p j by omega)
        calc √(p j : ℝ) ≤ √(p j : ℝ) * √(p j : ℝ) := le_mul_of_one_le_right (Real.sqrt_nonneg _)
                (by rw [Real.one_le_sqrt]; exact this)
          _ = p j := Real.mul_self_sqrt hp0.le
      calc π * (4 * exp (2 * γ)) * √(p j : ℝ) / exp (ε * p j)
          = π * (4 * exp (2 * γ)) * √(p j : ℝ) * exp (-ε * p j) := by
            rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
        _ ≤ π * (4 * exp (2 * γ)) * p j * exp (-ε * p j) := by gcongr
  have hae := ae_eventually_code_notMem hp_inj P code hmeas hcode B (by positivity) hε hB
  filter_upwards [hae] with ω' hω'
  filter_upwards [hω'] with j hj
  right
  simp only [B, Set.mem_ofPred_eq, not_or, not_not, not_le] at hj
  obtain ⟨hsh, hlt⟩ := hj
  have hp0 : 0 < p j := (hs.pos j).2
  refine log_avg_le hε.le ?_ (Mcode_pos γ _) hp0 hlt
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => ?_
  simp only [sigW]
  split_ifs with h1
  · exact le_min (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  · exact Nat.cast_nonneg _

end GaussianComparison.Limit
