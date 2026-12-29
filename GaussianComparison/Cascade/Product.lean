/-
Paper V, `sec:statbound`, `sec:ctype_k`, `sec:nucred`: product sets at every temperature (`thm:matrix_typeall`,
`cor:statbound`, `hyp:Ctype_k`, `lem:twopoint_k`, `cor:matrix_compact`, `lem:nuc_red`, `lem:tinquad_k`,
`cor:matrix_gramshell`).

**Status: in progress.** `lem_nuc_red_a` is proved (with its linear-algebra helpers); `lem:nuc_red` (b) is proved in
`NucRed.lean`. Every other theorem in this file is a stub (`sorry`). See `docs/paper5.md`.

Formulation.
* *Stationary pairs.* `StatPair α lam V μ ℓ ν C A B` says that `∂g_ν(λ²αA/2) = B` almost everywhere, with the constraints of
  part (b) of the theorem: `B ∈ 𝒬_{⪯Q_ν}`, and `A ⪯ Q_L` for a Lipschitz loss, `A ⪯ C I` for a quadratic one. The constant
  `C = C_{α,H}` comes from `thm_matrix_typeall_b`, before `Λ`, `μ`, `ν` and `λ`. `SstatNu` is `𝒮^ν_stat(λ)`.
* *Hypotheses of the paper.* `HypCtype V μ` is `hyp:Ctype_k`. It is a hypothesis, not a claim.
* *Ising convexity.* `BMConvFact` is the convexity of `g_m` for the set `{±1}` (Boursier–Mourrat, Prop. 6.10). The two-point results use the proof `bmConvFact`.
* *Ground states.* `gsV` is `min_{R ∈ Λ^p} [Φ(XR) + pG(ν̂(R))]` for a finite `Λ`, and `gsK` the infimum over `Λ^p` for
  a compact `Λ`.
* *Limits.* A statement "`lim_n a_n = lim_{λ→∞} b(λ)`" is written `∃ L : ℝ`, `b(λ) → L`, and `a_n → L` along every
  sequence of sizes; so it includes the existence of both limits.
-/
import GaussianComparison.Cascade.Types

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r m : ℕ}

/-! ### The main theorem -/

/-- The bound on the outer path in `thm:matrix_typeall` (b). -/
def Loss.bd : Loss k → ℝ → Set (ℝ → KM k)
  | .lip _ QL, _ => QLe QL
  | .quad _, C => QLe (C • (1 : KM k))

/-- A pair satisfying the stationarity equation `eq:stationary` and the constraints of `thm:matrix_typeall` (b). -/
structure StatPair (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) (ν : Fin m → ℝ) (C : ℝ)
    (A B : ℝ → KM k) : Prop where
  hA : A ∈ ℓ.bd C
  hB : B ∈ QLe (Qty V ν)
  stat : ∀ᵐ s ∂volume.restrict (Set.Ico (0 : ℝ) 1), dgnu V μ ν ((lam ^ 2 * α / 2) • A) s = B s

/-- `𝒮^ν_stat(λ)`: the supremum of `𝒫^ν` over the stationary pairs. -/
def SstatNu (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) (ν : Fin m → ℝ) (C : ℝ) : EReal :=
  ⨆ A, ⨆ B, ⨆ _ : StatPair α lam V μ ℓ ν C A B, ((Pnu α lam V μ ℓ ν A B : ℝ) : EReal)

section Main

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {α : ℝ}

-- `thm_matrix_typeall_a` (`thm:matrix_typeall` (a)) is proved in `TypeAllA.lean`.

-- Part (b) is proved in TypeAllB.lean.

/-- `eq:hyperplane`: the critical point `A_*` of `A ↦ 𝒫^ν(A,B_*)` is a global minimiser. -/
def Hyperplane (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) (ν : Fin m → ℝ)
    (As Bs : ℝ → KM k) : Prop :=
  ∀ A ∈ ℓ.𝒜, lam / 2 * ipP Bs (A - As) ≤ ToutNu α lam V μ ν A - ToutNu α lam V μ ν As

-- `thm_matrix_typeall_c` (`thm:matrix_typeall` (c)) is proved in `TypeAllC.lean` and `ProductCor.lean`, from (a), `lem:usc` and `lem:huber`.

end Main

section Main

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {α : ℝ}

/-! ### Ground states, and the stationary upper bound -/

/-- `min_{R ∈ Λ^p} [Φ(XR) + pG(ν̂(R))]` for `Λ = {V x}`. -/
def gsV (n p : ℕ) (V : Fin m → Fin k → ℝ) (u : (Fin k → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) (ω : Noise n p k → ℝ) : ℝ :=
  sInf (Set.range fun c : Fin p → Fin m => sepPhi n u (Xc ω * rowsV V c) + p * G (typ c))

/-- `n⁻¹ E min_{R ∈ Λ^p} [Φ(XR) + pG(ν̂(R))]`. -/
def EgsV (n p : ℕ) (V : Fin m → Fin k → ℝ) (u : (Fin k → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) : ℝ :=
  (∫ ω, gsV n p V u G ω ∂gam n p k) / n

-- `cor_statbound` (`cor:statbound`) is proved in `StatBound.lean`, from (b).

end Main

/-! ### Convexity at fixed type -/

/-- **`hyp:Ctype_k`** (convexity at fixed type): for every `ν` in the relative interior, `g_ν` is convex on `𝒬`. A
hypothesis of the paper, not a claim. -/
def HypCtype (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) : Prop := ∀ ν, IntType ν → ConvexOn ℝ (QP k) (gnu V μ ν)

/-- The set `{±1} ⊂ ℝ`, with `−1` first. -/
def Vpm : Fin 2 → Fin 1 → ℝ := ![fun _ => -1, fun _ => 1]

/-- The uniform probability on `{±1}`. -/
def mupm : Fin 2 → ℝ := fun _ => 1 / 2

/-- The type on `{±1}` with mean `m`. -/
def numean (m : ℝ) : Fin 2 → ℝ := ![(1 - m) / 2, (1 + m) / 2]

/-- Convexity of `g_m` for `{±1}` at every mean `m ∈ (−1,1)` (Boursier–Mourrat, Prop. 6.10). Proved as `bmConvFact` in `Cascade.IsingConvex`. -/
def BMConvFact : Prop := HypCtype Vpm mupm

-- `lem_twopoint_k` and `lem_twopoint_k_cvx` (`lem:twopoint_k`) are proved in `TwoPoint.lean`.

/-- The measure `μ^{⊗p}(R) e^{−λpG(ν̂(R))}` on `Λ^p`; with it, `𝔽_n(λ)` is the soft minimum of `Φ(XR) + pG(ν̂(R))`. -/
def prodMG (p : ℕ) (lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (G : (Fin m → ℝ) → ℝ) : Measure (Mat p k) :=
  ∑ c : Fin p → Fin m, ENNReal.ofReal ((∏ i, μ (c i)) * exp (-lam * p * G (typ c))) • Measure.dirac (rowsV V c)

/-- The value `inf_ν [𝒮^ν(λ) + G(ν)/α]`. -/
def infS (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) (G : (Fin m → ℝ) → ℝ) : EReal :=
  ⨅ ν ∈ stdSimplex ℝ (Fin m), Snu α lam V μ ℓ ν + ((G ν / α : ℝ) : EReal)

section Compact

variable {α : ℝ}

-- `cor_matrix_compact_ab` (`cor:matrix_compact` (a), (b)) is proved in `CompactAB.lean`.

-- `cor_matrix_compact_two` (`cor:matrix_compact` (a), two-point sets) is proved in `TwoPoint.lean`, from (a) and `lem:twopoint_k`.

/-- `Λ^p` for a set `Λ ⊂ ℝ^k`: the matrices with rows in `Λ`. -/
def rowSet (p : ℕ) (Λs : Set (Fin k → ℝ)) : Set (Mat p k) := {R | ∀ i, R i ∈ Λs}

/-- `n⁻¹ E min_{R ∈ Λ^p} Φ(XR)`. -/
def EgsK (n p : ℕ) (Λs : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : ℝ :=
  (∫ ω, groundV (rowSet p Λs) (fun _ => sepPhi n u) ω ∂gam n p k) / n

/-- `Λ_κ = {V x}` is a finite `κ`-net of `Λ` in the Euclidean norm, with points in `Λ`. -/
def IsNetV (Λs : Set (Fin k → ℝ)) (κ : ℝ) (V : Fin m → Fin k → ℝ) : Prop :=
  (∀ x, V x ∈ Λs) ∧ ∀ y ∈ Λs, ∃ x, √((y - V x) ⬝ᵥ (y - V x)) ≤ κ

-- `cor_matrix_compact_c_ub` (`cor:matrix_compact` (c), upper bound) is proved in `StatBound.lean`, from (b).

-- `cor_matrix_compact_c_lim` (`cor:matrix_compact` (c), the limit) is proved in `StatBound.lean`, from (a).

end Compact

/-! ### The inner maximisation over a Gram shell -/

/-- `H_M = Q_L^{1/2} M Q_L^{1/2}`. -/
def HM (QL M : KM k) : KM k := msq QL * M * msq QL

/-! The spectral helpers used below (`spec_psd`, `trace_msq_le`, `conj_diag_*`, …) are in `HighT.lean`. -/


/-- `n⁻¹ Φ_M(Y) = ½ tr(M Z)` with `Z = Q^{1/2}(YᵀY/n)Q^{1/2}`. -/
lemma sepPhi_HM (QL M : KM k) (Y : Mat n k) :
    (n : ℝ)⁻¹ * sepPhi n (quadU (HM QL M)) Y =
      1 / 2 * trace (M * (msq QL * ((n : ℝ)⁻¹ • (Yᵀ * Y)) * msq QL)) := by
  have e : sepPhi n (quadU (HM QL M)) Y = 1 / 2 * trace (HM QL M * (Yᵀ * Y)) := by
    set H := HM QL M
    have hi : ∀ i, Y i ⬝ᵥ (H *ᵥ Y i) = (Y * H * Yᵀ) i i := by
      intro i
      simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have h2 : trace (Y * H * Yᵀ) = trace (H * (Yᵀ * Y)) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [sepPhi, quadU, hi, ← mul_sum]
    rw [← h2]; rfl
  rw [e, HM]
  have : trace (msq QL * M * msq QL * (Yᵀ * Y)) = trace (M * (msq QL * (Yᵀ * Y) * msq QL)) := by
    rw [show msq QL * M * msq QL * (Yᵀ * Y) = msq QL * (M * msq QL * (Yᵀ * Y)) by
        simp only [Matrix.mul_assoc], trace_mul_comm,
      show M * msq QL * (Yᵀ * Y) * msq QL = M * (msq QL * (Yᵀ * Y) * msq QL) by simp only [Matrix.mul_assoc]]
  rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]; ring

lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The shell bound: for `LᵀL = nQ` and `M ≻ 0`, `tr(LᵀY)/n ≤ ½ tr M⁻¹ + ½ tr(MZ)`. -/
lemma shell_le (hn : 0 < n) {QL : KM k} (hQL : QL.PosDef) {L Y : Mat n k} (hL : Lᵀ * L = (n : ℝ) • QL)
    {M : KM k} (hM : M.PosDef) :
    (n : ℝ)⁻¹ * trace (Lᵀ * Y) ≤
      1 / 2 * trace M⁻¹ + 1 / 2 * trace (M * (msq QL * ((n : ℝ)⁻¹ • (Yᵀ * Y)) * msq QL)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Qh := msq QL
  set A := msq M
  have hQu : IsUnit Qh.det := msq_isUnit hQL
  have hAu : IsUnit A.det := msq_isUnit hM
  have hQT : Qhᵀ = Qh := msq_symm QL
  have hAT : Aᵀ = A := msq_symm M
  have hQiT : (Qh⁻¹)ᵀ = Qh⁻¹ := by rw [transpose_nonsing_inv, hQT]
  have hAiT : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAT]
  have hQQ : Qh * Qh = QL := msq_mul_self hQL.posSemidef
  have hAA : A * A = M := msq_mul_self hM.posSemidef
  have hMi : M⁻¹ = A⁻¹ * A⁻¹ := by rw [← hAA, Matrix.mul_inv_rev]
  set X1 := L * Qh⁻¹ * A⁻¹
  set X2 := Y * Qh * A
  have h := two_trace_le X1 X2
  have e1 : trace (X1ᵀ * X2) = trace (Lᵀ * Y) := by
    have : X1ᵀ * X2 = (A⁻¹ * Qh⁻¹) * (Lᵀ * Y * Qh * A) := by
      simp only [X1, X2, transpose_mul, hQiT, hAiT, Matrix.mul_assoc]
    rw [this, trace_mul_comm]
    congr 1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hAu,
      Matrix.mul_nonsing_inv _ hQu, Matrix.mul_one]
  have e2 : trace (X1ᵀ * X1) = n * trace M⁻¹ := by
    have : X1ᵀ * X1 = A⁻¹ * (Qh⁻¹ * (Lᵀ * L) * Qh⁻¹) * A⁻¹ := by
      simp only [X1, transpose_mul, hQiT, hAiT, Matrix.mul_assoc]
    have h2 : Qh⁻¹ * (Lᵀ * L) * Qh⁻¹ = (n : ℝ) • 1 := by
      rw [hL, Matrix.mul_smul, Matrix.smul_mul, ← hQQ,
      show Qh⁻¹ * (Qh * Qh) * Qh⁻¹ = (Qh⁻¹ * Qh) * (Qh * Qh⁻¹) by simp only [Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ hQu, Matrix.mul_nonsing_inv _ hQu, Matrix.mul_one]
    rw [this, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, hMi, smul_eq_mul]
  have e3 : trace (X2ᵀ * X2) = n * trace (M * (Qh * ((n : ℝ)⁻¹ • (Yᵀ * Y)) * Qh)) := by
    have : X2ᵀ * X2 = A * (Qh * (Yᵀ * Y) * Qh * A) := by
      simp only [X2, transpose_mul, hQT, hAT, Matrix.mul_assoc]
    rw [this, trace_mul_comm, Matrix.mul_assoc, hAA, trace_mul_comm, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, smul_eq_mul, mul_inv_cancel_left₀ hn'.ne']
  rw [e1, e2, e3] at h
  rw [inv_mul_le_iff₀ hn']
  nlinarith

/-- Orthonormal vectors `e_a ∈ ℝⁿ` (`a < k ≤ n`) aligned with the orthogonal columns of `W`. -/
lemma exists_aligned (hnk : k ≤ n) (W : Mat n k) {g : Fin k → ℝ} (hW : Wᵀ * W = diagonal g) :
    ∃ V : Mat n k, Vᵀ * V = 1 ∧ ∀ a j, (Vᵀ * W) a j = if a = j then √(g j) else 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let c : Fin k → E := fun j => WithLp.toLp 2 fun i => W i j
  have hc : ∀ a b, inner ℝ (c a) (c b) = (Wᵀ * W) a b := fun a b => by
    simp only [c, Matrix.mul_apply, transpose_apply]
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, mul_comm]
  let f : Fin n → E := fun i => if h : (i : ℕ) < k then c ⟨i, h⟩ else 0
  have hf : Pairwise fun i j => inner ℝ (f i) (f j) = 0 := by
    intro i j hij
    by_cases hi : (i : ℕ) < k
    · by_cases hj : (j : ℕ) < k
      · simp only [f, hi, hj, dif_pos, hc, hW, diagonal_apply]
        rw [if_neg]; intro h; exact hij (Fin.ext (by simpa using congrArg Fin.val h))
      · simp [f, hj]
    · simp [f, hi]
  have hdim : Module.finrank ℝ E = Fintype.card (Fin n) := by simp [E]
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  let e : Fin k → E := fun a => b (Fin.castLE hnk a)
  have he : ∀ a a', inner ℝ (e a) (e a') = if a = a' then 1 else 0 := fun a a' => by
    have := b.orthonormal
    rw [orthonormal_iff_ite] at this
    simp only [e, this]
    by_cases h : a = a'
    · simp [h]
    · rw [if_neg (fun h' => h (Fin.castLE_injective hnk h')), if_neg h]
  have hfc : ∀ j : Fin k, f (Fin.castLE hnk j) = c j := fun j => by
    simp [f, Fin.castLE, j.isLt]
  have hnorm : ∀ j, ‖c j‖ = √(g j) := fun j => by
    rw [norm_eq_sqrt_real_inner, hc, hW, diagonal_apply_eq]
  have hec : ∀ a j, inner ℝ (e a) (c j) = if a = j then √(g j) else 0 := fun a j => by
    by_cases h0 : c j = 0
    · have : √(g j) = 0 := by rw [← hnorm, h0, norm_zero]
      simp [h0, this]
    · have hb : b (Fin.castLE hnk j) = (‖c j‖⁻¹ : ℝ) • c j := by
        rw [← hfc]
        exact InnerProductSpace.gramSchmidtOrthonormalBasis_apply_of_orthogonal hdim hf (by rwa [hfc])
      have hcj : c j = ‖c j‖ • e j := by
        simp only [e, hb, smul_smul]
        rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
      rw [hcj, inner_smul_right, he, hnorm]
      split_ifs <;> simp
  refine ⟨Matrix.of fun i a => WithLp.ofLp (e a) i, ?_, fun a j => ?_⟩
  · ext a a'
    have := he a a'
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simp only [Matrix.mul_apply, transpose_apply, of_apply]
    rw [Matrix.one_apply, ← this]
    simp [dotProduct, mul_comm]
  · have := hec a j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simp only [Matrix.mul_apply, transpose_apply, of_apply]
    rw [← this]
    simp [dotProduct, c, mul_comm]

/-- **`lem:nuc_red` (a)** (nuclear-norm reduction): for `n ≥ k` and `Q_L ≻ 0`,
`n⁻¹ max_{L ∈ 𝕊_L(Q_L)} tr(LᵀY) = tr((Q_L^{1/2} (YᵀY/n) Q_L^{1/2})^{1/2}) = inf_{M ≻ 0} {½tr(M⁻¹) + Φ_M(Y)/n}`. -/
theorem lem_nuc_red_a (hn : 0 < n) (hnk : k ≤ n) {QL : KM k} (hQL : QL.PosDef) (Y : Mat n k) :
    IsGreatest ((fun L : Mat n k => (n : ℝ)⁻¹ * trace (Lᵀ * Y)) '' shell n QL)
        (trace (msq (msq QL * ((n : ℝ)⁻¹ • (Yᵀ * Y)) * msq QL))) ∧
      IsGLB ((fun M : KM k => 1 / 2 * trace M⁻¹ + (n : ℝ)⁻¹ * sepPhi n (quadU (HM QL M)) Y) '' {M | M.PosDef})
        (trace (msq (msq QL * ((n : ℝ)⁻¹ • (Yᵀ * Y)) * msq QL))) := by
  set Qh := msq QL with hQhdef
  set Z := Qh * ((n : ℝ)⁻¹ • (Yᵀ * Y)) * Qh with hZdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQT : Qhᵀ = Qh := msq_symm QL
  have hZ : Z.PosSemidef := by
    have e : Z = (n : ℝ)⁻¹ • ((Y * Qh)ᵀ * (Y * Qh)) := by
      rw [hZdef, transpose_mul, hQT]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [e]
    have := posSemidef_conjTranspose_mul_self (Y * Qh)
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.smul (by positivity)
  obtain ⟨U, d, hU, hU', hd, hZd⟩ := spec_psd hZ
  have hv : trace (msq Z) = ∑ i, √(d i) := by
    rw [hZd, msq_conj_diag hU hU' hd, trace_conj_diag hU hU']
  have hf : ∀ M : KM k, 1 / 2 * trace M⁻¹ + (n : ℝ)⁻¹ * sepPhi n (quadU (HM QL M)) Y =
      1 / 2 * trace M⁻¹ + 1 / 2 * trace (M * Z) := fun M => by rw [sepPhi_HM]
  have hGLB : IsGLB ((fun M : KM k => 1 / 2 * trace M⁻¹ + (n : ℝ)⁻¹ * sepPhi n (quadU (HM QL M)) Y) ''
      {M | M.PosDef}) (trace (msq Z)) := by
    constructor
    · rintro _ ⟨M, hM, rfl⟩
      simp only [hf]
      exact trace_msq_le hM hZ
    · intro b hb
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      set c := δ / (k + 1) with hc
      have hc0 : 0 < c := by positivity
      set ε := c ^ 2
      have hε : 0 < ε := by positivity
      have hs : ∀ i, 0 < √(d i + ε) := fun i => Real.sqrt_pos.2 (by linarith [hd i])
      set Mε := U * diagonal (fun i => (√(d i + ε))⁻¹) * Uᵀ
      have hMε : Mε.PosDef := conj_diag_pd hU hU' fun i => inv_pos.2 (hs i)
      have hb' := hb ⟨Mε, hMε, rfl⟩
      simp only [hf] at hb'
      have hinv : Mε⁻¹ = U * diagonal (fun i => √(d i + ε)) * Uᵀ := by
        rw [inv_conj_diag hU hU' fun i => (inv_pos.2 (hs i)).ne']; simp
      have hMZ : Mε * Z = U * diagonal ((fun i => (√(d i + ε))⁻¹) * d) * Uᵀ := by
        rw [hZd, conj_diag_mul hU hU']
      rw [hinv, hMZ, trace_conj_diag hU hU', trace_conj_diag hU hU'] at hb'
      rw [hv]
      have hterm : ∀ i, 1 / 2 * √(d i + ε) + 1 / 2 * ((√(d i + ε))⁻¹ * d i) ≤ √(d i) + c := by
        intro i
        have h1 : (√(d i + ε))⁻¹ * d i ≤ √(d i + ε) := by
          rw [inv_mul_le_iff₀ (hs i), ← pow_two, Real.sq_sqrt (by linarith [hd i])]; linarith
        have h2 : √(d i + ε) ≤ √(d i) + c := by
          have := sqrt_add_le' (hd i) hε.le
          rwa [Real.sqrt_sq hc0.le] at this
        linarith
      have hsum : ∑ i, (1 / 2 * √(d i + ε) + 1 / 2 * ((√(d i + ε))⁻¹ * d i)) ≤ ∑ i, (√(d i) + c) :=
        sum_le_sum fun i _ => hterm i
      have e1 : ∑ i, (√(d i) + c) = ∑ i, √(d i) + k * c := by simp [sum_add_distrib]
      have e2 : 1 / 2 * ∑ i, √(d i + ε) + 1 / 2 * ∑ i, ((fun i => (√(d i + ε))⁻¹) * d) i =
          ∑ i, (1 / 2 * √(d i + ε) + 1 / 2 * ((√(d i + ε))⁻¹ * d i)) := by
        simp [mul_sum, sum_add_distrib]
      have hkc : (k : ℝ) * c ≤ δ := by
        rw [hc, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
  refine ⟨?_, hGLB⟩
  refine ⟨?_, ?_⟩
  · -- the maximiser, by Gram–Schmidt
    set W' := Y * Qh * U with hW'def
    have hQWQ : Qh * (Yᵀ * Y) * Qh = (n : ℝ) • Z := by
      rw [hZdef, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul]
    have hW' : W'ᵀ * W' = diagonal fun i => (n : ℝ) * d i := by
      have : W'ᵀ * W' = Uᵀ * (Qh * (Yᵀ * Y) * Qh) * U := by
        simp only [hW'def, transpose_mul, hQT, Matrix.mul_assoc]
      rw [this, hQWQ, hZd, Matrix.mul_smul, Matrix.smul_mul,
        show Uᵀ * (U * diagonal d * Uᵀ) * U = (Uᵀ * U) * diagonal d * (Uᵀ * U) by simp only [Matrix.mul_assoc],
        hU, Matrix.one_mul, Matrix.mul_one]
      ext i j; by_cases h : i = j <;> simp [diagonal_apply, h]
    obtain ⟨V, hV, hVW⟩ := exists_aligned hnk W' hW'
    have hT : trace (Vᵀ * W') = √(n : ℝ) * ∑ j, √(d j) := by
      simp only [trace, Matrix.diag, hVW, if_true, mul_sum]
      exact sum_congr rfl fun j _ => Real.sqrt_mul hn'.le _
    refine ⟨√(n : ℝ) • (V * Uᵀ * Qh), ?_, ?_⟩
    · show (√(n : ℝ) • (V * Uᵀ * Qh))ᵀ * (√(n : ℝ) • (V * Uᵀ * Qh)) = (n : ℝ) • QL
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hn'.le]
      congr 1
      rw [transpose_mul, transpose_mul, hQT, transpose_transpose,
        show Qh * (U * Vᵀ) * (V * Uᵀ * Qh) = Qh * (U * ((Vᵀ * V) * (Uᵀ * Qh))) by simp only [Matrix.mul_assoc],
        hV, Matrix.one_mul, ← Matrix.mul_assoc U, hU', Matrix.one_mul]
      exact msq_mul_self hQL.posSemidef
    · show (n : ℝ)⁻¹ * trace ((√(n : ℝ) • (V * Uᵀ * Qh))ᵀ * Y) = trace (msq Z)
      rw [transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, hv]
      have : trace ((V * Uᵀ * Qh)ᵀ * Y) = trace (Vᵀ * W') := by
        rw [transpose_mul, transpose_mul, hQT, transpose_transpose,
          show Qh * (U * Vᵀ) * Y = (Qh * U) * (Vᵀ * Y) by simp only [Matrix.mul_assoc], trace_mul_comm]
        simp only [hW'def, Matrix.mul_assoc]
      rw [this, hT, ← mul_assoc (√(n : ℝ)), Real.mul_self_sqrt hn'.le, inv_mul_cancel_left₀ hn'.ne']
  · rintro _ ⟨L, hL, rfl⟩
    refine hGLB.2 ?_
    rintro _ ⟨M, hM, rfl⟩
    simp only [hf]
    exact shell_le hn hQL hL hM


/-- `n⁻¹ E V₁` for `I_L = 𝕊_L(Q_L)` and `f = 0`: `V₁ = min_{R ∈ I_R} max_{L ∈ 𝕊_L(Q_L)} tr(LᵀXR)`. -/
def EVsh (n p : ℕ) (QL : KM k) (SR : Set (Mat p k)) : ℝ := EV1 (n := n) (shell n QL) SR (fun _ _ => 0) / n

/-- The value `½tr(M⁻¹) + n⁻¹ E min_{R ∈ I_R} Φ_M(XR)`. -/
def nucVal (n p : ℕ) (QL : KM k) (SR : Set (Mat p k)) (M : KM k) : ℝ :=
  1 / 2 * trace M⁻¹ + (∫ ω, groundV SR (fun _ => sepPhi n (quadU (HM QL M))) ω ∂gam n p k) / n

/-! `lem:nuc_red` (b) is `lem_nuc_red_b` in `GaussianComparison/Cascade/NucRed.lean`. -/

/-- `Σ_B(s) = (λH)⁻¹ + Q − sB(s) − ∫_s^1 B(x) dx`. -/
def SigB (lam : ℝ) (H Q : KM k) (B : ℝ → KM k) (s : ℝ) : KM k :=
  (lam • H)⁻¹ + Q - s • B s - Matrix.of fun i j => ∫ x in s..1, B x i j

-- `lem_tinquad_k` (`lem:tinquad_k`, `eq:tinquad_k`) is proved in `TinQuadK.lean`.
-- `lem_tinquad_scalar` (`lem:tinquad_k`, the scalar case `eq:tinquad`) is proved in `TinQuad.lean`.

-- `cor_matrix_gramshell_ub` (`cor:matrix_gramshell`, upper bound) is proved in `GramShell.lean`.

-- `cor_matrix_gramshell_lim` (`cor:matrix_gramshell`, the limit) is proved in `GramShell.lean`.

end GaussianComparison.Cascade
