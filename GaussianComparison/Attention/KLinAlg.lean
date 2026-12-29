/-
Paper IV, `app:lbk`: linear algebra for the auxiliary problem with `k` columns.

**Status: proved.** The nuclear-norm term `tr (Ξ^{1/2} Q Ξ^{1/2})^{1/2}`, its variational bounds with a positive definite
multiplier, and the maximisation of `tr(YᵀM)` over the exact shell `YᵀY = NΞ`.
-/
import GaussianComparison.Attention.OffShellU
import GaussianComparison.Frozen.FPExist

open Finset Real MeasureTheory Matrix Filter Topology
open scoped MatrixOrder

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Static

namespace KLin

variable {k : ℕ}

lemma sq_sqrt' {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg

lemma sqrt_psd (A : Matrix (Fin k) (Fin k) ℝ) : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef

lemma psdT {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) : Aᵀ = A := by
  have := hA.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this

lemma sqrtT (A : Matrix (Fin k) (Fin k) ℝ) : (CFC.sqrt A)ᵀ = CFC.sqrt A := psdT (sqrt_psd A)

lemma gram_psd {N : ℕ} (M : Matrix (Fin N) (Fin k) ℝ) : (Mᵀ * M).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self M; rwa [conjTranspose_eq_transpose_of_trivial] at this

lemma conj_psd {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (T : Matrix (Fin k) (Fin k) ℝ) : (Tᵀ * S * T).PosSemidef := by
  have := hS.conjTranspose_mul_mul_same T; rwa [conjTranspose_eq_transpose_of_trivial] at this

lemma sqrt_pd {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  refine (sqrt_psd A).posDef_iff_isUnit.2 ?_
  have h : IsUnit (CFC.sqrt A * CFC.sqrt A) := by rw [sq_sqrt' hA.posSemidef]; exact hA.isUnit
  exact isUnit_of_mul_isUnit_left h

/-- The trace of the square root depends on the characteristic polynomial only. -/
lemma trace_sqrt_charpoly {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) : trace (CFC.sqrt A) = (A.charpoly.roots.map Real.sqrt).sum := by
  set U : Matrix (Fin k) (Fin k) ℝ := (hA.isHermitian.eigenvectorUnitary).1
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  set l := hA.isHermitian.eigenvalues
  have hl : ∀ i, 0 ≤ l i := hA.eigenvalues_nonneg
  have hAe : A = U * diagonal l * star U := by
    have := hA.isHermitian.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using this
  have hs : CFC.sqrt A = U * diagonal (fun i => √(l i)) * star U := by
    refine CFC.sqrt_unique ?_ ?_
    · calc U * diagonal (fun i => √(l i)) * star U * (U * diagonal (fun i => √(l i)) * star U)
          = U * diagonal (fun i => √(l i)) * (star U * U) * diagonal (fun i => √(l i)) * star U := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i => √(l i)) * diagonal (fun i => √(l i))) * star U := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U]
        _ = A := by rw [diagonal_mul_diagonal, hAe]; congr 3; funext i; exact Real.mul_self_sqrt (hl i)
    · have h : (diagonal (fun i => √(l i)) : Matrix (Fin k) (Fin k) ℝ).PosSemidef := PosSemidef.diagonal fun i => Real.sqrt_nonneg _
      exact (h.mul_mul_conjTranspose_same U).nonneg
  rw [hs, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal, hA.isHermitian.roots_charpoly_eq_eigenvalues]
  simp [Function.comp_def, l, List.sum_ofFn]

/-- `tr (Ξ^{1/2} Q Ξ^{1/2})^{1/2}`. -/
def tS (Ξ Q : Matrix (Fin k) (Fin k) ℝ) : ℝ := trace (CFC.sqrt (CFC.sqrt Ξ * Q * CFC.sqrt Ξ))

lemma D_psd (Ξ : Matrix (Fin k) (Fin k) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosSemidef) : (CFC.sqrt Ξ * Q * CFC.sqrt Ξ).PosSemidef := by
  have := conj_psd hQ (CFC.sqrt Ξ); rwa [sqrtT] at this

lemma tS_symm {Ξ Q : Matrix (Fin k) (Fin k) ℝ} (hΞ : Ξ.PosSemidef) (hQ : Q.PosSemidef) : trace (CFC.sqrt (CFC.sqrt Q * Ξ * CFC.sqrt Q)) = tS Ξ Q := by
  unfold tS
  rw [trace_sqrt_charpoly (D_psd Q hΞ), trace_sqrt_charpoly (D_psd Ξ hQ)]
  have h1 : CFC.sqrt Q * Ξ * CFC.sqrt Q = (CFC.sqrt Q * CFC.sqrt Ξ) * (CFC.sqrt Ξ * CFC.sqrt Q) := by
    conv_lhs => rw [← sq_sqrt' hΞ]
    simp only [Matrix.mul_assoc]
  have h2 : CFC.sqrt Ξ * Q * CFC.sqrt Ξ = (CFC.sqrt Ξ * CFC.sqrt Q) * (CFC.sqrt Q * CFC.sqrt Ξ) := by
    conv_lhs => rw [← sq_sqrt' hQ]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.charpoly_mul_comm]

lemma trace_mul_nonneg {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ trace (A * B) := by
  have h := (conj_psd hA (CFC.sqrt B)).trace_nonneg
  rw [sqrtT, Matrix.trace_mul_comm, ← Matrix.mul_assoc, sq_sqrt' hB, Matrix.trace_mul_comm] at h
  exact h

/-- `½[tr(PΞ) + tr(P⁻¹Q)]`. -/
def vS (Ξ P Q : Matrix (Fin k) (Fin k) ℝ) : ℝ := (trace (P * Ξ) + trace (P⁻¹ * Q)) / 2

/-- A near-optimal multiplier. -/
lemma exists_P {Ξ Q : Matrix (Fin k) (Fin k) ℝ} (hΞ : Ξ.PosDef) (hQ : Q.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Matrix (Fin k) (Fin k) ℝ, P.PosDef ∧ vS Ξ P Q ≤ tS Ξ Q + ε := by
  set s := CFC.sqrt Ξ with hs
  have hspd : s.PosDef := sqrt_pd hΞ
  have hss : s * s = Ξ := sq_sqrt' hΞ.posSemidef
  have hsu : IsUnit s.det := (Matrix.isUnit_iff_isUnit_det _).1 hspd.isUnit
  set r := CFC.sqrt (s * Q * s) with hr
  have hrp : r.PosSemidef := sqrt_psd _
  have hrr : r * r = s * Q * s := sq_sqrt' (D_psd Ξ hQ)
  set τ := ε / (k + 1) with hτ
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hτ0 : 0 < τ := by positivity
  set W := r + τ • (1 : Matrix (Fin k) (Fin k) ℝ) with hW
  have hWpd : W.PosDef := PosDef.posSemidef_add hrp (PosDef.one.smul hτ0)
  have hWu : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).1 hWpd.isUnit
  have hsiT : (s⁻¹)ᵀ = s⁻¹ := by rw [Matrix.transpose_nonsing_inv, sqrtT]
  have hsi := Matrix.nonsing_inv_mul s hsu
  have hsi' := Matrix.mul_nonsing_inv s hsu
  refine ⟨s⁻¹ * W * s⁻¹, ?_, ?_⟩
  · have hu : IsUnit s⁻¹ := (Matrix.isUnit_nonsing_inv_iff).2 hspd.isUnit
    have := (hWpd.conjTranspose_mul_mul_same (B := s⁻¹) (Matrix.mulVec_injective_of_isUnit hu))
    rwa [conjTranspose_eq_transpose_of_trivial, hsiT] at this
  · have e1 : trace (s⁻¹ * W * s⁻¹ * Ξ) = trace r + τ * k := by
      rw [← hss, show s⁻¹ * W * s⁻¹ * (s * s) = s⁻¹ * W * ((s⁻¹ * s) * s) by simp only [Matrix.mul_assoc], hsi, Matrix.one_mul,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, hsi', Matrix.one_mul, hW, trace_add, trace_smul, trace_one]
      simp
    have hinv : (s⁻¹ * W * s⁻¹)⁻¹ = s * W⁻¹ * s := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hsu, ← Matrix.mul_assoc]
    have e2 : trace ((s⁻¹ * W * s⁻¹)⁻¹ * Q) = trace (W⁻¹ * (r * r)) := by
      rw [hinv, hrr, show s * W⁻¹ * s * Q = s * (W⁻¹ * (s * Q)) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have e3 : W⁻¹ * (r * r) = r - τ • (W⁻¹ * r) := by
      have : r = W - τ • (1 : Matrix (Fin k) (Fin k) ℝ) := by rw [hW]; simp
      calc W⁻¹ * (r * r) = W⁻¹ * r * r := by rw [Matrix.mul_assoc]
        _ = W⁻¹ * (W - τ • (1 : Matrix (Fin k) (Fin k) ℝ)) * r := by rw [← this]
        _ = _ := by rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hWu, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have e4 : 0 ≤ trace (W⁻¹ * r) := trace_mul_nonneg hWpd.inv.posSemidef hrp
    unfold vS
    rw [e1, e2, e3, trace_sub, trace_smul, smul_eq_mul]
    have e5 : τ * k ≤ ε := by
      rw [hτ, div_mul_eq_mul_div, div_le_iff₀ hk]; nlinarith
    have e6 : tS Ξ Q = trace r := rfl
    rw [e6]
    have := mul_nonneg hτ0.le e4
    linarith

/-- `|tr(AᵀR)| ≤ ½[tr(P AᵀA) + tr(P⁻¹ RᵀR)]`. -/
lemma abs_trace_le_P {N : ℕ} {P : Matrix (Fin k) (Fin k) ℝ} (hP : P.PosDef) (A R : Matrix (Fin N) (Fin k) ℝ) :
    |trace (Aᵀ * R)| ≤ (trace (P * (Aᵀ * A)) + trace (P⁻¹ * (Rᵀ * R))) / 2 := by
  set q := CFC.sqrt P with hq
  have hqq : q * q = P := sq_sqrt' hP.posSemidef
  have hqu : IsUnit q.det := (Matrix.isUnit_iff_isUnit_det _).1 (sqrt_pd hP).isUnit
  have hqT : qᵀ = q := sqrtT P
  have hqi : (q⁻¹)ᵀ = q⁻¹ := by rw [Matrix.transpose_nonsing_inv, hqT]
  have h1 : frob (A * q) (R * q⁻¹) = trace (Aᵀ * R) := by
    rw [frob_eq_trace, transpose_mul, hqT, Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [show Aᵀ * (R * q⁻¹) * q = Aᵀ * R * (q⁻¹ * q) by simp only [Matrix.mul_assoc], Matrix.nonsing_inv_mul _ hqu, Matrix.mul_one]
  have h2 : frob (A * q) (A * q) = trace (P * (Aᵀ * A)) := by
    rw [frob_mul_right, hqT, hqq, frob_eq_trace, psdT hP.posSemidef]
  have h3 : frob (R * q⁻¹) (R * q⁻¹) = trace (P⁻¹ * (Rᵀ * R)) := by
    rw [frob_mul_right, hqi, ← Matrix.mul_inv_rev, hqq, frob_eq_trace, psdT hP.inv.posSemidef]
  rw [← h1, ← h2, ← h3]
  have h4 : ∀ (a b : Matrix (Fin N) (Fin k) ℝ), 2 * |frob a b| ≤ frob a a + frob b b := fun a b => by
    have p1 : 0 ≤ frob (a - b) (a - b) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have p2 : 0 ≤ frob (a + b) (a + b) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have q1 : frob (a - b) (a - b) = frob a a + frob b b - 2 * frob a b := by
      simp only [frob, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have q2 : frob (a + b) (a + b) = frob a a + frob b b + 2 * frob a b := by
      simp only [frob, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rcases abs_cases (frob a b) with h | h <;> rw [h.1] <;> linarith
  linarith [h4 (A * q) (R * q⁻¹)]

lemma continuousOn_tS (Ξ : Matrix (Fin k) (Fin k) ℝ) : ContinuousOn (tS Ξ) {S | S.PosSemidef} := by
  have h1 : Continuous fun Q : Matrix (Fin k) (Fin k) ℝ => CFC.sqrt Ξ * Q * CFC.sqrt Ξ := by fun_prop
  have h2 := (GaussianComparison.Bridge.cont_sqrt_psd (K := Fin k)).comp h1.continuousOn fun Q (hQ : Q ∈ {S : Matrix (Fin k) (Fin k) ℝ | S.PosSemidef}) => D_psd Ξ hQ
  exact (continuous_id.matrix_trace).comp_continuousOn h2

/-- Finitely many multipliers suffice on a compact set. -/
lemma finite_P {Ξ : Matrix (Fin k) (Fin k) ℝ} (hΞ : Ξ.PosDef) {K : Set (Matrix (Fin k) (Fin k) ℝ)} (hK : IsCompact K) (hKp : ∀ S ∈ K, S.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) : ∃ F : Finset (Matrix (Fin k) (Fin k) ℝ), (∀ P ∈ F, P.PosDef) ∧ ∀ S ∈ K, ∃ P ∈ F, vS Ξ P S ≤ tS Ξ S + ε := by
  classical
  have h0 : ∀ S : Matrix (Fin k) (Fin k) ℝ, ∃ P : Matrix (Fin k) (Fin k) ℝ, P.PosDef ∧ (S ∈ K → vS Ξ P S ≤ tS Ξ S + ε / 2) := fun S => by
    by_cases hS : S ∈ K
    · obtain ⟨P, h1, h2⟩ := exists_P hΞ (hKp S hS) (half_pos hε); exact ⟨P, h1, fun _ => h2⟩
    · exact ⟨1, PosDef.one, fun h => absurd h hS⟩
  choose P hP hPb using h0
  have hnb : ∀ S ∈ K, {S' | vS Ξ (P S) S' < tS Ξ S' + ε} ∈ 𝓝[K] S := fun S hS => by
    have c1 : ContinuousWithinAt (fun S' => tS Ξ S' + ε - vS Ξ (P S) S') K S := by
      have a1 := ((continuousOn_tS Ξ).mono fun S' h => hKp S' h) S hS
      have a2 : Continuous fun S' : Matrix (Fin k) (Fin k) ℝ => vS Ξ (P S) S' := by unfold vS; fun_prop
      exact (a1.add continuousWithinAt_const).sub a2.continuousWithinAt
    have := c1.eventually (lt_mem_nhds (show 0 < tS Ξ S + ε - vS Ξ (P S) S by have := hPb S hS; linarith))
    filter_upwards [this] with S' h
    show _ < _
    linarith
  obtain ⟨t, htK, ht⟩ := hK.elim_nhdsWithin_subcover _ hnb
  refine ⟨t.image P, fun Q hQ => ?_, fun S hS => ?_⟩
  · obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hQ; exact hP S
  · obtain ⟨S', hS', h⟩ := Set.mem_iUnion₂.1 (ht hS)
    exact ⟨P S', Finset.mem_image_of_mem _ hS', le_of_lt h⟩

/-- The rectangular identity (`N ≥ k`). -/
def V0 (N k : ℕ) : Matrix (Fin N) (Fin k) ℝ := fun i a => if i.1 = a.1 then 1 else 0

lemma V0_gram {N : ℕ} (h : k ≤ N) : (V0 N k)ᵀ * V0 N k = 1 := by
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, V0, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨a.1, by omega⟩]
  · simp [Fin.ext_iff]
  · intro i _ hi; rw [if_neg (fun h => hi (Fin.ext h))]; ring
  · simp

/-- A shift by a small multiple of `V₀` makes the Gram matrix invertible. -/
lemma exists_shift {N : ℕ} (h : k ≤ N) (M : Matrix (Fin N) (Fin k) ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t, 0 < t ∧ t < η ∧ ((M + t • V0 N k)ᵀ * (M + t • V0 N k)).PosDef := by
  classical
  -- the Gram determinant as a polynomial in `t`
  let q : Polynomial ℝ := Matrix.det (Matrix.of fun a b => Polynomial.C ((Mᵀ * M) a b) + Polynomial.X * Polynomial.C ((Mᵀ * V0 N k + (V0 N k)ᵀ * M) a b) + Polynomial.X ^ 2 * Polynomial.C ((1 : Matrix (Fin k) (Fin k) ℝ) a b))
  have hq : ∀ t : ℝ, q.eval t = ((M + t • V0 N k)ᵀ * (M + t • V0 N k)).det := fun t => by
    simp only [q]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    have : (M + t • V0 N k)ᵀ * (M + t • V0 N k) = Mᵀ * M + t • (Mᵀ * V0 N k + (V0 N k)ᵀ * M) + t ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      rw [← V0_gram h, transpose_add, transpose_smul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, pow_two]
      abel
    rw [this]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  -- for large `t` the Gram matrix is positive definite
  have hlarge : ∃ t : ℝ, q.eval t ≠ 0 := by
    have hc : Continuous fun s : ℝ => ((s • M + V0 N k)ᵀ * (s • M + V0 N k)).det := by fun_prop
    have h1 : ((0 : ℝ) • M + V0 N k)ᵀ * ((0 : ℝ) • M + V0 N k) = 1 := by rw [zero_smul, zero_add, V0_gram h]
    have h2 := (hc.tendsto 0).eventually_ne (by show ((((0 : ℝ) • M + V0 N k)ᵀ * ((0 : ℝ) • M + V0 N k)).det) ≠ 0; rw [h1, det_one]; exact one_ne_zero)
    obtain ⟨s, hs, hs0⟩ := (h2.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
    have hs0 : s ≠ 0 := hs0
    refine ⟨s⁻¹, ?_⟩
    rw [hq]
    have e : s • M + V0 N k = s • (M + s⁻¹ • V0 N k) := by rw [smul_add, smul_smul, mul_inv_cancel₀ hs0, one_smul]
    rw [e, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, det_smul] at hs
    exact right_ne_zero_of_mul hs
  have hq0 : q ≠ 0 := fun h => by obtain ⟨t, ht⟩ := hlarge; rw [h] at ht; simp at ht
  have hfin : (q.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨t, ht, htr⟩ := ((Set.Ioo_infinite hη).sdiff hfin).nonempty
  refine ⟨t, ht.1, ht.2, (gram_psd _).posDef_iff_isUnit.2 ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← hq]
  intro h0
  exact htr (by simp [Polynomial.mem_roots hq0, Polynomial.IsRoot, h0])

/-- The inner maximum on the exact shell. -/
lemma exists_Y {N : ℕ} (hN : k ≤ N) {Ξ : Matrix (Fin k) (Fin k) ℝ} (hΞ : Ξ.PosDef) (M : Matrix (Fin N) (Fin k) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Matrix (Fin N) (Fin k) ℝ, OnShell (N : ℝ) Ξ Y ∧ √(N : ℝ) * tS Ξ (Mᵀ * M) - ε ≤ trace (Yᵀ * M) := by
  set s := CFC.sqrt Ξ with hs
  have hspd : s.PosDef := sqrt_pd hΞ
  have hss : s * s = Ξ := sq_sqrt' hΞ.posSemidef
  have hsT : sᵀ = s := sqrtT Ξ
  -- the exact maximiser for a non-singular Gram matrix
  have key : ∀ M' : Matrix (Fin N) (Fin k) ℝ, (M'ᵀ * M').PosDef → ∃ Y : Matrix (Fin N) (Fin k) ℝ, OnShell (N : ℝ) Ξ Y ∧ trace (Yᵀ * M') = √(N : ℝ) * tS Ξ (M'ᵀ * M') := fun M' hM' => by
    set D := s * (M'ᵀ * M') * s with hD
    have hDpd : D.PosDef := by
      have := hM'.conjTranspose_mul_mul_same (B := s) (Matrix.mulVec_injective_of_isUnit hspd.isUnit)
      rwa [conjTranspose_eq_transpose_of_trivial, hsT] at this
    set r := CFC.sqrt D with hr
    have hrr : r * r = D := sq_sqrt' hDpd.posSemidef
    have hru : IsUnit r.det := (Matrix.isUnit_iff_isUnit_det _).1 (sqrt_pd hDpd).isUnit
    have hriT : (r⁻¹)ᵀ = r⁻¹ := by rw [Matrix.transpose_nonsing_inv, sqrtT]
    have hYT : (√(N : ℝ) • (M' * s * r⁻¹ * s))ᵀ = √(N : ℝ) • (s * r⁻¹ * s * M'ᵀ) := by
      rw [transpose_smul]; simp only [transpose_mul, hsT, hriT, Matrix.mul_assoc]
    refine ⟨√(N : ℝ) • (M' * s * r⁻¹ * s), ?_, ?_⟩
    · unfold OnShell
      rw [hYT, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      congr 1
      calc s * r⁻¹ * s * M'ᵀ * (M' * s * r⁻¹ * s) = s * r⁻¹ * (s * (M'ᵀ * M') * s) * r⁻¹ * s := by simp only [Matrix.mul_assoc]
        _ = s * (r⁻¹ * r) * (r * r⁻¹) * s := by rw [← hD, ← hrr]; simp only [Matrix.mul_assoc]
        _ = Ξ := by rw [Matrix.nonsing_inv_mul _ hru, Matrix.mul_nonsing_inv _ hru, Matrix.mul_one, Matrix.mul_one, hss]
    · rw [hYT, Matrix.smul_mul, trace_smul, smul_eq_mul]
      congr 1
      calc trace (s * r⁻¹ * s * M'ᵀ * M') = trace (s * (r⁻¹ * s * (M'ᵀ * M'))) := by simp only [Matrix.mul_assoc]
        _ = trace (r⁻¹ * (s * (M'ᵀ * M') * s)) := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = trace r := by rw [← hD, ← hrr, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hru, Matrix.one_mul]
        _ = _ := rfl
  -- approximation by non-singular matrices
  have c1 : ContinuousWithinAt (fun t : ℝ => √(N : ℝ) * tS Ξ ((M + t • V0 N k)ᵀ * (M + t • V0 N k))) Set.univ 0 := by
    have a : Continuous fun t : ℝ => (M + t • V0 N k)ᵀ * (M + t • V0 N k) := by fun_prop
    exact continuousWithinAt_const.mul (((continuousOn_tS Ξ).comp a.continuousOn fun t _ => gram_psd _) 0 (Set.mem_univ _))
  rw [continuousWithinAt_univ] at c1
  set cV := √((N : ℝ) * trace Ξ) * √(frob (V0 N k) (V0 N k)) with hcV
  have hcV0 : 0 ≤ cV := by positivity
  have h2 := c1.eventually (lt_mem_nhds (show √(N : ℝ) * tS Ξ (Mᵀ * M) - ε / 2 < √(N : ℝ) * tS Ξ ((M + (0 : ℝ) • V0 N k)ᵀ * (M + (0 : ℝ) • V0 N k)) by rw [zero_smul, add_zero]; linarith))
  obtain ⟨η, hη, hη2⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨t, ht0, ht1, htpd⟩ := exists_shift hN M (lt_min hη (show 0 < ε / 2 / (cV + 1) by positivity))
  obtain ⟨Y, hY, hYt⟩ := key _ htpd
  refine ⟨Y, hY, ?_⟩
  have h3 := hη2 (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht1.trans_le (min_le_left _ _))
  rw [← hYt, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul] at h3
  have h4 : |trace (Yᵀ * V0 N k)| ≤ cV := by
    have e : frob Y Y = (N : ℝ) * trace Ξ := by rw [frob_eq_trace, hY, trace_smul, smul_eq_mul]
    rw [← frob_eq_trace, hcV, ← e]
    have cs : frob Y (V0 N k) ^ 2 ≤ frob Y Y * frob (V0 N k) (V0 N k) := by
      simp only [frob, ← Finset.sum_product', ← pow_two]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [← Real.sqrt_mul (show 0 ≤ frob Y Y from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]
    exact Real.abs_le_sqrt cs
  have h5 : t * trace (Yᵀ * V0 N k) ≤ ε / 2 := by
    have h6 : t ≤ ε / 2 / (cV + 1) := (ht1.trans_le (min_le_right _ _)).le
    have h7 := (le_div_iff₀ (by positivity : 0 < cV + 1)).1 h6
    nlinarith [(abs_le.1 h4).2]
  linarith

end KLin

end GaussianComparison.Attention
