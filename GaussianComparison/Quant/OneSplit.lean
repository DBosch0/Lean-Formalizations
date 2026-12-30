import GaussianComparison.Quant.GaussianTail

/-! Conditional validation and arbitrary data-dependent refits. -/
namespace GaussianComparison.Quant.Split
open Matrix Finset MeasureTheory Real
open GaussianComparison.Static
open scoped Kronecker MatrixOrder
noncomputable section
variable {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

section
open scoped Matrix.Norms.L2Operator

private theorem sandwich_op (D R : Matrix I I ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hr : Rᵀ = R) (hu : R*R ≤ s • (1 : Matrix I I ℝ)) :
    Refit.op (-(R*D*R)) ≤ s*Refit.op D := by
  have h : ‖R‖ ≤ √s := Refit.op_le R (sqrt_nonneg s) (by rw [hr,sq_sqrt hs]; exact hu)
  unfold Refit.op
  rw [norm_neg]
  calc
    _ ≤ (‖R‖*‖D‖)*‖R‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (√s*‖D‖)*√s := by gcongr
    _ = _ := by rw [mul_right_comm, ← sq, sq_sqrt hs]

end
open scoped Matrix.Norms.Frobenius

private theorem sandwich_frob (D R : Matrix I I ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hr : Rᵀ = R) (hu : R*R ≤ s • (1 : Matrix I I ℝ)) :
    ‖-(R*D*R)‖ ≤ s*‖D‖ := by
  have h := Refit.op_le R (sqrt_nonneg s) (by rw [hr,sq_sqrt hs]; exact hu)
  have tr (M : Matrix I I ℝ) : ‖Mᵀ‖ = ‖M‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [Refit.frob,Refit.frob,transpose_transpose,trace_mul_comm])
  rw [norm_neg, Matrix.mul_assoc]
  have hd : ‖D*R‖ ≤ √s*‖D‖ := by
    rw [← tr (D*R),transpose_mul,hr,← tr D]
    exact (Refit.op_frob _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  refine (Refit.op_frob _ _).trans ((mul_le_mul h hd (norm_nonneg _) (sqrt_nonneg s)).trans_eq ?_)
  rw [← mul_assoc, ← sq, sq_sqrt hs]

def sample (R : Matrix I I ℝ) (W : Matrix J J ℝ) (z : I × J → ℝ) :=
  W * Matrix.of (fun i j => z (j,i)) * R

def empirical (R : Matrix I I ℝ) (W : Matrix J J ℝ) (z : I × J → ℝ) :=
  (W*W).trace⁻¹ • ((sample R W z)ᵀ * sample R W z)

omit [LinearOrder I] [LinearOrder J] in
private theorem stack (R D : Matrix I I ℝ) (W : Matrix J J ℝ)
    (hr : Rᵀ = R) (hw : Wᵀ = W) (hd : Dᵀ = D) (hh : 0 < (W*W).trace) (z : I × J → ℝ) :
    let C := (-(R*D*R)) ⊗ₖ (W*W)
    z ⬝ᵥ (C *ᵥ z) - C.trace =
      (W*W).trace * (((R*R)*D).trace - (empirical R W z * D).trace) := by
  let Z : Matrix J I ℝ := Matrix.of fun i j => z (j,i)
  intro C
  change (vec Z) ⬝ᵥ (C *ᵥ vec Z) - C.trace = _
  rw [show C = _ from rfl, kronecker_mulVec_vec, vec_dotProduct_vec, trace_kronecker]
  change _ = (W*W).trace * (((R*R)*D).trace -
    (((W*W).trace⁻¹ • ((W*Z*R)ᵀ*(W*Z*R))) * D).trace)
  simp only [transpose_neg, transpose_mul, hr, hw, hd, Matrix.mul_neg, trace_neg,
    Matrix.smul_mul,trace_smul,smul_eq_mul, Matrix.mul_assoc]
  rw [trace_mul_comm R (D*R), ← Matrix.mul_assoc R R D, trace_mul_comm R]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm D (R*R),Matrix.mul_assoc R R]
  field_simp
  ring

def radius (s t : ℝ) (O : Matrix J J ℝ) (D : Matrix I I ℝ) :=
  2*s*(‖D‖*√(t/(O.trace^2/‖O‖^2)) + Refit.op D*t/(O.trace/Refit.op O))

theorem fixed (R D : Matrix I I ℝ) (W : Matrix J J ℝ)
    (hr : Rᵀ = R) (hw : Wᵀ = W) (hd : Dᵀ = D) (hh : 0 < (W*W).trace)
    {s t : ℝ} (hs : 0 ≤ s) (hu : R*R ≤ s • (1 : Matrix I I ℝ)) (ht : 0 < t) :
    (gaussV 1).real {z | (R*R*D).trace > (empirical R W z * D).trace +
      radius s t (W*W) D} ≤ Real.exp (-t) := by
  have h := Tail.product (-(R*D*R)) (W*W) (by simp [transpose_mul,hr,hd,Matrix.mul_assoc])
    (by rw [transpose_mul,hw]) ht
  refine (measureReal_mono ?_).trans h
  intro z hz
  simp only [Set.mem_ofPred_eq, stack R D W hr hw hd hh] at hz ⊢
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr
    ((add_comm _ _).trans_lt hz)) hh)
  calc
    _ ≤ 2*(s*‖D‖*‖W*W‖)*√t + 2*(s*Refit.op D*Refit.op (W*W))*t := by
      have := Tail.op_pos (W*W)
      gcongr
      · exact sandwich_frob D R hs hr hu
      · exact sandwich_op D R hs hr hu
    _ = _ := by
      unfold radius
      rw [div_div_eq_mul_div, div_div_eq_mul_div, Real.sqrt_div (by positivity),
        Real.sqrt_mul ht.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hh.le]
      field_simp

variable {K : Type*} [Fintype K] [DecidableEq K]

def level (K : Type*) [Fintype K] (δ : ℝ) :=
  log ((Fintype.card K : ℝ)*(Fintype.card K-1 : ℝ)/δ)

omit [DecidableEq K] in
/-- The event depends only on pre-validation matrices. -/
theorem simultaneous (R : Matrix I I ℝ) (W : Matrix J J ℝ)
    (hr : Rᵀ = R) (hw : Wᵀ = W) (hh : 0 < (W*W).trace)
    {s δ : ℝ} (hs : 0 ≤ s) (hu : R*R ≤ s • (1 : Matrix I I ℝ))
    (hd : 0 < δ) (hd1 : δ < 1) (hk : 2 ≤ Fintype.card K)
    (A : K → Matrix I I ℝ) (ha : ∀ i, (A i)ᵀ = A i) :
    (gaussV 1).real {z | ∃ i j, i ≠ j ∧
      (R*R*(A i-A j)).trace > (empirical R W z * (A i-A j)).trace +
        radius s (level K δ) (W*W) (A i-A j)} ≤ δ := by
  let n : ℝ := Fintype.card K
  have hn : 2 ≤ n := by unfold n; exact_mod_cast hk
  have h : δ < n*(n-1) := by nlinarith
  have ht : 0 < level K δ := Real.log_pos ((one_lt_div hd).mpr h)
  let bad := fun p : K × K => {z | (R*R*(A p.1-A p.2)).trace >
    (empirical R W z * (A p.1-A p.2)).trace +
      radius s (level K δ) (W*W) (A p.1-A p.2)}
  have hbound (p : K × K) : (gaussV 1).real (bad p) ≤ Real.exp (-(level K δ)) :=
    fixed R _ W hr hw (by simp [ha]) hh hs hu ht
  refine le_trans (measureReal_mono (μ := gaussV 1) (s₂ := ⋃ p ∈ (univ (α := K)).offDiag, bad p) ?_ (measure_ne_top _ _)) ((measureReal_biUnion_finset_le
    (μ := gaussV 1) (univ (α := K)).offDiag bad).trans
      ((sum_le_sum (fun p _ => hbound p)).trans_eq ?_))
  · rintro z ⟨i,j,hij,hz⟩
    exact Set.mem_iUnion₂.mpr ⟨(i,j),by simp [hij],hz⟩
  · rw [sum_const, nsmul_eq_mul, offDiag_card, card_univ, ← Nat.mul_sub_one,
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Real.exp_neg, level,
      Real.exp_log (div_pos (hd.trans h) hd)]
    change n*(n-1) * (n*(n-1)/δ)⁻¹ = δ
    rw [inv_div, mul_div_cancel₀ _ (hd.trans h).ne']

omit [Fintype K] [DecidableEq K] [Fintype J] [LinearOrder J] in
theorem refitted {S T : Matrix I I ℝ} {s r : ℝ}
    (hS : 0 ≤ S) (hs : S ≤ s • (1 : Matrix I I ℝ))
    (A B M N : Matrix I I ℝ) (hg : IsSelfAdjoint (M-N-(A-B)))
    (h : (S*(A-B)).trace ≤ (T*(A-B)).trace + r) :
    (S*M).trace - (S*N).trace ≤ (T*A).trace - (T*B).trace + r +
      s*(M-N-(A-B))⁺.trace := by
  have h' := Refit.support hS hs hg
  simp only [Matrix.mul_sub,trace_sub] at h h'
  linarith

/-- Apply the simultaneous bounds at the selected index, even if the
selected index is also the best refit. -/
theorem regret [Nonempty K] (L score penalty : K → ℝ) (i : K)
    (hr : (univ.erase i).Nonempty)
    (h : ∀ j, i ≠ j → L i - L j ≤ score i - score j + penalty j) :
    L i - univ.inf' univ_nonempty L ≤
      (univ.erase i).sup' hr (fun j => max 0 (penalty j - (score j-score i))) := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty L
  rw [hj]
  by_cases he : i = j
  · rw [← he, sub_self]
    obtain ⟨k,hk⟩ := hr
    exact le_trans (le_max_left _ _) (le_sup' (fun j => max 0 (penalty j - (score j - score i))) hk)
  refine le_trans ?_ (le_sup' _ (mem_erase.mpr ⟨Ne.symm he,mem_univ j⟩))
  exact le_max_of_le_right (by linarith [h j he])


omit [DecidableEq K] in
/-- The full one-split comparison. The refit B may depend on the entire
Gaussian array. We bound outer probability, so no regularity of B is needed. -/
theorem one_split (R : Matrix I I ℝ) (W : Matrix J J ℝ)
    (hr : Rᵀ = R) (hw : Wᵀ = W) (hh : 0 < (W*W).trace)
    {s δ : ℝ} (hs : 0 ≤ s) (hu : R*R ≤ s • (1 : Matrix I I ℝ))
    (hd : 0 < δ) (hd1 : δ < 1) (hk : 2 ≤ Fintype.card K)
    (A : K → Matrix I I ℝ) (ha : ∀ i, (A i)ᵀ = A i)
    (B : (I × J → ℝ) → K → Matrix I I ℝ) (hb : ∀ z i, (B z i)ᵀ = B z i) :
    let L := fun z i => (R*R*B z i).trace
    let score := fun z i => (empirical R W z * A i).trace
    let D := fun i j => A i-A j
    let G := fun z i j => B z i-B z j-D i j
    (gaussV 1).real {z | ∃ i j, i ≠ j ∧ score z i - score z j +
      radius s (level K δ) (W*W) (D i j) + s*(G z i j)⁺.trace < L z i - L z j} ≤ δ := by
  intro L score D G
  have ps : 0 ≤ R*R := by simpa [hr] using (posSemidef_self_mul_conjTranspose R).nonneg
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (simultaneous R W hr hw hh hs hu hd hd1 hk A ha)
  rintro z ⟨i,j,hij,hfail⟩
  refine ⟨i,j,hij,?_⟩
  have hG : IsSelfAdjoint (G z i j) := by
    change (G z i j)ᴴ = G z i j
    simp [G,D,hb,ha]
  exact lt_of_not_ge fun hok => hfail.not_ge
    (refitted ps hu (A i) (A j) (B z i) (B z j) hG hok)

end
end GaussianComparison.Quant.Split
