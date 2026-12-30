import GaussianComparison.Quant.Refit

/-! Deterministic residuals and paired refit corrections. -/
namespace GaussianComparison.Quant.Refit
open Matrix
open scoped MatrixOrder
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section
open scoped Matrix.Norms.L2Operator
def op (A : Matrix ι ι ℝ) := ‖A‖

theorem op_bound (A : Matrix ι ι ℝ) :
    Aᵀ*A ≤ op A ^ 2 • (1 : Matrix ι ι ℝ) := by
  apply Matrix.le_iff.mpr
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun x => ?_⟩
  · simp [IsHermitian]
  · have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec ((EuclideanSpace.equiv ι ℝ).symm x)) 2
    rw [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_mulVec, vecMul_transpose, sub_nonneg]
    simpa [op, PiLp.norm_sq_eq_of_L2, dotProduct, mul_pow, sq_abs, Real.norm_eq_abs, ← sq] using h

private theorem op_nonneg (A : Matrix ι ι ℝ) : 0 ≤ op A := norm_nonneg _
end
open scoped Matrix.Norms.Frobenius

theorem op_frob (A M : Matrix ι ι ℝ) : ‖A*M‖ ≤ op A * ‖M‖ := by
  have h := ((sub_nonneg.mpr (op_bound A)).posSemidef.conjTranspose_mul_mul_same M).trace_nonneg
  simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul,
    Matrix.mul_assoc] at h
  apply le_of_sq_le_sq _ (mul_nonneg (op_nonneg A) (norm_nonneg _))
  rw [mul_pow, frob, frob, trace_mul_comm, trace_mul_comm M, transpose_mul]
  simpa only [Matrix.mul_assoc] using sub_nonneg.mp h

omit [Fintype ι] in
private theorem twice (A : Matrix ι ι ℝ) : lower (lower A) = lower A := by
  ext i j
  simp [lower]; grind

theorem lower_le (A : Matrix ι ι ℝ) : ‖lower A‖ ≤ ‖A‖ := by
  by_cases hz : lower A = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  have h := cs (-A) (lower A)
  rw [Matrix.neg_mul, trace_neg, neg_neg, project A _ (twice A), ← frob, norm_neg] at h
  exact (sq _).symm.le.trans h

theorem coercive {H E : Matrix ι ι ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hH : μ • (1 : Matrix ι ι ℝ) ≤ H) (he : lower E = E) :
    ‖E‖ ≤ ‖lower (H*E)‖ / μ := by
  by_cases hz : E = 0
  · simp [hz]
  have h := trace_nonneg (sub_nonneg.mpr hH) (B := E*Eᵀ)
    (by simpa using (posSemidef_self_mul_conjTranspose E).nonneg)
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
    smul_eq_mul, ← frob, ← Matrix.mul_assoc, project _ E he] at h
  have hc := cs (-lower (H*E)) E
  rw [Matrix.neg_mul, trace_neg, neg_neg, norm_neg] at hc
  rw [le_div_iff₀ hμ]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  linarith

def UnitLower (M : Matrix ι ι ℝ) := lower M = M-1

theorem residual_error {H M N : Matrix ι ι ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hH : μ • (1 : Matrix ι ι ℝ) ≤ H) (hm : UnitLower M)
    (hn : UnitLower N) (fit : lower (H*M) = 0) :
    ‖M-N‖ ≤ ‖lower (H*N)‖ / μ := by
  have h := coercive (E := M-N) hμ hH (by rw [map_sub, hm, hn]; abel)
  simpa only [Matrix.mul_sub, map_sub, fit, zero_sub, norm_neg] using h

private theorem tr_bound {S : Matrix ι ι ℝ} {s : ℝ} (hS : 0 ≤ S) (hs0 : 0 ≤ s)
    (hs : S ≤ s • (1 : Matrix ι ι ℝ)) (A B : Matrix ι ι ℝ) :
    |(S*A*Bᵀ).trace| ≤ s*‖A‖*‖B‖ := by
  have h : ‖S*A‖ ≤ s*‖A‖ := by
    have hn := norm_add_le (S*A+S*A-s • A) (s • A)
    rw [sub_add_cancel, ← two_smul ℝ, norm_smul, norm_smul, Real.norm_of_nonneg hs0,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hn
    rw [two_smul ℝ] at hn
    linarith [centred_norm hS hs0 hs A]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hh := cs (-(S*A)) B
  rw [Matrix.neg_mul, trace_neg, neg_neg, norm_neg] at hh
  exact abs_le.mpr ⟨neg_le.mp (cs (S*A) B), hh⟩

theorem loss_error {S : Matrix ι ι ℝ} {s e : ℝ} (hS : 0 ≤ S) (hs0 : 0 ≤ s)
    (hs : S ≤ s • (1 : Matrix ι ι ℝ)) (N M : Matrix ι ι ℝ) (herr : ‖M-N‖ ≤ e) :
    |(S*(M*Mᵀ)).trace - (S*(N*Nᵀ)).trace| ≤ s*e*(2*‖N‖+e) := by
  let E := M-N
  have he : M = N+E := by unfold E; abel
  have h := tr_bound hS hs0 hs N E
  have h' := tr_bound hS hs0 hs E N
  have h'' := tr_bound hS hs0 hs E E
  rw [he]
  simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, trace_add]
  refine le_trans (b := s*‖E‖*(2*‖N‖+‖E‖)) ?_ ?_
  · rw [abs_le] at *
    constructor <;> linarith
  · change ‖E‖ ≤ e at herr
    have : 0 ≤ e := (norm_nonneg _).trans herr
    gcongr

def change (p : ℝ) (A B M N : Matrix ι ι ℝ) := contrast p M N - contrast p A B

theorem paired {S : Matrix ι ι ℝ} {s p : ℝ} (hS : 0 ≤ S) (hs0 : 0 ≤ s)
    (hs : S ≤ s • (1 : Matrix ι ι ℝ)) (hp : 0 < p)
    (A B M N U V : Matrix ι ι ℝ) {e f : ℝ} (he : ‖M-U‖ ≤ e) (hf : ‖N-V‖ ≤ f) :
    (S * change p A B M N).trace ≤ s * (change p A B U V)⁺.trace +
      s*e*(2*‖U‖+e)/p + s*f*(2*‖V‖+f)/p := by
  have hg : IsSelfAdjoint (change p A B U V) := by
    change (change p A B U V)ᴴ = _
    simp [change,contrast]
  have h := support hS hs hg
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (loss_error hS hs0 hs U M he)).2
    (inv_nonneg.mpr hp.le)
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (loss_error hS hs0 hs V N hf)).1
    (inv_nonneg.mpr hp.le)
  simp only [change,contrast,Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
    smul_eq_mul, div_eq_mul_inv] at h ⊢
  linarith


theorem triangular {M : Matrix ι ι ℝ} (hm : UnitLower M) :
    M.IsLowerTriangular ∧ (∀ i, M i i = 1) ∧ IsUnit M := by
  have he (i j : ι) := congrArg (fun A : Matrix ι ι ℝ => A i j) hm
  have ht : M.IsLowerTriangular := by
    intro i j h
    change i < j at h
    simpa [lower, h.not_gt, h.ne] using (he i j).symm
  have hd (i : ι) : M i i = 1 := by
    simpa [lower, sub_eq_zero] using (he i i).symm
  refine ⟨ht,hd, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, det_of_isLowerTriangular M ht]
  simp [hd]

omit [Fintype ι] in
theorem upper_iff (A : Matrix ι ι ℝ) : A.IsUpperTriangular ↔ lower A = 0 := by
  constructor
  · intro h
    ext i j
    by_cases hij : j < i
    · simp [lower, hij, h hij]
    · simp [lower, hij]
  · intro h i j hij
    change j < i at hij
    simpa [lower, hij] using congrArg (fun B : Matrix ι ι ℝ => B i j) h

def step (H M R : Matrix ι ι ℝ) := M * (Mᵀ*H*M)⁻¹ * lower (Mᵀ*R)

/-- All projected suffix equations are solved in one update. -/
theorem correct {H M : Matrix ι ι ℝ} (hH : H.PosDef) (hm : UnitLower M)
    (fit : lower (H*M) = 0) (R : Matrix ι ι ℝ) (hR : lower R = R) :
    lower (step H M R) = step H M R ∧ lower (H*step H M R) = R := by
  obtain ⟨ht,_,hu⟩ := triangular hm
  let P := Mᵀ*H*M
  have hT : Mᵀ.IsUpperTriangular := fun _ _ h => ht h
  have hP : P.IsUpperTriangular := by
    unfold P
    rw [Matrix.mul_assoc]
    exact hT.mul ((upper_iff _).mpr fit)
  have hpt : Pᵀ = P := by
    have h : Hᵀ = H := by simpa using hH.isHermitian.eq
    simp [P, transpose_mul, h, Matrix.mul_assoc]
  have hL : P.IsLowerTriangular := by
    intro i j h
    rw [← hpt]
    exact hP h
  have htu : IsUnit Mᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  have hpu : IsUnit P := (htu.mul hH.isUnit).mul hu
  let _ := hpu.invertible
  let _ := htu.invertible
  have hlinv : P⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hL
  constructor
  · have hlow := ht.mul hlinv
    ext i j
    by_cases hij : j < i
    · simp [lower,hij]
    have zero : step H M R i j = 0 := by
      rw [step, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases h : j < k
      · exact mul_eq_zero_of_left (hlow (show i < k from lt_of_le_of_lt (le_of_not_gt hij) h)) _
      simp [lower, h]
    simp [lower,hij,zero]
  · have up : (Mᵀ)⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hT
    have hmul : Mᵀ * (H * step H M R) = lower (Mᵀ*R) := by
      change Mᵀ * (H * (M*P⁻¹*lower (Mᵀ*R))) = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show Mᵀ*H*M = P from rfl,
        Matrix.mul_inv_of_invertible, Matrix.one_mul]
    have hzero : lower (Mᵀ*(H*step H M R-R)) = 0 := by
      rw [Matrix.mul_sub, hmul, map_sub, twice, sub_self]
    have h := up.mul ((upper_iff _).mpr hzero)
    rw [Matrix.inv_mul_cancel_left_of_invertible] at h
    have h := (upper_iff _).mp h
    rw [map_sub, hR, sub_eq_zero] at h
    exact h


private theorem improve {H M C : Matrix ι ι ℝ}
    (fit : lower (H*M) = 0) (T : Matrix ι ι ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hlo : μ • (1 : Matrix ι ι ℝ) ≤ H) (hc : lower C = C) (hr : lower (H*C) = lower (T*M)) :
    ‖lower (T*(M-C))‖ ≤ op (T-H)^2 / μ * ‖M‖ := by
  have h0 : lower ((T-H)*M) = lower (T*M) := by rw [Matrix.sub_mul,map_sub,fit,sub_zero]
  have h1 : lower (T*(M-C)) = -lower ((T-H)*C) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, map_sub, map_sub, hr, neg_sub]
  have h2 := coercive hμ hlo hc
  rw [hr, ← h0] at h2
  rw [h1, norm_neg]
  refine (lower_le ((T-H)*C)).trans ((op_frob (T-H) C).trans ?_)
  have h3 := h2.trans (div_le_div_of_nonneg_right
    ((lower_le ((T-H)*M)).trans (op_frob (T-H) M)) hμ.le)
  refine (mul_le_mul_of_nonneg_left h3 (op_nonneg _)).trans_eq ?_
  ring

theorem quadratic {H M : Matrix ι ι ℝ} (hH : H.PosDef) (hm : UnitLower M)
    (fit : lower (H*M) = 0) (T : Matrix ι ι ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hlo : μ • (1 : Matrix ι ι ℝ) ≤ H) :
    ‖lower (T*(M-step H M (lower (T*M))))‖ ≤ op (T-H)^2 / μ * ‖M‖ := by
  obtain ⟨hc, hr⟩ := correct hH hm fit (lower (T*M)) (twice _)
  exact improve fit T hμ hlo hc hr

/-- The paired bound holds simultaneously at all iterates. The finite
minimum can therefore be chosen after observing the residuals. -/
theorem best_pair {S H K : Matrix ι ι ℝ} {s p μ ν : ℝ} (hS : 0 ≤ S)
    (hs0 : 0 ≤ s) (hs : S ≤ s • (1 : Matrix ι ι ℝ)) (hp : 0 < p)
    (hμ : 0 < μ) (hν : 0 < ν) (hH : μ • (1 : Matrix ι ι ℝ) ≤ H)
    (hK : ν • (1 : Matrix ι ι ℝ) ≤ K)
    (A B M N : Matrix ι ι ℝ) (hm : UnitLower M) (hn : UnitLower N)
    (fitM : lower (H*M) = 0) (fitN : lower (K*N) = 0)
    {J : Type*} (t : Finset J) (ht : t.Nonempty) (U V : J → Matrix ι ι ℝ)
    (hu : ∀ i ∈ t, UnitLower (U i)) (hv : ∀ i ∈ t, UnitLower (V i)) :
    let e := fun i => ‖lower (H*U i)‖/μ
    let f := fun i => ‖lower (K*V i)‖/ν
    (S * change p A B M N).trace ≤ t.inf' ht (fun i =>
      s * (change p A B (U i) (V i))⁺.trace +
      s*e i*(2*‖U i‖+e i)/p + s*f i*(2*‖V i‖+f i)/p) := by
  intro e f
  apply Finset.le_inf'
  intro i hi
  exact paired hS hs0 hs hp A B M N (U i) (V i)
    (residual_error hμ hH hm (hu i hi) fitM)
    (residual_error hν hK hn (hv i hi) fitN)

end
end GaussianComparison.Quant.Refit
