import GaussianComparison.Quant.Correction

/-! Deterministic alternatives in the one-split comparison. -/
namespace GaussianComparison.Quant.Refit
open Matrix
open scoped MatrixOrder
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section
open scoped Matrix.Norms.L2Operator

theorem op_le (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : Aᵀ*A ≤ c^2 • (1 : Matrix ι ι ℝ)) : op A ≤ c := by
  rw [op, l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have hx := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (x : ι → ℝ)
  rw [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_mulVec, vecMul_transpose, sub_nonneg] at hx
  change ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ x)‖ ≤ c * ‖x‖
  apply le_of_sq_le_sq _ (by positivity)
  simpa [PiLp.norm_sq_eq_of_L2, dotProduct, mul_pow, sq_abs, Real.norm_eq_abs, ← sq] using hx

private theorem bound_swap (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : Aᵀ*A ≤ c • (1 : Matrix ι ι ℝ)) : A*Aᵀ ≤ c • (1 : Matrix ι ι ℝ) := by
  have ha := op_le A (Real.sqrt_nonneg c) (by rw [Real.sq_sqrt hc]; exact h)
  have hb : op Aᵀ ≤ Real.sqrt c := by simpa [op,l2_opNorm_conjTranspose] using
    (show ‖Aᴴ‖ ≤ Real.sqrt c by rw [l2_opNorm_conjTranspose]; exact ha)
  have hsq : op Aᵀ ^ 2 ≤ c := (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
    (Real.sq_sqrt hc)
  have hh := op_bound Aᵀ
  rw [transpose_transpose] at hh
  exact hh.trans (smul_le_smul_of_nonneg_right hsq zero_le_one)

end

theorem pivot {M H : Matrix ι ι ℝ} {c : ℝ} (hm : UnitLower M)
    (hH : 0 ≤ H) (fit : lower (H*M) = 0) (hc : ∀ i, H i i ≤ c) :
    Mᵀ*H*M ≤ c • (1 : Matrix ι ι ℝ) := by
  obtain ⟨ht,hd,_⟩ := triangular hm
  have hT : Mᵀ.IsUpperTriangular := fun _ _ h => ht h
  have hB := (upper_iff _).mpr fit
  let P := Mᵀ*H*M
  have hu : P.IsUpperTriangular := by unfold P; rw [Matrix.mul_assoc]; exact hT.mul hB
  have h : Hᵀ = H := by simpa using hH.posSemidef.isHermitian.eq
  have hs : Pᵀ = P := by simp [P,transpose_mul,h,Matrix.mul_assoc]
  have he (i : ι) : P i i = (H*M) i i := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [transpose_apply, hd, one_mul]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hj | hj
      · exact mul_eq_zero_of_left (hT hj) _
      · exact mul_eq_zero_of_right _ (hB hj)
    · simp
  have bound (i : ι) : P i i ≤ c := by
    have h0 := (hH.posSemidef.conjTranspose_mul_mul_same (M-1)).diag_nonneg (i := i)
    have h1 : (Mᵀ*H) i i = (H*M) i i := by
      have h' : (Mᵀ*H)ᵀ = H*M := by rw [transpose_mul, h, transpose_transpose]
      exact congrArg (fun B => B i i) h'
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, h1] at h0
    unfold P at *
    linarith [he i, hc i]
  have diagP : c • (1 : Matrix ι ι ℝ) - P = diagonal (fun i => c-P i i) := by
    ext i j
    rcases lt_trichotomy i j with hij | hij | hij
    · have hz : P i j = 0 := by rw [← hs]; exact hu hij
      simp [hij.ne,hz]
    · subst j; simp
    · simp [hij.ne', show P i j = 0 from hu hij]
  change c • (1 : Matrix ι ι ℝ) - P |>.PosSemidef
  rw [diagP, posSemidef_diagonal_iff]
  exact fun i => sub_nonneg.mpr (bound i)

theorem ridge_bound {M H : Matrix ι ι ℝ} {l k l₀ : ℝ}
    (hl₀ : 0 < l₀) (hl : l₀ ≤ l) (hk : 0 ≤ k)
    (hm : UnitLower M) (hH : l • (1 : Matrix ι ι ℝ) ≤ H)
    (fit : lower (H*M) = 0) (hc : ∀ i, H i i ≤ k+l) :
    M*Mᵀ ≤ (1+k/l₀) • (1 : Matrix ι ι ℝ) := by
  have h : 0 < l := hl₀.trans_le hl
  have ha : 0 ≤ H := le_trans (smul_nonneg h.le zero_le_one) hH
  have h1 := ((sub_nonneg.mpr hH).posSemidef.conjTranspose_mul_mul_same M).nonneg
  simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sub_nonneg] at h1
  have h2 := h1.trans (pivot hm ha fit hc)
  apply bound_swap M (by positivity)
  have h3 := smul_le_smul_of_nonneg_left h2 (inv_nonneg.mpr h.le)
  rw [smul_smul, inv_mul_cancel₀ h.ne', one_smul, smul_smul] at h3
  refine h3.trans (smul_le_smul_of_nonneg_right ?_ zero_le_one)
  rw [mul_add, inv_mul_cancel₀ h.ne', add_comm, ← div_eq_inv_mul]
  gcongr

section
open scoped Matrix.Norms.L2Operator
private theorem square {D : Matrix ι ι ℝ} {c : ℝ}
    (hd : Dᵀ = D) (hu : D ≤ c • (1 : Matrix ι ι ℝ))
    (hl : -D ≤ c • (1 : Matrix ι ι ℝ)) :
    Dᵀ*D ≤ c^2 • (1 : Matrix ι ι ℝ) := by
  have h := Commute.mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)
    (by show _ * _ = _ * _
        simp only [sub_neg_eq_add, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
          Matrix.smul_mul,Matrix.mul_smul, Matrix.mul_one,Matrix.one_mul,smul_add,smul_sub]
        abel)
  simp only [sub_neg_eq_add, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul] at h
  rw [hd, sq]
  exact sub_nonneg.mp (by convert h using 1; abel)
end

open scoped Matrix.Norms.Frobenius

theorem contrast_norm {A B : Matrix ι ι ℝ} {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (ha : A*Aᵀ ≤ c • (1 : Matrix ι ι ℝ)) (hb : B*Bᵀ ≤ c • (1 : Matrix ι ι ℝ)) :
    op (contrast p A B) ≤ c/p ∧
      ‖contrast p A B‖ ≤ Real.sqrt (Fintype.card ι) * (c/p) := by
  have ps (M : Matrix ι ι ℝ) : 0 ≤ M*Mᵀ := by
    simpa using (posSemidef_self_mul_conjTranspose M).nonneg
  have bound (M N : Matrix ι ι ℝ) (hm : M*Mᵀ ≤ c • (1 : Matrix ι ι ℝ)) :
      contrast p M N ≤ (c/p) • (1 : Matrix ι ι ℝ) := by
    rw [contrast, div_eq_inv_mul, ← smul_smul]
    exact smul_le_smul_of_nonneg_left ((sub_le_self _ (ps N)).trans hm) (by positivity)
  have h := square (D := contrast p A B) (by simp [contrast,transpose_mul])
    (bound A B ha) (by rw [show -contrast p A B = contrast p B A by
      rw [contrast, contrast, ← smul_neg, neg_sub]]; exact bound B A hb)
  refine ⟨op_le _ (by positivity) h, ?_⟩
  have ht := (Matrix.le_iff.mp h).trace_nonneg
  rw [trace_sub, trace_smul, smul_eq_mul, trace_one, trace_mul_comm, ← frob] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

theorem radius {A B : Matrix ι ι ℝ} {c s t f g : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hf : 0 < f) (hg : 0 < g)
    (ha : A*Aᵀ ≤ c • (1 : Matrix ι ι ℝ)) (hb : B*Bᵀ ≤ c • (1 : Matrix ι ι ℝ))
    {p : ℝ} (hp : 0 < p) (hd : (Fintype.card ι : ℝ) = p) :
    2*s*(‖contrast p A B‖*Real.sqrt (t/f) + op (contrast p A B)*t/g) ≤
      2*s*c*(Real.sqrt (t/(p*f)) + t/(p*g)) := by
  obtain ⟨hop,hfro⟩ := contrast_norm hp hc ha hb
  rw [hd] at hfro
  calc
    _ ≤ 2*s*(Real.sqrt p*(c/p)*Real.sqrt (t/f) + c/p*t/g) := by gcongr
    _ = _ := by
      rw [Real.sqrt_div ht, Real.sqrt_div ht, Real.sqrt_mul hp.le]
      have h := Real.sq_sqrt hp.le
      field_simp
      linear_combination s*c*Real.sqrt t*g*h

theorem split_ridge {S H K : Matrix ι ι ℝ} {s p a b : ℝ} (hS : 0 ≤ S)
    (hs0 : 0 ≤ s) (hs : S ≤ s • (1 : Matrix ι ι ℝ)) (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b) (hH : a • (1 : Matrix ι ι ℝ) ≤ H)
    (hK : b • (1 : Matrix ι ι ℝ) ≤ K)
    (A B M N : Matrix ι ι ℝ) (hA : UnitLower A) (hB : UnitLower B)
    (hm : UnitLower M) (hn : UnitLower N)
    (fitM : lower (H*M) = 0) (fitN : lower (K*N) = 0) :
    let d := ‖lower (H*A)‖/a
    let e := ‖lower (K*B)‖/b
    (S * change p A B M N).trace ≤ s*d*(2*‖A‖+d)/p + s*e*(2*‖B‖+e)/p := by
  have h := paired hS hs0 hs hp A B M N A B
    (residual_error ha hH hm hA fitM) (residual_error hb hK hn hB fitN)
  simpa [change] using h

end
end GaussianComparison.Quant.Refit
