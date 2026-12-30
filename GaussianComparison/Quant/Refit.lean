import Mathlib

/-! Covariance bounds for the change of a regression contrast. -/
namespace GaussianComparison.Quant.Refit
open Matrix
open scoped MatrixOrder
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
open scoped Matrix.Norms.L2Operator

theorem trace_nonneg {A B : Matrix ι ι ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ (A*B).trace := by
  have h := (ha.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt B)).trace_nonneg
  rw [← Matrix.star_eq_conjTranspose, (CFC.sqrt_nonneg B).isSelfAdjoint.star_eq,
    trace_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self _ hb, trace_mul_comm] at h
  exact h

theorem support {S G : Matrix ι ι ℝ} {s : ℝ} (hS : 0 ≤ S)
    (hs : S ≤ s • (1 : Matrix ι ι ℝ)) (hg : IsSelfAdjoint G) :
    (S*G).trace ≤ s * G⁺.trace := by
  have h := trace_nonneg (sub_nonneg.mpr hs) (CFC.posPart_nonneg G)
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul] at h
  nth_rw 1 [← CFC.posPart_sub_negPart G hg]
  rw [Matrix.mul_sub, trace_sub]
  linarith [trace_nonneg hS (CFC.negPart_nonneg G)]

private theorem gap {S : Matrix ι ι ℝ} {s : ℝ} (hS : 0 ≤ S)
    (hs : S ≤ s • (1 : Matrix ι ι ℝ)) :
    0 ≤ S * (s • (1 : Matrix ι ι ℝ) - S) := by
  apply Commute.mul_nonneg hS (sub_nonneg.mpr hs)
  show S * _ = _ * S
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul]
end

open scoped Matrix.Norms.Frobenius

theorem frob (A : Matrix ι ι ℝ) : ‖A‖^2 = (A*Aᵀ).trace := by
  simpa using frobenius_norm_sq_eq_trace A

theorem cs (A B : Matrix ι ι ℝ) : -(A*Bᵀ).trace ≤ ‖A‖*‖B‖ := by
  by_cases ha : A = 0
  · simp [ha]
  by_cases hb : B = 0
  · simp [hb]
  have h := sq_nonneg ‖‖B‖ • A + ‖A‖ • B‖
  have hc : (B*Aᵀ).trace = (A*Bᵀ).trace := by rw [← trace_transpose, transpose_mul, transpose_transpose]
  rw [frob] at h
  simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, hc, ← frob] at h
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb))
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem symm {S : Matrix ι ι ℝ} (hS : 0 ≤ S) : Sᵀ = S := by
  simpa using hS.posSemidef.isHermitian.eq

theorem centred_norm {S : Matrix ι ι ℝ} {s : ℝ} (hS : 0 ≤ S) (hs0 : 0 ≤ s)
    (hs : S ≤ s • (1 : Matrix ι ι ℝ)) (N : Matrix ι ι ℝ) :
    ‖S*N + S*N - s • N‖ ≤ s*‖N‖ := by
  have h := ((gap hS hs).posSemidef.conjTranspose_mul_mul_same N).trace_nonneg
  simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul,
    Matrix.mul_assoc] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, frob, frob, trace_mul_comm, trace_mul_comm N]
  simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, symm hS,
    Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
    Matrix.smul_mul, trace_sub, trace_add, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  linarith

variable [LinearOrder ι]

def lower : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun A := Matrix.of fun i j => if j < i then A i j else 0
  map_add' A B := by ext; simp; split <;> simp
  map_smul' c A := by ext; simp

omit [DecidableEq ι] in
theorem project (N E : Matrix ι ι ℝ) (he : lower E = E) :
    (N*Eᵀ).trace = (lower N * Eᵀ).trace := by
  nth_rw 1 2 [← he]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, lower,
    LinearMap.coe_mk, AddHom.coe_mk, of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split <;> simp

/-- A unit lower triangular residual factor satisfying all suffix equations. -/
def Normal (S M : Matrix ι ι ℝ) (l : ℝ) :=
  lower M = M - 1 ∧ lower (S*M) + l • lower M = 0

theorem equation (S T A B A' B' : Matrix ι ι ℝ) (a b : ℝ)
    (ha : Normal S A a) (hb : Normal S B b)
    (ha' : Normal T A' a) (hb' : Normal T B' b) :
    let U := A'-A
    let V := B-A
    let C := B'-A'-V
    lower C = C ∧ lower (T*C) + b • C = (a-b) • U - lower ((T-S)*V) := by
  intro U V C
  have hc : lower C = C := by
    simp only [C,V,map_sub,ha.1,hb.1,ha'.1,hb'.1]
    abel
  refine ⟨hc, ?_⟩
  have hA := eq_neg_of_add_eq_zero_left ha.2
  have hB := eq_neg_of_add_eq_zero_left hb.2
  have hA' := eq_neg_of_add_eq_zero_left ha'.2
  have hB' := eq_neg_of_add_eq_zero_left hb'.2
  simp only [C,U,V,Matrix.mul_sub, Matrix.sub_mul,map_sub,hA,hB,hA',hB',
    ha.1,hb.1,ha'.1,hb'.1,sub_smul,smul_sub]
  abel

theorem allowance {S : Matrix ι ι ℝ} {s e : ℝ} (hS : 0 ≤ S) (hs0 : 0 ≤ s)
    (hs : S ≤ s • (1 : Matrix ι ι ℝ)) (N E : Matrix ι ι ℝ)
    (he : lower E = E) (herr : ‖E‖ ≤ e) :
    (S*(N*Nᵀ)).trace - (S*((N+E)*(N+E)ᵀ)).trace ≤
      s*e*(‖N‖+‖lower N‖) := by
  have hc := (cs (S*N+S*N-s • N) E).trans
    (mul_le_mul (centred_norm hS hs0 hs N) herr (norm_nonneg _) (by positivity))
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, trace_sub, trace_add,
    trace_smul, smul_eq_mul, project N E he] at hc
  have hd := mul_le_mul_of_nonneg_left
    ((cs (lower N) E).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _))) hs0
  have hpos := trace_nonneg hS (B := E*Eᵀ)
    (by simpa using (posSemidef_self_mul_conjTranspose E).nonneg)
  have heq : (S*E*Nᵀ).trace = (S*N*Eᵀ).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, symm hS,
      ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc,
    trace_add, heq] at *
  linarith


def contrast (p : ℝ) (A B : Matrix ι ι ℝ) := p⁻¹ • (A*Aᵀ-B*Bᵀ)

/-- Both inequalities for the measured and the worst-case covariance.
A and B denote the original residual factors. A' and B' denote their refits. -/
theorem direct {S : Matrix ι ι ℝ} {p s e : ℝ} (hS : 0 ≤ S) (hs0 : 0 ≤ s)
    (hs : S ≤ s • (1 : Matrix ι ι ℝ)) (hp : 0 < p)
    (A B A' B' approx : Matrix ι ι ℝ) (hC : lower (B'-A'-(B-A)) = B'-A'-(B-A))
    (ha : lower approx = approx) (herr : ‖B'-A'-(B-A)-approx‖ ≤ e) :
    let N := B+(A'-A)+approx
    let G := contrast p A' B' - contrast p A B
    let Gbar := contrast p A' N - contrast p A B
    let error := s*e/p*(‖N‖+‖lower N‖)
    (S*G).trace ≤ (S*Gbar).trace + error ∧
    (S*Gbar).trace + error ≤ s*Gbar⁺.trace + error := by
  intro N G Gbar error
  have hg : IsSelfAdjoint Gbar := by
    change Gbarᴴ = Gbar
    simp [Gbar, contrast]
  refine ⟨?_, add_le_add_left (support hS hs hg) _⟩
  have h := allowance hS hs0 hs N _ (by rw [map_sub, hC, ha]) herr
  rw [show N+(B'-A'-(B-A)-approx) = B' by unfold N; abel] at h
  simp only [G,Gbar,contrast,Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
    smul_eq_mul, error, div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)]

end
end GaussianComparison.Quant.Refit
