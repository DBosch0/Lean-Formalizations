import Mathlib

/-! Pooled initial data from spectral projectors, including the null space. -/
namespace GaussianComparison.Quant.Initial
open Matrix
noncomputable section
variable {p r o b : Type*} [Fintype p] [DecidableEq p] [Fintype r] [Fintype o] [Fintype b]

def pair (A B : Matrix o b ℝ) := (Aᵀ * B).trace

theorem resolvent (H : Matrix p p ℝ) (P : r → Matrix p p ℝ) (a : r → ℝ)
    (hI : ∑ i, P i = 1) (he : ∀ i, H * P i = a i • P i)
    {z : ℝ} (hz : ∀ i, a i + z ≠ 0) :
    (H + z • (1 : Matrix p p ℝ))⁻¹ = ∑ i, (a i + z)⁻¹ • P i := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_sum]
  refine Eq.trans ?_ hI
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.add_mul, he, Matrix.smul_mul, Matrix.one_mul, ← add_smul,
    smul_smul, inv_mul_cancel₀ (hz i), one_smul]

omit [DecidableEq p] in
private theorem energies (P : Matrix p p ℝ) (Y : Matrix o p ℝ) (W : Matrix p b ℝ)
    (hs : Pᵀ = P) (hp : P*P = P) :
    (Yᵀ * Y * P).trace = pair (Y*P) (Y*P) ∧ (Wᵀ * P * W).trace = pair (P*W) (P*W) := by
  unfold pair
  rw [transpose_mul, transpose_mul, hs, ← Matrix.mul_assoc (Wᵀ*P), Matrix.mul_assoc Wᵀ P P, hp]
  constructor
  · rw [Matrix.mul_assoc P, trace_mul_comm P, Matrix.mul_assoc Yᵀ, Matrix.mul_assoc Yᵀ, Matrix.mul_assoc Y, hp]
  · rfl

theorem initialise (H : Matrix p p ℝ) (P : r → Matrix p p ℝ) (a : r → ℝ)
    (hI : ∑ i, P i = 1) (he : ∀ i, H * P i = a i • P i)
    (hs : ∀ i, (P i)ᵀ = P i) (hp : ∀ i, P i*P i = P i)
    (Y : Matrix o p ℝ) (W : Matrix p b ℝ) {z y : ℝ}
    (hz : ∀ i, a i + z ≠ 0) (hy : ∀ i, a i + y ≠ 0) :
    let D := fun t => (H + t • (1 : Matrix p p ℝ))⁻¹
    let E := fun t => t • (Y * D t * W)
    let h := fun i => pair (P i*W) (P i*W)
    let C := fun i j => pair (Y*P i*W) (Y*P j*W)
    pair W W = ∑ i, h i ∧
    (D z).trace = ∑ i, (P i).trace / (a i+z) ∧
    (Yᵀ*Y*D z).trace = ∑ i, pair (Y*P i) (Y*P i) / (a i+z) ∧
    (Wᵀ * (H*D z) * W).trace = ∑ i, h i*a i/(a i+z) ∧
    pair (E z) (E y) = ∑ i, ∑ j, (z/(a i+z)) * C i j * (y/(a j+y)) := by
  intro D E h C
  have en (i : r) := energies (P i) Y W (hs i) (hp i)
  have dh (i : r) : (Wᵀ * P i * W).trace = h i := (en i).2
  have expz : D z = _ := resolvent H P a hI he hz
  have expy : D y = _ := resolvent H P a hI he hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [← dh, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hI, Matrix.mul_one]
    rfl
  · simp only [expz, trace_sum, trace_smul, smul_eq_mul, div_eq_inv_mul]
  · simp only [expz, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
      div_eq_inv_mul, fun i => (en i).1]
  · simp only [expz, Matrix.mul_sum, Matrix.mul_smul, he, Matrix.sum_mul, Matrix.smul_mul,
      trace_sum, trace_smul, smul_eq_mul, dh]
    exact Finset.sum_congr rfl fun i _ => by ring
  · unfold E pair C
    simp only [expz, expy, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      transpose_smul, transpose_sum, trace_smul, trace_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold pair
    ring

def project (u : r → p → ℝ) : Option r → Matrix p p ℝ
  | none => 1 - ∑ i, vecMulVec (u i) (u i)
  | some i => vecMulVec (u i) (u i)

def value (σ : r → ℝ) (l : ℝ) : Option r → ℝ
  | none => l
  | some i => σ i + l

/-- In full rank the extra projector is zero and contributes nothing. -/
theorem complete [DecidableEq r] (u : r → p → ℝ) (σ : r → ℝ) (l : ℝ)
    (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) :
    let H := (∑ i, σ i • vecMulVec (u i) (u i)) + l • (1 : Matrix p p ℝ)
    let P := project u
    (∑ i, P i) = 1 ∧ (∀ i, H * P i = value σ l i • P i) ∧
    (∀ i, (P i)ᵀ = P i) ∧ (∀ i, P i*P i = P i) := by
  intro H P
  let Q := fun i => vecMulVec (u i) (u i)
  have h (i j : r) : Q i * Q j = if i = j then Q j else 0 := by
    unfold Q
    rw [vecMulVec_mul_vecMulVec, hu]
    split
    · subst j
      simp
    · simp
  have hsum (i : r) : Q i * ∑ j, Q j = Q i := by simp [Matrix.mul_sum, h]
  have null (i : r) : Q i * P none = 0 := by
    change Q i * (1 - ∑ j, Q j) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, hsum, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_option]
    simp [P,project]
  · change ∀ i, ((∑ j, σ j • Q j) + l • (1 : Matrix p p ℝ)) * P i = _
    intro i
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sum_mul]
    cases i with
    | none => simp only [Matrix.smul_mul, null, smul_zero, Finset.sum_const_zero, zero_add, value]
    | some i =>
      change (∑ j, σ j • Q j * Q i) + l • Q i = (σ i + l) • Q i
      simp [h, smul_ite, add_smul]
  · rintro (_|i) <;> simp [P, project, transpose_sum]
  · rintro (_|i)
    · change (1 - ∑ j, Q j) * P none = P none
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul]
      simp [null]
    · exact (h i i).trans (by simp; rfl)

omit [DecidableEq p] in
theorem cross (u v : p → ℝ) (Y : Matrix o p ℝ) (W : Matrix p b ℝ) (F : Matrix o b ℝ) :
    let A := fun w => Y *ᵥ w
    let B := fun w => w ᵥ* W
    let D := fun w => Y * vecMulVec w w * W
    pair (D u) (D v) = (A u ⬝ᵥ A v) * (B u ⬝ᵥ B v) ∧
    pair (D u) F = (A u ᵥ* F) ⬝ᵥ B u := by
  intro A B D
  have he (w : p → ℝ) : D w = vecMulVec (A w) (B w) := by
    unfold D
    rw [mul_vecMulVec, vecMulVec_mul]
  rw [he, he]
  simp [pair, transpose_vecMulVec, vecMul_vecMulVec, vecMulVec_mul, trace_vecMulVec,
    dotProduct_comm]

omit [Fintype o] [Fintype b] in
theorem residual (u : r → p → ℝ) (Y : Matrix o p ℝ) (W : Matrix p b ℝ) :
    Y * project u none * W =
    Y * W - ∑ i, vecMulVec (Y *ᵥ u i) (u i ᵥ* W) := by
  simp [project, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
    mul_vecMulVec, vecMulVec_mul]


omit [DecidableEq p] in
theorem rank_one (u : p → ℝ) (hu : u ⬝ᵥ u = 1) (Y : Matrix o p ℝ) (W : Matrix p b ℝ) :
    let P := vecMulVec u u
    P.trace = 1 ∧ pair (Y*P) (Y*P) = (Y *ᵥ u) ⬝ᵥ (Y *ᵥ u) ∧
      pair (P*W) (P*W) = (u ᵥ* W) ⬝ᵥ (u ᵥ* W) := by
  intro P
  unfold P
  rw [mul_vecMulVec, vecMulVec_mul]
  simp [pair, transpose_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec, hu]

theorem remaining (P : Option r → Matrix p p ℝ)
    (hI : ∑ i, P i = 1) (hs : ∀ i, (P i)ᵀ = P i) (hp : ∀ i, P i*P i = P i)
    (Y : Matrix o p ℝ) (W : Matrix p b ℝ) :
    (P none).trace = (Fintype.card p : ℝ) - ∑ i, (P (some i)).trace ∧
    pair (Y*P none) (Y*P none) =
      pair Y Y - ∑ i, pair (Y*P (some i)) (Y*P (some i)) ∧
    pair (P none*W) (P none*W) =
      pair W W - ∑ i, pair (P (some i)*W) (P (some i)*W) := by
  have en (i : Option r) := energies (P i) Y W (hs i) (hp i)
  rw [Fintype.sum_option] at hI
  simp_rw [← (fun i => (en i).1), ← (fun i => (en i).2)]
  refine ⟨?_, ?_, ?_⟩ <;> rw [eq_sub_iff_add_eq] <;>
    simp only [← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← trace_add,
      ← Matrix.add_mul, ← Matrix.mul_add, hI, Matrix.mul_one, trace_one, pair]

/-- Dense arithmetic counts with the thin SVD charged separately.
The units for each matrix product are multiply-adds. -/
theorem cost (p m r l b K svd : ℕ) (hr : r ≤ m) (hm : m ≤ p) (hm0 : 0 < m)
    (hsvd : svd ≤ K*p*m^2) :
    svd + p*r*(l+b) + p*l*b + r^2*(l+b) + 2*r*l*b + p*(l+b) + l*b + r*b + r^2 ≤
      (K+5)*(p*m^2 + p*m*(l+b) + p*l*b) ∧
    p*(m+l+b) + p*r + r*(l+b) + l*b + r^2 ≤ 3*(p*(m+l+b)+l*b) := by
  have hrp := hr.trans hm
  have h1 : p*r*(l+b) ≤ p*m*(l+b) := by gcongr
  have h2 : r^2 ≤ p*m := by rw [sq]; gcongr
  have h3 : r^2*(l+b) ≤ p*m*(l+b) := by gcongr
  have h4 : 2*r*l*b ≤ 2*p*l*b := by gcongr
  have h5 : p*r ≤ p*m := by gcongr
  have h6 : r*(l+b) ≤ p*(l+b) := by gcongr
  have h7 : p*(l+b) ≤ p*m*(l+b) := by gcongr; exact le_mul_of_one_le_right (Nat.zero_le _) hm0
  have h8 : l*b ≤ p*l*b := by rw [mul_assoc]; exact le_mul_of_one_le_left (Nat.zero_le _) (hm0.trans_le hm)
  have h9 : r*b ≤ p*(l+b) := by gcongr; omega
  have h10 : p*m ≤ p*m^2 := by rw [sq]; gcongr; exact le_mul_of_one_le_right (Nat.zero_le _) hm0
  constructor <;> nlinarith [Nat.zero_le (K*(p*m*(l+b)+p*l*b)), Nat.zero_le (p*m*(l+b)), Nat.zero_le (p*l*b), Nat.zero_le (p*m^2)]

end
end GaussianComparison.Quant.Initial
