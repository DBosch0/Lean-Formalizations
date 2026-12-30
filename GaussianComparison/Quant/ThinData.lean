import GaussianComparison.Quant.Initial

/-! A thin factorisation suffices. The cost after factorisation depends on the
number of supplied columns, even if some singular values vanish. -/
namespace GaussianComparison.Quant.ThinData
open Matrix Initial
noncomputable section
variable {p r m : Type*} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] [Fintype m]

omit [Fintype p] [DecidableEq p] in
theorem gram (L : Matrix m r ℝ) (U : Matrix p r ℝ) (s : r → ℝ) (h : Lᵀ*L = 1) :
    let X := L * diagonal s * Uᵀ
    Xᵀ*X = ∑ i, s i ^ 2 • vecMulVec (Uᵀ i) (Uᵀ i) := by
  intro X
  unfold X
  rw [transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,
    Matrix.mul_assoc,Matrix.mul_assoc (diagonal s),← Matrix.mul_assoc Lᵀ,← Matrix.mul_assoc Lᵀ,h,Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal s),diagonal_mul_diagonal]
  ext i j
  rw [Matrix.mul_apply]
  simp [Matrix.sum_apply,vecMulVec_apply,Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem full (u : r → p → ℝ) (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hr : Fintype.card r = Fintype.card p) : project u none = 0 := by
  obtain ⟨_,_,hs,hp⟩ := complete u (fun _ => 0) 0 hu
  let P := project u none
  have he : (Pᵀ*P).trace = 0 := by
    rw [show Pᵀ = P from hs none,show P*P=P from hp none]
    simp [P,project,trace_sub,trace_sum,trace_vecMulVec,hu,hr]
  have hh : ∑ i, ∑ j, (P j i)^2 = 0 := by
    simpa [Matrix.trace,Matrix.mul_apply,sq] using he
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (P j i)))).mp hh i (Finset.mem_univ _)
  change P i j = 0
  rw [show P i j = P j i from congrArg (fun A : Matrix p p ℝ => A j i) (hs none)]
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (P j i))).mp hi j (Finset.mem_univ _))

theorem rank_cost (p r l b : ℕ) (hr : r ≤ p) (hp : 0 < p) :
    p*r*(l+b) + p*l*b + r^2*(l+b) + 2*r*l*b + p*(l+b) + l*b + r*b + r^2 ≤
      4*(p*(r+1)*(l+b)+p*l*b+r^2) ∧
    p*r + r*(l+b) + l*b + r^2 ≤ 2*(p*(r+l+b)+l*b) := by
  have h1 : r^2*(l+b) ≤ p*r*(l+b) := by rw [sq]; gcongr
  have h2 : 2*r*l*b ≤ 2*p*l*b := by gcongr
  have h3 : r*b ≤ p*b := by gcongr
  have h4 : l*b ≤ p*l*b := by rw [mul_assoc]; exact le_mul_of_one_le_left (Nat.zero_le _) hp
  have h5 : r*(l+b) ≤ p*(l+b) := by gcongr
  have h6 : r^2 ≤ p*r := by rw [sq]; gcongr
  constructor <;> nlinarith [Nat.zero_le (p*r*(l+b)),Nat.zero_le (p*l),Nat.zero_le (p*b),
    Nat.zero_le (l*b),Nat.zero_le (r^2)]


theorem data {o b : Type*} [Fintype o] [Fintype b]
    (L : Matrix m r ℝ) (U : Matrix p r ℝ) (s : r → ℝ) (h : Lᵀ*L = 1)
    (hu : Uᵀ*U = 1) (Y : Matrix o p ℝ) (W : Matrix p b ℝ)
    {l z y : ℝ} (hl : 0 < l) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    let X := L * diagonal s * Uᵀ
    let H := Xᵀ*X + l • (1 : Matrix p p ℝ)
    let P := project Uᵀ
    let a := value (fun i => s i^2) l
    let D := fun t => (H + t • (1 : Matrix p p ℝ))⁻¹
    let E := fun t => t • (Y * D t * W)
    let w := fun i => pair (P i*W) (P i*W)
    let C := fun i j => pair (Y*P i*W) (Y*P j*W)
    pair W W = ∑ i, w i ∧
    (D z).trace = ∑ i, (P i).trace / (a i+z) ∧
    (Yᵀ*Y*D z).trace = ∑ i, pair (Y*P i) (Y*P i) / (a i+z) ∧
    (Wᵀ * (H*D z) * W).trace = ∑ i, w i*a i/(a i+z) ∧
    pair (E z) (E y) = ∑ i, ∑ j, (z/(a i+z)) * C i j * (y/(a j+y)) := by
  intro X H P a D E w C
  have hi (i j : r) : Uᵀ i ⬝ᵥ Uᵀ j = if i = j then 1 else 0 :=
    (congrArg (fun A : Matrix r r ℝ => A i j) hu).trans Matrix.one_apply
  obtain ⟨hI,he,hs,hp⟩ := complete Uᵀ (fun i => s i^2) l hi
  have he' (i : Option r) : H * P i = a i • P i := by
    unfold H X
    rw [gram L U s h]
    exact he i
  have ha (i : Option r) : 0 < a i := by
    cases i <;> simp only [a,value] <;> positivity
  exact initialise H P a hI he' hs hp Y W (fun i => (add_pos_of_pos_of_nonneg (ha i) hz).ne')
    (fun i => (add_pos_of_pos_of_nonneg (ha i) hy).ne')
end
end GaussianComparison.Quant.ThinData
