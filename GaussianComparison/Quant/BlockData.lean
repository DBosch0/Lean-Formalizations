import GaussianComparison.Quant.Pooling

/-! Diagonal copies in the fitting eigenbasis. No commutation of the test
matrix with the fitting matrix is needed. -/
namespace GaussianComparison.Quant.BlockData
open Matrix Finset
noncomputable section
variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq I]
    (l : P → ℝ) (T : Matrix P P ℝ) (w : I → P → ℝ) (t : I → ℝ)

def avg (x : P → ℝ) := (∑ i, x i) / Fintype.card P
def lift (I : Type*) (x : P → ℝ) (i : P × I) := x i.1
def target (s : P × I) := Real.sqrt (Fintype.card I * t s.2) * w s.2 s.1
def test (I : Type*) [DecidableEq I] (T : Matrix P P ℝ) := blockDiagonal (fun _ : I => T)

def bil (x y : P → ℝ) := x ⬝ᵥ (T *ᵥ y)
def spec (g : ℝ → ℝ) := avg fun i => g (l i)
def J (z : ℝ) := avg fun i => T i i / (l i+z)
def L (v : P → ℝ) (z : ℝ) := avg fun i => v i^2 * (z*l i/(l i+z))
def err (v : P → ℝ) (z : ℝ) := fun i => z/(l i+z)*v i
def K (v : P → ℝ) (z y : ℝ) := bil T (err l v z) (err l v y) / Fintype.card P

omit [DecidableEq I] in
theorem average [Nonempty I] (x : P → ℝ) : avg (lift I x) = avg x := by
  simp [avg,lift,Fintype.sum_prod_type,Fintype.card_prod,← Finset.mul_sum]
  have hp : (Fintype.card I:ℝ) ≠ 0 := by positivity
  field_simp

omit [DecidableEq I] in
theorem law [Nonempty I] (g : ℝ → ℝ) : spec (lift I l) g = spec l g :=
  average (I:=I) (fun i => g (l i))

theorem test_trace [Nonempty I] (z : ℝ) : J (lift I l) (test I T) z = J l T z := by
  convert average (I:=I) (fun i => T i i/(l i+z)) using 1
  simp [J,lift,test,blockDiagonal]
  all_goals rfl

theorem blocks (x y : P × I → ℝ) :
    bil (test I T) x y = ∑ i, bil T (fun j => x (j,i)) (fun j => y (j,i)) := by
  simp only [bil,dotProduct,mulVec,Fintype.sum_prod_type,test,blockDiagonal,of_apply]
  rw [sum_comm]
  simp [ite_mul]

theorem bounds {H : ℝ} (hb : ∀ x, 0 ≤ bil T x x ∧ bil T x x ≤ H*∑ j, x j^2)
    (x : P × I → ℝ) :
    0 ≤ bil (test I T) x x ∧ bil (test I T) x x ≤ H*∑ j, x j^2 := by
  rw [blocks,Fintype.sum_prod_type,Finset.sum_comm (s:=univ (α:=P)) (t:=univ (α:=I)),mul_sum]
  exact ⟨sum_nonneg (fun _ _ => (hb _).1),sum_le_sum (fun _ _ => (hb _).2)⟩

omit [DecidableEq I] in
theorem weighted [Nonempty I] (ht : ∀ i, 0 ≤ t i) (c : P → ℝ) :
    avg (fun j => target w t j ^ 2 * lift I c j) =
      ∑ i, t i * avg (fun j => w i j ^ 2 * c j) := by
  unfold avg
  rw [Fintype.sum_prod_type,sum_comm,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [target,lift,mul_pow,Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (ht i)),
    mul_assoc,← Finset.mul_sum,Fintype.card_prod,Nat.cast_mul]
  have hp : (Fintype.card I:ℝ) ≠ 0 := by positivity
  rw [mul_comm (Fintype.card P:ℝ),mul_div_mul_left _ _ hp,mul_div_assoc]

omit [DecidableEq I] in
theorem normal [Nonempty I] (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1)
    (hw : ∀ i, avg (fun j => w i j ^ 2) = 1) :
    avg (fun j => target w t j ^ 2) = 1 := by
  simpa [lift,hw,hs] using weighted w t ht (fun _ => 1)

omit [DecidableEq I] in
theorem fit [Nonempty I] (ht : ∀ i, 0 ≤ t i) (z : ℝ) :
    L (lift I l) (target w t) z = ∑ i, t i * L l (w i) z :=
  weighted w t ht (fun i => z*l i/(l i+z))

theorem kernel [Nonempty I] (ht : ∀ i, 0 ≤ t i) (z y : ℝ) :
    K (lift I l) (test I T) (target w t) z y = ∑ i, t i * K l T (w i) z y := by
  unfold K
  rw [blocks,sum_div]
  refine sum_congr rfl fun i _ => ?_
  have he (s : ℝ) : (fun j => err (lift I l) (target w t) s (j,i)) =
      Real.sqrt (Fintype.card I * t i) • err l (w i) s := by
    ext j
    simp [err,target,lift]
    ring
  rw [he,he,bil,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (ht i)),
    Fintype.card_prod,Nat.cast_mul,mul_comm (Fintype.card P:ℝ),mul_assoc,
    mul_div_mul_left _ _ (by positivity),mul_div_assoc]
  rfl

omit [Fintype I] [Fintype P] in
theorem symmetric (hs : Tᵀ = T) : (test I T)ᵀ = test I T := by
  ext ⟨i,j⟩ ⟨k,s⟩
  have he : T k i = T i k := congrArg (fun A : Matrix P P ℝ => A i k) hs
  simp [test,blockDiagonal,he,eq_comm]

omit [Fintype P] [DecidableEq I] in
theorem repeat_target [Nonempty I] (x : P → ℝ) :
    target (fun _ : I => x) (fun _ => (Fintype.card I:ℝ)⁻¹) = lift I x := by
  ext i
  simp [target,lift]

theorem repeat_data [Nonempty I] (x : P → ℝ) (z y : ℝ) :
    L (lift I l) (lift I x) z = L l x z ∧
    K (lift I l) (test I T) (lift I x) z y = K l T x z y := by
  have hp : (Fintype.card I:ℝ) ≠ 0 := by positivity
  have ht : ∀ _ : I, 0 ≤ (Fintype.card I:ℝ)⁻¹ := fun _ => by positivity
  rw [← repeat_target (I:=I) x,fit _ _ _ ht,kernel _ _ _ _ ht]
  simp [hp]

end
end GaussianComparison.Quant.BlockData
