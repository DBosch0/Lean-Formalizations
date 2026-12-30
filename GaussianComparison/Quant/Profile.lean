import GaussianComparison.Quant.BlockData

/-! The finite profiles in the eigenbasis of the fitting matrix. -/
namespace GaussianComparison.Quant.Profile
open Matrix BlockData Finset
noncomputable section

structure Data (a h v : ℝ) where
  P : Type
  [fin : Fintype P]
  [ne : Nonempty P]
  l : P → ℝ
  T : Matrix P P ℝ
  w : P → ℝ
  pos : 0 < a
  low : ∀ i, a ≤ l i
  high : ∀ i, l i ≤ h
  sym : Tᵀ = T
  bound : ∀ x, 0 ≤ bil T x x ∧ bil T x x ≤ h*∑ i, x i^2
  norm : avg (fun i => w i^2) = 1
  var : v ≤ spec l (fun x => x^2) - (spec l id)^2

attribute [instance] Data.fin Data.ne
variable {a h v : ℝ} (A : Data a h v)

def dim := Fintype.card A.P

include A in
theorem positive : 0 < h := by
  obtain ⟨i⟩ := A.ne
  exact A.pos.trans_le ((A.low i).trans (A.high i))

theorem diag (i : A.P) : A.T i i ∈ Set.Icc 0 h := by
  classical
  simpa [bil,Pi.single_apply,ite_pow] using A.bound (Pi.single i 1)

theorem trace_bound {z : ℝ} (hz : 0 ≤ z) : J A.l A.T z ∈ Set.Icc 0 (h/a) := by
  have hd : (0:ℝ) < Fintype.card A.P := by positivity
  have hp (i) := A.pos.trans_le (A.low i)
  unfold BlockData.J avg
  refine ⟨div_nonneg (sum_nonneg fun i _ => div_nonneg (diag A i).1
    (add_nonneg (hp i).le hz)) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  calc
    _ ≤ ∑ _ : A.P, h/a := sum_le_sum fun i _ => div_le_div₀ (positive A).le (diag A i).2
      A.pos ((A.low i).trans (le_add_of_nonneg_right hz))
    _ = _ := by simp [mul_comm]

theorem energy : ∑ i, A.w i^2 = (Fintype.card A.P:ℝ) := by
  have h1 := A.norm
  rw [avg,div_eq_iff (by positivity),one_mul] at h1
  exact h1

theorem fit_bound {z : ℝ} (hz : 0 ≤ z) : L A.l A.w z ∈ Set.Icc 0 h := by
  have hd : (0:ℝ) < Fintype.card A.P := by positivity
  have hp (i) := A.pos.trans_le (A.low i)
  unfold L avg
  refine ⟨div_nonneg (sum_nonneg fun i _ => by have := hp i; positivity) hd.le,
    (div_le_iff₀ hd).mpr ?_⟩
  rw [mul_comm,← energy A,Finset.sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine le_trans ?_ (A.high i)
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg (hp i) hz)]
  nlinarith [sq_nonneg (A.l i)]

theorem bil_bound (x y : A.P → ℝ) :
    2*|bil A.T x y| ≤ h*((∑ i, x i^2) + ∑ i, y i^2) := by
  have he : bil A.T y x = bil A.T x y := by
    unfold bil
    simpa only [A.sym] using dotProduct_transpose_mulVec A.T y x
  have h1 := (A.bound (x+y)).1
  have h2 := (A.bound (x-y)).1
  simp only [bil,mulVec_add,mulVec_sub,dotProduct_add,dotProduct_sub,add_dotProduct,
    sub_dotProduct] at h1 h2
  unfold bil at he ⊢
  have hx := (A.bound x).2
  have hy := (A.bound y).2
  unfold bil at hx hy
  rcases le_total 0 (x ⬝ᵥ A.T *ᵥ y) with hr|hr
  · rw [abs_of_nonneg hr]; linarith
  rw [abs_of_nonpos hr]; linarith

theorem err_bound {z : ℝ} (hz : 0 ≤ z) :
    ∑ i, err A.l A.w z i ^ 2 ≤ (Fintype.card A.P:ℝ) := by
  rw [← energy A]
  refine sum_le_sum fun i _ => ?_
  have hp := A.pos.trans_le (A.low i)
  have he : z/(A.l i+z) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [err,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) he)

theorem kernel_bound {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    |K A.l A.T A.w z t| ≤ h := by
  rw [K,abs_div,abs_of_pos (by positivity : (0:ℝ) < Fintype.card A.P),div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (add_le_add (err_bound A hz) (err_bound A ht))
    (positive A).le
  linarith [bil_bound A (err A.l A.w z) (err A.l A.w t)]
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

def mix (w : I → A.P → ℝ) (t : I → ℝ)
    (hw : ∀ i, avg (fun j => w i j ^ 2) = 1)
    (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) : Data a h v where
  P := A.P × I
  l := lift I A.l
  T := test I A.T
  w := target w t
  pos := A.pos
  low := fun i => A.low i.1
  high := fun i => A.high i.1
  sym := BlockData.symmetric A.T A.sym
  bound := bounds A.T A.bound
  norm := normal w t ht hs hw
  var := by rw [law,law]; exact A.var

def copies (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] : Data a h v :=
  mix A (fun _ : I => A.w) (fun _ => (Fintype.card I:ℝ)⁻¹)
    (fun _ => A.norm) (fun _ => by positivity) (by simp)

theorem large (n : ℕ) : n ≤ dim (copies A (Fin (n+1))) := by
  change n ≤ Fintype.card (A.P × Fin (n+1))
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.le_succ _).trans (le_mul_of_one_le_left (Nat.zero_le _) Fintype.card_pos)

theorem copy_eq (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (z y : ℝ) :
    let B := copies A I
    (∀ g, spec B.l g = spec A.l g) ∧ BlockData.J B.l B.T z = BlockData.J A.l A.T z ∧
    L B.l B.w z = L A.l A.w z ∧ K B.l B.T B.w z y = K A.l A.T A.w z y := by
  intro B
  have hw : B.w = lift I A.w := repeat_target A.w
  refine ⟨law A.l, test_trace A.l A.T z,?_⟩
  rw [hw]
  exact repeat_data A.l A.T A.w z y

end
end GaussianComparison.Quant.Profile
