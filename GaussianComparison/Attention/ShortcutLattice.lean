import GaussianComparison.Attention.ShortcutComposite

/-! Paper VII, Appendix A. Integer lattice operations for the finite certificate. -/
namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

def gridScale : ℕ := 10^32
def gridBase : ℕ := 99999321833896778936561082076779
def gridUnit : ℝ := (gridScale:ℝ)⁻¹
def decodeGrid (m : ℕ) : ℝ := m*gridUnit
def gridMul (m n : ℕ) := m*n/gridScale

theorem grid_pos : 0 < (gridScale:ℝ) := by unfold gridScale; positivity

theorem unit_pos : 0 < gridUnit := inv_pos.mpr grid_pos

theorem grid_one : decodeGrid gridScale = 1 := mul_inv_cancel₀ grid_pos.ne'

theorem grid_range {m : ℕ} (h : m ≤ gridScale) :
    0 ≤ decodeGrid m ∧ decodeGrid m ≤ 1 := by
  have hp := unit_pos
  exact ⟨by unfold decodeGrid; positivity,
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (m:ℝ) ≤ gridScale) hp.le).trans_eq grid_one⟩

theorem grid_base_accuracy :
    |decodeGrid gridBase-exp (-1/384^2)| ≤ 2*gridUnit := by
  have he := exp_bound (x := -1/384^2) (by norm_num) (n := 8) (by norm_num)
  rw [abs_le] at he ⊢
  norm_num [Finset.sum_range_succ,Nat.factorial,decodeGrid,gridBase,gridUnit,gridScale] at he ⊢
  constructor <;> linarith

theorem grid_division (m : ℕ) {n : ℕ} (hn : 0 < n) :
    0 ≤ (m:ℝ)/n - ↑(m/n) ∧ (m:ℝ)/n - ↑(m/n) ≤ 1 := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have hu : (m:ℝ) < ↑(m/n)*(n:ℝ)+n := by exact_mod_cast Nat.lt_div_mul_add (a := m) hn
  constructor
  · rw [sub_nonneg,le_div_iff₀ h]
    exact_mod_cast Nat.div_mul_le_self m n
  · rw [sub_le_iff_le_add,div_le_iff₀ h]; linarith

theorem grid_mul_error (m n : ℕ) :
    |decodeGrid (gridMul m n)-decodeGrid m*decodeGrid n| ≤ gridUnit := by
  obtain ⟨h₁,h₂⟩ := grid_division (m*n) (n := gridScale) (by unfold gridScale; positivity)
  have h := mul_nonneg h₁ unit_pos.le
  have hu := mul_le_mul_of_nonneg_right h₂ unit_pos.le
  rw [abs_le]
  unfold gridMul decodeGrid
  unfold gridUnit at *
  push_cast at h hu
  simp only [div_eq_mul_inv] at h hu
  constructor <;> linarith [unit_pos]

theorem grid_mul_range {m n : ℕ} (hm : m ≤ gridScale) (hn : n ≤ gridScale) :
    gridMul m n ≤ gridScale := by
  have hp : 0 < gridScale := by unfold gridScale; positivity
  exact (Nat.div_le_div_right (Nat.mul_le_mul hm hn)).trans_eq (Nat.mul_div_cancel _ hp)

theorem grid_mul_stability {m n : ℕ} {x y : ℝ} (hm : m ≤ gridScale)
    (hy : |y| ≤ 1) :
    |decodeGrid (gridMul m n)-x*y| ≤
      gridUnit + |decodeGrid m-x| + |decodeGrid n-y| := by
  have hab := grid_range hm
  have hx : |decodeGrid m| ≤ 1 := by rw [abs_of_nonneg hab.1]; exact hab.2
  have h₁ := mul_le_mul_of_nonneg_right hx (abs_nonneg (decodeGrid n-y))
  have h₂ := mul_le_mul_of_nonneg_left hy (abs_nonneg (decodeGrid m-x))
  rw [← abs_mul,abs_le] at h₁ h₂
  have h₃ := abs_le.mp (grid_mul_error m n)
  rw [abs_le]
  constructor <;> linarith


def gridPow (a : ℕ) : ℕ → ℕ
  | 0 => gridScale
  | n+1 => gridMul (gridPow a n) a

theorem grid_pow_range {m : ℕ} (hm : m ≤ gridScale) (n : ℕ) :
    gridPow m n ≤ gridScale := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact grid_mul_range ih hm

theorem grid_pow_error {m : ℕ} (hm : m ≤ gridScale) {x δ : ℝ}
    (hx : |x| ≤ 1) (he : |decodeGrid m-x| ≤ δ) (n : ℕ) :
    |decodeGrid (gridPow m n)-x^n| ≤ n*(δ+gridUnit) := by
  induction n with
  | zero => simp [gridPow,grid_one]
  | succ n ih =>
    rw [gridPow,pow_succ,Nat.cast_succ]
    exact (grid_mul_stability (grid_pow_range hm n) hx).trans (by linarith)

def gridExp (m : ℕ) :=
  gridMul (gridPow (gridPow gridBase 1536) (m/1536)) (gridPow gridBase (m%1536))

theorem base_range : gridBase ≤ gridScale := by decide

theorem grid_exp_range (m : ℕ) : gridExp m ≤ gridScale :=
  grid_mul_range (grid_pow_range (grid_pow_range base_range _) _) (grid_pow_range base_range _)

theorem grid_exp_error (m : ℕ) :
    |decodeGrid (gridExp m) - exp (-(m:ℝ)/384^2)| ≤
      (1+4*(m:ℝ))*gridUnit := by
  let x := exp (-1/384^2)
  have h : |x| ≤ 1 := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (by norm_num)
  have hp (n : ℕ) : |x^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h
  have h₁ := grid_pow_error base_range h grid_base_accuracy
  have h₂ := grid_pow_error (grid_pow_range base_range 1536) (hp 1536) (h₁ 1536) (m/1536)
  have he : exp (-(m:ℝ)/384^2) = (x^1536)^(m/1536)*x^(m%1536) := by
    rw [← pow_mul,← pow_add,Nat.div_add_mod]
    unfold x
    rw [← exp_natCast_mul]
    congr 1
    ring
  rw [he]
  refine (grid_mul_stability (grid_pow_range (grid_pow_range base_range 1536) (m/1536))
    (hp (m%1536))).trans ?_
  have hs : (1536:ℝ)*↑(m/1536)+↑(m%1536) = m := by exact_mod_cast Nat.div_add_mod m 1536
  have hu := unit_pos
  push_cast at h₂
  linarith only [h₂,h₁ (m%1536),congrArg (fun t => t*gridUnit) hs,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (m/1536)) hu.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (m%1536)) hu.le]

theorem grid_exp_uniform {m : ℕ} (hm : m ≤ 2*1536^2) :
    |decodeGrid (gridExp m) - exp (-(m:ℝ)/384^2)| ≤ 10^(-24:ℤ) := by
  have hn : (m:ℝ) ≤ 2*1536^2 := by exact_mod_cast hm
  refine (grid_exp_error m).trans ?_
  norm_num [gridUnit,gridScale]
  linarith


def gridProb (m : ℕ) := gridScale^2/(gridScale+gridExp m)

theorem grid_prob_range (m : ℕ) : gridProb m ≤ gridScale := by
  have hp : 0 < gridScale := by unfold gridScale; positivity
  unfold gridProb
  rw [sq]
  exact (Nat.div_le_div_left (Nat.le_add_right _ _) hp).trans_eq (Nat.mul_div_cancel _ hp)

theorem grid_prob_error {m : ℕ} (hm : m ≤ 2*1536^2) :
    |decodeGrid (gridProb m)-sigmoid ((m:ℝ)/384^2)| ≤ 2*10^(-24:ℤ) := by
  have hs := grid_pos
  have hn : 0 < gridScale+gridExp m := by exact_mod_cast
    (show (0:ℝ) < gridScale+(gridExp m:ℝ) by positivity)
  let x := decodeGrid (gridExp m)
  let y := exp (-(m:ℝ)/384^2)
  have hx : 0 ≤ x := (grid_range (grid_exp_range m)).1
  have hy : 0 < y := exp_pos _
  have he : (1+x)⁻¹ = ((gridScale^2:ℕ):ℝ)/(↑(gridScale+gridExp m:ℕ):ℝ)*gridUnit := by
    unfold x decodeGrid gridUnit
    push_cast
    field_simp
  have ha : |decodeGrid (gridProb m)-(1+x)⁻¹| ≤ gridUnit := by
    have hd := grid_division (gridScale^2) hn
    rw [he,decodeGrid,gridProb,← sub_mul,abs_mul,abs_of_pos unit_pos]
    exact mul_le_of_le_one_left unit_pos.le (by rw [abs_le]; constructor <;> linarith)
  have hb : |(1+x)⁻¹-(1+y)⁻¹| ≤ 10^(-24:ℤ) := by
    have hl : 1 ≤ (1+x)*(1+y) := by nlinarith
    rw [show (1+x)⁻¹-(1+y)⁻¹ = (y-x)/((1+x)*(1+y)) by field_simp; ring,
      abs_div,abs_of_pos (by linarith : 0 < (1+x)*(1+y)),abs_sub_comm y x]
    exact (div_le_self (abs_nonneg _) hl).trans (grid_exp_uniform hm)
  rw [sigmoid_def,← neg_div]
  refine (abs_sub_le _ (1+x)⁻¹ _).trans ((add_le_add ha hb).trans ?_)
  norm_num [gridUnit,gridScale]


def gridTarget (m : ℤ) : ℤ :=
  let p : ℤ := gridProb m.natAbs
  if 0 ≤ m then 70*p-32*gridScale else 38*gridScale-70*p

def readTarget (m : ℤ) := (gridTarget m : ℝ)/(100*gridScale)

theorem grid_target_error {m : ℤ} (hm : m.natAbs ≤ 2*1536^2) :
    |readTarget m - deviationAt ((m:ℝ)/384^2)| ≤ 2*10^(-24:ℤ) := by
  have hs := grid_pos
  have h := grid_prob_error hm
  rw [show (m.natAbs:ℝ) = |(m:ℝ)| by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]] at h
  unfold readTarget gridTarget deviationAt
  by_cases hm' : 0 ≤ m
  · simp only [hm',ite_true]
    push_cast
    rw [abs_of_nonneg (by exact_mod_cast hm' : 0 ≤ (m:ℝ))] at h
    rw [show (70*(gridProb m.natAbs:ℝ)-32*gridScale)/(100*gridScale) =
      0.7*(decodeGrid (gridProb m.natAbs)-1/2)+0.03 by
        unfold decodeGrid gridUnit; field_simp; ring]
    rw [abs_le] at h ⊢
    constructor <;> linarith
  · simp only [hm',ite_false]
    push_cast
    rw [abs_of_neg (by exact_mod_cast (not_le.mp hm') : (m:ℝ) < 0),neg_div,sigmoid_neg] at h
    rw [show (38*(gridScale:ℝ)-70*gridProb m.natAbs)/(100*gridScale) =
      0.7*((1-decodeGrid (gridProb m.natAbs))-1/2)+0.03 by
        unfold decodeGrid gridUnit; field_simp; ring]
    rw [abs_le] at h ⊢
    constructor <;> linarith

def gridPi : ℝ := 314159265358979323846/10^20

theorem grid_pi_error : |2/gridPi-2/π| ≤ 10^(-20:ℤ) := by
  have hl : 3 < gridPi := by norm_num [gridPi]
  have hh : gridPi < π := by unfold gridPi; linarith [pi_gt_d20]
  have hu : π-gridPi ≤ 10^(-20:ℤ) := by
    unfold gridPi
    norm_num
    linarith [pi_lt_d20]
  rw [div_sub_div _ _ (by linarith : gridPi ≠ 0) pi_ne_zero,
    abs_of_nonneg (div_nonneg (by linarith) (mul_nonneg (by linarith) pi_pos.le)),
    div_le_iff₀ (mul_pos (by linarith) pi_pos)]
  nlinarith [mul_lt_mul_of_pos_right hl pi_pos,pi_gt_three]

end
end GaussianComparison.Attention.Shortcut
