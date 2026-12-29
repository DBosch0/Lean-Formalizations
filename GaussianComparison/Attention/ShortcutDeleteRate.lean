import GaussianComparison.Attention.ShortcutDeletedPath

namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

def deleteLog (δ : ℝ) := 1-log δ
def deletePrefix (δ : ℝ) := ⌈1000*deleteLog δ⌉₊
def deleteRadius (δ : ℝ) := √(δ*deleteLog δ)
def fieldTail (δ : ℝ) := deleteRadius δ * deleteLog δ

variable {δ q : ℝ}

theorem delete_log_ge (hd : 0 < δ) (hu : δ ≤ 1) : 1 ≤ deleteLog δ := by
  unfold deleteLog
  linarith [log_nonpos hd.le hu]

theorem delete_log_moment (hd : 0 < δ) (hu : δ ≤ 1) (k : ℕ) :
    δ*(deleteLog δ)^k ≤ 3*k.factorial := by
  have hp := delete_log_ge hd hu
  have he := Real.pow_div_factorial_le_exp _ (show 0 ≤ deleteLog δ by linarith) k
  rw [deleteLog,exp_sub,exp_log hd,le_div_iff₀ hd,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at he
  unfold deleteLog
  linarith only [he,mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
    (Nat.cast_nonneg (α := ℝ) k.factorial)]

theorem delete_prefix_bounds (hd : 0 < δ) (hu : δ ≤ 1) :
    1000*deleteLog δ ≤ deletePrefix δ ∧ (deletePrefix δ:ℝ) ≤ 1001*deleteLog δ := by
  have hp := delete_log_ge hd hu
  exact ⟨Nat.le_ceil _,by unfold deletePrefix; linarith [Nat.ceil_lt_add_one (show 0 ≤ 1000*deleteLog δ by linarith)]⟩

theorem delete_prefix_tail (hd : 0 < δ) (hu : δ ≤ 1) (hq : 0 ≤ q) (hg : q ≤ 0.999) :
    q^deletePrefix δ ≤ fieldTail δ := by
  have h := (delete_prefix_bounds hd hu).1
  have ht : q ≤ exp (-0.001) := by linarith [add_one_le_exp (-0.001)]
  have hp := delete_log_ge hd hu
  have hs : δ ≤ deleteRadius δ :=
    le_sqrt_of_sq_le (by nlinarith)
  apply le_trans (pow_le_pow_left₀ hq ht (deletePrefix δ))
  rw [← exp_natCast_mul]
  refine le_trans ?_ (hs.trans (le_mul_of_one_le_right (by unfold deleteRadius; positivity) hp))
  rw [← le_log_iff_exp_le hd] 
  unfold deleteLog at h
  linarith

theorem field_tail_le (hd : 0 < δ) (hu : δ ≤ 1) : fieldTail δ ≤ 5 := by
  have h := delete_log_moment hd hu 3
  norm_num [Nat.factorial] at h
  have hp := delete_log_ge hd hu
  apply le_of_sq_le_sq _ (by norm_num)
  rw [fieldTail,deleteRadius,mul_pow,sq_sqrt (mul_nonneg hd.le (by linarith))]
  linarith


def deleteConstant (a B C : ℝ) := ((1+1002*B)*a)*(C*exp (5005*a))+2*B*C

theorem delete_cost_bound {a B C : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ B) (hc : 0 ≤ C) (hq : 0 ≤ q) (hg : q ≤ 0.999) :
    deleteCost (deletePrefix δ) (a*deleteRadius δ) B C + 2*B*(q^deletePrefix δ*C) ≤
      deleteConstant a B C * fieldTail δ := by
  have hp := delete_log_ge hd hu
  have hr : 0 ≤ deleteRadius δ := sqrt_nonneg _
  have hs := (delete_prefix_bounds hd hu).2
  have he : (1+a*deleteRadius δ)^deletePrefix δ ≤ exp (5005*a) := by
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (show 1+a*deleteRadius δ ≤ exp (a*deleteRadius δ) by
        rw [add_comm]; exact add_one_le_exp _) _)
    rw [← exp_natCast_mul,exp_le_exp]
    have ht := mul_le_mul_of_nonneg_right hs hr
    have hf := field_tail_le hd hu
    unfold fieldTail at hf
    linarith only [mul_le_mul_of_nonneg_left (show
      (deletePrefix δ:ℝ)*deleteRadius δ ≤ 5005 by linarith) ha]
  have hj : 1+B*(1+(deletePrefix δ:ℝ)) ≤ (1+1002*B)*deleteLog δ := by
    linarith only [hp,mul_le_mul_of_nonneg_left hs hb,mul_le_mul_of_nonneg_left hp hb]
  have hi := mul_le_mul (mul_le_mul_of_nonneg_right hj (mul_nonneg ha hr))
    (mul_le_mul_of_nonneg_left he hc) (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity))
  have ht := mul_le_mul_of_nonneg_left (delete_prefix_tail hd hu hq hg)
    (show 0 ≤ 2*B*C by positivity)
  unfold deleteCost deleteConstant
  unfold fieldTail at *
  linarith only [hi,ht]

theorem delete_constant_pos {a B C : ℝ} (ha : 0 < a) (hb : 0 ≤ B) (hc : 0 < C) :
    0 < deleteConstant a B C := by unfold deleteConstant; positivity

end
end GaussianComparison.Attention.Shortcut
