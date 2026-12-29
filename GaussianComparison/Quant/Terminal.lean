import Mathlib

/-! Paper VI. The scalar part of the terminal estimate after taking expectations. -/
namespace GaussianComparison.Quant

theorem round_residual (q y M : ℝ) (hq : q ^ 2 ≤ M ^ 2) :
    y ^ 2 / 2 - M ^ 2 ≤ (q - y) ^ 2 := by
  nlinarith [sq_nonneg (y - 2 * q)]

/-- Eliminate the second moment v from the two expected loss bounds. -/
theorem tail_step {a h m p M u w v : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hm : 0 < m) (hp : 0 < p) (gap : u ≤ 2 * h * (m / p) * (v + M ^ 2))
    (inc : a / p * (v / 2 - M ^ 2) ≤ u - w) :
    w ≤ (1 - a / (4 * h) / m) * u + 3 * a * M ^ 2 / (2 * p) := by
  have aux := mul_le_mul_of_nonneg_left gap (show 0 ≤ a / (4 * h) / m by positivity)
  field_simp at aux inc ⊢
  nlinarith [mul_le_mul_of_nonneg_left inc (show 0 ≤ 2 * h * m by positivity)]

private theorem contraction {x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t / x) * (x + 1) ^ t ≤ x ^ t := by
  have xp : 0 < x := by linarith
  have htX : 0 ≤ 1 - t / x := sub_nonneg.mpr ((div_le_one xp).mpr (ht'.trans hx))
  have b := rpow_one_add_le_one_add_mul_self (show (-1 : ℝ) ≤ 1 / x by
    linarith [one_div_pos.mpr xp]) ht ht'
  rw [show x + 1 = (1 + 1 / x) * x by field_simp, Real.mul_rpow (by positivity) xp.le,
      ← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  refine (mul_le_mul_of_nonneg_left b htX).trans ?_
  rw [← mul_div_assoc, mul_one]
  nlinarith [sq_nonneg (t / x)]

/-- Adding c per free coordinate absorbs the additive error in the recursion. -/
theorem tail_iterate (U : ℕ → ℝ) {p m : ℕ} (hm : m ≤ p) {t c : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) (hc : 0 ≤ c) (hu : ∀ k ≤ p, 0 ≤ U k)
    (step : ∀ k : ℕ, k < p → U k ≤ (1 - t / (k + 1 : ℝ)) * U (k + 1) + c * (1 - t)) :
    U m + c * m ≤ (U p + c * p) * (((m : ℝ) + 1) / (p + 1 : ℝ)) ^ t := by
  let V (k : ℕ) := U k + c * k
  let F (k : ℕ) := V k / ((k : ℝ) + 1) ^ t
  have adj (k : ℕ) (hk : k < p) : F k ≤ F (k + 1) := by
    have hv : 0 ≤ V (k + 1) := add_nonneg (hu _ hk) (by positivity)
    have hs : V k ≤ (1 - t / (k + 1 : ℝ)) * V (k + 1) := by
      unfold V
      push_cast
      refine (add_le_add (step k hk) (le_refl (c * k))).trans_eq ?_
      field_simp
      ring
    unfold F
    rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
    rw [mul_comm _ (V (k + 1)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (contraction (by simp) ht ht'.le) hv
  have chain (n : ℕ) (mn : m ≤ n) : n ≤ p → F m ≤ F n := by
    induction n, mn using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk ih => exact fun h => (ih (by omega)).trans (adj k h)
  have endPt := chain p hm le_rfl
  unfold F V at endPt
  rw [Real.div_rpow (by positivity) (by positivity), ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp endPt

end GaussianComparison.Quant
