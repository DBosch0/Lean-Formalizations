import GaussianComparison.Attention.ShortcutDelayStrip
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {B x y z t s k : ℝ}

private theorem prod_diff {a b c d P Q R S : ℝ}
    (ha : |a| ≤ P) (hd : |d| ≤ Q) (hab : |a-b| ≤ R) (hcd : |c-d| ≤ S) :
    |a*c-b*d| ≤ P*S+R*Q := by
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hcd (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hab hd (abs_nonneg _) ((abs_nonneg _).trans hab))

theorem term_field_change {a b d : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 1)
    (hd : |d| ≤ 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hB : 1 ≤ B) (hx : |x| ≤ B) (hy : |y| ≤ B) (hz : |z| ≤ B) :
    |scoreTermD t (a*y) b (y^2) (d*y) x-scoreTermD t (a*z) b (z^2) (d*z) x| ≤
    64*B^3*|y-z| := by
  have hp : 0 < B := by linarith
  have he (w) : |d*w| ≤ |w| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hd
  let l := fun w : ℝ => w^2+d*w*x
  have hl : |l y-l z| ≤ 3*B*|y-z| := by
    rw [show l y-l z = (y+z+d*x)*(y-z) by unfold l; ring,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith only [abs_add_le (y+z) (d*x),abs_add_le y z,hy,hz,he x,hx]
  have hf : |b*logisticFactor t (l y)-b*logisticFactor t (l z)| ≤ 3*B*|y-z| := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans ((delay_factor_bound ht _ _).trans hl)
  have hh : |d*y-d*z| ≤ |y-z| := by rw [← mul_sub]; exact he _
  have hc : |logisticSlope t (l y)*(d*y)-logisticSlope t (l z)*(d*z)| ≤
      1*|y-z|+6*(3*B*|y-z|)*B :=
    prod_diff ((logisticFactor_bounds ht _).2.trans (by norm_num)) ((he _).trans hz)
      ((delay_slope_bound ht _ _).trans (by gcongr)) hh
  have hi : |a*y+b*x| ≤ 3*B := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul ha hy (abs_nonneg _) (by norm_num),
      mul_le_mul hb hx (abs_nonneg _) zero_le_one]
  have hj : |a*y+b*x-(a*z+b*x)| ≤ 2*|y-z| := by
    rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hk : |logisticSlope t (l z)*(d*z)| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((logisticFactor_bounds ht _).2.trans
      (by norm_num))).trans ((he _).trans hz)
  unfold scoreTermD
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add hf (prod_diff hi hk hj hc)).trans
  linarith only [mul_le_mul_of_nonneg_right (show B ≤ B^3 from
    by simpa using pow_le_pow_right₀ hB (by norm_num : (1:ℕ) ≤ 3)) (abs_nonneg (y-z)),
    show 0 ≤ B^3*|y-z| by positivity]


theorem derivative_fields (g : Bool) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hk : |k| ≤ 1) (hB : 1 ≤ B) (hx : |x| ≤ B) (hy : |y| ≤ B)
    {w : ℝ} (hw : |w| ≤ B) (hz : |z| ≤ B) :
    |sumScoreD g k t s y x-sumScoreD g k t s z w| ≤
      40*B^3*|x-w|+128*B^3*|y-z| := by
  have hh := (score_smooth g hB hk ht hs hy).lip x w hx hw
  apply (abs_sub_le _ (sumScoreD g k t s y w) _).trans
  apply add_le_add hh
  unfold sumScoreD
  rw [← mul_sub,abs_mul,add_sub_add_comm]
  apply (mul_le_of_le_one_left (abs_nonneg _) hk).trans
  apply (abs_add_le _ _).trans
  have h₁ := term_field_change (a := if g then 2 else 1) (b := if g then 1 else 0)
    (d := 1) (by split <;> norm_num) (by split <;> norm_num) (by norm_num) ht hB hw hy hz
  have h₂ := term_field_change (a := if g then 2 else -1) (b := if g then -1 else 0)
    (d := -1) (by split <;> norm_num) (by split <;> norm_num) (by norm_num) hs hB hw hy hz
  cases g <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] at h₁ h₂ ⊢ <;>
    linarith only [h₁,h₂]

theorem flat_transfer {w Z : ℝ} (hz : 1000*B^2 ≤ Z) (hB : 1 ≤ B)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hw : |w| ≤ B) (hz' : |z| ≤ B)
    (h₁ : |x-w| ≤ 100*exp (-2*Z)) (h₂ : |y-z| ≤ 100*exp (-2*Z))
    {q : ℝ × ℝ} (hf : flatScores x y (exp (-Z)) q) : flatScores w z (2*exp (-Z)) q := by
  have hp : 0 < B := by linarith
  have he : 16800*B^3 ≤ exp Z := by
    have hi : B ≤ exp (B^2) := by nlinarith [add_one_le_exp (B^2)]
    have hj : 16800 ≤ exp 15 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) 15
      rw [← exp_natCast_mul] at hh
      norm_num at hh
      linarith
    apply (mul_le_mul hj (pow_le_pow_left₀ hp.le hi 3) (by positivity) (by positivity)).trans
    rw [← exp_natCast_mul,← exp_add,exp_le_exp]
    norm_num; nlinarith
  have hi := mul_le_mul_of_nonneg_right he (exp_pos (-2*Z)).le
  rw [← exp_add,show Z+ -2*Z = -Z by ring] at hi
  intro g
  have hh := derivative_fields g (diag_range q) (diag_range q.swap)
    (by norm_num : |(1:ℝ)| ≤ 1) hB hx hy hw hz'
  have hu := hh.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  linarith only [hi,hu,hf g,abs_sub_abs_le_abs_sub
    (sumScoreD g 1 (teacherDiag q) (teacherDiag q.swap) z w)
    (sumScoreD g 1 (teacherDiag q) (teacherDiag q.swap) y x),
    abs_sub_comm (sumScoreD g 1 (teacherDiag q) (teacherDiag q.swap) z w)
      (sumScoreD g 1 (teacherDiag q) (teacherDiag q.swap) y x)]

end
end GaussianComparison.Attention.Shortcut
