import GaussianComparison.Attention.ShortcutDelayPartition
import GaussianComparison.Attention.ShortcutAxial
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {x y t B : ℝ}

private theorem prod_gap {a b c d P Q R S : ℝ}
    (ha : |a| ≤ P) (hd : |d| ≤ Q) (hab : |a-b| ≤ R) (hcd : |c-d| ≤ S) :
    |a*c-b*d| ≤ P*S+R*Q := by
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hcd (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hab hd (abs_nonneg _) ((abs_nonneg _).trans hab))

theorem delay_slope_bound (ht : t ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    |logisticSlope t x-logisticSlope t y| ≤ 6*|x-y| := by
  let p := fun z : ℝ => sigmoid z*(1-sigmoid z)
  have hp (z) : |p z| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ p z from mul_nonneg (sigmoid_nonneg _)
      (sub_nonneg.mpr (sigmoid_le_one _)))]
    unfold p
    nlinarith [sq_nonneg (sigmoid z-1/2)]
  have hz (z) : |1-2*sigmoid z| ≤ 1 := abs_le.mpr
    ⟨by linarith [sigmoid_le_one z],by linarith [sigmoid_nonneg z]⟩
  have hd : |sigmoid x-sigmoid y| ≤ |x-y| := by
    have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a _ => (hasDerivAt_sigmoid a).hasDerivWithinAt)
      (fun a _ => by rw [Real.norm_eq_abs]; exact hp a) (mem_univ y) (mem_univ x)
    simpa using h
  have he : |p x-p y| ≤ |x-y| := by
    rw [show p x-p y = (sigmoid x-sigmoid y)*(1-sigmoid x-sigmoid y) by unfold p; ring,
      abs_mul]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) _) hd
    rw [abs_le]
    constructor <;> linarith [sigmoid_nonneg x,sigmoid_nonneg y,sigmoid_le_one x,sigmoid_le_one y]
  have hf : |1-2*sigmoid x-(1-2*sigmoid y)| ≤ 2*|x-y| := by
    rw [show 1-2*sigmoid x-(1-2*sigmoid y) = -(2*(sigmoid x-sigmoid y)) by ring,
      abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hg := prod_gap (hp x) (hz y) he hf
  have hh : |p y*(1-2*sigmoid y)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hz y)).trans (hp y)
  have hj := prod_gap (show |sigmoid x-t| ≤ 1 from abs_le.mpr
    ⟨by linarith [ht.2,sigmoid_nonneg x],by linarith [ht.1,sigmoid_le_one x]⟩) hh
    (show |sigmoid x-t-(sigmoid y-t)| ≤ |x-y| by rw [sub_sub_sub_cancel_right]; exact hd) hg
  unfold logisticSlope
  rw [sq,sq,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  change |p x*p x-p y*p y|+|(sigmoid x-t)*(p x*(1-2*sigmoid x))-
    (sigmoid y-t)*(p y*(1-2*sigmoid y))| ≤ _
  linarith only [prod_gap (hp x) (hp y) he he,hj]

theorem delay_factor_bound (ht : t ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    |logisticFactor t x-logisticFactor t y| ≤ |x-y| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (logisticFactor_deriv t a).hasDerivWithinAt)
    (fun a _ => by rw [Real.norm_eq_abs]; exact (logisticFactor_bounds ht a).2.trans (by norm_num : (5:ℝ)/16 ≤ 1)) (mem_univ y) (mem_univ x)
  simpa using h


def scoreTerm (t a b c d x : ℝ) := (a+b*x)*logisticFactor t (c+d*x)
def scoreTermD (t a b c d x : ℝ) :=
  b*logisticFactor t (c+d*x) + (a+b*x)*(logisticSlope t (c+d*x)*d)

theorem term_smooth (ht : t ∈ Icc (0:ℝ) 1) {a b c d : ℝ} (hb : 1 ≤ B)
    (ha : |a| ≤ 2*B) (hi : |b| ≤ 1) (hd : |d| ≤ B) :
    ScoreSmooth (scoreTerm t a b c d) (scoreTermD t a b c d) B (20*B^3) := by
  have hB : 0 ≤ B := by linarith
  have h₂ : B ≤ B^2 := by nlinarith
  have h₃ : B^2 ≤ B^3 := by nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg B)]
  have hp (z : ℝ) (hz : |z| ≤ B) : |a+b*z| ≤ 3*B := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith [mul_le_mul hi hz (abs_nonneg _) zero_le_one]
  have hq (z : ℝ) : |logisticSlope t z*d| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((logisticFactor_bounds ht z).2.trans
      (by norm_num))).trans hd
  constructor
  · intro z
    have hz := ((hasDerivAt_id' z).const_mul d).const_add c
    have hw := ((hasDerivAt_id' z).const_mul b).const_add a
    simp only [mul_one] at hz hw
    exact hw.mul ((logisticFactor_deriv t _).comp z hz)
  · intro z hz
    unfold scoreTermD
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul (a+_)]
    linarith only [mul_le_mul hi (logisticFactor_bounds ht (c+d*z)).1 (abs_nonneg _) zero_le_one,
      mul_le_mul (hp z hz) (hq (c+d*z)) (abs_nonneg _) (by positivity),hb,h₂,h₃]
  intro x y hx hy
  have he : |c+d*x-(c+d*y)| ≤ B*|x-y| := by
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  have hf : |b*logisticFactor t (c+d*x)-b*logisticFactor t (c+d*y)| ≤ B*|x-y| := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans ((delay_factor_bound ht _ _).trans he)
  have hg : |a+b*x-(a+b*y)| ≤ |x-y| := by
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hi
  have hj : |logisticSlope t (c+d*x)*d-logisticSlope t (c+d*y)*d| ≤ 6*(B*|x-y|)*B := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul ((delay_slope_bound ht _ _).trans (by gcongr)) hd (abs_nonneg _) (by positivity)
  unfold scoreTermD
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  linarith only [hf,prod_gap (hp x hx) (hq (c+d*y)) hg hj,
    mul_le_mul_of_nonneg_right (h₂.trans h₃) (abs_nonneg (x-y))]

end
end GaussianComparison.Attention.Shortcut
