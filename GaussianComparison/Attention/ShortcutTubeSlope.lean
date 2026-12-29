import GaussianComparison.Attention.ShortcutLogitLoss
namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section
variable {T z : ℝ}

def slopeThird (T z : ℝ) :=
  let d := z*(1-z)
  3*d*(d*(1-2*z)) + (z-T)*(d*(1-6*d))

theorem slope_second_deriv (T x : ℝ) :
    HasDerivAt (fun u => slopeDerivative T (sigmoid u)) (slopeThird T (sigmoid x)) x := by
  have h := hasDerivAt_sigmoid x
  have hd := h.mul (h.const_sub 1)
  convert (hd.pow 2).add ((h.sub_const T).mul (hd.mul ((h.const_mul 2).const_sub 1))) using 1
  · rfl
  simp only [slopeThird,Pi.mul_apply]
  ring

theorem sigmoid_third_bound (hz : 0 ≤ z) (hu : z ≤ 1) :
    |z*(1-z)*(1-6*(z*(1-z)))| ≤ 1/8 := by
  have h : z*(1-z) ≤ 1/4 := by nlinarith [sq_nonneg (z-1/2)]
  have hp := mul_nonneg hz (sub_nonneg.mpr hu)
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 6*(z*(1-z))+1/2 by linarith)]
  · linarith [sq_nonneg (12*(z*(1-z))-1)]

theorem tube_slope_bounds (hz : 0 ≤ z) (hu : z ≤ 1) (ht : 0 ≤ T) (hs : T ≤ 1) :
    |slopeDerivative T z| ≤ 0.1625 ∧ |slopeThird T z| ≤ 0.2 := by
  have hp : |z*(1-z)| ≤ 1/4 := by
    rw [abs_of_nonneg (mul_nonneg hz (sub_nonneg.mpr hu))]
    nlinarith [sq_nonneg (z-1/2)]
  have hr : |z-T| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hf := sigmoid_second_bound hz hu
  have hg := sigmoid_third_bound hz hu
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_pow,abs_mul (z-T)]
    exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hp 2)
      (mul_le_mul hr hf (abs_nonneg _) zero_le_one)).trans (by norm_num : (1/4:ℝ)^2+1*0.1 ≤ 0.1625)
  · unfold slopeThird
    dsimp only
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (3:ℝ),abs_mul (z-T)]
    exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hp (abs_nonneg (3:ℝ))) hf
      (abs_nonneg _) (by positivity)) (mul_le_mul hr hg (abs_nonneg _) zero_le_one)).trans (by norm_num : |(3:ℝ)| *(1/4)*0.1+1*(1/8) ≤ 0.2)

theorem tube_lip {g d : ℝ → ℝ} {M : ℝ} (hd : ∀ x, HasDerivAt g (d x) x)
    (hb : ∀ x, |d x| ≤ M) (x y : ℝ) : |g x-g y| ≤ M*|x-y| := by
  have aux (u v : ℝ) (h : u < v) : |g v-g u| ≤ M*|v-u| := by
    have hc : Continuous g := continuous_iff_continuousAt.2 fun z => (hd z).continuousAt
    obtain ⟨c,_,he⟩ := exists_hasDerivAt_eq_slope g d h hc.continuousOn (fun z _ => hd z)
    rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb c) (abs_nonneg _)
  rcases lt_trichotomy y x with h|h|h
  · exact aux y x h
  · simp [h]
  · rw [abs_sub_comm,abs_sub_comm x]; exact aux x y h

theorem tube_variation (ht : 0 ≤ T) (hs : T ≤ 1) (x y : ℝ) :
    |logitSlope T (sigmoid x)-logitSlope T (sigmoid y)| ≤ 0.1625*|x-y| ∧
    |slopeDerivative T (sigmoid x)-slopeDerivative T (sigmoid y)| ≤ 0.2*|x-y| :=
  ⟨tube_lip (logit_slope_deriv T)
    (fun u => (tube_slope_bounds (sigmoid_nonneg u) (sigmoid_le_one u) ht hs).1) x y,
   tube_lip (slope_second_deriv T)
    (fun u => (tube_slope_bounds (sigmoid_nonneg u) (sigmoid_le_one u) ht hs).2) x y⟩
end
end GaussianComparison.Attention.Shortcut
