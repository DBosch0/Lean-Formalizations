import GaussianComparison.Attention.ShortcutDelayScores
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {B x y l M : ℝ}

def gateSlope (l : ℝ) := sigmoid l*(1-sigmoid l)

theorem sigmoid_floor (hl : |l| ≤ M) : exp (-M)/2 ≤ sigmoid l := by
  have hm := (abs_nonneg l).trans hl
  rw [sigmoid_def,exp_neg,div_eq_mul_inv,← mul_inv,inv_le_inv₀ (by positivity) (by positivity)]
  linarith [one_le_exp_iff.mpr hm,exp_le_exp.mpr (show -l ≤ M by linarith [(abs_le.mp hl).1])]

theorem gate_floor (hl : |l| ≤ M) : exp (-2*M)/4 ≤ gateSlope l := by
  have hi := sigmoid_floor hl
  have hj := sigmoid_floor (show |-l| ≤ M by rwa [abs_neg])
  rw [sigmoid_neg] at hj
  unfold gateSlope
  apply le_trans _ (mul_le_mul hi hj (by positivity) (sigmoid_nonneg _))
  rw [div_mul_div_comm,← exp_add,show -M + -M = -2*M by ring]
  norm_num

theorem far_sigmoid (hl : 0.1 ≤ |l|) : 0.04 ≤ |1-2*sigmoid l| := by
  have hi : sigmoid (-0.1) ≤ 0.48 := by
    rw [sigmoid_def,neg_neg,inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [add_one_le_exp (0.1:ℝ)]
  have hj : 0.52 ≤ sigmoid 0.1 := by rw [sigmoid_neg] at hi; linarith
  rcases le_abs.mp hl with h|h
  · linarith [sigmoid_strictMono.monotone h,neg_le_abs (1-2*sigmoid l)]
  · linarith [sigmoid_strictMono.monotone (show l ≤ -0.1 by linarith),le_abs_self (1-2*sigmoid l)]

def pureCoeff (y l : ℝ) := y^2*(gateSlope l*(1-2*sigmoid l))
def mixedCoeff (y l : ℝ) := gateSlope l*(1+(l+y^2)*(1-2*sigmoid l))

theorem far_pure (hb : 1 ≤ B) (hl : 0.1 ≤ |l|) (hu : |l| ≤ 2*B^2)
    (hy : |l| ≤ 2*B*|y|) :
    exp (-4*B^2)/(40000*B^2) ≤ |pureCoeff y l| := by
  have hp : 0 < B := by linarith
  have hi : 1/(400*B^2) ≤ y^2 := by
    rw [div_le_iff₀ (by positivity)]
    have hi := pow_le_pow_left₀ (by norm_num) (hl.trans hy) 2
    rw [mul_pow,sq_abs] at hi
    linarith
  have hg := gate_floor hu
  rw [show -2*(2*B^2) = -4*B^2 by ring] at hg
  unfold pureCoeff
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg y)]
  apply le_trans _ (mul_le_mul hi (mul_le_mul (hg.trans (le_abs_self _)) (far_sigmoid hl)
    (by norm_num) (abs_nonneg _)) (by positivity) (sq_nonneg _))
  exact le_of_eq (by field_simp; ring)

theorem near_mixed (hb : 1 ≤ B) (hl : |l| ≤ 0.1) (hy : y^2 ≤ 0.1) :
    exp (-4*B^2)/(40000*B^2) ≤ |mixedCoeff y l| := by
  have hp : 0 < B := by linarith
  have hi : |l+y^2| ≤ 0.2 := (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg y)]; linarith)
  have hj : |1-2*sigmoid l| ≤ 1 := abs_le.mpr
    ⟨by linarith [sigmoid_le_one l],by linarith [sigmoid_nonneg l]⟩
  have he : 0.8 ≤ 1+(l+y^2)*(1-2*sigmoid l) := by
    have hx := mul_le_mul hi hj (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hx
    linarith [(abs_le.mp hx).1]
  have hg := gate_floor (hl.trans (by nlinarith : 0.1 ≤ 2*B^2))
  rw [show -2*(2*B^2) = -4*B^2 by ring] at hg
  apply le_trans _ (le_abs_self _)
  apply le_trans _ (mul_le_mul hg he (by norm_num) ((by positivity : 0 ≤ exp (-4*B^2)/4).trans hg))
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (by nlinarith : 1 ≤ 8000*B^2)
    (exp_pos (-4*B^2)).le]


def targetCoeff (g : Bool) (x y : ℝ) :=
  if g then mixedCoeff y (y^2+y*x) else pureCoeff y (y^2+y*x)

theorem derivative_affine (g : Bool) (k t s y x : ℝ) :
    sumScoreD g k t s y x = k*(sumScoreD g 1 0 0 y x -
      targetCoeff g x y*t - (if g then -targetCoeff g (-x) y else targetCoeff g (-x) y)*s) := by
  cases g <;> simp [sumScoreD,scoreTermD,logisticSlope,logisticFactor,targetCoeff,
    mixedCoeff,pureCoeff,gateSlope] <;> ring_nf <;> simp

theorem coefficient_dichotomy (hb : 1 ≤ B) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    ∃ g : Bool, exp (-4*B^2)/(40000*B^2) ≤ |targetCoeff g x y| ∨
      exp (-4*B^2)/(40000*B^2) ≤ |targetCoeff g (-x) y| := by
  have hi (z : ℝ) (hz : |z| ≤ B) : |y^2+y*z| ≤ 2*B*|y| := by
    rw [sq,← mul_add,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have hj (z : ℝ) (hz : |z| ≤ B) : |y^2+y*z| ≤ 2*B^2 :=
    (hi z hz).trans (by nlinarith)
  have hn : |-x| ≤ B := by rwa [abs_neg]
  by_cases h₁ : 0.1 ≤ |y^2+y*x|
  · exact ⟨false,Or.inl (far_pure hb h₁ (hj x hx) (hi x hx))⟩
  by_cases h₂ : 0.1 ≤ |y^2+y*(-x)|
  · exact ⟨false,Or.inr (far_pure hb h₂ (hj (-x) hn) (hi (-x) hn))⟩
  exact ⟨true,Or.inl (near_mixed hb (le_of_not_ge h₁)
    (by linarith [le_abs_self (y^2+y*x),le_abs_self (y^2+y*(-x))]))⟩

end
end GaussianComparison.Attention.Shortcut
