import GaussianComparison.Attention.ShortcutDelayMass
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {x y B Z l t : ℝ} {q : ℝ × ℝ}

theorem cap_threshold (hb : 1 ≤ B) (hz : 1000*B^2 ≤ Z) :
    exp (-Z) < 0.001*exp (-4*B^2) := by
  have h₁ : 1 ≤ B^2 := by nlinarith
  have he : 1000 < exp (Z-4*B^2) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) 10
    rw [← exp_natCast_mul] at hh
    exact lt_of_lt_of_le (by norm_num : (1000:ℝ) < 2^10)
      (hh.trans (exp_le_exp.mpr (by norm_num; linarith)))
  have hh := mul_lt_mul_of_pos_right he (exp_pos (-Z))
  rw [← exp_add,show Z-4*B^2+ -Z = -4*B^2 by ring] at hh
  linarith

def asymPatch := {q : ℝ × ℝ | 0.01 < |teacherDiag q.swap-teacherDiag q|}

theorem asym_open : IsOpen asymPatch := by
  apply isOpen_lt continuous_const
  unfold teacherDiag teacherField teacherLogit deviationAt sigmoid
  fun_prop (disch := intro; positivity)

theorem asym_nonempty : asymPatch.Nonempty := by
  refine ⟨(1,0),?_⟩
  have he : sigmoid (-1) ≤ 1/3 := by
    rw [sigmoid_def,neg_neg,inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [add_one_le_exp 1]
  rw [sigmoid_neg] at he
  change 0.01 < |teacherDiag ((1,0) : ℝ × ℝ).swap-teacherDiag (1,0)|
  simp [teacherDiag,teacherField,teacherLogit,deviationAt,sigmoid_zero]
  rw [abs_of_pos (by norm_num : (0:ℝ)<0.7)]
  linarith [le_abs_self (sigmoid 1-2⁻¹)]

theorem small_responds (hq : q ∈ asymPatch) (hx : |x| ≤ 0.000001) (hy : |y| ≤ 0.000001)
    (hb : 1 ≤ B) (hz : 1000*B^2 ≤ Z) : ¬flatScores x y (exp (-Z)) q := by
  intro h
  have he := derivative_fields true (diag_range q) (diag_range q.swap)
    (by norm_num : |(1:ℝ)| ≤ 1) (le_refl 1) (by norm_num : |(0:ℝ)| ≤ 1)
    (by norm_num : |(0:ℝ)| ≤ 1) (hx.trans (by norm_num)) (hy.trans (by norm_num))
  rw [score_at_origin,one_mul,zero_sub,zero_sub,abs_neg,abs_neg] at he
  have hh := (abs_sub_abs_le_abs_sub _ _).trans he
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)] at hh
  change 0.01 < |teacherDiag q.swap-teacherDiag q| at hq
  have hi : exp (-4*B^2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg B])
  linarith only [hh,h true,hq,cap_threshold hb hz,hi,hx,hy]

theorem saturated_slope (ht : t ≤ 0.88) (hl : 8 ≤ l) (hu : |l| ≤ 2*B^2) :
    logisticSlope t l ≤ -0.02*exp (-4*B^2) := by
  have hi : 0.99 ≤ sigmoid l := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) 8
    rw [← exp_natCast_mul] at hh
    have he : 99 ≤ exp l := le_trans (by norm_num : (99:ℝ) ≤ 2^8)
      (hh.trans (exp_le_exp.mpr (by norm_num; linarith)))
    rw [sigmoid_def,exp_neg,le_inv_comm₀ (by norm_num) (by positivity)]
    linarith [inv_anti₀ (by norm_num) he]
  have hp : 0 ≤ gateSlope l := mul_nonneg (sigmoid_nonneg _) (sub_nonneg.mpr (sigmoid_le_one _))
  have hj : gateSlope l ≤ 0.01 := (mul_le_of_le_one_left
    (sub_nonneg.mpr (sigmoid_le_one _)) (sigmoid_le_one _)).trans (by linarith)
  have hg := gate_floor hu
  rw [show -2*(2*B^2) = -4*B^2 by ring] at hg
  have hk := mul_le_mul (by linarith : 0.1 ≤ sigmoid l-t)
    (by linarith : 0.98 ≤ 2*sigmoid l-1) (by norm_num) (by linarith)
  have he : logisticSlope t l = gateSlope l*(gateSlope l-(sigmoid l-t)*(2*sigmoid l-1)) := by
    unfold logisticSlope gateSlope
    ring
  rw [he]
  linarith only [hg,mul_le_mul_of_nonneg_left (show gateSlope l-(sigmoid l-t)*(2*sigmoid l-1)
    ≤ -0.08 by linarith) hp]


theorem saturated_responds (hb : 1 ≤ B) (hz : 1000*B^2 ≤ Z)
    (hy : |y| ≤ B) (hd : 4 ≤ |y|) (he : 2*|x| ≤ |y|)
    (q : ℝ × ℝ) : ¬flatScores x y (exp (-Z)) q := by
  have ht (z : ℝ × ℝ) : teacherDiag z ≤ 0.88 := by
    unfold teacherDiag teacherField deviationAt
    linarith [sigmoid_le_one (teacherLogit z)]
  have hf : |y*x| ≤ y^2/2 := by
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left he (abs_nonneg y),sq_abs y]
  have h₁ := pow_le_pow_left₀ (by norm_num) hd 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h₁ h₂
  obtain ⟨ha,hc⟩ := abs_le.mp hf
  have h₃ := saturated_slope (ht q) (by linarith : 8 ≤ y^2+y*x)
    (by rw [abs_le]; constructor <;> linarith : |y^2+y*x| ≤ 2*B^2)
  have h₄ := saturated_slope (ht q.swap) (by linarith : 8 ≤ y^2-y*x)
    (by rw [abs_le]; constructor <;> linarith : |y^2-y*x| ≤ 2*B^2)
  intro h
  have hh := h false
  rw [score_pure,one_mul] at hh
  linarith only [(abs_le.mp hh).1,mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (sq_nonneg y),
    mul_le_mul_of_nonneg_right h₁ (exp_pos (-4*B^2)).le,cap_threshold hb hz,exp_pos (-4*B^2)]

end
end GaussianComparison.Attention.Shortcut
