import GaussianComparison.Attention.ShortcutDelayCoefficient
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {x y M H : ℝ} {z w : ℝ × ℝ}

def teacherDiag (z : ℝ × ℝ) := 1/2+teacherField z
def teacherBox (M : ℝ) (z : ℝ × ℝ) :=
  |z.1| ≤ M ∧ |z.2| ≤ M ∧ 1 ≤ M*|z.1-z.2|

theorem diag_range (z : ℝ × ℝ) : teacherDiag z ∈ Icc (0:ℝ) 1 := by
  unfold teacherDiag teacherField
  constructor <;> linarith [abs_le.mp (deviation_bound (teacherLogit z)) |>.1,
    abs_le.mp (deviation_bound (teacherLogit z)) |>.2]

private theorem recover_lt (hx : |x| ≤ M) (hy : |y| ≤ M) (h : x < y) :
    |y-x| ≤ 8*exp (2*M)*|deviationAt y-deviationAt x| := by
  have hd (a : ℝ) : HasDerivAt deviationAt (0.7*gateSlope a) a :=
    (((hasDerivAt_sigmoid a).sub_const (1/2)).const_mul (0.7:ℝ)).add_const 0.03
  have hc : Continuous deviationAt := continuous_iff_continuousAt.mpr fun a => (hd a).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope deviationAt (fun a => 0.7*gateSlope a)
    h hc.continuousOn (fun a _ => hd a)
  have hh := gate_floor (show |t| ≤ M from abs_le.mpr
    ⟨(abs_le.mp hx).1.trans ht.1.le,ht.2.le.trans (abs_le.mp hy).2⟩)
  have hi : 1 ≤ 8*exp (2*M)*(0.7*gateSlope t) := by
    have hi := mul_le_mul_of_nonneg_left hh (exp_pos (2*M)).le
    rw [← mul_div_assoc,← exp_add,show 2*M+ -2*M = 0 by ring,exp_zero] at hi
    linarith
  have hj := mul_le_mul_of_nonneg_right hi (abs_nonneg (y-x))
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he,abs_mul,abs_of_nonneg
    (by have := (by positivity : 0 ≤ exp (-2*M)/4).trans hh; positivity : 0 ≤ 0.7*gateSlope t)]
  linarith

theorem recover_logit (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |x-y| ≤ 8*exp (2*M)*|deviationAt x-deviationAt y| := by
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_sub_comm x,abs_sub_comm (deviationAt x)]
    exact recover_lt hx hy h
  · simp
  exact recover_lt hy hx h

theorem teacherBox.logit (hz : teacherBox M z) : |teacherLogit z| ≤ 2*M^2 := by
  unfold teacherLogit
  rw [abs_mul]
  apply le_trans (mul_le_mul hz.1 ((abs_sub _ _).trans (add_le_add hz.1 hz.2.1))
    (abs_nonneg _) ((abs_nonneg _).trans hz.1))
  exact le_of_eq (by ring)

theorem teacherBox.swap (hz : teacherBox M z) : teacherBox M z.swap :=
  ⟨hz.2.1,hz.1,by simpa [abs_sub_comm z.2 z.1] using hz.2.2⟩

theorem teacherBox.gap (hz : teacherBox M z) (hw : teacherBox M w)
    (h : |teacherDiag z-teacherDiag w| ≤ H) :
    |teacherLogit z-teacherLogit w| ≤ 8*exp (4*M^2)*H := by
  unfold teacherDiag teacherField at h
  rw [add_sub_add_left_eq_sub] at h
  apply (recover_logit hz.logit hw.logit).trans
  rw [show 2*(2*M^2) = 4*M^2 by ring]
  gcongr


def teacherBranch (z : ℝ × ℝ) := decide (0 ≤ z.1-z.2)
def recoveryCost (M : ℝ) := M*(1+M^2)*(8*exp (4*M^2))

private theorem recover_coordinate {a b d e : ℝ} (hm : 0 ≤ M) (hd : 1 ≤ M*|d|)
    (hb : |b| ≤ M) (h : |a*d-b*e| ≤ H) (he : |d-e| ≤ M*H) :
    |a-b| ≤ M*(1+M^2)*H := by
  have hi : |a-b| * |d| ≤ H+M*(M*H) := by
    rw [← abs_mul,show (a-b)*d = a*d-b*e-b*(d-e) by ring]
    exact (abs_sub _ _).trans (add_le_add h (by rw [abs_mul]; exact mul_le_mul hb he (abs_nonneg _) hm))
  linarith only [mul_le_mul_of_nonneg_right hd (abs_nonneg (a-b)),
    mul_le_mul_of_nonneg_left hi hm]

theorem teacherBox.recover (hm : 1 ≤ M) (hz : teacherBox M z) (hw : teacherBox M w)
    (hb : teacherBranch z = teacherBranch w)
    (h : |teacherDiag z-teacherDiag w| ≤ H) (h' : |teacherDiag z.swap-teacherDiag w.swap| ≤ H) :
    ‖z-w‖ ≤ recoveryCost M*H := by
  let d := z.1-z.2
  let e := w.1-w.2
  let R := 8*exp (4*M^2)*H
  have hp : 0 ≤ M := by linarith
  have h₁ : |z.1*d-w.1*e| ≤ R := hz.gap hw h
  have h₂ : |z.2*d-w.2*e| ≤ R := by
    rw [← abs_neg,show -(z.2*d-w.2*e) = teacherLogit z.swap-teacherLogit w.swap by
      simp [teacherLogit,d,e]; ring]
    exact hz.swap.gap hw.swap h'
  have hi : |d+e| = |d|+|e| := by
    simp only [teacherBranch,decide_eq_decide] at hb
    change 0 ≤ d ↔ 0 ≤ e at hb
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd,abs_of_nonneg (hb.mp hd),abs_of_nonneg (add_nonneg hd (hb.mp hd))]
    · have he := lt_of_not_ge (mt hb.mpr hd)
      rw [abs_of_neg (lt_of_not_ge hd),abs_of_neg he,abs_of_neg (add_neg (lt_of_not_ge hd) he)]
      ring
  have hj : 2 ≤ M*|d+e| := by
    rw [hi,mul_add]
    linarith only [show 1 ≤ M*|d| from hz.2.2,show 1 ≤ M*|e| from hw.2.2]
  have hk : |d-e| * |d+e| ≤ R+R := by
    rw [← abs_mul,show (d-e)*(d+e) = z.1*d-w.1*e-(z.2*d-w.2*e) by unfold d e; ring]
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  have he : |d-e| ≤ M*R := by
    linarith only [mul_le_mul_of_nonneg_left hk hp,mul_le_mul_of_nonneg_left hj (abs_nonneg (d-e))]
  rw [Prod.norm_def,max_le_iff]
  unfold recoveryCost
  rw [mul_assoc]
  exact ⟨recover_coordinate hp hz.2.2 hw.1 h₁ he,recover_coordinate hp hz.2.2 hw.2.1 h₂ he⟩

end
end GaussianComparison.Attention.Shortcut
