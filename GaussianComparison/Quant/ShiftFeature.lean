import GaussianComparison.Quant.ShiftSpectrum

namespace GaussianComparison.Quant.ShiftFeature
open Set Metric
noncomputable section

abbrev Interval (a : ℝ) := Icc (0:ℝ) (1/a)
abbrev Functions (a : ℝ) := C(Interval a, ℂ)
abbrev Space (a : ℝ) := ℂ × Functions a × Functions a
variable {a : ℝ} {z : ℂ}
def axis (a : ℝ) : Functions a := ⟨fun t => (t.val:ℂ),by fun_prop⟩
def denom (a : ℝ) (z : ℂ) : Functions a := 1 + z • axis a
def resolvent (a : ℝ) (z : ℂ) : Functions a := Ring.inverse (denom a z)
def feature (a : ℝ) (z : ℂ) : Space a := (1,resolvent a z,z • resolvent a z)
def region (a : ℝ) : Set ℂ := {z | -a/2 < z.re}

theorem lower (ha : 0 < a) (hz : z ∈ region a) (t : Interval a) :
    1/2 ≤ ‖denom a z t‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  change 1/2 ≤ (1 + z*(t.val : ℂ)).re
  simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  have h := (le_div_iff₀ ha).mp t.property.2
  have h' : -a/2 < z.re := hz
  nlinarith [mul_le_mul_of_nonneg_right h'.le t.property.1]

theorem unit (ha : 0 < a) (hz : z ∈ region a) : IsUnit (denom a z) := by
  have hn (t : Interval a) : denom a z t ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (lower ha hz t))
  let g : Functions a := ⟨fun t => (denom a z t)⁻¹,(denom a z).continuous.inv₀ hn⟩
  have he : denom a z * g = 1 := by
    ext1 t
    exact mul_inv_cancel₀ (hn t)
  exact ⟨⟨denom a z,g,he,(mul_comm _ _).trans he⟩,rfl⟩

theorem value (ha : 0 < a) (hz : z ∈ region a) (t : Interval a) :
    resolvent a z t = (1+(t.val:ℂ)*z)⁻¹ := by
  have h := congrArg (fun g : Functions a => g t)
    (Ring.inverse_mul_cancel (denom a z) (unit ha hz))
  rw [mul_comm (t.val : ℂ)]
  exact eq_inv_of_mul_eq_one_left h

theorem bound (ha : 0 < a) (hz : z ∈ region a) : ‖resolvent a z‖ ≤ 2 := by
  refine (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 2)).mpr fun t => ?_
  rw [value ha hz,norm_inv,mul_comm (t.val : ℂ)]
  exact (inv_le_comm₀ ((by norm_num : (0:ℝ)<1/2).trans_le (lower ha hz t))
    (by norm_num : (0:ℝ)<2)).mpr (by rw [← one_div]; exact lower ha hz t)

theorem analytic (ha : 0 < a) (hz : z ∈ region a) : AnalyticAt ℂ (feature a) z := by
  have hd : AnalyticAt ℂ (denom a) z :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h : AnalyticAt ℂ (resolvent a) z :=
    (analyticAt_inverse (𝕜:=ℂ) (unit ha hz).unit).comp (f:=denom a) hd
  exact analyticAt_const.prod (h.prod (analyticAt_id.smul h))

theorem size (ha : 0 < a) (hz : z ∈ region a) :
    ‖feature a z‖ ≤ 2*(1+‖z‖) := by
  simp only [feature,Prod.norm_def,norm_one,norm_smul,max_le_iff]
  have h := bound ha hz
  exact ⟨by linarith [norm_nonneg z],by linarith [norm_nonneg z],
    by nlinarith [norm_nonneg z]⟩
end
end GaussianComparison.Quant.ShiftFeature
