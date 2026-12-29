import GaussianComparison.Attention.ShortcutDirection
/-! Paper VII. Scalar logit Taylor estimates for the path criterion. -/
namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

def logitLoss (T x : ℝ) := (sigmoid x-T)^2/2

def slopeDerivative (T z : ℝ) :=
  (z*(1-z))^2 + (z-T)*(z*(1-z)*(1-2*z))

theorem logit_loss_deriv (T x : ℝ) :
    HasDerivAt (logitLoss T) (logitSlope T (sigmoid x)) x := by
  convert (((hasDerivAt_sigmoid x).sub_const T).pow 2).div_const 2 using 1
  · rfl
  unfold logitSlope
  ring

theorem logit_slope_deriv (T x : ℝ) :
    HasDerivAt (fun u => logitSlope T (sigmoid u)) (slopeDerivative T (sigmoid x)) x := by
  have hd := hasDerivAt_sigmoid x
  convert (((hd.sub_const T).mul hd).mul (hd.const_sub 1)) using 1
  · rfl
  simp only [slopeDerivative, Pi.mul_apply]
  ring

theorem sigmoid_second_bound {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    |z*(1-z)*(1-2*z)| ≤ 0.1 := by
  have hp := mul_nonneg hz (sub_nonneg.mpr hu)
  have h := mul_nonneg (sq_nonneg (1-6*(z*(1-z))))
    (show 0 ≤ 1+12*(z*(1-z)) by linarith)
  have he : (z*(1-z)*(1-2*z))^2 ≤ 0.01 := by linarith
  rw [abs_le]
  constructor <;> nlinarith

theorem logit_curvature {z T : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1)
    (ht : 0.18 ≤ T) (hs : T ≤ 0.88) : slopeDerivative T z ≤ 0.101 := by
  have hp := mul_nonneg hz (sub_nonneg.mpr hu)
  have hq : (z*(1-z))^2 ≤ 1/16 := by
    have h : z*(1-z) ≤ 1/4 := by nlinarith [sq_nonneg (z-1/2)]
    nlinarith
  have he := abs_le.mp (sigmoid_second_bound hz hu)
  unfold slopeDerivative
  rcases le_total z (1/2) with h|h
  · have hf := mul_nonneg hp (show 0 ≤ 1-2*z by linarith)
    have hg := mul_le_mul_of_nonneg_right (show z-T ≤ 0.38 by linarith) hf
    linarith
  · have hf := mul_nonpos_of_nonneg_of_nonpos hp (show 1-2*z ≤ 0 by linarith)
    have hg := mul_le_mul_of_nonpos_right (show -0.38 ≤ z-T by linarith) hf
    linarith

private theorem gain_at (f d : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (d x) x)
    {x y : ℝ} (h : x < y) : ∃ c ∈ Set.Ioo x y, f y-f x = d c*(y-x) := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun z => (hd z).continuousAt
  obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope f d h hc.continuousOn (fun z _ => hd z)
  exact ⟨c,hc',((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

private theorem tangent_bound (f d : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (d x) x)
    (hm : Antitone d) (x y : ℝ) : f y - f x ≤ d x*(y-x) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,hc,he⟩ := gain_at f d hd h
    rw [he]
    exact mul_le_mul_of_nonneg_right (hm hc.1.le) (sub_pos.mpr h).le
  · simp [h]
  · obtain ⟨c,hc,he⟩ := gain_at f d hd h
    linarith [mul_le_mul_of_nonneg_right (hm hc.2.le) (sub_pos.mpr h).le]

theorem logit_taylor {T : ℝ} (ht : 0.18 ≤ T) (hs : T ≤ 0.88) (x y : ℝ) :
    2*(logitLoss T y-logitLoss T x-logitSlope T (sigmoid x)*(y-x)) ≤ 0.101*(y-x)^2 := by
  let d := fun u => logitSlope T (sigmoid u) - 0.101*u
  have hd (u : ℝ) : HasDerivAt d (slopeDerivative T (sigmoid u)-0.101) u := by
    convert (logit_slope_deriv T u).sub ((hasDerivAt_id' u).const_mul 0.101) using 1
    ring
  have hm : Antitone d := by
    apply antitone_of_deriv_nonpos (fun u => (hd u).differentiableAt)
    intro u
    rw [(hd u).deriv]
    exact sub_nonpos.mpr (logit_curvature (sigmoid_nonneg _) (sigmoid_le_one _) ht hs)
  let f := fun u => logitLoss T u - 0.101*u^2/2
  have hf (u : ℝ) : HasDerivAt f (d u) u := by
    convert (logit_loss_deriv T u).sub ((((hasDerivAt_id' u).pow 2).const_mul 0.101).div_const 2) using 1
    unfold d
    ring
  have h := tangent_bound f d hf hm x y
  unfold f d at h
  linarith

theorem logit_linear {T : ℝ} (ht : 0.18 ≤ T) (hs : T ≤ 0.88) (x y : ℝ) :
    2*(logitLoss T y-logitLoss T x-logitSlope T (sigmoid x)*(y-x)) ≤ 0.47*|y-x| := by
  have h (u : ℝ) := slope_range (sigmoid_nonneg u) (sigmoid_le_one u) ht hs
  rcases lt_trichotomy x y with e|e|e
  · obtain ⟨c,_,hc⟩ := gain_at _ _ (logit_loss_deriv T) e
    rw [abs_of_pos (sub_pos.mpr e)]
    have hd : logitSlope T (sigmoid c)-logitSlope T (sigmoid x) ≤ 0.235 := by
      linarith [h c,h x]
    linarith [mul_le_mul_of_nonneg_right hd (sub_pos.mpr e).le]
  · simp [e]
  · obtain ⟨c,_,hc⟩ := gain_at _ _ (logit_loss_deriv T) e
    rw [abs_of_neg (sub_neg.mpr e)]
    have hd : logitSlope T (sigmoid x)-logitSlope T (sigmoid c) ≤ 0.235 := by
      linarith [h c,h x]
    linarith [mul_le_mul_of_nonneg_right hd (sub_pos.mpr e).le]

theorem logit_clipped {T : ℝ} (ht : 0.18 ≤ T) (hs : T ≤ 0.88) (x y : ℝ) :
    2*(logitLoss T y-logitLoss T x-logitSlope T (sigmoid x)*(y-x)) ≤
      0.101*min ((y-x)^2) (470/101*|y-x|) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.101)]
  exact le_min (logit_taylor ht hs x y) (by linarith [logit_linear ht hs x y])

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def clippedChange (d : ℝ) := min (d^2) (470/101*|d|)

theorem logit_increment (x p w v : E) :
    logit x p (w+v)-logit x p w = ⟪symOp x p w,v⟫_ℝ + logit x p v := by
  simp only [logit,inner_add_right,sym_apply,inner_add_left,real_inner_smul_left]
  ring

theorem row_increment (x p w v : E) {k : ℝ} (hk : 0 ≤ k) (t : ℝ)
    {cost : ℝ → ℝ} (hc : ∀ d, clippedChange d ≤ cost d) :
    2*(rowLoss x p k (deviationAt t) (w+v) - rowLoss x p k (deviationAt t) w -
        ⟪rowGrad x p k (deviationAt t) w,v⟫_ℝ) ≤
      2*k*targetSlope t (logit x p w)*logit x p v +
        0.101*k*cost (logit x p (w+v)-logit x p w) := by
  have h₁ : 0.18 ≤ deviationAt t+1/2 := by unfold deviationAt; linarith [sigmoid_pos t]
  have h₂ : deviationAt t+1/2 ≤ 0.88 := by unfold deviationAt; linarith [sigmoid_lt_one t]
  have hh := (logit_clipped h₁ h₂ (logit x p w) (logit x p (w+v))).trans
    (mul_le_mul_of_nonneg_left (hc _) (by norm_num))
  have he := mul_le_mul_of_nonneg_left hh hk
  rw [logit_increment] at he
  simp only [rowLoss,residual,rowGrad,real_inner_smul_left,score,targetSlope,
    logitLoss,logitSlope] at he ⊢
  rw [logit_increment]
  linarith only [he]

end
end GaussianComparison.Attention.Shortcut
