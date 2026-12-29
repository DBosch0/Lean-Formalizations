import GaussianComparison.Attention.ShortcutSimplexMap
import GaussianComparison.Attention.ShortcutTaylor

/-! Paper VII. Global secant estimates for the two signed fields. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def simplexGain := simplexT-1/2

theorem gain_range : 0.20 < simplexGain ∧ simplexGain < 0.21 := by
  unfold simplexGain
  constructor <;> linarith [simplex_target.1,simplex_target.2]

theorem force_slope_error (x : ℝ) : |forceSlope simplexT x-simplexGain| ≤ 7*x^2 := by
  let z := sigmoid (2*x^2)
  let b := 4*z*(1-z)
  have hl : 1/2 ≤ z := by
    simpa only [z,sigmoid_zero,one_div] using sigmoid_le (show 0 ≤ 2*x^2 by positivity)
  have hu : z < 1 := sigmoid_lt_one _
  have hb : 0 ≤ b := mul_nonneg (by linarith) (by linarith)
  have hb' : b ≤ 1 := by unfold b; nlinarith [sq_nonneg (z-1/2)]
  have hd : z-1/2 ≤ x^2/2 := by
    have ht := sigmoid_linear_bound (2*x^2)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*x^2)] at ht
    exact (le_abs_self _).trans (ht.trans (by linarith))
  have hgap : |b-1| ≤ x^2 := by
    rw [abs_of_nonpos (by linarith : b-1 ≤ 0)]
    unfold b
    nlinarith
  have ha : |simplexT-z| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [simplex_target.1,simplex_target.2]
  have ht : |(simplexT-z)*(1-2*z)-z*(1-z)| ≤ 5/4 := by
    refine (abs_sub _ _).trans (add_le_add (b := (1:ℝ)) ?_ ?_ |>.trans (by norm_num : (1:ℝ)+1/4 ≤ 5/4))
    · rw [abs_mul]
      exact (mul_le_mul ha (show |1-2*z| ≤ 1 by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) zero_le_one).trans (by norm_num)
    · rw [abs_le]; unfold b at hb hb'; constructor <;> linarith
  have he : forceSlope simplexT x-simplexGain =
      (b-1)*(simplexT-z) - (z-1/2) +
      b*(4*x^2)*((simplexT-z)*(1-2*z)-z*(1-z)) := by
    unfold forceSlope simplexGain b z
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg (by positivity : 0 ≤ 4*x^2),
    abs_of_nonneg (by linarith : 0 ≤ z-1/2)]
  have h₁ := mul_le_mul hgap ha (abs_nonneg _) (sq_nonneg x)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ 4*x^2))
    ht (abs_nonneg _) (by positivity)
  linarith

theorem force_secant {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ∃ t, |t-simplexGain| ≤ 7*R^2 ∧
      pairedForce simplexT x - pairedForce simplexT y = t*(x-y) := by
  have hd (a : ℝ) : HasDerivAt (fun t => pairedForce simplexT t-simplexGain*t)
      (forceSlope simplexT a-simplexGain) a := by
    have hf := (force_deriv simplexT a).sub ((hasDerivAt_id' a).const_mul simplexGain)
    rw [mul_one] at hf
    exact hf
  have he := (convex_Icc (𝕜 := ℝ) (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (hd a).hasDerivWithinAt)
    (fun a h => by
      rw [Real.norm_eq_abs]
      exact (force_slope_error a).trans
        (mul_le_mul_of_nonneg_left (sq_le_sq' h.1 h.2) (by norm_num : (0:ℝ) ≤ 7)))
    (abs_le.mp hy) (abs_le.mp hx)
  simp only [Real.norm_eq_abs] at he
  by_cases h : x = y
  · exact ⟨simplexGain,by simp; positivity,by simp [h]⟩
  have hp := sub_ne_zero.mpr h
  refine ⟨(pairedForce simplexT x-pairedForce simplexT y)/(x-y),?_,(div_mul_cancel₀ _ hp).symm⟩
  rw [div_sub' hp,abs_div,div_le_iff₀ (abs_pos.mpr hp)]
  convert he using 2
  ring


def coupledStep (ρ δ a b : ℝ) (z : Plane) : Plane :=
  ((ρ+a)*z.1+δ*simplexA*b*z.2,δ*simplexA*a*z.1+(ρ+simplexA^2*b)*z.2)

theorem signed_secants (z : Plane) :
    ∃ a b, |a-simplexGain| ≤ 28*‖z‖^2 ∧ |b-simplexGain| ≤ 28*‖z‖^2 ∧
      ∀ ρ δ, signedPlane ρ δ 1 z = coupledStep ρ δ a b z := by
  have hu : |z.1| ≤ ‖z‖ := norm_fst_le z
  have hv : |z.2| ≤ ‖z‖ := norm_snd_le z
  have hs : |simplexA*z.2| ≤ ‖z‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num [simplexA])).trans hv
  have hp : |z.1+simplexA*z.2| ≤ 2*‖z‖ := (abs_add_le _ _).trans (by linarith)
  have hn : |z.1-simplexA*z.2| ≤ 2*‖z‖ := (abs_sub _ _).trans (by linarith)
  obtain ⟨a,ha,he⟩ := force_secant hp (show |-(z.1-simplexA*z.2)| ≤ 2*‖z‖ by rwa [abs_neg])
  obtain ⟨b,hb,hf⟩ := force_secant hp hn
  rw [force_odd] at he
  refine ⟨a,b,by linarith,by linarith,fun ρ δ => ?_⟩
  ext <;> simp only [signedPlane,coupledStep,one_mul]
  · linear_combination he/2 + δ*hf/2
  · linear_combination simplexA*δ*he/2 + simplexA*hf/2

end
end GaussianComparison.Attention.Shortcut
