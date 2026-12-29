import GaussianComparison.Attention.ShortcutTubeSlope
import GaussianComparison.Attention.ShortcutBlockTest
namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

def tubeDot (x y a b : ℝ) := (2*x-y)*a-x*b
def gradientCap (x y A : ℝ) := (2*x-y)^2+x^2 ≤ A^2
def tubePoly (A : ℝ) := 0.2*A^3+1.21875*A

variable {A D x y w z a b t : ℝ}

theorem tubePoly_nonneg (h : 0 ≤ A) : 0 ≤ tubePoly A := by unfold tubePoly; positivity

theorem tube_dot_le (ha : 0 ≤ A) (h : gradientCap x y A) (a b : ℝ) :
    |tubeDot x y a b| ≤ A*√(a^2+b^2) := by
  have hs : tubeDot x y a b ^ 2 ≤ (A*√(a^2+b^2))^2 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    unfold tubeDot
    linarith only [mul_le_mul_of_nonneg_right (show (2*x-y)^2+x^2 ≤ A^2 from h)
      (show 0 ≤ a^2+b^2 by positivity),sq_nonneg ((2*x-y)*b+x*a)]
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

theorem gradient_cap_step (h : x^2+y^2 ≤ D^2) : gradientCap x y (2.5*D) := by
  unfold gradientCap
  linarith only [h,sq_nonneg (x+2*y),sq_nonneg x,sq_nonneg y]

theorem gradient_cap_ball (h : (x-w)^2+(y-z)^2 ≤ D^2) (hd : 0 ≤ D)
    (hc : |2*w-z|+|w|+2.5*D ≤ A) : gradientCap x y A := by
  have he : (2*(x-w)-(y-z))^2+(x-w)^2 ≤ (2.5*D)^2 := gradient_cap_step h
  have h₁ : |2*(x-w)-(y-z)| ≤ 2.5*D :=
    le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg (x-w)]) (by positivity)
  have h₂ : |x-w| ≤ 2.5*D :=
    le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg (2*(x-w)-(y-z))]) (by positivity)
  have ht := pow_le_pow_left₀ (by positivity) hc 2
  have hm := (abs_le.mp ((show |(2*w-z)*(2*(x-w)-(y-z))| ≤ |2*w-z| *(2.5*D) by
    rw [abs_mul]; gcongr))).2
  have hn := (abs_le.mp ((show |w*(x-w)| ≤ |w| *(2.5*D) by rw [abs_mul]; gcongr))).2
  unfold gradientCap
  linarith only [ht,he,hm,hn,sq_abs w,sq_abs (2*w-z),mul_nonneg (abs_nonneg (2*w-z)) (abs_nonneg w)]

theorem logit_gap (ha : 0 ≤ A) (hx : gradientCap x y A) (hw : gradientCap w z A)
    (hd : 0 ≤ D) (he : (x-w)^2+(y-z)^2 ≤ D^2) :
    |x*(x-y)-w*(w-z)| ≤ A*D := by
  have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hd,he⟩) ha
  have h₁ := abs_le.mp ((tube_dot_le ha hx (x-w) (y-z)).trans hh)
  have h₂ := abs_le.mp ((tube_dot_le ha hw (x-w) (y-z)).trans hh)
  unfold tubeDot at *
  rw [abs_le]; constructor <;> linarith

theorem dot_square_gap (ha : 0 ≤ A) (hx : gradientCap x y A) (hw : gradientCap w z A)
    (hd : 0 ≤ D) (he : (x-w)^2+(y-z)^2 ≤ D^2) (a b : ℝ) :
    |tubeDot x y a b ^ 2-tubeDot w z a b ^ 2| ≤ 5*A*D*(a^2+b^2) := by
  have h₁ := tube_dot_le ha hx a b
  have h₂ := tube_dot_le ha hw a b
  have h₃ := tube_dot_le (by positivity) (gradient_cap_step he) a b
  rw [show tubeDot (x-w) (y-z) a b = tubeDot x y a b-tubeDot w z a b by unfold tubeDot; ring] at h₃
  rw [sq_sub_sq,abs_mul]
  refine (mul_le_mul ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃ (abs_nonneg _) (by positivity)).trans ?_
  have hi := sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  linarith only [congrArg (fun v : ℝ => 5*A*D*v) hi]

theorem tube_direction_sq (a b : ℝ) : |2*a*(a-b)| ≤ 2.5*(a^2+b^2) := by
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (a+2*b),sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]

def tubeRow (t x y a b : ℝ) :=
  slopeDerivative (1/2+t) (sigmoid (x*(x-y)))*tubeDot x y a b^2+
  logitSlope (1/2+t) (sigmoid (x*(x-y)))*(2*a*(a-b))

theorem tube_row_identity (t x y a b : ℝ) :
    fieldCurve t x (x-y) a (a-b) = 2*tubeRow t x y a b := by
  unfold fieldCurve tubeRow scoreD score residual logisticSlope slopeDerivative logitSlope tubeDot
  ring

theorem tube_row_gap (ht : |t| ≤ 1/2) (ha : 0 ≤ A)
    (hx : gradientCap x y A) (hw : gradientCap w z A)
    (hd : 0 ≤ D) (he : (x-w)^2+(y-z)^2 ≤ D^2) (a b : ℝ) :
    |tubeRow t x y a b-tubeRow t w z a b| ≤ tubePoly A*D*(a^2+b^2) := by
  have ht₀ : 0 ≤ 1/2+t := by linarith [abs_le.mp ht]
  have ht₁ : 1/2+t ≤ 1 := by linarith [abs_le.mp ht]
  have hs := (tube_slope_bounds (sigmoid_nonneg (w*(w-z))) (sigmoid_le_one _) ht₀ ht₁).1
  obtain ⟨hf,hg⟩ := tube_variation ht₀ ht₁ (x*(x-y)) (w*(w-z))
  have hl := logit_gap ha hx hw hd he
  have h₁ := hf.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  have h₂ := hg.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) (tube_dot_le ha hx a b) 2
  rw [mul_pow,sq_sqrt (by positivity),← abs_pow] at h₃
  have h₄ := dot_square_gap ha hx hw hd he a b
  have hi (x y p q u v r : ℝ) : x*p+u*r-(y*q+v*r) =
      (x-y)*p+y*(p-q)+(u-v)*r := by ring
  unfold tubeRow
  rw [hi]
  have H₁ := mul_le_mul h₂ h₃ (abs_nonneg _) (by positivity)
  have H₂ := mul_le_mul hs h₄ (abs_nonneg _) (by positivity)
  have H₃ := mul_le_mul h₁ (tube_direction_sq a b) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at H₁ H₂ H₃
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add H₁ H₂)) H₃).trans ?_)
  unfold tubePoly; exact le_of_eq (by ring)
end
end GaussianComparison.Attention.Shortcut
