import GaussianComparison.Attention.ShortcutStripReal
import GaussianComparison.Attention.ShortcutTeacherStrip
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {x y : ℂ} {a b q : ℝ}

structure StripPair (x y : ℂ) : Prop where
  left : |x.re| ≤ 641/128
  right : |y.re| ≤ 641/128
  imag : |x.im|+|y.im| ≤ 1/10

theorem StripPair.swap (h : StripPair x y) : StripPair y x :=
  ⟨h.right,h.left,by rw [add_comm]; exact h.imag⟩

theorem strip_slice (hx : x ∈ meshRegion) (hb : |b| ≤ 5) : StripPair x b := by
  rw [meshRegion,Complex.mem_reProdIm] at hx
  refine ⟨abs_le.mpr ⟨by linarith [hx.1.1],hx.1.2⟩,by simp; linarith,?_⟩
  simp only [Complex.ofReal_im,abs_zero,add_zero]
  exact abs_le.mpr ⟨by linarith [hx.2.1],hx.2.2⟩

theorem StripPair.norm (h : StripPair x y) : ‖x‖ ≤ 6 := by
  apply (Complex.norm_le_abs_re_add_abs_im x).trans
  linarith [h.left,h.imag,abs_nonneg y.im]

def stripLogit (a : ℝ) (x y : ℂ) := ((a:ℂ)+x)*((a+x)-(-a+y))

theorem StripPair.shift (h : StripPair x y) (ha : |a| ≤ 1) :
    ‖(a:ℂ)+x‖ ≤ 7 ∧ ‖-(a:ℂ)+y‖ ≤ 7 ∧ ‖stripLogit a x y‖ ≤ 98 := by
  have hl := (norm_add_le (a:ℂ) x).trans
    (add_le_add (show ‖(a:ℂ)‖ ≤ 1 by simpa using ha) h.norm)
  have hr := (norm_add_le (-(a:ℂ)) y).trans
    (add_le_add (show ‖-(a:ℂ)‖ ≤ 1 by simpa using ha) h.swap.norm)
  norm_num at hl hr
  refine ⟨hl,hr,?_⟩
  rw [stripLogit,norm_mul]
  exact (mul_le_mul hl ((norm_sub_le _ _).trans (add_le_add hl hr))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem StripPair.logit_im (h : StripPair x y) :
    |(stripLogit a x y).im| ≤ 3*(641/128+|a|)*(1/10) := by
  have h₁ : |((a:ℂ)+x).re| ≤ 641/128+|a| := by
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith [h.left,abs_add_le a x.re]
  have h₂ : |((a:ℂ)+x-(-a+y)).re| ≤ 2*(641/128+|a|) := by
    rw [Complex.sub_re]
    apply (abs_sub _ _).trans
    simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re] at *
    linarith [h.right,abs_add_le (-a) y.re,abs_neg a]
  have h₃ : |((a:ℂ)+x-(-a+y)).im| ≤ 1/10 := by
    simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.neg_im,neg_zero,zero_add]
    exact (abs_sub _ _).trans h.imag
  have h₄ : |((a:ℂ)+x).im| ≤ 1/10 := by simp; linarith [h.imag,abs_nonneg y.im]
  rw [stripLogit,Complex.mul_im]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₁ h₃ (abs_nonneg _) (by positivity))
    (mul_le_mul h₄ h₂ (abs_nonneg _) (by norm_num))).trans (by linarith)

theorem StripPair.teacher (h : StripPair x y) : |(x*(x-y)).im| ≤ 49/32 := by
  have hi := h.logit_im (a := 0)
  simp only [stripLogit,Complex.ofReal_zero,zero_add,neg_zero,abs_zero,add_zero] at hi
  exact hi.trans (by norm_num)

theorem StripPair.student (h : StripPair x y) (ha : |a| ≤ 1) (hq : |q| ≤ 1/4) :
    |((q:ℂ)*stripLogit a x y).im| ≤ 49/32 := by
  rw [Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,abs_mul]
  exact (mul_le_mul hq h.logit_im (abs_nonneg _) (by norm_num)).trans (by linarith)

theorem StripPair.density (h : StripPair x y) :
    ‖complexDensity x y‖ ≤ exp (-2*(x.re^2+y.re^2)) := by
  have hm : (-2*(x^2+y^2)).re ≤ 1/32 + -2*(x.re^2+y.re^2) := by
    norm_num [sq,Complex.mul_re,Complex.add_re]
    have ha := pow_le_pow_left₀ (by positivity : 0 ≤ |x.im|+|y.im|) h.imag 2
    nlinarith [sq_abs x.im,sq_abs y.im,mul_nonneg (abs_nonneg x.im) (abs_nonneg y.im)]
  rw [complexDensity,norm_mul,norm_div,Complex.norm_exp,Complex.norm_ofNat,
    Complex.norm_of_nonneg pi_pos.le]
  have he := Real.exp_le_exp.mpr hm
  rw [Real.exp_add] at he
  refine (mul_le_mul (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num) pi_gt_three.le) he (exp_pos _).le (by norm_num)).trans ?_
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (exp_pos _).le
  have hh := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)
  linarith

theorem StripPair.edge_decay (h : StripPair x y) (he : 5 ≤ |x.re| ∨ 5 ≤ |y.re|) :
    ‖complexDensity x y‖ ≤ 1/10^20 := by
  have hh : 25 ≤ x.re^2+y.re^2 := by
    rcases he with he|he <;> nlinarith [sq_abs x.re,sq_abs y.re,sq_nonneg x.re,sq_nonneg y.re]
  apply h.density.trans
  apply le_trans (Real.exp_le_exp.mpr (by linarith : -2*(x.re^2+y.re^2) ≤ -50))
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 50
  rw [← exp_natCast_mul] at hp
  norm_num at hp
  linarith
end
end GaussianComparison.Attention.Shortcut
