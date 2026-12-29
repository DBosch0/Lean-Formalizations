/- A deterministic comparison of the two loop identities. The smaller
shift is h² with h=1/p. The larger one is r² with h ≤ r⁴. -/
import GaussianComparison.Limit.EdgeSplit
open Real
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {a B h r l x y u v : ℝ}

structure Window (a B h r : ℝ) : Prop where
  pos : 0 < a
  big : 1 ≤ B
  lower : 1 ≤ B*a^2
  upper : a^2+2*a+2 ≤ B
  hp : 0 < h
  rp : 0 < r
  small : r ≤ 1
  fine : h ≤ r^4
  sep : 16*r^2 ≤ a^2

namespace Window
theorem hle (w : Window a B h r) : h ≤ r^2 :=
  w.fine.trans (pow_le_pow_of_le_one w.rp.le w.small (by decide))

theorem coarse (w : Window a B h r) (hl : a^2-r^2 ≤ l)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ r^2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (a*x-1)^2/2 - 12*B*r^2 +
      h/t * (2*(a^2-2*r^2)*x - 2*a - 3*r^2) ≤ drift a h t l x y := by
  have hb := w.big
  have hh := w.hp
  have he := w.sep
  have hz : a^2-2*r^2 ≤ l-t := by linarith
  have hzn : 0 ≤ l-t := by linarith [sq_nonneg r]
  have h3 : 4*r^2*x^2 ≤ (a*x-1)^2/2+8*B*r^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos w.pos)
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (a*x-1)),
      mul_le_mul_of_nonneg_right w.lower (sq_nonneg r),
      mul_nonneg (sq_nonneg r) (sq_nonneg (a*x-2))]
  have h4 := mul_le_mul_of_nonneg_left (show x+x^2 ≤ 2*x^2+1 by nlinarith [sq_nonneg (x-1/2)])
    (sq_nonneg r)
  have h5 := mul_le_mul_of_nonneg_right hz (show 0 ≤ x+x^2 by positivity)
  have h6 : 2*(a^2-2*r^2)*x-2*a-3*r^2 ≤ 2*(l-t)*x+(l-t)-(a^2+2*a)-h := by
    linarith [mul_le_mul_of_nonneg_right hz hx,w.hle]
  unfold drift
  linarith [mul_le_mul_of_nonneg_left h6 (div_pos hh ht).le,mul_nonneg hzn hy,
    mul_nonneg hh.le hx,mul_le_mul_of_nonneg_right hb (sq_nonneg r)]

theorem compare (w : Window a B h r) (hl : a^2-r^2 ≤ l)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ u) (hv : 0 ≤ v) :
    a^2*(u-x) ≤ h*drift a h (h^2) l u v + drift a h (r^2) l x y / r + 40*B*r := by
  have hr := w.rp
  have hh := w.hp
  have ha := w.pos
  have hb := w.big
  have hb0 : 0 < B := by linarith
  have hr2 : r^2 ≤ r := by nlinarith [w.small]
  have hhr := w.hle.trans hr2
  have h1 := mul_le_mul_of_nonneg_left
    (w.coarse hl (sq_pos_of_pos hh) (pow_le_pow_left₀ hh.le hhr 2) (hx.trans hu) hv) hh.le
  rw [mul_add,← mul_assoc h (h/h^2),show h*(h/h^2)=1 by field_simp,one_mul] at h1
  have h2 := w.coarse hl (sq_pos_of_pos hr) le_rfl hx hy
  have h3 : h/r^2*(2*(a^2-2*r^2)*x-2*a-3*r^2) ≥ -2*B*r^2 := by
    have hh' : h/r^2 ≤ r^2 := (div_le_iff₀ (by positivity)).mpr (by linarith [w.fine])
    have hn : 0 ≤ a^2-2*r^2 := by linarith [w.sep,sq_nonneg r]
    have hm : -(2*B) ≤ 2*(a^2-2*r^2)*x-2*a-3*r^2 := by
      linarith [mul_nonneg hn hx,w.upper,w.small,sq_nonneg a]
    linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ h/r^2 by positivity),
      mul_le_mul_of_nonneg_left hh' hb0.le]
  have h4 : 2*(a^2-2*r^2)*x-2*a ≥ -(a*x-1)^2/(2*r)-6*B*r := by
    have h5 := sq_nonneg (a*(a*x-1)+2*r*(a^2-2*r^2))
    have h6 := mul_le_mul_of_nonneg_left (show (a^2-2*r^2)^2 ≤ a^2*B by
      have hl' : 0 ≤ a^2-2*r^2 := by linarith [w.sep,sq_nonneg r]
      rw [pow_two (a^2-2*r^2)]; exact mul_le_mul (by nlinarith) (by linarith [w.upper,sq_nonneg r]) hl' (sq_nonneg a)) (sq_nonneg r)
    have h7 : a*r ≤ B*a^2 := by nlinarith [w.sep,sq_nonneg (a-r),mul_le_mul_of_nonneg_right hb (sq_nonneg a)]
    have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg r)
    field_simp
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    linarith
  have h5 : (a*x-1)^2/(2*r)-14*B*r ≤ drift a h (r^2) l x y / r := by
    field_simp
    linarith
  have h6 : h*(12*B*r^2) ≤ 12*B*r := by
    have := mul_le_mul hhr hr2 (sq_nonneg r) hr.le
    linarith [mul_le_mul_of_nonneg_left (this.trans (by nlinarith : r*r ≤ r)) hb0.le]
  have h7 := mul_le_mul_of_nonneg_right w.sep (sub_nonneg.mpr hu)
  rw [neg_div] at h4
  linarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hu),
    mul_nonneg hh.le (sq_nonneg (a*u-1)),mul_le_mul_of_nonneg_right hb hr.le]
end Window
end GaussianComparison.Limit.Edge
