import GaussianComparison.Attention.ShortcutCurvature
import GaussianComparison.Attention.ShortcutAnalyticNull

/-! Paper VII, Theorem 7.1. Quantitative estimates before departure. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {M : E →L[ℝ] E} {L C K b r : ℝ} {x y : E}

structure Departure (f : E → E) (M : E →L[ℝ] E) (L C : ℝ) : Prop where
  expands : 1 < L
  bound : ∀ x, ‖M x‖ ≤ L*‖x‖
  positive : 0 < C
  zero : f 0 = 0
  change : ∀ {r : ℝ} {x y : E}, ‖x‖ ≤ r → ‖y‖ ≤ r →
    ‖(f x - M x) - (f y - M y)‖ ≤ C*r^2*‖x-y‖

structure DepartureRadius (L C K b : ℝ) : Prop where
  barrier : 8*C ≤ K*(L^3-L)
  pos : 0 < K
  radius : 0 < b
  small : K*b^2 ≤ 1

theorem Departure.radius (h : Departure f M L C) : ∃ K b, DepartureRadius L C K b := by
  have he := h.expands
  have hc := h.positive
  have hd : 0 < L^3-L := by
    rw [show L^3-L = L*(L+1)*(L-1) by ring]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  let k := 8*C/(L^3-L)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,√(1/k),le_of_eq (div_mul_cancel₀ _ hd.ne').symm,hk,by positivity,?_⟩
  rw [sq_sqrt (by positivity)]
  exact (mul_one_div_cancel hk.ne').le

theorem Departure.lip (h : Departure f M L C) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖f x-f y‖ ≤ (L+C*r^2)*‖x-y‖ := by
  have ht := norm_le_norm_sub_add (f x-f y) (M (x-y))
  rw [map_sub,show f x - f y - (M x-M y) = (f x-M x)-(f y-M y) by abel,
    ← map_sub] at ht
  exact ht.trans ((add_le_add (h.change hx hy) (h.bound _)).trans (le_of_eq (by ring)))

theorem Departure.error (h : Departure f M L C) (hx : ‖x‖ ≤ r) :
    ‖f x-M x‖ ≤ C*r^2*‖x‖ := by
  simpa [h.zero] using h.change hx (show ‖(0:E)‖ ≤ r by simpa using (norm_nonneg _).trans hx)

theorem DepartureRadius.one (d : DepartureRadius L C K b) (hr : 0 ≤ r) (hb : r ≤ b) :
    1+K*r^2 ≤ 2 := by
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hb 2) d.pos.le,d.small]

theorem Departure.barrier (h : Departure f M L C) (d : DepartureRadius L C K b)
    (hr : 0 ≤ r) (hb : r ≤ b) :
    (L+C*(2*r)^2)*(1+K*r^2) ≤ (1+K*(L*r)^2)*L := by
  have hc := h.positive
  have he := mul_le_mul_of_nonneg_left (d.one hr hb) (show 0 ≤ C*(2*r)^2 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right d.barrier (sq_nonneg r)]

theorem Departure.growth (h : Departure f M L C) (d : DepartureRadius L C K b)
    (hx : ‖x‖ ≤ r) (n : ℕ) (hb : L^n*r ≤ b) :
    ‖f^[n] x‖ ≤ (1+K*(L^n*r)^2)*(L^n*r) := by
  have hl := zero_lt_one.trans h.expands
  have hr := (norm_nonneg _).trans hx
  have hc := h.positive
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul]
    exact hx.trans (le_mul_of_one_le_left hr (le_add_of_nonneg_right
      (mul_nonneg d.pos.le (sq_nonneg _))))
  | succ n ih =>
    simp only [pow_succ' L n,mul_assoc L (L^n) r] at hb ⊢
    have ht : 0 ≤ L^n*r := by positivity
    have hn := (le_mul_of_one_le_left ht h.expands.le).trans hb
    have hu := ih hn
    have hv := hu.trans (mul_le_mul_of_nonneg_right (d.one ht hn) ht)
    have hw := h.lip hv (show ‖(0:E)‖ ≤ 2*(L^n*r) by rw [norm_zero]; positivity)
    rw [h.zero,sub_zero,sub_zero] at hw
    rw [Function.iterate_succ_apply']
    exact hw.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans
      (by linarith only [mul_le_mul_of_nonneg_right (h.barrier d ht hn) ht]))


theorem Departure.doubled (h : Departure f M L C) (d : DepartureRadius L C K b)
    (hx : ‖x‖ ≤ r) (n : ℕ) (hb : L^n*r ≤ b) : ‖f^[n] x‖ ≤ 2*(L^n*r) := by
  have ht := mul_nonneg (pow_nonneg (zero_lt_one.trans h.expands).le n) ((norm_nonneg _).trans hx)
  exact (h.growth d hx n hb).trans (mul_le_mul_of_nonneg_right (d.one ht hb) ht)

theorem Departure.iter_lip (h : Departure f M L C) (d : DepartureRadius L C K b)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) (hb : L^n*r ≤ b) :
    ‖f^[n] x-f^[n] y‖ ≤ 2*L^n*‖x-y‖ := by
  have hl := zero_lt_one.trans h.expands
  have hr := (norm_nonneg _).trans hx
  have hc := h.positive
  suffices ‖f^[n] x-f^[n] y‖ ≤ (1+K*(L^n*r)^2)*(L^n*‖x-y‖) by
    rw [mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_right (d.one (by positivity) hb) (by positivity))
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right
      (mul_nonneg d.pos.le (sq_nonneg _)))
  | succ n ih =>
    simp only [pow_succ' L n,mul_assoc L (L^n)] at hb ⊢
    have ht : 0 ≤ L^n*r := by positivity
    have hn := (le_mul_of_one_le_left ht h.expands.le).trans hb
    have hp := h.lip (h.doubled d hx n hn) (h.doubled d hy n hn)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply hp.trans ((mul_le_mul_of_nonneg_left (ih hn) (by positivity)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right (h.barrier d ht hn) (show 0 ≤ L^n*‖x-y‖ by positivity)]

theorem Departure.iter_error (h : Departure f M L C) (d : DepartureRadius L C K b)
    (hx : ‖x‖ ≤ r) (n : ℕ) (hb : L^n*r ≤ b) :
    ‖f^[n] x-M^[n] x‖ ≤ K*(L^n*r)^3 := by
  have hl := zero_lt_one.trans h.expands
  have hr := (norm_nonneg _).trans hx
  have hc := h.positive
  have hk := d.pos
  induction n with
  | zero => rw [Function.iterate_zero_apply,Function.iterate_zero_apply,sub_self,norm_zero]; positivity
  | succ n ih =>
    simp only [pow_succ' L n,mul_assoc L (L^n)] at hb ⊢
    have ht : 0 ≤ L^n*r := by positivity
    have hn := (le_mul_of_one_le_left ht h.expands.le).trans hb
    have hp := h.doubled d hx n hn
    have he := (h.error hp).trans (mul_le_mul_of_nonneg_left hp (by positivity))
    have hg := (h.bound (f^[n] x-M^[n] x)).trans (mul_le_mul_of_nonneg_left (ih hn) hl.le)
    rw [map_sub] at hg
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rw [← dist_eq_norm]
    apply (dist_triangle _ (M (f^[n] x)) _).trans
    rw [dist_eq_norm,dist_eq_norm]
    linarith only [he,hg,mul_le_mul_of_nonneg_right d.barrier (pow_nonneg ht 3)]
end
end GaussianComparison.Attention.Shortcut
