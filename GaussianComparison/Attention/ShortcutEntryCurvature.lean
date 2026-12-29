import GaussianComparison.Attention.ShortcutTubeOperator
namespace GaussianComparison.Attention.Shortcut
open Real Finset Metric
open scoped InnerProductSpace
noncomputable section

variable {A D H k s t x y w z : ℝ}

theorem gradient_cap_move (h : gradientCap w z H) (hh : 0 ≤ H)
    (he : gradientCap (x-w) (y-z) D) (hd : 0 ≤ D) :
    gradientCap x y (H+D) := by
  have ht : (2*w-z)*(2*(x-w)-(y-z))+w*(x-w) ≤ H*D := by
    have ha := mul_le_mul (show (2*w-z)^2+w^2 ≤ H^2 from h)
      (show (2*(x-w)-(y-z))^2+(x-w)^2 ≤ D^2 from he) (by positivity) (sq_nonneg _)
    apply le_of_sq_le_sq _ (mul_nonneg hh hd)
    linarith only [ha,sq_nonneg ((2*w-z)*(x-w)-w*(2*(x-w)-(y-z)))]
  unfold gradientCap at *
  linarith

theorem gradient_cap_mono (h : gradientCap x y H) (hh : 0 ≤ H) (ha : H ≤ A) :
    gradientCap x y A :=
  le_trans h (pow_le_pow_left₀ hh ha 2)

theorem entry_row_bound (ht : |t| ≤ 1/2) (hw : gradientCap w z H) (hh : 0 ≤ H)
    (hd : 0 ≤ D) (he : (x-w)^2+(y-z)^2 ≤ D^2) (hD : 2.5*D ≤ 1) (a b : ℝ) :
    |tubeRow t x y a b-tubeRow t w z a b| ≤ tubePoly (H+1)*D*(a^2+b^2) := by
  have hm := gradient_cap_move hw hh (gradient_cap_step he) (by positivity)
  exact tube_row_gap ht (by positivity) (gradient_cap_mono hm (by positivity) (by linarith))
    (gradient_cap_mono hw hh (by linarith)) hd he a b

theorem entry_pair_bound {K : ℝ} (hk : |k| ≤ K) (ht : |t| ≤ 1/2) (hs : |s| ≤ 1/2)
    (h₁ : gradientCap w z H) (h₂ : gradientCap z w H) (hh : 0 ≤ H)
    (hd : 0 ≤ D) (he : (x-w)^2+(y-z)^2 ≤ D^2) (hD : 2.5*D ≤ 1) (a b : ℝ) :
    |fieldBlock k t s x y a b-fieldBlock k t s w z a b| ≤
      2*K*tubePoly (H+1)*D*(a^2+b^2) := by
  have he' : (y-z)^2+(x-w)^2 ≤ D^2 := by rwa [add_comm]
  have hl := entry_row_bound ht h₁ hh hd he hD a b
  have hr := entry_row_bound hs h₂ hh hd he' hD b a
  simp only [fieldBlock,tube_row_identity]
  rw [show ∀ p q r u : ℝ, k/2*(2*p+2*q)-k/2*(2*r+2*u) =
    k*((p-r)+(q-u)) from fun _ _ _ _ => by ring,abs_mul]
  exact (mul_le_mul hk ((abs_add_le _ _).trans (add_le_add hl hr)) (abs_nonneg _)
    ((abs_nonneg _).trans hk)).trans (le_of_eq (by ring))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {X : Fin n → Example E} {u w v : E} {M S R K : ℝ}

structure EntryDesign (X : Fin n → Example E) (u : E) (M S K : ℝ) : Prop where
  gram : 0 ≤ K
  op : 0 ≤ M
  stack : 0 ≤ S
  row : ∀ i z, pairFieldsSq (X i) u z ≤ (M*‖z‖)^2
  total : ∀ z, ∑ i, pairFieldsSq (X i) u z ≤ S*n*‖z‖^2
  weights : ∀ i, |(X i).k| ≤ K ∧ |(X i).t| ≤ 1/2 ∧ |(X i).s| ≤ 1/2

def EntryCaps (X : Fin n → Example E) (u w : E) (a : ℝ) :=
  ∀ i, let x := ⟪(X i).x+u,w⟫_ℝ
       let y := ⟪(X i).y-u,w⟫_ℝ
       gradientCap x y a ∧ gradientCap y x a

theorem EntryDesign.row_gap (h : EntryDesign X u M S K) (ha : 0 ≤ H) (hr : 2.5*(M*R) ≤ 1)
    (hc : EntryCaps X u w H) (hv : v ∈ closedBall w R) (i : Fin n) (z : E) :
    |pairCurve (X i) u v z-pairCurve (X i) u w z| ≤
      2*K*tubePoly (H+1)*(M*dist v w)*pairFieldsSq (X i) u z := by
  have hd := h.row i (v-w)
  rw [pairFieldsSq,inner_sub_right,inner_sub_right,← dist_eq_norm] at hd
  have hi := hc i
  dsimp only at hi
  rw [pair_as_block,pair_as_block]
  unfold blockTest pairFieldsSq
  have hr₁ := mul_le_mul_of_nonneg_left (mem_closedBall.mp hv) h.op
  exact entry_pair_bound (h.weights i).1 (h.weights i).2.1 (h.weights i).2.2 hi.1 hi.2 ha
    (mul_nonneg h.op dist_nonneg) hd (by linarith) _ _

theorem EntryDesign.operator_gap (h : EntryDesign X u M S K) (hn : 0 < n) (ha : 0 ≤ H) (hr : 2.5*(M*R) ≤ 1)
    (hc : EntryCaps X u w H) (hv : v ∈ closedBall w R) (r : ℝ) :
    ‖fderiv ℝ (update X r u) v - fderiv ℝ (update X r u) w‖ ≤
      4*M*S*K*tubePoly (H+1)*dist v w := by
  have hp := tubePoly_nonneg (show 0 ≤ H+1 by positivity)
  have hk := h.gram
  have hm := h.op
  have hs := h.stack
  have hd := dist_nonneg (x := v) (y := w)
  have he (z : E) :
      |stepCurve X r u v z-stepCurve X r u w z| ≤ 4*M*S*K*tubePoly (H+1)*dist v w*‖z‖^2 := by
    have ht := (abs_sum_le_sum_abs _ univ).trans
      (sum_le_sum (fun i _ => h.row_gap ha hr hc hv i z))
    rw [sum_sub_distrib,← Finset.mul_sum] at ht
    have hh := ht.trans (mul_le_mul_of_nonneg_left (h.total z) (by positivity))
    have hn' : 0 < (n:ℝ) := by positivity
    rw [stepCurve,stepCurve,sub_sub_sub_cancel_left,abs_sub_comm,← mul_sub,abs_mul,
      abs_of_pos (show 0 < 2*(n:ℝ)⁻¹ by positivity)]
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(n:ℝ)⁻¹)).trans
    exact le_of_eq (by field_simp; ring)
  have H (z : E) := he z
  simp_rw [line_fderiv,abs_le] at H
  refine symmetric_form_norm ?_ (by positivity) ?_ ?_
  · intro x y
    change ⟪(_ - _ : E →L[ℝ] E) x,y⟫_ℝ = ⟪x,(_ - _ : E →L[ℝ] E) y⟫_ℝ
    simp only [sub_apply,inner_sub_left,inner_sub_right,gate_symmetric]
  · intro x
    rw [sub_apply,inner_sub_left]
    exact (H x).2
  · intro x
    rw [sub_apply,inner_sub_left,neg_mul]
    exact (H x).1

end
end GaussianComparison.Attention.Shortcut
