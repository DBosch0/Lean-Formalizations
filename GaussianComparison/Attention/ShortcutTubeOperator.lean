import GaussianComparison.Attention.ShortcutTubeField
import GaussianComparison.Attention.ShortcutApproxMode
import GaussianComparison.Attention.ShortcutTube
namespace GaussianComparison.Attention.Shortcut
open Real Finset Metric
open scoped InnerProductSpace
noncomputable section

def tubeOne (x y : ℝ) := |2*x-y| + |x|

theorem tube_field_block {A D k t s x y w z : ℝ}
    (hk : |k| ≤ 1) (ht : |t| ≤ 1/2) (hs : |s| ≤ 1/2)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (he : (x-w)^2+(y-z)^2 ≤ D^2)
    (h₁ : tubeOne w z+2.5*D ≤ A) (h₂ : tubeOne z w+2.5*D ≤ A) (a b : ℝ) :
    |fieldBlock k t s x y a b-fieldBlock k t s w z a b| ≤ 2*tubePoly A*D*(a^2+b^2) := by
  have hd' : (y-z)^2+(x-w)^2 ≤ D^2 := by rwa [add_comm]
  have cap (u v : ℝ) (h : tubeOne u v+2.5*D ≤ A) : gradientCap u v A :=
    gradient_cap_ball (w := u) (z := v) (D := 0) (by simp) le_rfl (by unfold tubeOne at h; linarith)
  have hl := tube_row_gap ht ha (gradient_cap_ball he hd h₁) (cap _ _ h₁) hd he a b
  have hr := tube_row_gap hs ha (gradient_cap_ball hd' hd h₂) (cap _ _ h₂) hd hd' b a
  simp only [fieldBlock,tube_row_identity]
  rw [show ∀ p q r u : ℝ, k/2*(2*p+2*q)-k/2*(2*r+2*u) =
    k*((p-r)+(q-u)) from fun _ _ _ _ => by ring,abs_mul]
  exact (mul_le_mul hk ((abs_add_le _ _).trans (add_le_add hl hr)) (abs_nonneg _) zero_le_one).trans
    (le_of_eq (by ring))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {X : Fin n → Example E} {u w v : E} {A M S R : ℝ}

structure TubeDesign (X : Fin n → Example E) (u : E) (M S : ℝ) : Prop where
  op : 0 ≤ M
  stack : 0 ≤ S
  row : ∀ i z, pairFieldsSq (X i) u z ≤ (M*‖z‖)^2
  total : ∀ z, ∑ i, pairFieldsSq (X i) u z ≤ S*n*‖z‖^2
  weights : ∀ i, |(X i).k| ≤ 1 ∧ |(X i).t| ≤ 1/2 ∧ |(X i).s| ≤ 1/2

def TubeCaps (X : Fin n → Example E) (u w : E) (a : ℝ) :=
  ∀ i, let x := ⟪(X i).x+u,w⟫_ℝ
       let y := ⟪(X i).y-u,w⟫_ℝ
       tubeOne x y ≤ a ∧ tubeOne y x ≤ a

theorem TubeDesign.row_gap (h : TubeDesign X u M S) (ha : 0 ≤ A)
    (hc : TubeCaps X u w (A-2.5*(M*R))) (hv : v ∈ closedBall w R) (i : Fin n) (z : E) :
    |pairCurve (X i) u v z-pairCurve (X i) u w z| ≤
      2*tubePoly A*(M*dist v w)*pairFieldsSq (X i) u z := by
  have hd := h.row i (v-w)
  rw [pairFieldsSq,inner_sub_right,inner_sub_right,← dist_eq_norm] at hd
  have hi := hc i
  dsimp only at hi
  rw [pair_as_block,pair_as_block]
  unfold blockTest pairFieldsSq
  have hr := mul_le_mul_of_nonneg_left (mem_closedBall.mp hv) h.op
  exact tube_field_block (h.weights i).1 (h.weights i).2.1 (h.weights i).2.2 ha
    (mul_nonneg h.op dist_nonneg) hd (by linarith) (by linarith) _ _

theorem TubeDesign.operator_gap (h : TubeDesign X u M S) (hn : 0 < n) (ha : 0 ≤ A)
    (hc : TubeCaps X u w (A-2.5*(M*R))) (hv : v ∈ closedBall w R) (r : ℝ) :
    ‖fderiv ℝ (update X r u) v - fderiv ℝ (update X r u) w‖ ≤
      4*M*S*tubePoly A*dist v w := by
  have hp := tubePoly_nonneg ha
  have hm := h.op
  have hs := h.stack
  have hd := dist_nonneg (x := v) (y := w)
  have he (z : E) :
      |stepCurve X r u v z-stepCurve X r u w z| ≤ 4*M*S*tubePoly A*dist v w*‖z‖^2 := by
    have ht := (abs_sum_le_sum_abs _ univ).trans
      (sum_le_sum (fun i _ => h.row_gap ha hc hv i z))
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

theorem TubeDesign.step (h : TubeDesign X u M S) (hn : 0 < n) (ha : 0 ≤ A)
    (hc : TubeCaps X u w (A-2.5*(M*R))) {e q r B : ℝ}
    (hr : 0 ≤ R) (hb : 4*M*S*tubePoly A ≤ B)
    (he : dist (update X r u w) v ≤ e) (hq : ‖fderiv ℝ (update X r u) w‖ ≤ q) :
    StepTest (update X r u) w v R e q B := by
  have h₁ := h.op
  have h₂ := h.stack
  have h₃ := tubePoly_nonneg ha
  exact ⟨hr,le_trans (by positivity) hb,he,hq,fun y _ =>
    (smooth_gate X r u).differentiable (by simp) y,fun y hy =>
    (h.operator_gap hn ha hc hy r).trans (mul_le_mul_of_nonneg_right hb dist_nonneg)⟩

theorem TubeDesign.passage_step (h : TubeDesign X u 12 10) (hn : 0 < n) (ha : 0 ≤ A)
    (hc : TubeCaps X u w (A-0.001)) {e q r : ℝ} (hr : 0 ≤ R) (hr' : R ≤ 1/10^5)
    (he : dist (update X r u w) v ≤ e) (hq : ‖fderiv ℝ (update X r u) w‖ ≤ q) :
    StepTest (update X r u) w v R e q (480*(0.2*A^3+1.3*A)) := by
  refine h.step hn ha ?_ hr ?_ he hq
  · intro i
    have hh := hc i
    dsimp only at hh ⊢
    constructor <;> linarith
  · unfold tubePoly
    linarith
end
end GaussianComparison.Attention.Shortcut
