/-
Paper VII. Deterministic steps of the proportional sampling results.
The random design, moment estimates and limits are separate inputs.
-/
import Mathlib

namespace GaussianComparison.Attention.Proportional

/-- The order gap in the three-step projected response (Theorem 6.3). -/
theorem response_gap (A B u g r h : ℝ) :
    (B*A^2 + 2*A*u + B*(u+g) + r + h) -
      (B*A^2 + A*u + B*(u+g) + B*u + r) = (A-B)*u + h := by
  ring

/-- Nonempty open interval of teacher-to-position initial ratios yielding opposite rankings. -/
theorem opposite_rankings {A B u g r h C : ℝ} (hA : B < A) (hu : 0 < u)
    (hh : 0 ≤ h) (hc : 0 < C) :
    let early := B*A^2 + A*u + B*(u+g) + B*u + r
    let late := B*A^2 + 2*A*u + B*(u+g) + r + h
    early/C < late/C ∧ ∀ m c : ℝ, 0 < m → early/C < c/m → c/m < late/C →
      early*m < C*c ∧ C*c < late*m := by
  intro early late
  have gap : early < late := by
    apply sub_pos.mp
    rw [show late - early = _ from response_gap A B u g r h]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hA) hu) hh
  refine ⟨(div_lt_div_iff_of_pos_right hc).mpr gap, ?_⟩
  intro m c hm h₁ h₂
  rw [div_lt_div_iff₀ hc hm] at h₁
  rw [div_lt_div_iff₀ hm hc] at h₂
  rw [mul_comm C c]
  exact ⟨h₁, h₂⟩

/-- Separation of the critical duration coefficient from 20 in Theorem 6.4.
The logarithmic rate bounds must be supplied. -/
theorem duration_lower {P H U : ℝ} (hH : 0 < H) (h₁ : H < 385/10000)
    (h₂ : H-U < 27/1000) (h₃ : 128/1000 < P-U) :
    20 < (P-H)/(H*(P-U)) := by
  have h : 0 < P-U := by linarith
  rw [lt_div_iff₀ (mul_pos hH h)]
  nlinarith [mul_pos (sub_pos.mpr h₁) h]

section
variable {E : Type*} [NormedAddCommGroup E]

/-- The cone obstruction excludes two consecutive points in a sufficiently thin cone.
No restriction on the projection beyond the two displayed bounds is needed. -/
theorem cone_step {P F : E → E} {η C : ℝ} (hη : 0 < η) {w : E}
    (hw : w ≠ 0) (hg : ‖F w‖ ≤ C * ‖w‖) (hc : 2*η*‖w‖ ≤ ‖P (F w)‖) :
    η * ‖F w‖ < C * ‖P (F w)‖ ∨ C ≤ 0 := by
  by_cases h : C ≤ 0
  · exact Or.inr h
  have hp : 0 < C := lt_of_not_ge h
  left
  calc
    _ ≤ η * (C * ‖w‖) := mul_le_mul_of_nonneg_left hg hη.le
    _ < C * (2*η*‖w‖) := by
      nlinarith [mul_pos (mul_pos hp hη) (norm_pos_iff.mpr hw)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hp.le

/-- Accumulated error along a path before first exit. -/
theorem shadow_bound {x y : ℕ → E} {L δ R : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ δ)
    (h0 : x 0 = y 0) (T : ℕ)
    (growth : ∀ j < T, ‖x j‖ ≤ (L+δ)^j*R)
    (step : ∀ j < T, ‖x (j+1) - y (j+1)‖ ≤ L*‖x j-y j‖ + δ*‖x j‖) :
    ‖x T-y T‖ ≤ ((L+δ)^T-L^T)*R := by
  induction T with
  | zero => simp [h0]
  | succ t ih =>
    have h := ih (fun j hj => growth j (by omega)) (fun j hj => step j (by omega))
    refine le_trans (step t (by omega)) ?_
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h hL)
      (mul_le_mul_of_nonneg_left (growth t (by omega)) hd))
    rw [pow_succ, pow_succ]
    exact le_of_eq (by ring)

/-- If the linear lower bound beats the radius and the accumulated defect,
the nonlinear path must have exited by the indicated step. -/
theorem escape_by {x y : ℕ → E} {L δ R r : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ δ)
    (h0 : x 0 = y 0) (T : ℕ)
    (bound : ∀ j < T, ‖x j‖ < r → ‖x (j+1)‖ ≤ (L+δ)*‖x j‖)
    (step : ∀ j < T, ‖x j‖ < r →
      ‖x (j+1) - y (j+1)‖ ≤ L*‖x j-y j‖ + δ*‖x j‖)
    (init : ‖x 0‖ ≤ R)
    (large : r + ((L+δ)^T-L^T)*R ≤ ‖y T‖) :
    ∃ j ≤ T, r ≤ ‖x j‖ := by
  by_contra! hn
  have growth : ∀ j ≤ T, ‖x j‖ ≤ (L+δ)^j*R := by
    intro j
    induction j with
    | zero => simpa using init
    | succ i ih =>
      intro hi
      refine le_trans (bound i hi (hn i (by omega))) ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (add_nonneg hL hd)
  have err := shadow_bound hL hd h0 T (fun j hj => growth j hj.le)
    (fun j hj => step j hj (hn j hj.le))
  have triangle := norm_sub_norm_le (y T) (x T)
  rw [norm_sub_rev] at triangle
  linarith [hn T le_rfl]

end

/-- A symmetric linearisation controls the loss of norm growth in two consecutive
nonlinear steps. No condition on the top eigenvector is required. -/
theorem ratio_step {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : F → F} (symm : ∀ x y, inner ℝ x (M y) = inner ℝ (M x) y)
    {x y z : F} {a b : ℝ} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (h₁ : ‖y - M x‖ ≤ a * ‖x‖) (h₂ : ‖z - M y‖ ≤ b * ‖y‖) :
    ‖y‖ / ‖x‖ - a - b ≤ ‖z‖ / ‖y‖ := by
  have h₃ := (real_inner_le_norm (y - M x) y).trans
    (mul_le_mul_of_nonneg_right h₁ hy.le)
  have h₄ := (real_inner_le_norm x (M y - z)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_rev (M y) z).le.trans h₂) hx.le)
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h₃
  rw [inner_sub_right, symm] at h₄
  rw [le_div_iff₀ hy, sub_mul, sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add,
    sub_le_iff_le_add, div_le_iff₀ hx]
  nlinarith [real_inner_le_norm x z]

/-- A fast step with gain g sustains any positive rate l with 20 l² ≥ 22
and enough room for the pre-exit defect budget. -/
theorem persistent_growth_rate {l g : ℝ} (hl : 0 < l) (hsq : 22 ≤ 20*l^2) {x : ℕ → ℝ} {C r : ℝ} (hC : 0 ≤ C)
    (small : 21 * C * r^2 < g-l) (start : 0 < x 0)
    (fast : g ≤ x 1 / x 0) (T : ℕ)
    (inside : ∀ i ≤ T, 0 ≤ x i ∧ x i < r)
    (step : ∀ i < T, 0 < x i → 0 < x (i+1) →
      x (i+1) / x i - C * (x i)^2 - C * (x (i+1))^2 ≤ x (i+2) / x (i+1)) :
    l^T * x 0 ≤ x T := by
  have aux : ∀ j ≤ T, l^j * x 0 ≤ x j ∧
      g ≤ x (j+1) / x j + 21*C*(x j)^2 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨by simp, le_add_of_le_of_nonneg fast (by positivity)⟩
    | succ i ih =>
      intro hi
      obtain ⟨grow, inv⟩ := ih (by omega)
      have hpos : 0 < x i := lt_of_lt_of_le (by positivity) grow
      have hs := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hpos.le (inside i (by omega)).2.le 2) (show 0 ≤ 21*C by positivity)
      have gain : l * x i ≤ x (i+1) := (le_div_iff₀ hpos).mp (by linarith)
      have hp : 0 < x (i+1) := lt_of_lt_of_le (by positivity) gain
      have sq := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) gain 2) hC
      have hsq' := mul_le_mul_of_nonneg_right hsq (mul_nonneg hC (sq_nonneg (x i)))
      constructor
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left grow hl.le).trans gain
      · nlinarith only [step i hi hpos hp, inv, sq, hsq']
  exact (aux T le_rfl).1

/-- From a fast step, growth persists up to exit. The defect budget is
proportional to squared norm, hence grows by at least 1.0528² per step. -/
theorem persistent_growth {x : ℕ → ℝ} {C r : ℝ} (hC : 0 ≤ C)
    (small : 21 * C * r^2 < 1/10000) (start : 0 < x 0)
    (fast : 1.0529 ≤ x 1 / x 0) (T : ℕ)
    (inside : ∀ i ≤ T, 0 ≤ x i ∧ x i < r)
    (step : ∀ i < T, 0 < x i → 0 < x (i+1) →
      x (i+1) / x i - C * (x i)^2 - C * (x (i+1))^2 ≤ x (i+2) / x (i+1)) :
    1.0528^T * x 0 ≤ x T := by
  apply persistent_growth_rate (g := 1.0529) (by norm_num) (by norm_num) hC _ start fast T inside step
  linarith

end GaussianComparison.Attention.Proportional
