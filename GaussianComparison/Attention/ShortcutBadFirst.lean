import GaussianComparison.Attention.ShortcutChordChoice
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w y : E} {r T R : ℝ} {i : Fin n}

def rawCost (x : ℝ) := x^2

theorem diagonal_sum (Y : Example E) (u w : E) :
    logit (Y.x+u) (Y.p+2 • u) w+logit (Y.y-u) (-(Y.p+2 • u)) w =
      ⟪deltaRow Y u,w⟫_ℝ^2 := by
  have hi : Y.p+2 • u = deltaRow Y u := by unfold deltaRow Example.p; rw [two_smul]; abel
  simp only [logit,hi,deltaRow,inner_sub_left,inner_neg_left]
  ring

theorem first_pair_cost {Y : Example E} (hk : 0.4 ≤ Y.k)
    (ht : 10^11 ≤ T) (hw : |⟪deltaRow Y u,w⟫_ℝ| ≤ 1)
    (hy : T/10^9 ≤ |⟪deltaRow Y u,y⟫_ℝ|) :
    T^4/10^38 ≤ pairChange rawCost Y u w (y-w) := by
  let a := logit (Y.x+u) (Y.p+2 • u) y-logit (Y.x+u) (Y.p+2 • u) w
  let b := logit (Y.y-u) (-(Y.p+2 • u)) y-logit (Y.y-u) (-(Y.p+2 • u)) w
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hw 2
  have h₂ := pow_le_pow_left₀ (by linarith) hy 2
  rw [sq_abs] at h₁ h₂
  have hi : T^2/(2*10^18) ≤ a+b := by
    unfold a b
    linarith only [h₁,h₂,diagonal_sum Y u w,diagonal_sum Y u y,pow_le_pow_left₀ (by norm_num) ht 2]
  rw [pairChange,add_sub_cancel]
  change _ ≤ Y.k*(a^2+b^2)
  apply le_trans _ (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ a^2+b^2))
  linarith only [pow_le_pow_left₀ (by positivity) hi 2,sq_nonneg (a-b),pow_nonneg (sq_nonneg T) 2]

theorem pair_cost_nonneg (Y : Example E) (hk : 0 ≤ Y.k) (u w y : E) :
    0 ≤ pairChange rawCost Y u w y := by
  unfold pairChange rawCost
  positivity

theorem RoughDesign.raw_large (h : RoughDesign X u) (i : Fin n) (hr : 0 ≤ r)
    (hp : 0 < R) (ht : 10^11 ≤ R*√(n:ℝ)) :
    ∃ w, ‖w‖ = R ∧ update X r u w ≠ w ∧
      n*R^4/10^38 ≤ designChange rawCost X u w (update X r u w-w) := by
  obtain ⟨w,hw,hi,hj⟩ := h.sphere_start i hr hp ht
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  refine ⟨w,hw,fun he => ?_,?_⟩
  · rw [he] at hj
    linarith
  rw [designChange,Fintype.card_fin,← div_eq_inv_mul,le_div_iff₀ hn]
  apply le_trans _ (single_le_sum (f := fun j => pairChange rawCost (X j) u w (update X r u w-w))
    (fun j _ => pair_cost_nonneg _ (by linarith [(h.bounded j).2.2.1]) _ _ _) (mem_univ i))
  apply le_trans _ (first_pair_cost (h.bounded i).2.2.1 ht hi hj)
  rw [mul_pow,show √(n:ℝ)^4 = (n:ℝ)^2 by rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_sqrt hn.le]]
  exact le_of_eq (by ring)

theorem RoughDesign.growth (h : RoughDesign X u) (hv : ∀ i, validPair (X i))
    (hr : |1-2*r| ≤ 1) (w : E) : ‖update X r u w‖ ≤ 513*‖w‖ := by
  by_cases hn : n = 0
  · subst n
    have hh : update X r u w = (1-2*r) • w := by
      simp [update,empGrad]; module
    rw [hh,norm_smul,Real.norm_eq_abs]
    gcongr; linarith
  have : NeZero n := ⟨hn⟩
  have hs : StackControl X u 4 := by
    intro z
    simp_rw [field_sq]
    linarith only [h.stack z,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖z‖)]
  exact (update_growth (by norm_num) hv hs r w).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end
end GaussianComparison.Attention.Shortcut
