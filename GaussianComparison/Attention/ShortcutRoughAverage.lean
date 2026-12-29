import GaussianComparison.Attention.ShortcutDualRow
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w : E} {r T R : ℝ}

theorem RoughDesign.dual_stack (h : RoughDesign X u) {z : Fin n → E}
    (hz : ∀ i v, (n:ℝ)^2*⟪z i,v⟫_ℝ^2 ≤ 12800*pairFieldsSq (X i) u v)
    (j : Fin n) : ∑ i, pairFieldsSq (X j) u (z i) ≤ 20480 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hi (v : E) (hv : diagGood n v) : ∑ i, ⟪v,z i⟫_ℝ^2 ≤ 10240 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
    rw [mul_sum]
    apply (sum_le_sum fun i _ => show (n:ℝ)^2*⟪v,z i⟫_ℝ^2 ≤ 12800*pairFieldsSq (X i) u v by
      rw [real_inner_comm]; exact hz i v).trans
    rw [← mul_sum]
    have hh := hv.2
    rw [real_inner_self_eq_norm_sq] at hh
    linarith only [h.stack v,mul_le_mul_of_nonneg_left hh hn.le]
  simp only [pairFieldsSq,sum_add_distrib]
  linarith only [hi _ (h.diag j).1,hi _ (h.diag j).2]

theorem RoughDesign.pick (h : RoughDesign X u) (hn : 0 < n) (w : E) :
    ∃ i a b, PairLift X u i a b ∧
      pairFieldsSq (X i) u w + ∑ j, curveCost (X j) u w (a-b) ≤ 4000000*(1+‖w‖^2) := by
  choose a b hb hz using h.lifts
  let z := fun i => a i-b i
  have hc (j : Fin n) : ∑ i, curveCost (X j) u w (z i) ≤
      (16*pairFieldsSq (X j) u w+2)*20480 := by
    unfold curveCost
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.dual_stack hz j) (by unfold pairFieldsSq; positivity)
  have hi := sum_le_sum (s := univ) fun j _ => hc j
  rw [sum_comm] at hi
  simp only [← sum_mul,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  by_contra! he
  have hh := sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    fun i _ => he i (a i) (b i) (hb i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold z at hi
  linarith only [hi,hh,h.stack w,mul_nonneg hn'.le (sq_nonneg ‖w‖),hn']

theorem RoughDesign.expand (h : RoughDesign X u) (hn : 0 < n) (hr : 0 ≤ r)
    (hw : 100000000*(1+‖w‖) ≤ R*√(n:ℝ)) :
    BallExpansion (update X r u) w R (20/(n*R)) (R/40000000) := by
  let T := R*√(n:ℝ)/100
  have ht : 1000 ≤ T := by unfold T; linarith [norm_nonneg w]
  have hi : 4000000*(1+‖w‖^2) ≤ T^2/4000 := by
    have he : 1000000*(1+‖w‖) ≤ T := by unfold T; linarith
    linarith only [pow_le_pow_left₀ (by positivity) he 2,norm_nonneg w,sq_nonneg ‖w‖]
  obtain ⟨i,a,b,hh,hc⟩ := h.pick hn w
  have hs : 0 ≤ ∑ j, curveCost (X j) u w (a-b) := by
    unfold curveCost pairFieldsSq
    positivity
  have hf : 0 ≤ pairFieldsSq (X i) u w := by unfold pairFieldsSq; positivity
  exact hh.expand h.bounded hr ht rfl (by linarith [sq_nonneg T]) (by linarith)
    ((h.stack (a-b)).trans (by linarith [hh.length.2.2]))

end
end GaussianComparison.Attention.Shortcut
