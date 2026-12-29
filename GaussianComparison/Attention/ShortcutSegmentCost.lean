import GaussianComparison.Attention.ShortcutSegmentSlope
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w z a b : E} {r T s : ℝ}

def tinyRead (X : Example E) (u a : E) :=
  |⟪X.x+u,a⟫_ℝ| ≤ 0.0000001 ∧ |⟪X.y-u,a⟫_ℝ| ≤ 0.0000001

structure PairLift (X : Fin n → Example E) (u : E) (i : Fin n) (a b : E) : Prop where
  xa : ⟪(X i).x+u,a⟫_ℝ = 1
  ya : ⟪(X i).y-u,a⟫_ℝ = 0
  xb : ⟪(X i).x+u,b⟫_ℝ = 0
  yb : ⟪(X i).y-u,b⟫_ℝ = 1
  na : √(n:ℝ)*‖a‖ ≤ 10
  nb : √(n:ℝ)*‖b‖ ≤ 10
  cross : ∀ j, j ≠ i → tinyRead (X j) u a ∧ tinyRead (X j) u b

def segmentBase (X : Example E) (u w a b : E) (T : ℝ) :=
  w+(T-⟪X.x+u,w⟫_ℝ) • a+(T-⟪X.y-u,w⟫_ℝ) • b

theorem tiny_step {x y f g A D : ℝ} (ht : 0 ≤ T) (hs : |s| ≤ T)
    (hf : |f| ≤ T) (hg : |g| ≤ T) (ha : |A| ≤ 0.0000001) (hb : |D| ≤ 0.0000001)
    (he : y = x+(T-f)*A+(T-g)*D+s*(A-D)) :
    y^2 ≤ 2*x^2+0.000000000001*T^2 := by
  have hi (p q : ℝ) (hp : |p| ≤ T) (hq : |q| ≤ 0.0000001) :
      |(T-p)*q| ≤ 2*T*0.0000001 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr (by constructor <;> linarith [abs_le.mp hp]))
      hq (abs_nonneg _) (by positivity)
  have hj : |s*(A-D)| ≤ T*0.0000002 := by
    rw [abs_mul]
    exact mul_le_mul hs ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) ht
  have hk : |y-x| ≤ 0.0000006*T := by
    rw [abs_le]
    constructor <;> linarith only [he,abs_le.mp (hi _ _ hf ha),abs_le.mp (hi _ _ hg hb),abs_le.mp hj]
  have hm := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at hm
  linarith only [hm,sq_nonneg (y-2*x),sq_nonneg T]

theorem tiny_cost (Y W : Example E) (ht : 0 ≤ T) (hs : |s| ≤ T)
    (hf : pairFieldsSq Y u w ≤ T^2) (ha : tinyRead W u a) (hb : tinyRead W u b) (z : E) :
    curveCost W u (segmentBase Y u w a b T+s • (a-b)) z ≤
      2*curveCost W u w z + 0.000000000032*T^2*pairFieldsSq W u z := by
  unfold pairFieldsSq at hf
  have hx : |⟪Y.x+u,w⟫_ℝ| ≤ T := by
    rw [← sq_le_sq₀ (abs_nonneg _) ht,sq_abs]
    linarith [sq_nonneg ⟪Y.y-u,w⟫_ℝ]
  have hy : |⟪Y.y-u,w⟫_ℝ| ≤ T := by
    rw [← sq_le_sq₀ (abs_nonneg _) ht,sq_abs]
    linarith [sq_nonneg ⟪Y.x+u,w⟫_ℝ]
  have h : pairFieldsSq W u (segmentBase Y u w a b T+s • (a-b)) ≤
      2*pairFieldsSq W u w+0.000000000002*T^2 := by
    simp only [pairFieldsSq,segmentBase,inner_add_right,inner_sub_right,real_inner_smul_right]
    exact (add_le_add (tiny_step (x := ⟪W.x+u,w⟫_ℝ) ht hs hx hy ha.1 hb.1 rfl)
      (tiny_step (x := ⟪W.y-u,w⟫_ℝ) ht hs hx hy ha.2 hb.2 rfl)).trans (le_of_eq (by ring))
  unfold curveCost
  have hz : 0 ≤ pairFieldsSq W u z := by unfold pairFieldsSq; positivity
  linarith only [hz,mul_le_mul_of_nonneg_right h hz]

theorem segment_cost {i : Fin n} (h : PairLift X u i a b)
    (ht : 1000 ≤ T) (hs : |s| ≤ T)
    (hf : pairFieldsSq (X i) u w ≤ T^2)
    (hc : ∑ j, curveCost (X j) u w (a-b) ≤ T^2/4000)
    (hz : ∑ j, pairFieldsSq (X j) u (a-b) ≤ 4000) :
    ∑ j ∈ univ.erase i, curveCost (X j) u (segmentBase (X i) u w a b T+s • (a-b)) (a-b)
      ≤ T^2/1000 := by
  refine (sum_le_sum fun j hj => tiny_cost _ _ (by linarith : 0 ≤ T) hs hf
    (h.cross j (mem_erase.mp hj).1).1 (h.cross j (mem_erase.mp hj).1).2 (a-b)).trans ?_
  apply (sum_le_sum_of_subset_of_nonneg (erase_subset i univ) ?_).trans
  · rw [sum_add_distrib,← mul_sum,← mul_sum]
    linarith only [hc,mul_le_mul_of_nonneg_left hz (sq_nonneg T),sq_nonneg T]
  · intro j _ _
    unfold curveCost pairFieldsSq
    positivity

end
end GaussianComparison.Attention.Shortcut
