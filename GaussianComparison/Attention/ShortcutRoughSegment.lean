import GaussianComparison.Attention.ShortcutSegmentCost
namespace GaussianComparison.Attention.Shortcut
open Real Finset Set
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w a b : E} {r T s R : ℝ} {i : Fin n}

theorem PairLift.length (h : PairLift X u i a b) :
    0 < ‖a-b‖ ∧ √(n:ℝ)*‖a-b‖ ≤ 20 ∧ n*‖a-b‖^2 ≤ (400:ℝ) := by
  have hi : √(n:ℝ)*‖a-b‖ ≤ 20 := by
    apply (mul_le_mul_of_nonneg_left (norm_sub_le a b) (sqrt_nonneg _)).trans
    rw [mul_add]
    linarith [h.na,h.nb]
  have hz := pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_pow,sq_sqrt (by positivity)] at hz
  refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr ?_),hi,by linarith⟩
  intro he
  have hh := h.xa
  rw [he,h.xb] at hh
  norm_num at hh

theorem PairLift.inside (h : PairLift X u i a b) (ht : 0 ≤ T) (hs : |s| ≤ T)
    (hf : pairFieldsSq (X i) u w ≤ T^2) :
    √(n:ℝ)*‖segmentBase (X i) u w a b T+s • (a-b)-w‖ ≤ 60*T := by
  have hi {z : E} {x : ℝ} (hz : √(n:ℝ)*‖z‖ ≤ 10) (hx : x^2 ≤ T^2) :
      √(n:ℝ)*‖(T-x) • z‖ ≤ 20*T := by
    have hh : |x| ≤ T := by rw [← sq_le_sq₀ (abs_nonneg _) ht,sq_abs]; exact hx
    rw [norm_smul,Real.norm_eq_abs,mul_left_comm]
    exact (mul_le_mul (show |T-x| ≤ 2*T from abs_le.mpr (by constructor <;> linarith [abs_le.mp hh])) hz (by positivity) (by positivity)).trans (by linarith)
  have hj : √(n:ℝ)*‖s • (a-b)‖ ≤ 20*T := by
    rw [norm_smul,Real.norm_eq_abs,mul_left_comm]
    exact (mul_le_mul hs h.length.2.1 (by positivity) ht).trans (by linarith)
  unfold pairFieldsSq at hf
  have ha := hi h.na (show ⟪(X i).x+u,w⟫_ℝ^2 ≤ T^2 from
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) hf)
  have hb := hi h.nb (show ⟪(X i).y-u,w⟫_ℝ^2 ≤ T^2 from
    le_trans (le_add_of_nonneg_left (sq_nonneg _)) hf)
  rw [segmentBase,add_assoc w,add_assoc w,add_sub_cancel_left]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) (sqrt_nonneg _)).trans
  rw [mul_add,mul_add]
  linarith

theorem PairLift.slope (h : PairLift X u i a b) (hb : ∀ j, boundedExample (X j))
    (hr : 0 ≤ r) (ht : 1000 ≤ T) (hs : 0 ≤ s) (hs' : s*T ≤ 0.01)
    (hf : pairFieldsSq (X i) u w ≤ T^2)
    (hc : ∑ j, curveCost (X j) u w (a-b) ≤ T^2/4000)
    (hz : ∑ j, pairFieldsSq (X j) u (a-b) ≤ 4000) :
    stepCurve X r u (segmentBase (X i) u w a b T+s • (a-b)) (a-b) ≤ -(T^2/(200*n)) := by
  apply adverse_slope i hb hr ht h.length.2.2 _ (segment_cost h ht
    (abs_le.mpr (by constructor <;> nlinarith)) hf hc hz)
  apply dominant_pair (hb i) _ _ _ _ (by linarith : 100 ≤ T) hs hs'
  all_goals simp only [segmentBase,inner_add_right,inner_sub_right,real_inner_smul_right,
    h.xa,h.xb,h.ya,h.yb]; ring

def BallExpansion (f : E → E) (w : E) (R D c : ℝ) :=
  ∃ x y : E, ‖x-w‖ < R ∧ ‖y-w‖ < R ∧ 0 < ‖y-x‖ ∧ ‖y-x‖ ≤ D ∧ c ≤ ‖f y-f x‖

theorem PairLift.expand (h : PairLift X u i a b) (hb : ∀ j, boundedExample (X j))
    (hr : 0 ≤ r) (ht : 1000 ≤ T) (he : T = R*√(n:ℝ)/100)
    (hf : pairFieldsSq (X i) u w ≤ T^2)
    (hc : ∑ j, curveCost (X j) u w (a-b) ≤ T^2/4000)
    (hz : ∑ j, pairFieldsSq (X j) u (a-b) ≤ 4000) :
    BallExpansion (update X r u) w R (20/(n*R)) (R/40000000) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hn' := sqrt_pos_of_pos hn
  have ht' : 0 < T := by linarith
  have hR : 0 < R := pos_of_mul_pos_left (by linarith : 0 < R*√(n:ℝ)) hn'.le
  let x := segmentBase (X i) u w a b T
  let m := 0.01/T
  have hm : 0 < m := by unfold m; positivity
  have hm' : m*T = 0.01 := div_mul_cancel₀ _ ht'.ne'
  have hi (s : ℝ) (hs : |s| ≤ T) : ‖x+s • (a-b)-w‖ < R := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    exact (h.inside ht'.le hs hf).trans_lt (by linarith)
  have hg := segment_gain X r u x (a-b) hm (B := T^2/(200*n)) (fun s hs =>
    h.slope hb hr ht hs.1.le ((mul_le_mul_of_nonneg_right hs.2.le ht'.le).trans hm'.le) hf hc hz)
  refine ⟨x,x+m • (a-b),by simpa using hi 0 (by simpa using ht'.le),
    hi m (by rw [abs_of_pos hm]; nlinarith),?_⟩
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hm]
  refine ⟨mul_pos hm h.length.1,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ = (m*T)*(√(n:ℝ)*‖a-b‖)*100 := by
        rw [he]; ring_nf; rw [sq_sqrt hn.le]; ring
      _ ≤ 20 := by rw [hm']; linarith [h.length.2.1]
  · apply le_of_mul_le_mul_right _ h.length.1
    apply le_trans _ hg
    rw [show T^2/(200*n)*m = T*0.01/(200*n) by rw [← hm']; ring]
    rw [le_div_iff₀ (by positivity),he]
    have hj := mul_le_mul_of_nonneg_left h.length.2.1 (mul_nonneg hR.le hn'.le)
    rw [← mul_assoc, mul_assoc R,← sq,sq_sqrt hn.le] at hj
    linarith

end
end GaussianComparison.Attention.Shortcut
