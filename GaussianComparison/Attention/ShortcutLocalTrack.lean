import GaussianComparison.Attention.ShortcutLocalNorm

namespace GaussianComparison.Attention.Shortcut
open Real ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {X : TrainingPairs E n} {v g w : E} {d r : ℝ}

theorem change_split {m a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 4 ≤ k)
    (hm : 0 ≤ m) (hu : m ≤ 1) (hc : m ≤ 8*(a+b)) :
    m^2*a ≤ (k^2)^2*a^3 + (4/k)^2*b := by
  have hp : 0 < k := by linarith
  have hh : 16 ≤ k^2 := by nlinarith
  by_cases hi : m ≤ k^2*a
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hi 2) ha).trans
    exact le_of_eq (by ring)
  apply le_add_of_nonneg_of_le (by positivity)
  have hj : 16*a ≤ m := (mul_le_mul_of_nonneg_right hh ha).trans (le_of_not_ge hi)
  have hs : m^2 ≤ 1 := by nlinarith
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hi) (sq_nonneg m),
    mul_le_mul_of_nonneg_right hs hm,hj,hc]

theorem field_split_change (Y : Example E) (g w z : E) {k : ℝ} (hk : 4 ≤ k) :
    (localChange Y g w*fieldSize Y g z)^2 ≤
      (k^2)^2*fieldSize Y g z^6 + (4/k)^2*pairFieldsSq Y g (w-z) := by
  rw [mul_pow,show 6 = 2*3 from rfl,pow_mul]
  obtain ⟨hm,hu⟩ := local_change_range Y g w
  apply change_split (sq_nonneg _) (by unfold pairFieldsSq; positivity) hk hm hu
  apply (min_le_right _ _).trans
  rw [field_sq]
  simp only [pairFieldsSq,inner_sub_right]
  linarith only [sq_nonneg (⟪Y.x+g,w⟫_ℝ-2*⟪Y.x+g,z⟫_ℝ),
    sq_nonneg (⟪Y.y-g,w⟫_ℝ-2*⟪Y.y-g,z⟫_ℝ)]

theorem local_track {z : E} {k a L : ℝ} (hk : 4 ≤ k) (ha : 0 ≤ a)
    (hn : 0 < n) (hu : ‖g‖ ≤ 1) (h : FieldBound X 1.14)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2)
    (hs : ∑ i, fieldSize (sampleDesign v d X i) g z ^ 6 ≤ n*a^2)
    (hl : ‖localStep (sampleDesign v d X) r g w‖ ≤ L) :
    let Y := sampleDesign v d X
    ‖update Y r g w-linearStep Y r g z‖ ≤ (L+144/k)*‖w-z‖+12*k^2*a := by
  intro Y
  have hp : 0 < k := by linarith
  have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ => field_split_change (Y i) g w z hk
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hi
  have hb : ‖localStep Y r g w z-linearStep Y r g z‖ ≤ 12*k^2*a+144/k*‖w-z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
    apply (changed_column_sq v g z g w d r hn hu h hg).trans
    apply (mul_le_mul_of_nonneg_left (hi.trans (add_le_add
      (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (shifted_stack_three v g d hu h (w-z)) (sq_nonneg _))))
      (by norm_num : (0:ℝ) ≤ 144)).trans
    rw [add_sq,add_right_comm,add_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_of_eq (by ring)
  rw [← local_update]
  rw [← dist_eq_norm]
  apply (dist_triangle _ (localStep Y r g w z) _).trans
  rw [dist_eq_norm,dist_eq_norm]
  rw [← map_sub]
  linarith only [hb,((localStep Y r g w).le_opNorm (w-z)).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))]


theorem cubic_tracking {s : ℕ → ℝ} {e : ℕ → ℝ} {l L D b : ℝ}
    (hd : 0 ≤ D) (hl : 1 ≤ l) (hL : 0 ≤ L) (hgap : L+0.003 ≤ l^3)
    (hs : ∀ i, 0 ≤ s i) (h0 : e 0 = 0)
    (step : ∀ i, s i ≤ b → e i ≤ 400*D*(s i)^3 → e (i+1) ≤ L*e i+D*(s i)^3)
    (i : ℕ) (grow : ∀ j < i, l*s j ≤ s (j+1)) (hi : s i ≤ b) :
    e i ≤ 400*D*(s i)^3 := by
  induction i with
  | zero => rw [h0]; have := hs 0; positivity
  | succ i ih =>
    have hg := grow i (Nat.lt_succ_self _)
    have hp := hs i
    have hb : s i ≤ b := by nlinarith
    have hu := ih (fun j hj => grow j (Nat.lt_succ_of_lt hj)) hb
    have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg 3)
      (show 0 ≤ 400*D by positivity)
    linarith only [step i hb hu,mul_le_mul_of_nonneg_left hu hL,hx,
      mul_le_mul_of_nonneg_right hgap (show 0 ≤ D*(s i)^3 by positivity),
      show 0 ≤ D*(s i)^3 by positivity]

end
end GaussianComparison.Attention.Shortcut
