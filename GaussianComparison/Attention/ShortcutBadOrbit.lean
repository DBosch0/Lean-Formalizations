import GaussianComparison.Attention.ShortcutBadFirst
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w y : E} {r T R : ℝ}

private theorem two_logits (Y : Example E) (u w : E) :
    |logit (Y.x+u) (Y.p+2 • u) w|+|logit (Y.y-u) (-(Y.p+2 • u)) w| ≤
    2*pairFieldsSq Y u w := by
  have hi : Y.p+2 • u = deltaRow Y u := by unfold deltaRow Example.p; rw [two_smul]; abel
  simp only [logit,hi,deltaRow,inner_sub_left,inner_neg_left,abs_mul,abs_neg,pairFieldsSq]
  rw [← add_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
  generalize ⟪Y.x+u,w⟫_ℝ = a
  generalize ⟪Y.y,w⟫_ℝ-⟪u,w⟫_ℝ = b
  nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]

theorem clipped_pair {Y : Example E} (hk : boundedExample Y) (u w y : E) :
    pairChange clippedChange Y u w (y-w) ≤
      10*(pairFieldsSq Y u w + pairFieldsSq Y u y) := by
  rw [pairChange,add_sub_cancel]
  have hc (a b : ℝ) : clippedChange (a-b) ≤ 5*(|a|+|b|) := by
    apply le_trans (min_le_right _ _)
    linarith [abs_sub a b,abs_nonneg (a-b)]
  have hn (a : ℝ) : 0 ≤ clippedChange a := le_min (sq_nonneg _) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right hk.2.2.2 (add_nonneg (hn _) (hn _)))
  rw [one_mul]
  apply le_trans (add_le_add (hc _ _) (hc _ _))
  linarith only [two_logits Y u w,two_logits Y u y]

theorem RoughDesign.clipped (h : RoughDesign X u) (w y : E) :
    designChange clippedChange X u w (y-w) ≤ 100*(‖w‖^2+‖y‖^2) := by
  unfold designChange
  rw [Fintype.card_fin]
  by_cases hn : n = 0
  · simp [hn]; positivity
  rw [← div_eq_inv_mul,div_le_iff₀ (by positivity : (0:ℝ) < n)]
  apply le_trans (sum_le_sum (fun i _ => clipped_pair (h.bounded i) u w y))
  rw [← mul_sum,sum_add_distrib]
  linarith only [h.stack w,h.stack y]

omit [InnerProductSpace ℝ E] in
theorem orbit_energy {f : E → E} (hg : ∀ z, ‖f z‖ ≤ 513*‖z‖) (w : E) (m : ℕ) :
    ‖f^[m] w‖ ≤ 1024^m*‖w‖ ∧
    stepEnergy (fun j => f^[j] w) m ≤ (1024^m*‖w‖)^2 := by
  induction m with
  | zero => simp [stepEnergy]
  | succ m ih =>
    unfold stepEnergy at *
    rw [sum_range_succ,Function.iterate_succ_apply',pow_succ]
    have hi : ‖f (f^[m] w)‖ ≤ 513*(1024^m*‖w‖) :=
      (hg _).trans (by gcongr; exact ih.1)
    have hs : ‖f (f^[m] w)-f^[m] w‖ ≤ 514*(1024^m*‖w‖) :=
      (norm_sub_le _ _).trans (by linarith only [hi,ih.1])
    constructor
    · linarith only [hi,show 0 ≤ (1024:ℝ)^m*‖w‖ by positivity]
    · simp only [Function.iterate_succ_apply' f m]
      linarith only [ih.2,pow_le_pow_left₀ (norm_nonneg _) hs 2,sq_nonneg ((1024:ℝ)^m*‖w‖)]


theorem RoughDesign.bad_orbit (h : RoughDesign X u) (hv : ∀ i, validPair (X i))
    (i : Fin n) (hr : 0 ≤ r) (hr' : r ≤ 1) (hp : 0 < R) (ht : 10^11 ≤ R*√(n:ℝ)) :
    ∃ w, ‖w‖ = R ∧ designChange clippedChange X u w (update X r u w-w) ≤ 27000000*R^2 ∧
    ∀ m : ℕ, let z := fun j => (update X r u)^[j] w
             ‖z m‖ ≤ 1024^m*R ∧ (0 < m → 0 < stepEnergy z m ∧
               stepEnergy z m ≤ (1024^m*R)^2 ∧ n*R^4/10^38 ≤ pathChange rawCost X u z m) := by
  obtain ⟨w,hw,hn,hj⟩ := h.raw_large i hr hp ht
  have hg := h.growth hv (r := r) (by rw [abs_le]; constructor <;> linarith)
  refine ⟨w,hw,(h.clipped w _).trans ?_,fun m => ?_⟩
  · have hy := pow_le_pow_left₀ (norm_nonneg _) (hg w) 2
    rw [hw] at hy ⊢
    linarith only [hy,sq_nonneg R]
  have he := orbit_energy hg w m
  rw [hw] at he
  intro z
  refine ⟨he.1,fun hm => ⟨lt_of_lt_of_le ?_ (stepEnergy_mono z (show 1 ≤ m from hm)),he.2,?_⟩⟩
  · simpa [stepEnergy,z] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
  unfold pathChange
  apply le_trans hj
  apply le_trans (b := designChange rawCost X u (z 0) (z (0+1)-z 0)) (le_of_eq rfl)
  apply single_le_sum (f := fun j => designChange rawCost X u (z j) (z (j+1)-z j)) _ (mem_range.mpr hm)
  intro j _
  unfold designChange
  exact mul_nonneg (by positivity) (sum_nonneg (fun k _ => pair_cost_nonneg _ (hv k).1.1 _ _ _))

end
end GaussianComparison.Attention.Shortcut
