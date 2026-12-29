import GaussianComparison.Attention.ShortcutLocalBulk

namespace GaussianComparison.Attention.Shortcut
open Real ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {X : TrainingPairs E n} {v g w : E} {d r : ℝ}

theorem changed_pair (Y : Example E) (g w u z y : E) (hk : |Y.k| ≤ 1)
    (ht : |(adjusted Y g w).t-Y.t| ≤ localChange Y g w)
    (hs : |(adjusted Y g w).s-Y.s| ≤ localChange Y g w) :
    |⟪(adjusted Y g w).hess u z-Y.hess u z,y⟫_ℝ| ≤
      2*(localChange Y g w*fieldSize Y u z)*fieldSize Y u y := by
  let A := adjusted Y g w
  let B := A.weighted + A.total • u - (Y.weighted + Y.total • u)
  have he : B = (A.t-Y.t) • (Y.x+u) - (A.s-Y.s) • (Y.y-u) := by
    simp only [B,A,Example.weighted,Example.total,adjusted]
    module
  have hi (x : E) : |⟪B,x⟫_ℝ| ≤ 2*localChange Y g w*fieldSize Y u x := by
    rw [he,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_mul]
    have hm := (local_change_range Y g w).1
    unfold A
    linarith only [mul_le_mul ht ((field_control Y u).1 x).1 (abs_nonneg _) hm,
      mul_le_mul hs ((field_control Y u).2 x).1 (abs_nonneg _) hm]
  have heq : (adjusted Y g w).hess u z-Y.hess u z =
      (-Y.k/4) • symOp (Y.p+2 • u) B z := by
    simp only [Example.hess,smul_apply,sym_apply,B,A,inner_sub_left,adjusted,Example.p]
    module
  rw [heq,real_inner_smul_left,abs_mul,abs_div,abs_neg,sym_apply,inner_add_left,
    real_inner_smul_left,real_inner_smul_left]
  have hh : |Y.k| / |(4:ℝ)| ≤ 1/4 := by norm_num; linarith
  apply le_trans (mul_le_mul hh (abs_add_le _ _) (abs_nonneg _) (by norm_num))
  rw [abs_mul,abs_mul]
  have hm := (local_change_range Y g w).1
  have hz : 0 ≤ fieldSize Y u z := sqrt_nonneg _
  linarith only [mul_le_mul ((field_control Y u).1 z).2 (hi y) (abs_nonneg _) (by positivity),
    mul_le_mul (hi z) ((field_control Y u).1 y).2 (abs_nonneg _) (by positivity)]

theorem changed_column_sq (v u z g w : E) (d r : ℝ) (hn : 0 < n)
    (hu : ‖u‖ ≤ 1) (h : FieldBound X 1.14)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2) :
    let Y := sampleDesign v d X
    ‖changedStep v d r X g w u z-linearStep Y r u z‖^2 * n ≤
      144*∑ i, (localChange (Y i) g w*fieldSize (Y i) u z)^2 := by
  intro Y
  let D := fun i => (adjusted (Y i) g w).hess u z-(Y i).hess u z
  let y := ∑ i, D i
  let f := fun i => localChange (Y i) g w*fieldSize (Y i) u z
  have he : changedStep v d r X g w u z-linearStep Y r u z = (-2/(n:ℝ)) • y := by
    simp only [changedStep,linearStep,empHess,sub_apply,add_apply,smul_apply,sum_apply,
      Fintype.card_fin,y,D,Finset.sum_sub_distrib,Y]
    module
  have hi (i) : ⟪D i,y⟫_ℝ ≤ 2*f i*fieldSize (Y i) u y := by
    obtain ⟨ht,hs⟩ := adjusted_change v d (X i) g w
    apply le_of_abs_le (changed_pair _ _ _ _ _ _ _ ht hs)
    change |gramWeight d (X i)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hg i)).1,(abs_le.mp (hg i)).2]
  have ht : ‖y‖^2 ≤ ∑ i, 2*f i*fieldSize (Y i) u y := by
    rw [← real_inner_self_eq_norm_sq]
    exact (sum_inner (𝕜 := ℝ) _ _ _).le.trans (Finset.sum_le_sum fun i _ => hi i)
  have hc := (pow_le_pow_left₀ (sq_nonneg _) ht 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => 2*f i) (fun i => fieldSize (Y i) u y))
  simp only [field_sq,mul_pow,← Finset.mul_sum] at hc
  have hh : ∑ i, pairFieldsSq (Y i) u y ≤ n*(3*‖y‖)^2 := shifted_stack_three v u d hu h y
  have hy : ‖y‖^2 ≤ (∑ i, (f i)^2)*n*36 := by
    by_cases hz : y = 0
    · rw [hz,norm_zero]; norm_num; positivity
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
    linarith only [hc,mul_le_mul_of_nonneg_left hh (show 0 ≤ ∑ i, (f i)^2 by positivity)]
  rw [he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hp : 0 < (n:ℝ) := by positivity
  field_simp
  simp only [f,mul_pow] at hy
  linarith only [hy]


def columnCost (B : ℝ) := 12*√(6*√(momentFactor (B^2) 2))

theorem changed_column (r : ℝ) {B : ℝ} {u z : E} (hn : 0 < n)
    (hu : ‖u‖ ≤ 1) (ha : ‖g‖ ≤ 1) (h : FieldBound X 1.14)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2)
    (hz : FieldMoments (sampleDesign v d X) z B) (w : E) :
    ‖changedStep v d r X g w u z-linearStep (sampleDesign v d X) r u z‖ ≤
      columnCost B*√‖w‖ := by
  let Y := sampleDesign v d X
  let m := fun i => localChange (Y i) g w
  let f := fun i => fieldSize (Y i) u z
  let M := momentFactor (B^2) 2
  have hm : 0 ≤ M := by unfold M momentFactor; positivity
  have hi : ∑ i, ((m i)^2)^2 ≤ 36*n*‖w‖^2 := by
    apply le_trans _ (total_change v d ha h w)
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hp,hq⟩ := local_change_range (Y i) g w
    have hh : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a^2 ≤ a := fun a h1 h2 => by nlinarith
    exact (hh _ (sq_nonneg _) (pow_le_one₀ hp hq)).trans (hh _ hp hq)
  have hj : ∑ i, ((f i)^2)^2 ≤ n*M := by
    simp only [← pow_mul]
    exact hz.sum hu 2
  have hc : ∑ i, (m i*f i)^2 ≤ n*(6*√M)*‖w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow,sq_sqrt hm]
    apply (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => (m i)^2) (fun i => (f i)^2)).trans
    exact (mul_le_mul hi hj (by positivity) (by positivity)).trans (by ring_nf; exact le_rfl)
  have hp : 0 < (n:ℝ) := by positivity
  unfold columnCost
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ hp
  apply (changed_column_sq v u z g w d r hn hu h hg).trans
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  unfold m f Y M at hc
  linarith only [hc]

end
end GaussianComparison.Attention.Shortcut
