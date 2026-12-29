import GaussianComparison.Attention.ShortcutSubsetNorm
import GaussianComparison.Attention.ShortcutSignAverage
import GaussianComparison.Attention.ShortcutModulus

namespace GaussianComparison.Attention.Shortcut
open Real Finset ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def omitRows (s : Finset (Fin n)) (X : TrainingPairs E n) :=
  fun i => if i ∈ s then (0:E × E) else X i

omit [InnerProductSpace ℝ E] in
theorem omit_splice (s : Finset (Fin n)) (X Y : TrainingPairs E n) :
    omitRows s (spliceRows s X Y) = omitRows s X := by
  ext i <;> by_cases hi : i ∈ s <;> simp [omitRows,spliceRows,hi]

theorem insertion_identity (v u w : E) (d r : ℝ) (s : Finset (Fin n)) (X : TrainingPairs E n) :
    linearStep (sampleDesign v d X) r u w -
      linearStep (sampleDesign v d (omitRows s X)) r u w =
    (-2/(n:ℝ)) • ∑ i ∈ s, (sampleDesign v d X i).hess u w := by
  have he : ∑ i, ((sampleDesign v d X i).hess u w -
      (sampleDesign v d (omitRows s X) i).hess u w) =
      ∑ i ∈ s, (sampleDesign v d X i).hess u w := by
    rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ s) (by
      intro i _ hi
      by_contra hh
      simp [sampleDesign,omitRows,hh] at hi)]
    simp only [filter_mem_eq_inter,univ_inter]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [sampleDesign,omitRows,hi,gaussianExample,Example.hess]
  rw [← he,Finset.sum_sub_distrib]
  simp only [linearStep,empHess,sub_apply,add_apply,smul_apply,sum_apply,Fintype.card_fin]
  module

theorem weighted_field (X : Example E) (u w : E) (ht : |X.t| ≤ 1/2) (hs : |X.s| ≤ 1/2) :
    |⟪X.weighted + X.total • u,w⟫_ℝ| ≤ fieldSize X u w := by
  have he : X.weighted + X.total • u = X.t • (X.x+u) - X.s • (X.y-u) := by
    unfold Example.weighted Example.total
    module
  rw [he,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul]
  have hn : 0 ≤ fieldSize X u w := sqrt_nonneg _
  linarith only [mul_le_mul ht ((field_control X u).1 w).1 (abs_nonneg _) (by norm_num),
    mul_le_mul hs ((field_control X u).2 w).1 (abs_nonneg _) (by norm_num)]

theorem hess_pair_bound (X : Example E) (u w y : E)
    (hk : |X.k| ≤ 1) (ht : |X.t| ≤ 1/2) (hs : |X.s| ≤ 1/2) :
    |⟪X.hess u w,y⟫_ℝ| ≤ fieldSize X u w * fieldSize X u y := by
  have hw : 0 ≤ fieldSize X u w := sqrt_nonneg _
  have hy : 0 ≤ fieldSize X u y := sqrt_nonneg _
  rw [Example.hess,smul_apply,sym_apply,real_inner_smul_left,abs_mul,abs_div,abs_neg]
  have hi : |X.k| / |(4:ℝ)| ≤ 1/4 := by norm_num; linarith
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  apply le_trans (mul_le_mul hi (abs_add_le _ _) (abs_nonneg _) (by norm_num))
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul ((field_control X u).1 w).2 (weighted_field X u y ht hs)
    (abs_nonneg _) (by positivity),mul_le_mul (weighted_field X u w ht hs)
    ((field_control X u).1 y).2 (abs_nonneg _) hw]


theorem insertion_bound (v u w : E) (d r : ℝ) (s : Finset (Fin n)) {X : TrainingPairs E n}
    (hn : 0 < n) (hu : ‖u‖ ≤ 1) (h : FieldBound X 1.14)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2) :
    ‖linearStep (sampleDesign v d X) r u w -
      linearStep (sampleDesign v d (omitRows s X)) r u w‖ ≤
        6*selectedNorm (sampleDesign v d X) s u w := by
  rw [insertion_identity,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by norm_num),
    abs_of_pos (by positivity)]
  let Y := sampleDesign v d X
  let y := ∑ i ∈ s, (Y i).hess u w
  have hp : 0 < (n:ℝ) := by positivity
  have hi (i : Fin n) : ⟪(Y i).hess u w,y⟫_ℝ ≤ fieldSize (Y i) u w * fieldSize (Y i) u y := by
    apply (le_abs_self _).trans
    apply hess_pair_bound _ _ _ _ _ (deviation_bound _) (deviation_bound _)
    change |gramWeight d (X i)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hg i)).1,(abs_le.mp (hg i)).2]
  have ht : ‖y‖^2 ≤ ∑ i ∈ s, fieldSize (Y i) u w * fieldSize (Y i) u y := by
    rw [← real_inner_self_eq_norm_sq]
    exact (sum_inner (𝕜 := ℝ) _ _ _).le.trans (Finset.sum_le_sum fun i _ => hi i)
  have hc := (pow_le_pow_left₀ (sq_nonneg _) ht 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => fieldSize (Y i) u w)
      (fun i => fieldSize (Y i) u y))
  simp only [field_sq] at hc
  have hh : ∑ i ∈ s, pairFieldsSq (Y i) u y ≤ n*(3*‖y‖)^2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by unfold pairFieldsSq; positivity)).trans (shifted_stack_three v u d hu h y)
  have hw : 0 ≤ ∑ i ∈ s, pairFieldsSq (Y i) u w := by unfold pairFieldsSq; positivity
  have hy : ‖y‖^2 ≤ (∑ i ∈ s, pairFieldsSq (Y i) u w)*n*9 := by
    by_cases hz : y = 0
    · rw [hz,norm_zero]; norm_num; positivity
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
    linarith only [hc,mul_le_mul_of_nonneg_left hh hw]
  change 2/(n:ℝ)*‖y‖ ≤ 6*selectedNorm Y s u w
  unfold selectedNorm
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  field_simp
  linarith


theorem sign_removed (v : E) (d : ℝ) (s : Finset (Fin n)) {X : TrainingPairs E n}
    (hn : 0 < n) (h : FieldBound X 1.14)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2) :
    ‖signColumn (sampleDesign v d X)-signColumn (sampleDesign v d (omitRows s X))‖ ≤
      √((s.card:ℝ)/n) := by
  let Y := sampleDesign v d X
  let y := ∑ i ∈ s, signRow (Y i)
  have hp : 0 < (n:ℝ) := by positivity
  have he : signColumn (sampleDesign v d X)-signColumn (sampleDesign v d (omitRows s X)) =
      (n:ℝ)⁻¹ • y := by
    rw [signColumn,signColumn,← smul_sub,← Finset.sum_sub_distrib]
    rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ s) (by
      intro i _ hi
      by_contra hh
      simp [sampleDesign,omitRows,hh] at hi)]
    simp only [filter_mem_eq_inter,univ_inter]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Y,sampleDesign,omitRows,hi,signRow,gaussianExample,Example.cross]
  have hi := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ⟪signRow (Y i),y⟫_ℝ) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,← sum_inner] at hi
  change ⟪y,y⟫_ℝ^2 ≤ _ at hi
  rw [real_inner_self_eq_norm_sq] at hi
  have ht : ∑ i ∈ s, ⟪signRow (Y i),y⟫_ℝ^2 ≤ 0.573*n*‖y‖^2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)).trans
      (sign_row_sum v y h hg)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← div_eq_inv_mul]
  by_cases hz : y = 0
  · simp [hz]; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity)]
  field_simp
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
  linarith only [hi,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) s.card),
    show 0 ≤ (n:ℝ)*s.card*‖y‖^2 by positivity]

end
end GaussianComparison.Attention.Shortcut
