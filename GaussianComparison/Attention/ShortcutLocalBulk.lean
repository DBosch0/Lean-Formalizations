import GaussianComparison.Attention.ShortcutApproxMode

namespace GaussianComparison.Attention.Shortcut
open Real ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {X : TrainingPairs E n} {v g w : E} {d r : ℝ}

def rowForm (a b : ℝ) (z : FieldPair) := (a*z.1-b*z.2)*(z.1-z.2)/2

theorem rowForm_abs {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) (z : FieldPair) :
    |rowForm a b z| ≤ R*fieldEnergy z := by
  have hp := (abs_nonneg _).trans ha
  unfold rowForm fieldEnergy
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hi := abs_sub (a*z.1) (b*z.2)
  rw [abs_mul,abs_mul] at hi
  have hj := mul_le_mul (hi.trans (add_le_add
    (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))) (abs_sub z.1 z.2) (abs_nonneg _) (by positivity)
  have hk := mul_nonneg hp (sq_nonneg (|z.1|-|z.2|))
  rw [sub_sq,sq_abs,sq_abs] at hk
  simp only [add_mul,mul_add,mul_assoc,← sq,sq_abs] at hj
  linarith only [hj,hk]

def changedForm (v : E) (d : ℝ) (x : E × E) (g w z : E) :=
  let Y := adjusted (gaussianExample v d x) g w
  rowForm Y.t Y.s (readPair z x)

theorem changedForm_abs (x : E × E) (z : E) :
    |changedForm v d x g w z| ≤ 0.5*fieldEnergy (readPair z x) := by
  obtain ⟨ha,hb⟩ := adjusted_bound v d x g w
  rw [show (0.5:ℝ) = 1/2 by norm_num]
  exact rowForm_abs ha hb _

theorem changedForm_diff (x : E × E) (z : E) :
    |changedForm v d x g w z-blockForm (readPair v x) (readPair z x)| ≤
      localChange (gaussianExample v d x) g w * fieldEnergy (readPair z x) := by
  obtain ⟨ha,hb⟩ := adjusted_change v d x g w
  refine le_trans (le_of_eq (congrArg abs ?_)) (rowForm_abs ha hb (readPair z x))
  simp only [changedForm,rowForm,blockForm,pairDot,blockMul,gaussianExample,targetField,readPair,Prod.swap]
  ring

def changedStep (v : E) (d r : ℝ) (X : TrainingPairs E n) (g w h : E) :=
  linearStep (fun i => adjusted (sampleDesign v d X i) g w) r h

theorem changedStep_form (z : E) :
    ⟪changedStep v d r X g w 0 z,z⟫_ℝ = (1-2*r)*‖z‖^2 +
      (n:ℝ)⁻¹*∑ i, 2*gramWeight d (X i)*changedForm v d (X i) g w z := by
  have hi (i : Fin n) : ⟪(adjusted (sampleDesign v d X i) g w).hess 0 z,z⟫_ℝ =
      -(2*gramWeight d (X i)*changedForm v d (X i) g w z)/2 := by
    simp only [Example.hess,smul_apply,sym_apply,smul_zero,add_zero,Example.weighted,Example.p,
      changedForm,rowForm,sampleDesign,adjusted,gaussianExample,gramWeight,readPair,field,
      innerSL_apply_apply,real_inner_smul_left,inner_add_left,inner_sub_left,
      real_inner_comm z (X i).1,real_inner_comm z (X i).2]
    ring
  simp only [changedStep,linearStep,empHess,sub_apply,add_apply,smul_apply,id_apply,sum_apply,
    Fintype.card_fin,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    sum_inner,hi,← Finset.sum_div,Finset.sum_neg_distrib]
  ring


theorem total_change (v : E) (d : ℝ) (hg : ‖g‖ ≤ 1) (h : FieldBound X 1.14) (w : E) :
    ∑ i, localChange (sampleDesign v d X i) g w ≤ 36*n*‖w‖^2 := by
  apply le_trans (Finset.sum_le_sum (fun i _ => min_le_right (1:ℝ)
    (4*pairFieldsSq (sampleDesign v d X i) g w)))
  rw [← Finset.mul_sum]
  linarith only [shifted_stack_three v g d hg h w]

def changeMask (Y : Fin n → Example E) (g w : E) :=
  fun i => decide (0.00001 < localChange (Y i) g w)

theorem change_sparse (v : E) (d : ℝ) (hg : ‖g‖ ≤ 1) (h : FieldBound X 1.14)
    (hw : ‖w‖ ≤ 0.0000000001) : sparseMask (changeMask (sampleDesign v d X) g w) := by
  let Y := sampleDesign v d X
  have hi (i : Fin n) :
      (if changeMask Y g w i then (4100000:ℝ) else 0) ≤ 410000000000*localChange (Y i) g w := by
    simp only [changeMask,decide_eq_true_eq]
    split <;> linarith [(local_change_range (Y i) g w).1]
  apply le_trans (Finset.sum_le_sum (fun i _ => hi i))
  rw [← Finset.mul_sum]
  unfold Y
  linarith only [total_change v d hg h w, mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hw 2) (Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) n]

theorem changed_lower (h : FieldBound X 1.14) (hn : 0 < n) (hr : 0.994 ≤ 1-2*r)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2) (z : E) :
    0.423*‖z‖^2 ≤ ⟪changedStep v d r X g w 0 z,z⟫_ℝ := by
  rw [changedStep_form]
  exact h.modified_lower hn hr hg z _ fun i => by
    rw [neg_mul]
    exact (abs_le.mp (changedForm_abs _ _)).1

theorem changed_upper (h : FieldBound X 1.14) (hn : 0 < n)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2)
    (hb : RobustBulk v d r X) (hu : ‖g‖ ≤ 1) (hw : ‖w‖ ≤ 0.0000000001)
    (z : E) (hz : ⟪v,z⟫_ℝ = 0) :
    ⟪changedStep v d r X g w 0 z,z⟫_ℝ ≤ 1.0525*‖z‖^2 := by
  let q := fun i => changedForm v d (X i) g w z
  let e := fun i => fieldEnergy (readPair z (X i))
  have he (i) : 0 ≤ e i := by unfold e fieldEnergy; positivity
  have hi := hb z hz _ (change_sparse v d hu h hw) (fun i => q i-0.00001*e i) (by
    intro i
    simp only [changeMask,decide_eq_true_eq]
    split
    · exact (sub_le_self _ (mul_nonneg (by norm_num) (he i))).trans
        (le_of_abs_le (changedForm_abs _ _))
    · rename_i ha
      have hj := (le_of_abs_le (changedForm_diff (v := v) (d := d) (g := g) (w := w) (X i) z)).trans
        (mul_le_mul_of_nonneg_right (le_of_not_gt ha) (he i))
      unfold q e
      linarith only [hj])
  have hj (i) : 2*gramWeight d (X i)*(0.00001*e i) ≤ 0.00001001*e i := by
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (hg i)).2 (he i)]
  have hk := Finset.sum_le_sum (s := Finset.univ) fun i _ => hj i
  rw [← Finset.mul_sum] at hk
  simp only [mul_sub (2*gramWeight d _) (q _) _,Finset.sum_sub_distrib] at hi
  rw [← le_sub_iff_add_le',← div_eq_inv_mul,div_le_iff₀ (by positivity)] at hi
  rw [changedStep_form,← le_sub_iff_add_le',← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  unfold q e at hi
  unfold e at hk
  linarith only [hi,hk,h z,show 0 ≤ (n:ℝ)*‖z‖^2 by positivity]

end
end GaussianComparison.Attention.Shortcut
