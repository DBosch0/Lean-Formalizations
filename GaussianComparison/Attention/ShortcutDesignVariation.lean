import GaussianComparison.Attention.ShortcutRowVariation

namespace GaussianComparison.Attention.Shortcut
open Real Finset ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {X Y : TrainingPairs E n} {B d r : ℝ} {u v w : E}

def sampleCost (v u w : E) (d : ℝ) (x : E × E) :=
  testPairCost (gramWeight d x) (inputs 0 v x) (inputs u w x)

theorem linear_test (v u w : E) (d r : ℝ) (X : TrainingPairs E n) :
    ⟪linearStep (sampleDesign v d X) r u w,w⟫_ℝ =
    (1-2*r)*‖w‖^2+(n:ℝ)⁻¹*∑ i, sampleCost v u w d (X i) := by
  have hi (i : Fin n) : ⟪(sampleDesign v d X i).hess u w,w⟫_ℝ =
      -sampleCost v u w d (X i)/2 := by
    simp only [Example.hess,smul_apply,sym_apply,Example.weighted,Example.total,Example.p,
      sampleCost,testPairCost,sampleDesign,gaussianExample,gramWeight,inputs,field,
      targetField,Prod.swap,innerSL_apply_apply,real_inner_smul_left,inner_add_left,
      inner_sub_left,inner_zero_left,real_inner_comm w (X i).1,real_inner_comm w (X i).2,
      add_zero,neg_zero,two_smul]
    unfold teacherLogit
    dsimp
    ring
  simp only [linearStep,empHess,sub_apply,add_apply,smul_apply,id_apply,sum_apply,
    Fintype.card_fin,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    sum_inner,hi,← Finset.sum_div,Finset.sum_neg_distrib]
  ring

def designDist (X Y : TrainingPairs E n) := √(∑ i, rowDistance (X i) (Y i)^2)

def designCost (v u w : E) (d : ℝ) (X Y : TrainingPairs E n) (i : Fin n) :=
  variationCost (fieldSize (sampleDesign v d X i) u w) (fieldSize (sampleDesign v d Y i) u w)
    (fieldSize (sampleDesign v d X i) 0 v) (fieldSize (sampleDesign v d Y i) 0 v)

theorem sample_cost_change (hd : 1 ≤ d) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hx : signGood d X) (hy : signGood d Y) (u : E) (i : Fin n) :
    |sampleCost v u w d (X i)-sampleCost v u w d (Y i)| ≤
      2*designCost v u w d X Y i*rowDistance (X i) (Y i) := by
  have hg {z : E × E} (h : |gramWeight d z-1/2| ≤ 0.001/2) : |gramWeight d z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  exact test_pair_change (input_bounds v u w d (X i)) (input_bounds v u w d (Y i))
    (input_bounds v 0 v d (X i)) (input_bounds v 0 v d (Y i)) (inputs_diff u hw _ _)
    (inputs_diff 0 hv _ _) (hg (hx.2 i)) (hg (hy.2 i))
    (gram_variation hd (le_of_abs_le (hg (hx.2 i))) (le_of_abs_le (hg (hy.2 i))))

def changeFactor (B : ℝ) := 200*(10+3*momentFactor (B^2) 3)

theorem design_cost_sq (hu : ‖u‖ ≤ 1) (hw : ‖w‖ = 1) (hy : signGood d Y)
    (hx : FieldMoments (sampleDesign v d X) v B)
    (ht : FieldMoments (sampleDesign v d Y) v B)
    (hf : FieldMoments (sampleDesign v d X) w B) :
    ∑ i, (designCost v u w d X Y i)^2 ≤ n*changeFactor B := by
  have hp : ‖(0:E)‖ ≤ 1 := by simp
  apply (Finset.sum_le_sum fun i _ => variation_sq
    (show 0 ≤ fieldSize (sampleDesign v d X i) u w from sqrt_nonneg _)
    (show 0 ≤ fieldSize (sampleDesign v d X i) 0 v from sqrt_nonneg _)
    (show 0 ≤ fieldSize (sampleDesign v d Y i) 0 v from sqrt_nonneg _)
    (G := fieldSize (sampleDesign v d Y i) u w)).trans
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,field_sq]
  have hh := shifted_stack_three v u d hu hy.1 w
  rw [hw] at hh
  unfold changeFactor
  linarith only [hh,hf.sum hu 3,hx.sum hp 3,ht.sum hp 3]


def variationSlope (B : ℝ) (n : ℕ) := 2*√(changeFactor B)/√(n:ℝ)

theorem design_variation (r : ℝ) (hn : 0 < n) (hd : 1 ≤ d)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hx : signGood d X) (hy : signGood d Y)
    (ha : FieldMoments (sampleDesign v d X) v B)
    (ht : FieldMoments (sampleDesign v d Y) v B)
    (hf : FieldMoments (sampleDesign v d X) w B) :
    |⟪linearStep (sampleDesign v d X) r u w,w⟫_ℝ-⟪linearStep (sampleDesign v d Y) r u w,w⟫_ℝ| ≤
      variationSlope B n*designDist X Y := by
  rw [linear_test,linear_test,add_sub_add_left_eq_sub,← mul_sub,← Finset.sum_sub_distrib,
    abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => sample_cost_change hd hv hw hx hy u i))) (by positivity)).trans
  let f := designCost v u w d X Y
  let g := fun i => rowDistance (X i) (Y i)
  have hp : 0 ≤ changeFactor B := by unfold changeFactor momentFactor; positivity
  have hi : ∑ i, f i*g i ≤ √(n:ℝ)*√(changeFactor B)*designDist X Y := by
    apply le_of_sq_le_sq _ (by unfold designDist; positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hp,designDist,sq_sqrt (by positivity)]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ f g).trans
      (mul_le_mul_of_nonneg_right (design_cost_sq hu hw hy ha ht hf) (by positivity))
  simp only [mul_assoc (2:ℝ),← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans
  unfold variationSlope
  have ht' : 0 < (n:ℝ) := by positivity
  exact le_of_eq (by field_simp; ring_nf; rw [sq_sqrt ht'.le]; ring)


def RegularMode (v u : E) (d r B : ℝ) (X : TrainingPairs E n) (l : ℝ) :=
  signGood d X ∧ FieldMoments (sampleDesign v d X) v B ∧
    ∃ q e, Leading (linearStep (sampleDesign v d X) r u) l q e ∧
      FieldMoments (sampleDesign v d X) e B

theorem RegularMode.compare {l L : ℝ} (h : RegularMode v u d r B X l)
    (g : RegularMode v u d r B Y L) (hn : 0 < n) (hd : 1 ≤ d)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) :
    l-L ≤ variationSlope B n*designDist X Y := by
  obtain ⟨hx,ha,_,w,hw,hf⟩ := h
  obtain ⟨hy,ht,_,_,hg,_⟩ := g
  have hi := le_of_abs_le (design_variation r hn hd hu hv hw.unit hx hy ha ht hf)
  rw [hw.eigen,real_inner_smul_left,real_inner_self_eq_norm_sq,hw.unit] at hi
  have hj := (abs_real_inner_le_norm _ w).trans (mul_le_mul_of_nonneg_right (hg.bound w)
    (norm_nonneg w))
  rw [hw.unit] at hj
  linarith only [hi,le_of_abs_le hj]

theorem RegularMode.lip {l L : ℝ} (h : RegularMode v u d r B X l)
    (g : RegularMode v u d r B Y L) (hn : 0 < n) (hd : 1 ≤ d)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) :
    |l-L| ≤ variationSlope B n*designDist X Y := by
  have hh : designDist Y X = designDist X Y := by
    unfold designDist rowDistance
    simp only [norm_sub_rev (Y _).1 (X _).1,norm_sub_rev (Y _).2 (X _).2]
  have hi := g.compare h hn hd hu hv
  rw [hh] at hi
  exact abs_le.mpr ⟨by linarith,h.compare g hn hd hu hv⟩

end
end GaussianComparison.Attention.Shortcut
