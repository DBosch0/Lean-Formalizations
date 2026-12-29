import GaussianComparison.Attention.ShortcutSubsetRead
import GaussianComparison.Attention.ShortcutFieldSummation

namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def selectedFields (X : Fin n → Example E) (s : Finset (Fin n)) (u w : E) :
    EuclideanSpace ℝ (↥s × Fin 2) :=
  WithLp.toLp 2 fun i => ![⟪(X i.1).x+u,w⟫_ℝ,⟪(X i.1).y-u,w⟫_ℝ] i.2

def selectedNorm (X : Fin n → Example E) (s : Finset (Fin n)) (u w : E) :=
  √((∑ i ∈ s, pairFieldsSq (X i) u w)/(n:ℝ))

theorem selected_norm_eq (X : Fin n → Example E) (s : Finset (Fin n)) (u w : E) :
    selectedNorm X s u w = ‖selectedFields X s u w‖ / √(n:ℝ) := by
  rw [selectedNorm,sqrt_div (by unfold pairFieldsSq; positivity),
    EuclideanSpace.norm_eq,Fintype.sum_prod_type]
  simp only [selectedFields,WithLp.ofLp_toLp,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Real.norm_eq_abs,sq_abs]
  rw [← Finset.sum_attach s (fun i => pairFieldsSq (X i) u w)]
  rfl

theorem selected_scale (X : Fin n → Example E) (s : Finset (Fin n)) (u : E) (a : ℝ) (w : E) :
    selectedNorm X s u (a • w) = |a| *selectedNorm X s u w := by
  have he : selectedFields X s u (a • w) = a • selectedFields X s u w := by
    ext ⟨i,j⟩
    fin_cases j <;> simp [selectedFields,real_inner_smul_right]
  rw [selected_norm_eq,selected_norm_eq,he,norm_smul,Real.norm_eq_abs,mul_div_assoc]

theorem selected_lip {X : Fin n → Example E} {u : E} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ w, ∑ i, pairFieldsSq (X i) u w ≤ n*(B*‖w‖)^2)
    (s : Finset (Fin n)) (a b : E) :
    selectedNorm X s u a ≤ selectedNorm X s u b + B*‖a-b‖ := by
  have he : selectedFields X s u (a-b) = selectedFields X s u a - selectedFields X s u b := by
    ext ⟨i,j⟩
    fin_cases j <;> simp [selectedFields,inner_sub_right]
  have ht : selectedNorm X s u a ≤ selectedNorm X s u b + selectedNorm X s u (a-b) := by
    simp only [selected_norm_eq,he,← add_div]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    linarith only [norm_sub_norm_le (selectedFields X s u a) (selectedFields X s u b)]
  refine ht.trans (add_le_add_right (sqrt_le_iff.mpr ⟨by positivity,?_⟩) _)
  by_cases hn : n = 0
  · simp [hn]; positivity
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => by unfold pairFieldsSq; positivity)).trans (h _)


theorem shifted_subset_sum (v u w : E) (d : ℝ) (X : TrainingPairs E n) (s : Finset (Fin n))
    (hu : ‖u‖ ≤ 1) :
    ∑ i ∈ s, pairFieldsSq (sampleDesign v d X i) u w ≤
      2*∑ i ∈ s, fieldEnergy (readPair w (X i)) + 4*s.card*‖w‖^2 := by
  have ht := pow_le_pow_left₀ (abs_nonneg _)
    ((abs_real_inner_le_norm u w).trans (mul_le_of_le_one_left (norm_nonneg _) hu)) 2
  rw [sq_abs] at ht
  have hi (i : Fin n) : pairFieldsSq (sampleDesign v d X i) u w ≤
      2*fieldEnergy (readPair w (X i)) + 4*‖w‖^2 := by
    simp only [sampleDesign,gaussianExample,pairFieldsSq,inner_add_left,inner_sub_left,
      real_inner_smul_left,fieldEnergy,readPair,field,innerSL_apply_apply,
      real_inner_comm w (X i).1,real_inner_comm w (X i).2]
    linarith only [ht,sq_nonneg (1/2*⟪w,(X i).1⟫_ℝ-⟪u,w⟫_ℝ),
      sq_nonneg (1/2*⟪w,(X i).2⟫_ℝ+⟪u,w⟫_ℝ)]
  have he := Finset.sum_le_sum (s := s) fun i _ => hi i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at he
  linarith

theorem shifted_stack_three (v u : E) (d : ℝ) {X : TrainingPairs E n} (hu : ‖u‖ ≤ 1)
    (h : FieldBound X 1.14) (w : E) :
    ∑ i, pairFieldsSq (sampleDesign v d X i) u w ≤ n*(3*‖w‖)^2 := by
  have hi := shifted_subset_sum v u w d X univ hu
  rw [card_univ,Fintype.card_fin] at hi
  linarith only [hi,h w,show 0 ≤ (n:ℝ)*‖w‖^2 by positivity]

theorem shifted_read_prefix (v u : E) (d : ℝ) {X : TrainingPairs E n} (hu : ‖u‖ ≤ 1)
    {w : Finset (Fin n) → ℕ → TrainingPairs E n → E} (h : ReadPrefix w X)
    {s : Finset (Fin n)} (hs : s.Nonempty) {i : ℕ} (hi : i ≤ deletePrefix ((s.card:ℝ)/n)) :
    selectedNorm (sampleDesign v d X) s u (w s i X) ≤
      6*deleteRadius ((s.card:ℝ)/n)*‖w s i X‖ := by
  have hp := card_pos.mpr hs
  have hl := card_finset_fin_le s
  have hn := hp.trans_le hl
  have ht := delete_log_ge (show 0 < (s.card:ℝ)/n by positivity)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hl))
  have hm : 0 ≤ deleteLog ((s.card:ℝ)/n) := by linarith
  unfold selectedNorm deleteRadius
  rw [sqrt_le_iff,div_le_iff₀ (by positivity),mul_pow,mul_pow,sq_sqrt (by positivity),
    div_mul_eq_mul_div,← mul_div_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ (by positivity)]
  exact ⟨by positivity,by
    linarith only [shifted_subset_sum v u (w s i X) d X s hu,
      h s hs i hi,mul_le_mul_of_nonneg_right ht (show 0 ≤ (s.card:ℝ)*‖w s i X‖^2 by positivity)]⟩

end
end GaussianComparison.Attention.Shortcut
