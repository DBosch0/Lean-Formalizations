import GaussianComparison.Attention.ShortcutAllRows
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : TrainingPairs E n} {u v : E} {d : ℝ}

def rawRow (X : TrainingPairs E n) (i : TokenIndex n) := (1/2:ℝ) • unpairRows X i

structure CleanArray (d : ℝ) (X : TrainingPairs E n) : Prop where
  large : 10^20 ≤ d
  lower : 3.8*d ≤ n
  upper : (n:ℝ) ≤ 4.2*d
  good : ∀ i j, rowCheck d 0.000000001 X i j
  field : FieldBound X 1.14

theorem CleanArray.size (h : CleanArray d X) (i : TokenIndex n) :
    |⟪rawRow X i,rawRow X i⟫_ℝ-0.25*d| ≤ 0.00000000025*d ∧
    ‖rawRow X i‖ ≤ 0.0000000001*d := by
  have hi := abs_le.mp ((h.good i i).1 rfl)
  have hh : |⟪rawRow X i,rawRow X i⟫_ℝ-0.25*d| ≤ 0.00000000025*d := by
    rw [real_inner_self_eq_norm_sq,rawRow,norm_smul,Real.norm_eq_abs,
      abs_of_pos (show (0:ℝ)<1/2 by norm_num),abs_le]
    constructor <;> linarith
  refine ⟨hh,?_⟩
  rw [real_inner_self_eq_norm_sq] at hh
  have hd : 0 < d := by linarith [h.large]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  linarith only [(abs_le.mp hh).2,mul_le_mul_of_nonneg_right h.large hd.le,hd]

theorem CleanArray.shift (h : CleanArray d X) (i j : TokenIndex n) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |⟪rawRow X i+u,rawRow X j+v⟫_ℝ-⟪rawRow X i,rawRow X j⟫_ℝ| ≤ 0.000000001*d := by
  have hi := (abs_real_inner_le_norm (rawRow X i) v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (h.size i).2)
  have hj := (abs_real_inner_le_norm u (rawRow X j)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (h.size j).2)
  have hh := (abs_real_inner_le_norm u v).trans (mul_le_mul hu hv (norm_nonneg _) zero_le_one)
  rw [inner_add_left,inner_add_right,inner_add_right,abs_le]
  constructor <;> linarith [abs_le.mp hi,abs_le.mp hj,abs_le.mp hh,h.large]

theorem CleanArray.diag (h : CleanArray d X) (i : TokenIndex n) (hu : ‖u‖ ≤ 1) :
    diagGood n (rawRow X i+u) := by
  have hi := abs_le.mp (h.shift i i hu hu)
  have hj := abs_le.mp (h.size i).1
  constructor <;> linarith [h.lower,h.upper,h.large]

theorem CleanArray.cross (h : CleanArray d X) {i j : TokenIndex n} (hij : i ≠ j)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : crossGood n (rawRow X i+u) (rawRow X j+v) := by
  have hd : 0 < d := by linarith [h.large]
  have hh := abs_le.mp ((h.good i j).2 hij)
  change -(0.000000001/2) ≤ ‖rawRow X i-rawRow X j‖^2/d-1/2 ∧
    ‖rawRow X i-rawRow X j‖^2/d-1/2 ≤ 0.000000001/2 at hh
  rw [le_sub_iff_add_le,le_div_iff₀ hd,sub_le_iff_le_add,div_le_iff₀ hd,
    norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq] at hh
  have hi := abs_le.mp (h.shift i j hu hv)
  unfold crossGood
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h.size i).1,abs_le.mp (h.size j).1,h.lower]

theorem FieldBound.shift_stack (h : FieldBound X 1.14) (hu : ‖u‖ ≤ 1) (v : E) (d : ℝ) (z : E) :
    ∑ i, pairFieldsSq (sampleDesign v d X i) u z ≤ 10*n*‖z‖^2 := by
  have he := (abs_real_inner_le_norm u z).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  have hi (i : Fin n) : pairFieldsSq (sampleDesign v d X i) u z ≤
      2*fieldEnergy (readPair z (X i))+4*‖z‖^2 := by
    simp only [sampleDesign,gaussianExample,pairFieldsSq,inner_add_left,inner_sub_left,
      fieldEnergy,readPair,field,innerSL_apply_apply,real_inner_smul_left,
      real_inner_comm z (X i).1,real_inner_comm z (X i).2]
    linarith only [hs,sq_nonneg (1/2*⟪z,(X i).1⟫_ℝ-⟪u,z⟫_ℝ),
      sq_nonneg (1/2*⟪z,(X i).2⟫_ℝ+⟪u,z⟫_ℝ)]
  apply (sum_le_sum (s := univ) fun i _ => hi i).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [h z,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖z‖)]


theorem CleanArray.rough (h : CleanArray d X) (v : E) (hu : ‖u‖ ≤ 1) :
    RoughDesign (sampleDesign v d X) u := by
  have hm : ‖-u‖ ≤ 1 := by simpa using hu
  refine ⟨?_,h.field.shift_stack hu v d,?_,?_,?_⟩
  · intro i
    have hg := (h.good (.inl i) (.inr i)).2 (by simp)
    change |gramWeight d (X i)-1/2| ≤ 0.000000001/2 at hg
    refine ⟨(target_abs38 v (X i)).trans (by norm_num),
      (target_abs38 v (X i).swap).trans (by norm_num),?_⟩
    change 0.4 ≤ gramWeight d (X i) ∧ gramWeight d (X i) ≤ 1
    constructor <;> linarith [abs_le.mp hg]
  · intro i
    rw [sub_eq_add_neg]
    exact ⟨h.diag (.inl i) hu,h.diag (.inr i) hm⟩
  · intro i
    rw [sub_eq_add_neg]
    exact h.cross (i := .inl i) (j := .inr i) (by simp) hu hm
  · intro i j hj
    simp only [sub_eq_add_neg]
    exact ⟨h.cross (i := .inl j) (j := .inl i) (by simp [hj.symm]) hu hu,
      h.cross (i := .inl j) (j := .inr i) (by simp) hu hm,
      h.cross (i := .inr j) (j := .inl i) (by simp) hm hu,
      h.cross (i := .inr j) (j := .inr i) (by simp [hj.symm]) hm hm⟩

end
end GaussianComparison.Attention.Shortcut
