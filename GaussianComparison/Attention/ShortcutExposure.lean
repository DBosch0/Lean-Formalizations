import GaussianComparison.Attention.ShortcutRegression

/-! Paper VII, Proposition C.1. Paired row coordinates and orthogonal
deflation. P and Q below project onto the *unseen* directions. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

abbrev ExposureRows (n : ℕ) := Fin n → ℝ × ℝ
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rowDot (a b : ExposureRows n) := ∑ i, ((a i).1*(b i).1+(a i).2*(b i).2)

theorem rowDot_comm (a b : ExposureRows n) : rowDot a b = rowDot b a := by
  unfold rowDot
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rowDot_self (a : ExposureRows n) : rowDot a a = rowMass a := by
  simp only [rowDot,rowMass,sq]

theorem rowDot_add (a b c : ExposureRows n) :
    rowDot a (b+c) = rowDot a b + rowDot a c := by
  simp only [rowDot,Pi.add_apply,Prod.fst_add,Prod.snd_add,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rowDot_sub (a b c : ExposureRows n) :
    rowDot a (b-c) = rowDot a b - rowDot a c := by
  simp only [rowDot,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rowDot_scale (a b : ExposureRows n) (r : ℝ) : rowDot a (r • b) = r*rowDot a b := by
  simp only [rowDot,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rowMass_zero (a : ExposureRows n) : rowMass a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun i => (a i).1^2+(a i).2^2) (by intros; positivity)).mp h
    ext i
    · change (a i).1 = 0
      nlinarith [hx i (Finset.mem_univ i),sq_nonneg (a i).2]
    · change (a i).2 = 0
      nlinarith [hx i (Finset.mem_univ i),sq_nonneg (a i).1]
  · rintro rfl
    simp [rowMass]

def rowLength (a : ExposureRows n) := √(rowMass a)
def rowDir (a : ExposureRows n) := (rowLength a)⁻¹ • a

theorem rowLength_sq (a : ExposureRows n) : rowLength a ^ 2 = rowMass a :=
  sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

theorem rowLength_pos {a : ExposureRows n} (ha : a ≠ 0) : 0 < rowLength a :=
  sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity)
    (Ne.symm (mt (rowMass_zero a).mp ha)))

theorem rowDir_unit {a : ExposureRows n} (ha : a ≠ 0) : rowMass (rowDir a) = 1 := by
  rw [← rowDot_self,rowDir,rowDot_scale,rowDot_comm,rowDot_scale,rowDot_self,← rowLength_sq]
  have h := rowLength_pos ha
  field_simp

def RowProj (Q : ExposureRows n →L[ℝ] ExposureRows n) :=
  (∀ z, Q (Q z) = Q z) ∧ ∀ x y, rowDot x (Q y) = rowDot (Q x) y

def WeightProj (P : E →L[ℝ] E) :=
  (∀ z, P (P z) = P z) ∧ ∀ x y, ⟪x,P y⟫_ℝ = ⟪P x,y⟫_ℝ

def rowFunctional (q : ExposureRows n) : ExposureRows n →L[ℝ] ℝ where
  toFun := rowDot q
  map_add' := rowDot_add q
  map_smul' := fun r x => rowDot_scale q x r
  cont := by unfold rowDot; fun_prop

def dropRow (Q : ExposureRows n →L[ℝ] ExposureRows n) (q : ExposureRows n) :=
  Q - (rowFunctional q).smulRight q

def dropWeight (P : E →L[ℝ] E) (w : E) := P - (innerSL ℝ w).smulRight w

theorem dropRow_apply (Q : ExposureRows n →L[ℝ] ExposureRows n) (q x : ExposureRows n) :
    dropRow Q q x = Q x - rowDot q x • q := rfl

theorem dropWeight_apply (P : E →L[ℝ] E) (w x : E) :
    dropWeight P w x = P x - ⟪w,x⟫_ℝ • w := rfl

variable {Q : ExposureRows n →L[ℝ] ExposureRows n} {P : E →L[ℝ] E}
    {q : ExposureRows n} {w : E}

theorem row_drop (hQ : RowProj Q) (hq : Q q = q) (hu : rowMass q = 1) :
    RowProj (dropRow Q q) ∧ dropRow Q q q = 0 := by
  refine ⟨⟨fun z => ?_,fun x y => ?_⟩,?_⟩
  · simp only [dropRow_apply,map_sub,map_smul,hQ.1,hq,rowDot_self,hu,hQ.2,one_smul,sub_self,smul_zero,sub_zero]
  · rw [dropRow_apply,dropRow_apply,rowDot_sub,hQ.2,rowDot_scale,
      rowDot_comm (_ - _),rowDot_sub,rowDot_scale,rowDot_comm y (Q x),rowDot_comm x q,rowDot_comm y q]
    ring
  · rw [dropRow_apply,hq,rowDot_self,hu,one_smul,sub_self]

theorem weight_drop (hP : WeightProj P) (hw : P w = w) (hu : ‖w‖ = 1) :
    WeightProj (dropWeight P w) ∧ dropWeight P w w = 0 := by
  refine ⟨⟨fun z => ?_,fun x y => ?_⟩,?_⟩
  · simp only [dropWeight_apply,map_sub,map_smul,hP.1,hw,real_inner_self_eq_norm_sq,hu,hP.2,one_pow,one_smul,sub_self,smul_zero,sub_zero]
  · rw [dropWeight_apply,dropWeight_apply,inner_sub_right,inner_sub_left,
      real_inner_smul_left,real_inner_smul_right,hP.2,real_inner_comm x w]
    ring
  · simp [dropWeight_apply,hw,hu]


def colMap (X : TrainingPairs E n) : E →L[ℝ] ExposureRows n :=
  ContinuousLinearMap.pi (fun i => (field (X i).1).prod (field (X i).2))

theorem colMap_apply (X : TrainingPairs E n) (z : E) (i : Fin n) :
    colMap X z i = readPair z (X i) := by
  change (field (X i).1 z,field (X i).2 z) = _
  simp only [field,readPair,innerSL_apply_apply,real_inner_smul_left]
  rw [real_inner_comm (X i).1,real_inner_comm (X i).2]

theorem colMap_dot (X : TrainingPairs E n) (z : E) (a : ExposureRows n) :
    rowDot a (colMap X z) = (1/2:ℝ)*⟪alongRows a X,z⟫_ℝ := by
  simp only [rowDot,colMap_apply,readPair,field,innerSL_apply_apply,real_inner_smul_left,
    alongRows,sum_inner,inner_add_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm z (X i).1,real_inner_comm z (X i).2]
  ring

theorem colMap_refresh (X : TrainingPairs E n) (z y : E) (a : ExposureRows n) :
    colMap (refreshRows a y X) z = colMap X z +
      ((1/2:ℝ)*⟪y,z⟫_ℝ-rowDot a (colMap X z)) • a := by
  rw [colMap_dot]
  ext i <;> simp only [colMap_apply,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,refreshRows,liftRows,readPair,field,
    innerSL_apply_apply,real_inner_smul_left,inner_add_right,real_inner_smul_right,
    inner_sub_right] <;> rw [real_inner_comm y z,real_inner_comm (alongRows a X) z] <;> ring

theorem colMap_inject (X : TrainingPairs E n) (z w : E) (b : ExposureRows n) :
    colMap (injectDesign w b X) z =
      ⟪w,z⟫_ℝ • b + colMap X (transversePart w z) := by
  ext i <;> simp only [colMap_apply,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,injectDesign,injectPair,injectField,readPair,field,
    innerSL_apply_apply,real_inner_smul_left,inner_add_right,real_inner_smul_right,
    transverse_move,transverse_scale] <;> rw [real_inner_comm w z] <;> ring

def unseen (P : E →L[ℝ] E) (Q : ExposureRows n →L[ℝ] ExposureRows n)
    (X : TrainingPairs E n) := Q.comp ((colMap X).comp P)

def weightDir (P : E →L[ℝ] E) (y : E) := ‖P y‖⁻¹ • P y

def addedColumn (Q : ExposureRows n →L[ℝ] ExposureRows n) (q : ExposureRows n)
    (γ : ℝ) (b : ExposureRows n) := γ • q + dropRow Q q b

theorem weightDir_props (hP : WeightProj P) {y : E} (hy : P y ≠ 0) :
    P (weightDir P y) = weightDir P y ∧ ‖weightDir P y‖ = 1 ∧
      ‖P y‖ • weightDir P y = P y := by
  simp [weightDir,map_smul,hP.1,norm_smul,norm_ne_zero_iff.mpr hy,smul_smul]


theorem expose_block (hP : WeightProj P) (hq : Q q = q)
    (hw : P w = w) {y : E} (hy : ‖P y‖ • w = P y)
    (b : ExposureRows n) (X : TrainingPairs E n) :
    unseen P Q (refreshRows q y (injectDesign w b X)) =
      (innerSL ℝ w).smulRight (addedColumn Q q (‖P y‖/2) b) +
      unseen (dropWeight P w) (dropRow Q q) X := by
  apply ContinuousLinearMap.ext
  intro z
  have h₁ : ⟪y,P z⟫_ℝ = ‖P y‖ * ⟪w,z⟫_ℝ := by
    rw [hP.2,← real_inner_smul_left,hy]
  have h₂ : ⟪w,P z⟫_ℝ = ⟪w,z⟫_ℝ := by rw [hP.2,hw]
  have h₃ : transversePart w (P z) = dropWeight P w z := by
    rw [transversePart,h₂,dropWeight_apply]
  simp only [unseen,ContinuousLinearMap.comp_apply,add_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,colMap_refresh,map_add,map_smul,
    hq,h₁,colMap_inject,h₂,h₃,rowDot_add,rowDot_scale,addedColumn,dropRow_apply]
  module

theorem dropRow_query (hQ : RowProj Q) {a : ExposureRows n} (ha : Q a ≠ 0) :
    Q (rowDir (Q a)) = rowDir (Q a) ∧
    rowDot a (rowDir (Q a)) = rowLength (Q a) ∧
    dropRow Q (rowDir (Q a)) a = 0 := by
  have hh : Q (rowDir (Q a)) = rowDir (Q a) := by rw [rowDir,map_smul,hQ.1]
  have hd : rowDot a (rowDir (Q a)) = rowLength (Q a) := by
    conv_lhs => rhs; rw [← hh]
    rw [hQ.2,rowDir,rowDot_scale,rowDot_self,← rowLength_sq]
    have h := rowLength_pos ha
    field_simp
  refine ⟨hh,hd,?_⟩
  rw [dropRow_apply,rowDot_comm,hd,rowDir,smul_smul,mul_inv_cancel₀ (rowLength_pos ha).ne',
    one_smul,sub_self]

theorem query_coordinate (hQ : RowProj Q) {a : ExposureRows n} (ha : Q a ≠ 0)
    (γ : ℝ) (b : ExposureRows n) :
    rowDot a (addedColumn Q (rowDir (Q a)) γ b) = γ*rowLength (Q a) := by
  obtain ⟨hq,hd,hz⟩ := dropRow_query hQ ha
  rw [addedColumn,rowDot_add,rowDot_scale,hd,
    (row_drop hQ hq (rowDir_unit ha)).1.2,hz]
  simp [rowDot]

theorem column_query_zero (hQ : RowProj Q) {a : ExposureRows n} (ha : Q a = 0)
    (P : E →L[ℝ] E) (X : TrainingPairs E n) (z : E) :
    rowDot a (unseen P Q X z) = 0 := by
  simp only [unseen,ContinuousLinearMap.comp_apply,hQ.2,ha]
  simp [rowDot]


theorem initial_block (hP : WeightProj P) (hw : P w = w) (Q : ExposureRows n →L[ℝ] ExposureRows n)
    (b : ExposureRows n) (X : TrainingPairs E n) :
    unseen P Q (injectDesign w b X) =
      (innerSL ℝ w).smulRight (Q b) + unseen (dropWeight P w) Q X := by
  apply ContinuousLinearMap.ext
  intro z
  have he : ⟪w,P z⟫_ℝ = ⟪w,z⟫_ℝ := by rw [hP.2,hw]
  have ht : transversePart w (P z) = dropWeight P w z := by
    rw [transversePart,he,dropWeight_apply]
  simp only [unseen,ContinuousLinearMap.comp_apply,colMap_inject,ht,he,map_add,map_smul,
    add_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]

theorem colMap_cont [FiniteDimensional ℝ E] :
    Continuous (colMap (n := n) (E := E)) := by
  let L : TrainingPairs E n →ₗ[ℝ] (E →L[ℝ] ExposureRows n) :=
    { toFun := colMap
      map_add' := by
        intro X Y
        ext z i <;> simp [colMap_apply,readPair]
      map_smul' := by
        intro r X
        ext z i <;> simp [colMap_apply,readPair] }
  exact L.continuous_of_finiteDimensional

theorem rowFunctional_cont :
    Continuous (rowFunctional (n := n)) := by
  let L : ExposureRows n →ₗ[ℝ] (ExposureRows n →L[ℝ] ℝ) :=
    { toFun := rowFunctional
      map_add' := by
        intro a b
        ext c
        change rowDot (a+b) c = rowDot a c + rowDot b c
        rw [rowDot_comm,rowDot_add,rowDot_comm c a,rowDot_comm c b]
      map_smul' := by
        intro r a
        ext c
        change rowDot (r • a) c = r*rowDot a c
        rw [rowDot_comm,rowDot_scale,rowDot_comm] }
  exact L.continuous_of_finiteDimensional

theorem unseen_cont [FiniteDimensional ℝ E] :
    Continuous (fun x : (E →L[ℝ] E) × (ExposureRows n →L[ℝ] ExposureRows n) × TrainingPairs E n =>
      unseen x.1 x.2.1 x.2.2) := by
  have hc := colMap_cont (E := E) (n := n)
  unfold unseen
  fun_prop

end
end GaussianComparison.Attention.Shortcut
