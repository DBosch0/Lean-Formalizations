import GaussianComparison.Attention.ShortcutSignBlock

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def bitSign (b : Bool) : ℝ := if b then -1 else 1

def flipBit (i : Fin n) (s : Fin n → Bool) := fun j => if j = i then !(s j) else s j

theorem bit_cancel (i j : Fin n) (h : i ≠ j) :
    ∑ s : Fin n → Bool, bitSign (s i)*bitSign (s j) = 0 := by
  let e : Equiv.Perm (Fin n → Bool) := Function.Involutive.toPerm (flipBit i)
    (by intro s; ext k; by_cases hk : k = i <;> simp [flipBit,hk])
  have ht := Equiv.sum_comp e (fun s => bitSign (s i)*bitSign (s j))
  have he (s : Fin n → Bool) : bitSign (e s i)*bitSign (e s j) = -(bitSign (s i)*bitSign (s j)) := by
    change bitSign (flipBit i s i)*bitSign (flipBit i s j) = _
    cases hs : s i <;> cases hj : s j <;> simp [bitSign,flipBit,h.symm,hs,hj]
  simp_rw [he,Finset.sum_neg_distrib] at ht
  linarith

theorem signs_square (f : Fin n → ℝ) :
    ∑ s : Fin n → Bool, (∑ i, bitSign (s i)*f i)^2 =
      (Fintype.card (Fin n → Bool):ℝ)*∑ i, (f i)^2 := by
  simp only [sq,Finset.sum_mul_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_eq_single i]
  · have he (s : Fin n → Bool) : bitSign (s i)*f i*(bitSign (s i)*f i) = f i*f i := by
      cases hs : s i <;> simp [bitSign]
    simp [he]
  · intro j _ hj
    have he (s : Fin n → Bool) : bitSign (s i)*f i*(bitSign (s j)*f j) =
        bitSign (s i)*bitSign (s j)*(f i*f j) := by ring
    simp_rw [he,← Finset.sum_mul,bit_cancel i j hj.symm,zero_mul]
  · simp

def signedTokens (s : Fin n → Bool) (X : TrainingPairs E n) :=
  fun i => if s i then -(X i) else X i

theorem signed_law [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Fin n → Bool) : MeasurePreserving (signedTokens s)
      (sampleLaw (tokenLaw E) n) (sampleLaw (tokenLaw E) n) := by
  have hn : MeasurePreserving (fun x : E => -x) (stdGaussian E) (stdGaussian E) :=
    ⟨by fun_prop,stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  apply measurePreserving_pi (fun _ => tokenLaw E) (fun _ => tokenLaw E)
    (f := fun i x => if s i then -x else x)
  intro i
  cases hi : s i
  · exact MeasurePreserving.id _
  · exact hn.prod hn


theorem teacher_even (v : E) (x : E × E) : targetField v (-x) = targetField v x := by
  simp [targetField,teacherField,teacherLogit]
  congr 1
  ring

theorem sign_row_odd (v : E) (d : ℝ) (x : E × E) :
    signRow (gaussianExample v d (-x)) = -signRow (gaussianExample v d x) := by
  have hg : gramWeight d (-x) = gramWeight d x := by
    simp only [gramWeight,Prod.fst_neg,Prod.snd_neg,smul_neg,neg_sub_neg,norm_sub_rev]
  have hs : (-x).swap = -x.swap := rfl
  change signRow ⟨_,_,gramWeight d (-x),targetField v (-x),targetField v (-x).swap⟩ = _
  rw [hg,hs,teacher_even,teacher_even]
  simp only [signRow,Example.cross,Example.total,Example.p,Example.weighted,gaussianExample,
    gramWeight,Prod.fst_neg,Prod.snd_neg]
  module

theorem signed_column (v w : E) (d : ℝ) (X : TrainingPairs E n) (s : Fin n → Bool) :
    ⟪signColumn (sampleDesign v d (signedTokens s X)),w⟫_ℝ =
    (n:ℝ)⁻¹ * ∑ i, bitSign (s i)*⟪signRow (sampleDesign v d X i),w⟫_ℝ := by
  rw [signColumn,real_inner_smul_left,sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : s i <;> simp [sampleDesign,signedTokens,hi,bitSign,sign_row_odd,inner_neg_left]


theorem sign_average (v w : E) {d : ℝ} {X : TrainingPairs E n} (h : FieldBound X 1.14)
    (hn : 0 < n) (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2) :
    (∑ s : Fin n → Bool, ⟪signColumn (sampleDesign v d (signedTokens s X)),w⟫_ℝ^2) /
      (Fintype.card (Fin n → Bool):ℝ) ≤ 0.573*‖w‖^2/n := by
  have hc : 0 < (Fintype.card (Fin n → Bool):ℝ) := by positivity
  have hp : 0 < (n:ℝ) := by positivity
  simp_rw [signed_column,mul_pow,← Finset.mul_sum]
  rw [signs_square (fun i => ⟪signRow (sampleDesign v d X i),w⟫_ℝ),
    div_le_iff₀ hc]
  field_simp
  linarith only [sign_row_sum v w h hg]

theorem off_row_even (v w : E) (d : ℝ) (x : E × E) :
    offRow v d (-x) w = offRow v d x w := by
  have hs : (-x).swap = -x.swap := rfl
  simp only [offRow,gaussianExample,hs,teacher_even,Example.weighted,Example.p,
    Prod.fst_neg,Prod.snd_neg,smul_neg,neg_sub_neg,norm_sub_rev]
  simp only [inner_sub_left]
  module

theorem signed_tokens_off (v : E) (d r : ℝ) (X : TrainingPairs E n) (s : Fin n → Bool) :
    offOperator v d r (signedTokens s X) = offOperator v d r X := by
  ext w
  have he (i : Fin n) : offRow v d (signedTokens s X i) w = offRow v d (X i) w := by
    cases hi : s i <;> simp [signedTokens,hi,off_row_even]
  simp only [off_apply,he]

end
end GaussianComparison.Attention.Shortcut
