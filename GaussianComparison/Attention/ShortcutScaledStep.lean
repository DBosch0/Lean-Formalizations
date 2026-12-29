import GaussianComparison.Attention.ShortcutMatrixMoment
import GaussianComparison.Attention.ShortcutLeakUpdate

/-! Theorem 6.2. Identification of the normalized score with the empirical gradient. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def flatExample (v : E) (x : E × E) : Example E :=
  ⟨(1/2:ℝ) • x.1,(1/2:ℝ) • x.2,1/2,targetField v x,targetField v x.swap⟩

def flatDesign (v : E) (X : TrainingPairs E n) := fun i => flatExample v (X i)

theorem flat_valid (v : E) (x : E × E) : validPair (flatExample v x) :=
  ⟨by norm_num [flatExample],field v x.1,field v x.2,rfl,rfl⟩

theorem gram_grad (v : E) (x : E × E) (d : ℝ) (h w : E) :
    (gaussianExample v d x).grad h w = (2*gramWeight d x) • (flatExample v x).grad h w := by
  simp only [gaussianExample,flatExample,Example.grad,Example.p,rowGrad,gramWeight,score,smul_add]
  module

theorem matrixField_pair (X : TrainingPairs E n) (u w : E) (g : ℝ) (i : Fin n) :
    matrixField (colMap X) u w g i =
    (⟪(1/2:ℝ) • (X i).1+g • u,w⟫_ℝ,⟪(1/2:ℝ) • (X i).2-g • u,w⟫_ℝ) := by
  simp only [matrixField,Pi.add_apply,colMap_apply,readPair,field,innerSL_apply_apply,
    inner_add_left,inner_sub_left,real_inner_smul_left]
  rw [real_inner_comm w (X i).1,real_inner_comm w (X i).2]
  ext <;> simp [sub_eq_add_neg]

theorem scaled_pair (X : TrainingPairs E n) (u v w : E) (g r : ℝ) (i : Fin n) :
    (2:ℝ) • (flatDesign v X i).grad (g • u) (r • w) =
      r • ((matrixQuery (colMap X) u v w r g i).1 • ((1/2:ℝ) • (X i).1 + g • u) +
        (matrixQuery (colMap X) u v w r g i).2 • ((1/2:ℝ) • (X i).2 - g • u)) := by
  let a := (1/2:ℝ) • (X i).1+g • u
  let b := (1/2:ℝ) • (X i).2-g • u
  let z := readPair v (X i)
  have hp : (flatDesign v X i).p + 2 • (g • u) = a-b := by
    simp only [Example.p,flatDesign,flatExample,a,b,two_smul]
    abel
  have hl (x y : ℝ) (q : FieldPair) :
      score (1/2) (teacherField q) (r*x*(r*x-r*y)) = (1/2)*planeSlope r x y q := by
    unfold planeSlope score
    ring_nf
  rw [Example.grad,hp,neg_sub]
  simp only [matrixQuery,matrixField_pair,colMap_apply]
  change (2:ℝ) • (rowGrad a (a-b) (1/2) (teacherField z) (r • w) +
    rowGrad b (b-a) (1/2) (teacherField z.swap) (r • w)) =
    r • ((normalizedScore r z (⟪a,w⟫_ℝ,⟪b,w⟫_ℝ)).1 • a +
      (normalizedScore r z (⟪a,w⟫_ℝ,⟪b,w⟫_ℝ)).2 • b)
  simp only [rowGrad,logit,sym_apply,inner_sub_left,real_inner_smul_right,hl,normalizedScore]
  module

theorem scaled_sixth (X : TrainingPairs E n) (u v w : E) (d g r : ℝ) (i : Fin n) :
    fieldSize (sampleDesign v d X i) (g • u) (r • w)^6 =
      sixthField (matrixField (colMap X) u w g i)*r^6 := by
  rw [show 6 = 2*3 from rfl,pow_mul,field_sq,matrixField_pair]
  simp only [pairFieldsSq,sampleDesign,gaussianExample,real_inner_smul_right,sixthField]
  ring


variable [FiniteDimensional ℝ E]

theorem shifted_adjoint (X : TrainingPairs E n) (u : E) (g : ℝ) (b : ExposureRows n) :
    ∑ i, ((b i).1 • ((1/2:ℝ) • (X i).1 + g • u) +
      (b i).2 • ((1/2:ℝ) • (X i).2 - g • u)) =
    answerVector (transposeAnswer (colMap X) b) +
      (g*rowDot (fun _ => (1,-1)) b) • u := by
  apply ext_inner_right ℝ
  intro y
  rw [sum_inner,inner_add_left,answer_inner,real_inner_smul_left]
  change _ = rowDot b (colMap X y) + _
  rw [colMap_dot]
  simp only [alongRows,sum_inner,inner_add_left,real_inner_smul_left,inner_sub_left,
    rowDot,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem flat_scaled_update (X : TrainingPairs E n) (u v w : E) (g r ρ : ℝ) :
    update (flatDesign v X) ρ (g • u) (r • w) =
      r • matrixStep (colMap X) u v w r g (1-2*ρ) := by
  let b := matrixQuery (colMap X) u v w r g
  have he : (2:ℝ) • (∑ i, (flatDesign v X i).grad (g • u) (r • w)) =
      r • (answerVector (transposeAnswer (colMap X) b) +
        (g*rowDot (fun _ => (1,-1)) b) • u) := by
    rw [← shifted_adjoint X u g b,Finset.smul_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => scaled_pair X u v w g r i
  rw [update,empGrad,Fintype.card_fin,smul_add,smul_comm (2:ℝ) ((n:ℝ)⁻¹),he]
  unfold matrixStep matrixUpdate b
  simp only [div_eq_mul_inv]
  module

theorem sixth_of_matrix {X : TrainingPairs E n} {u v w : E} {g : ℕ → ℝ} {r ρ M : ℝ}
    (hn : 0 < n) (d : ℝ) (t : ℕ)
    (hm : matrixMoment u v w r ρ g t (colMap X) ≤ M^2) :
    ∑ i, fieldSize (sampleDesign v d X i) (g t • u)
      (r • matrixIter (colMap X) u v w r ρ g t)^6 ≤ n*(M*r^3)^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [matrixMoment,average,div_le_iff₀ hp] at hm
  simp_rw [scaled_sixth]
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ r^6)).trans (by right; ring)

end
end GaussianComparison.Attention.Shortcut
