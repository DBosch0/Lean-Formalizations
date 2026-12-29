import GaussianComparison.Attention.ShortcutOrientation

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
open ContinuousLinearMap
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def signRow (X : Example E) := (2:ℝ) • X.cross 0
def signAxis (X : Example E) := 2*X.k*X.total
def signColumn (X : Fin n → Example E) := (n:ℝ)⁻¹ • ∑ i, signRow (X i)
def signMean (X : Fin n → Example E) := (n:ℝ)⁻¹ * ∑ i, signAxis (X i)

theorem gate_column (X : Fin n → Example E) (u : E) :
    (2:ℝ) • empCross X u = signColumn X + (signMean X/2) • u := by
  have h (a : Example E) : (2:ℝ) • a.cross u = signRow a + (signAxis a/2) • u := by
    unfold signRow signAxis Example.cross
    module
  unfold empCross signColumn signMean
  rw [Fintype.card_fin,smul_comm,Finset.smul_sum]
  simp_rw [h]
  rw [Finset.sum_add_distrib,smul_add,← Finset.sum_smul,← Finset.sum_div,smul_smul]
  ring_nf

theorem gate_split (X : Fin n → Example E) (u w : E) (r : ℝ) :
    linearStep X r u w - linearStep X r 0 w =
      symOp u (signColumn X) w + (signMean X*⟪u,w⟫_ℝ) • u := by
  have ht := sub_eq_iff_eq_add.mp (hess_shift X r u)
  have hi := gate_column X u
  simp only [linearStep,ht,sub_apply,smul_apply,add_apply,neg_apply,sym_apply]
  rw [show empCross X u = (1/2:ℝ) • (signColumn X + (signMean X/2) • u) by
    rw [← hi,smul_smul]; norm_num]
  simp only [real_inner_smul_left,inner_add_left]
  module

theorem sign_row_pair (v w : E) (d : ℝ) (x : E × E) :
    ⟪signRow (gaussianExample v d x),w⟫_ℝ =
      2*gramWeight d x*pairDot (blockMul (readPair v x) (1,-1)) (readPair w x) := by
  simp only [signRow,Example.cross,Example.total,Example.p,Example.weighted,gaussianExample,
    gramWeight,targetField,readPair,pairDot,blockMul,Prod.swap,field,innerSL_apply_apply,
    real_inner_smul_left,inner_add_left,inner_sub_left,smul_zero,add_zero,two_smul,
    real_inner_comm w x.1,real_inner_comm w x.2]
  ring


theorem sign_row_square (v w : E) {d : ℝ} {x : E × E} (h : |gramWeight d x-1/2| ≤ 0.001/2) :
    ⟪signRow (gaussianExample v d x),w⟫_ℝ^2 ≤ 0.502*fieldEnergy (readPair w x) := by
  rw [sign_row_pair,mul_pow]
  let a := blockMul (readPair v x) (1,-1)
  let b := readPair w x
  have he : pairDot a b ^ 2 ≤ (a.1^2+a.2^2)*fieldEnergy b := by
    unfold pairDot fieldEnergy
    linarith only [sq_nonneg (a.1*b.2-a.2*b.1)]
  have hi : a.1^2+a.2^2 ≤ 0.5 := by
    exact (block_norm_bound _ (1,-1)).trans (by norm_num)
  have hp : 0 ≤ fieldEnergy b := by unfold fieldEnergy; positivity
  have ht : (2*gramWeight d x)^2 ≤ 1.004 := by
    obtain ⟨hl,hu⟩ := abs_le.mp h
    nlinarith
  exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (by
    change 1.004*pairDot a b ^ 2 ≤ 0.502*fieldEnergy b
    linarith only [he,mul_le_mul_of_nonneg_right hi hp])

theorem sign_row_sum (v w : E) {d : ℝ} {X : TrainingPairs E n} (h : FieldBound X 1.14)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2) :
    ∑ i, ⟪signRow (sampleDesign v d X i),w⟫_ℝ^2 ≤ 0.573*n*‖w‖^2 := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => sign_row_square v w (hg i)
  rw [← Finset.mul_sum] at ht
  unfold sampleDesign
  linarith only [ht,h w,show 0 ≤ (n:ℝ)*‖w‖^2 by positivity]


theorem sign_bounds (v : E) {d : ℝ} {X : TrainingPairs E n} (h : FieldBound X 1.14)
    (hn : 0 < n) (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2) :
    ‖signColumn (sampleDesign v d X)‖^2 ≤ 0.573 ∧
    |signMean (sampleDesign v d X)| ≤ 1.001 := by
  let Y := sampleDesign v d X
  let w := signColumn Y
  have hp : 0 < (n:ℝ) := by positivity
  constructor
  · have hi := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ⟪signRow (Y i),w⟫_ℝ) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hi
    have hs : ∑ i, ⟪signRow (Y i),w⟫_ℝ = n*‖w‖^2 := by
      rw [← sum_inner,← real_inner_self_eq_norm_sq]
      have he : (n:ℝ) • w = ∑ i, signRow (Y i) := smul_inv_smul₀ hp.ne' _
      rw [← he,real_inner_smul_left]
    rw [hs] at hi
    have ht := hi.trans (mul_le_mul_of_nonneg_right (sign_row_sum v w h hg) hp.le)
    change ‖w‖^2 ≤ _
    by_cases hw : w = 0
    · simp [hw]; norm_num
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2*‖w‖^2 by positivity)
    linarith only [ht]
  · have hi (i : Fin n) : |signAxis (Y i)| ≤ 1.001 := by
      have ht : |(Y i).total| ≤ 1 :=
        (abs_add_le _ _).trans (by
          linarith [show |(Y i).t| ≤ 1/2 from deviation_bound _,
            show |(Y i).s| ≤ 1/2 from deviation_bound _])
      have hu : |2*(Y i).k| ≤ 1.001 := by
        change |2*gramWeight d (X i)| ≤ _
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp (hg i)).1,(abs_le.mp (hg i)).2]
      rw [signAxis,abs_mul]
      exact (mul_le_mul hu ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [signMean,← div_eq_inv_mul,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans
      (by simp [mul_comm]))

end
end GaussianComparison.Attention.Shortcut
