import GaussianComparison.Attention.ShortcutMatrixBump
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w z : E} {A B C m : ℝ}

def fieldRead (Y : Example E) (u w : E) : FieldPair :=
  (⟪Y.x+u,w⟫_ℝ,⟪Y.y-u,w⟫_ℝ)

def occupancy (X : Fin n → Example E) (u w : E) (A B : ℝ) :=
  average (fieldBump A B) (fun i => fieldRead (X i) u w)

theorem matrix_occupancy (v u w : E) (d r G A B : ℝ) (X : TrainingPairs E n) :
    average (fieldBump A B) (r • matrixField (colMap X) u w G) =
      occupancy (sampleDesign v d X) (G • u) (r • w) A B := by
  unfold occupancy
  congr 1
  funext i
  simp only [Pi.smul_apply,matrixField,Pi.add_apply,colMap_apply,readPair,field,innerSL_apply_apply,
    fieldRead,sampleDesign,gaussianExample,Prod.mk_add_mk,Prod.smul_mk,inner_add_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right,smul_eq_mul,real_inner_comm w (X i).1,
    real_inner_comm w (X i).2]
  congr 1
  all_goals ring

theorem occupancy_separates (h : RoughDesign X u)
    (hf : ∀ x y, ¬ forbiddenStrip C x y → fieldBump A B (x,y) = 0)
    (hm : 0 < m) (ho : m ≤ occupancy X u w A B) (hz : Excludes X u z C)
    (hn : 0 < n) : m/10 ≤ ‖w-z‖ := by
  let f := fun i => fieldBump A B (fieldRead (X i) u w)
  have hi (i) : f i ^ 2 ≤ 8*pairFieldsSq (X i) u (w-z) := by
    have he : fieldBump A B (fieldRead (X i) u z) = 0 := hf _ _ (hz i).2
    have hb := bump_lip A B (fieldRead (X i) u w) (fieldRead (X i) u z)
    rw [he,sub_zero] at hb
    have ht := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at ht
    let x := ⟪(X i).x+u,w⟫_ℝ-⟪(X i).x+u,z⟫_ℝ
    let y := ⟪(X i).y-u,w⟫_ℝ-⟪(X i).y-u,z⟫_ℝ
    change f i ^ 2 ≤ (2*(|x|+|y|))^2 at ht
    rw [pairFieldsSq,inner_sub_right,inner_sub_right]
    change _ ≤ 8*(x^2+y^2)
    linarith only [ht,sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have hh := sum_le_sum (s := univ) fun i _ => hi i
  rw [← mul_sum] at hh
  have ht := Finset.sum_mul_sq_le_sq_mul_sq univ f (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hp : (0:ℝ) < n := by positivity
  have he : m*n ≤ ∑ i, f i := (le_div_iff₀ hp).mp ho
  rw [div_le_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_right _ hp
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  apply (pow_le_pow_left₀ (by positivity) he 2).trans
  apply ht.trans
  have hc := hh.trans (mul_le_mul_of_nonneg_left (h.stack (w-z)) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right hc hp.le,
    mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg ‖w-z‖)]

end
end GaussianComparison.Attention.Shortcut
