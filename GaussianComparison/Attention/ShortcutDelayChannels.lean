import GaussianComparison.Attention.ShortcutDelaySelect
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (M : ChannelMap E n) (Y : Fin n → E) (v u w : E) (i : Fin n)

def channelRow := adjoint M (EuclideanSpace.single i 1)

theorem channelRow_inner : ⟪channelRow M i,w⟫_ℝ = M w i := by
  rw [channelRow,adjoint_inner_left]
  simp [PiLp.inner_apply]

theorem channel_inverse (X : Fin n → E) : channelRow (channel X) = X := by
  funext j
  apply ext_inner_right ℝ
  intro a
  rw [channelRow_inner,channel_apply]

theorem row_inverse : channel (channelRow M) = M := by
  ext a j
  rw [channel_apply,channelRow_inner]

def rotatePair (p : E × E) :=
  ((√2)⁻¹ • (p.1+p.2),(√2)⁻¹ • (p.1-p.2))

def channelPairs := fun j => rotatePair (channelRow M j,Y j)

def pairValues (x y : ℝ) := ((x+y)/√2/2,(x-y)/√2/2)

theorem pair_read : readPair w (channelPairs M Y i) = pairValues (M w i) ⟪Y i,w⟫_ℝ := by
  simp only [readPair,channelPairs,rotatePair,field,innerSL_apply_apply,pairValues,
    real_inner_smul_left,real_inner_smul_right,inner_add_right,inner_sub_right,
    real_inner_comm _ w,channelRow_inner]
  apply Prod.ext <;> dsimp <;> ring

theorem sum_read : sumField w (channelPairs M Y i) = M w i/2 := by
  rw [sumField,pair_read]
  unfold pairValues sumRead
  dsimp
  field_simp
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem diff_read : diffField u w (channelPairs M Y i) = ⟪Y i,w⟫_ℝ/2 + √2*⟪u,w⟫_ℝ := by
  rw [diffField,pair_read]
  unfold pairValues diffRead
  dsimp
  field_simp
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring
theorem channel_difference :
    (1/2:ℝ) • (channelPairs M Y i).1 - (1/2:ℝ) • (channelPairs M Y i).2 =
      (√2)⁻¹ • Y i := by
  unfold channelPairs rotatePair
  dsimp
  module

def diffTranspose := (1/2:ℝ) • (adjoint (channel Y)).toLinearMap

theorem diff_restrict (d : ℝ) (J : Finset (Fin n)) (q : Channel n)
    (hq : ∀ j ∉ J, q j = 0) :
    diffTranspose Y q = differenceAdjoint (sampleDesign v d (channelPairs M Y)) J (cutMap J q) := by
  apply ext_inner_right ℝ
  intro a
  change ⟪(1/2:ℝ) • adjoint (channel Y) q,a⟫_ℝ =
    ⟪adjoint (readMap _ J 0) (antiEmbed J (cutMap J q)),a⟫_ℝ
  rw [real_inner_smul_left,adjoint_inner_left,adjoint_inner_left,PiLp.inner_apply,
    PiLp.inner_apply,Fintype.sum_prod_type]
  rw [← Finset.sum_subset (Finset.subset_univ J)
    (f := fun j => ⟪q j,channel Y a j⟫_ℝ) (fun j _ hj => by rw [hq j hj,inner_zero_left])]
  rw [← Finset.sum_attach J,Finset.attach_eq_univ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Fin.sum_univ_two,readMap,selectedFields,antiEmbed,cutMap,sampleDesign,gaussianExample,
    channel_apply,real_inner_smul_left,channelPairs,rotatePair,inner_add_left,inner_sub_left]
  field_simp
  simp only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring
end
end GaussianComparison.Attention.Shortcut
