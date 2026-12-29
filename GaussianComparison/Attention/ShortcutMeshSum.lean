import GaussianComparison.Attention.ShortcutMeshFold
namespace GaussianComparison.Attention.Shortcut
open Real Finset MeasureTheory
noncomputable section

theorem mesh_full (f : ℝ → ℝ) :
    (∑ j ∈ range 641, meshMultiplicity j * f (meshNode j)) = 128*realMesh f := by
  have hh (j : ℕ) : meshMultiplicity j * f (meshNode j) =
      2*f (meshNode j) - (if j = 0 then f (meshNode 0) else 0) -
      (if j = 640 then f (meshNode 640) else 0) := by
    by_cases hi : j = 0
    · subst j; norm_num [meshMultiplicity]; ring
    by_cases hj : j = 640
    · subst j; norm_num [meshMultiplicity]; ring
    simp [meshMultiplicity,hi,hj]
  simp_rw [hh]
  rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_range.mpr (by decide)),ite_eq_left (mem_range.mpr (by decide)),
    show meshNode 0 = -5 by norm_num [meshNode],show meshNode 640 = 5 by norm_num [meshNode],
    ← Finset.mul_sum,realMesh,← Finset.mul_sum]
  ring

theorem mesh_total (F : Fields → ℝ) :
    (∑ i ∈ range 641, weightedLine F i) = 16384*meshMean F := by
  unfold weightedLine
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (j : ℕ) : (∑ i ∈ range 641,
      meshMultiplicity i * (meshMultiplicity j * meshWeighted F (meshNode i) (meshNode j))) =
      128 * (meshMultiplicity j * realMesh (fun x => meshWeighted F x (meshNode j))) := by
    simp_rw [mul_left_comm (meshMultiplicity _ ) (meshMultiplicity j)]
    rw [← Finset.mul_sum,mesh_full (fun x => meshWeighted F x (meshNode j))]
    ring
  simp_rw [hh]
  rw [← Finset.mul_sum,mesh_full (fun y => realMesh (fun x => meshWeighted F x y)),meshMean]
  ring

attribute [local irreducible] meshMean gridScale meshBias

theorem RowCert.bound {F : Fields → ℝ} {a : MeshHull}
    (h : RowCert F 0 641 a) : a.Has (16384*meshMean F) := by
  rw [← mesh_total]
  simpa only [RowCert,zero_add] using h

theorem RowCert.integral {F : Fields → ℝ} {a : MeshHull} {l r : ℝ}
    (h : RowCert F 0 641 a) (hs : MeshSlices F) (he : RealEnvelope F)
    (hl : (a.neg:ℝ) ≤ meshBias-16384*(l+5/10^8)*gridScale)
    (hr : (a.up:ℝ) ≤ meshBias+16384*(r-5/10^8)*gridScale) :
    (∫ z, F z ∂axisLaw2) ∈ Set.Icc l r := by
  have hh := hs.total he (show |(1:ℝ)| ≤ 4 by norm_num)
  rw [one_mul,one_mul,abs_lt] at hh
  have hd := grid_pos
  have h₁ : l+5/10^8 ≤ meshMean F := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hl,h.bound.2]
  have h₂ : meshMean F ≤ r-5/10^8 := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hr,h.bound.1]
  exact ⟨by linarith,by linarith⟩

structure MeshInputs : Prop where
  mean : meanTarget (0,0) ∈ Set.Icc (0.56990237:ℝ) 0.56990249
  xx : targetXX ∈ Set.Icc (0.16010165:ℝ) 0.16010176
  xy : targetXY ∈ Set.Icc (-0.00910184:ℝ) (-0.00910173)
  yy : targetYY ∈ Set.Icc (0.14189807:ℝ) 0.14189819

theorem RowCert.scaled {F : Fields → ℝ} {a : MeshHull} {l r v c : ℝ}
    (h : RowCert F 0 641 a) (hc : 0 ≤ c)
    (he : |v - -c*meshMean F| < 5/10^8)
    (hl : c*((a.up:ℝ)-meshBias) ≤ -16384*(l+5/10^8)*gridScale)
    (hr : c*((a.neg:ℝ)-meshBias) ≤ 16384*(r-5/10^8)*gridScale) :
    v ∈ Set.Icc l r := by
  have ht := abs_lt.mp he
  have hd := grid_pos
  have h₁ : l+5/10^8 ≤ -c*meshMean F := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hl,mul_le_mul_of_nonneg_left h.bound.1 hc]
  have h₂ : -c*meshMean F ≤ r-5/10^8 := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hr,mul_le_mul_of_nonneg_left h.bound.2 hc]
  exact ⟨by linarith,by linarith⟩
end
end GaussianComparison.Attention.Shortcut
