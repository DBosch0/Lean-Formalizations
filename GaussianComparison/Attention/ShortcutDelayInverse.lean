import GaussianComparison.Attention.ShortcutDelayScores
import GaussianComparison.Attention.ShortcutSparseLift
namespace GaussianComparison.Attention.Shortcut
open Real Module ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ} {s : Finset (Fin n)} {c : ℝ}

theorem subspace_pullback (A : F →ₗ[ℝ] E) (W : Submodule ℝ E)
    (hc : 0 < c) (hl : ∀ x, c*‖x‖ ≤ ‖A x‖) :
    ∃ V : Submodule ℝ F, finrank ℝ V ≤ finrank ℝ W ∧
      ∀ x, ∀ w ∈ W, ∃ v : V, c*‖x-v.val‖ ≤ ‖A x-w‖ := by
  have hi : Function.Injective A := by
    intro x y he
    have h := hl (x-y)
    rw [map_sub,he,sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hc))
  let e := LinearEquiv.ofInjective A hi
  let P := A.range.orthogonalProjectionOnto
  let B := e.symm.toLinearMap.comp P.toLinearMap
  refine ⟨W.map B,Submodule.finrank_map_le B W,fun x w hw =>
    ⟨⟨B w,⟨w,hw,rfl⟩⟩,?_⟩⟩
  have hh : P (A x) = e x := A.range.orthogonalProjectionOnto_mem_subspace_eq_self (e x)
  have he : e (B w) = P w := e.apply_symm_apply _
  have ht := A.range.norm_orthogonalProjectionOnto_apply_le (A x-w)
  change ‖P (A x-w)‖ ≤ _ at ht
  rw [map_sub,hh,← he,← map_sub] at ht
  exact (hl (x-B w)).trans ht

def antiEmbed (s : Finset (Fin n)) : EuclideanSpace ℝ (↥s) →ₗ[ℝ] SparseVec s where
  toFun q := WithLp.toLp 2 fun i => ![q i.1/√2,-(q i.1/√2)] i.2
  map_add' := by
    intro x y
    ext ⟨i,j⟩
    fin_cases j <;> simp <;> ring
  map_smul' := by
    intro r x
    ext ⟨i,j⟩
    fin_cases j <;> simp <;> ring

theorem anti_norm (q : EuclideanSpace ℝ (↥s)) : ‖antiEmbed s q‖ = ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [antiEmbed,Fin.sum_univ_two,div_pow]

def differenceAdjoint (X : Fin n → Example E) (s : Finset (Fin n)) :=
  (adjoint (readMap X s 0)).toLinearMap.comp (antiEmbed s)

theorem SparseLower.difference {X : Fin n → Example E} (h : SparseLower X s 0)
    (q : EuclideanSpace ℝ (↥s)) : √(n:ℝ)/20*‖q‖ ≤ ‖differenceAdjoint X s q‖ := by
  have hh := h (antiEmbed s q)
  rw [anti_norm] at hh
  exact hh


theorem difference_formula (X : Fin n → Example E) (q : EuclideanSpace ℝ (↥s)) :
    differenceAdjoint X s q = ∑ i : ↥s, (q i / √2) • ((X i).x-(X i).y) := by
  apply ext_inner_right ℝ
  intro w
  change ⟪adjoint (readMap X s 0) (antiEmbed s q),w⟫_ℝ = _
  rw [adjoint_inner_left,PiLp.inner_apply,Fintype.sum_prod_type,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : Fin 2, ⟪antiEmbed s q (i,j),selectedFields X s 0 w (i,j)⟫_ℝ) = _
  simp [antiEmbed,selectedFields,Fin.sum_univ_two,real_inner_smul_left,inner_sub_left]
  ring

theorem SparseLower.pullback {X : Fin n → Example E} (h : SparseLower X s 0)
    (hn : 0 < n) (W : Submodule ℝ E) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (↥s)), finrank ℝ V ≤ finrank ℝ W ∧
      ∀ q R, (∃ w ∈ W, ‖differenceAdjoint X s q-w‖ ≤ (n:ℝ)/20*R) →
        ∃ v : V, ‖q-v.val‖ ≤ R*√(n:ℝ) := by
  obtain ⟨V,hv,hi⟩ := subspace_pullback (differenceAdjoint X s) W
    (by positivity : 0 < √(n:ℝ)/20) h.difference
  refine ⟨V,hv,fun q R hq => ?_⟩
  obtain ⟨w,hw,he⟩ := hq
  obtain ⟨v,hv'⟩ := hi q w hw
  refine ⟨v,le_of_mul_le_mul_left (hv'.trans (he.trans ?_)) (by positivity)⟩
  rw [show √(n:ℝ)/20*(R*√(n:ℝ)) = √(n:ℝ)^2/20*R by ring,sq_sqrt (by positivity)]

end
end GaussianComparison.Attention.Shortcut
