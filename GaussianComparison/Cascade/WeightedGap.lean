import GaussianComparison.Cascade.SoftmaxCurvature

/-! Hilbert space step of the matrix-weighted Poincaré estimate in Appendix A of
Boursier et al. The operator acts on a test space, not on all of L². Its range
need not be closed. Only coordinates indexed by s carry a Gaussian penalty. -/
open Finset Submodule
open scoped InnerProductSpace
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw

variable {E T J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup T] [Module ℝ T] [Fintype J]

/-- Integrated commutation gives (A.2) from the two integrations by parts.
Here R is the quadratic form of the negative commutator. -/
theorem coercive (s : Finset J) (L : T →ₗ[ℝ] E) (D : J → T → T)
    (embed : T → E) (DL : J → T → E) (R : T → ℝ)
    (green : ∀ u, ⟪L u, embed u⟫_ℝ = -∑ j, ‖embed (D j u)‖ ^ 2)
    (greenL : ∀ u, ‖L u‖ ^ 2 = -∑ j, ⟪DL j u, embed (D j u)⟫_ℝ)
    (comm : ∀ u, ∑ j, ⟪L (D j u) - DL j u, embed (D j u)⟫_ℝ = R u)
    (curv : ∀ u, ∑ j ∈ s, ‖embed (D j u)‖ ^ 2 ≤ R u) (u : T) :
    ∑ j ∈ s, ‖embed (D j u)‖ ^ 2 ≤ ‖L u‖ ^ 2 := by
  refine (curv u).trans ?_
  rw [← comm, greenL]
  simp only [inner_sub_left, sum_sub_distrib, green]
  have hh : (∑ j, -(∑ l, ‖embed (D l (D j u))‖ ^ 2)) ≤ 0 :=
    sum_nonpos fun _ _ => neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _)
  linarith

omit [Fintype J] in
/-- Orthogonal projection supplies a single constant correction, even in
the presence of extra coordinates. The kernel condition concerns the adjoint. -/
theorem weighted_gap [CompleteSpace E] (C : Submodule ℝ E)
    (s : Finset J) (L : T →ₗ[ℝ] E) (grad : J → T → E)
    (kernel : ∀ v : E, (∀ u, ⟪L u, v⟫_ℝ = 0) → v ∈ C)
    (bound : ∀ u, ∑ j ∈ s, ‖grad j u‖ ^ 2 ≤ ‖L u‖ ^ 2)
    (f : E) (df : J → E)
    (parts : ∀ u, ⟪f, L u⟫_ℝ = -∑ j ∈ s, ⟪df j, grad j u⟫_ℝ) :
    ∃ c ∈ C, ‖f + c‖ ^ 2 ≤ ∑ j ∈ s, ‖df j‖ ^ 2 := by
  let K := (LinearMap.range L).topologicalClosure
  obtain ⟨y, hy, z, hz, he⟩ := exists_add_mem_mem_orthogonal (K := K) f
  have hker : z ∈ C := kernel z fun u =>
    (K.mem_orthogonal z).mp hz _ ((LinearMap.range L).le_topologicalClosure ⟨u,rfl⟩)
  refine ⟨-z, C.neg_mem hker, ?_⟩
  let S : Set E := {x | 2 * ⟪f, x⟫_ℝ - ‖x‖ ^ 2 ≤ ∑ j ∈ s, ‖df j‖ ^ 2}
  have hclosed : IsClosed S := isClosed_le (by fun_prop) continuous_const
  have hsub : (LinearMap.range L : Set E) ⊆ S := by
    rintro _ ⟨u,rfl⟩
    have hh := sum_nonneg (s := s) fun j _ => sq_nonneg ‖df j - (-grad j u)‖
    simp only [norm_sub_sq_real, inner_neg_right, norm_neg, sum_add_distrib,
      sum_sub_distrib, ← mul_sum, sum_neg_distrib] at hh
    change 2 * ⟪f, L u⟫_ℝ - ‖L u‖ ^ 2 ≤ _
    rw [parts]
    linarith [bound u]
  have hmem : y ∈ closure (LinearMap.range L : Set E) := by
    rw [← topologicalClosure_coe]
    exact hy
  have h : 2 * ⟪f, y⟫_ℝ - ‖y‖ ^ 2 ≤ _ := closure_minimal hsub hclosed hmem
  rw [he, inner_add_left, real_inner_self_eq_norm_sq, (K.mem_orthogonal' z).mp hz y hy] at h
  rw [he, add_assoc, add_neg_cancel, add_zero]
  linarith
end GaussianComparison.Cascade.FixedLaw
