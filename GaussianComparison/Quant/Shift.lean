import Mathlib

/-! Paper VI. Deterministic quadratic identities used in the shifted loss argument.
The space in one_step consists of increments in the unrounded subspace. -/
namespace GaussianComparison.Quant

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A new linear constraint on the free increment. The local quadratic
comes from stationarity on the previous affine space. The vector v represents
the new constraint in this quadratic form. -/
theorem one_step (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u : E →ₗ[ℝ] ℝ)
    (symm : ∀ x y, B x y = B y x) (pos : ∀ x, 0 ≤ B x x)
    (v : E) (rep : ∀ x, B v x = u x) (hv : 0 < u v) (r : ℝ) :
    let a := (r / u v) • v
    u a = r ∧ B a a = r^2 / u v ∧
    ∀ x, u x = r → B x x = r^2 / u v + B (x-a) (x-a) ∧ r^2 / u v ≤ B x x := by
  intro a
  have ha : u a = r := by
    simp only [a, map_smul, smul_eq_mul]
    field_simp
  have hlin (x : E) : B a x = r / u v * u x := by
    simp only [a, map_smul, LinearMap.smul_apply, smul_eq_mul, rep]
  have haa : B a a = r^2 / u v := by rw [hlin, ha]; ring
  refine ⟨ha, haa, ?_⟩
  intro x hx
  have h : B x x = r^2 / u v + B (x-a) (x-a) := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [symm x a, haa, hlin, hx]
    ring
  exact ⟨h, h.ge.trans' (le_add_of_nonneg_right (pos (x-a)))⟩

/-- The inverse after eliminating the direction u, given the old inverse M
on the remaining space and the action H of the shifted metric. -/
theorem eliminate (H M : E →ₗ[ℝ] E) (inv : ∀ x, M (H x) = x)
    (u : E →ₗ[ℝ] ℝ) (v : E) (hv : 0 < u (M v)) :
    let N := fun x => M x - (u (M x) / u (M v)) • M v
    N v = 0 ∧ (∀ x, u (N x) = 0) ∧ ∀ x, u x = 0 → N (H x) = x := by
  intro N
  refine ⟨by simp [N, hv.ne'], ?_, ?_⟩
  · intro x
    simp only [N, map_sub, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hv.ne', sub_self]
  · intro x hx
    simp [N, inv, hx]

/-- Shifted minima encode the cross Gram entry. Stationarity is needed
only in the feasible direction x-y. The constant term cancels. -/
theorem shifted_gram (B G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (l : E →ₗ[ℝ] ℝ)
    (symm : ∀ x y, B x y = B y x) (gs : ∀ x y, G x y = G y x)
    (x y : E) (z t : ℝ)
    (hx : B x (x-y) + z * G x (x-y) = l (x-y))
    (hy : B y (x-y) + t * G y (x-y) = l (x-y)) :
    (B x x - 2*l x + z*G x x) - (B y y - 2*l y + t*G y y) = (z-t)*G x y := by
  simp only [map_sub] at hx hy
  rw [symm y x, gs y x] at hy
  linear_combination hx + hy

end GaussianComparison.Quant
