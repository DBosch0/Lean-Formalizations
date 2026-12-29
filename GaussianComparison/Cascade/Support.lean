import GaussianComparison.Cascade.SymPathNS

open Finset Matrix
open GaussianComparison.Static GaussianComparison.Limit
noncomputable section
namespace GaussianComparison.Cascade

/-- At positive temperature any extra cost, including a type cost, is allowed.
Restrict the alphabet and compose the cost with the inclusion. -/
theorem sum_on_support {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] (μ : A → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (F : (I → A) → ℝ) :
    (∑ x : I → A, (∏ i, μ (x i)) * F x) =
    ∑ y : I → {a // 0 < μ a}, (∏ i, μ (y i)) * F (fun i => (y i).val) := by
  classical
  let e := fun y : I → {a // 0 < μ a} => fun i => (y i).val
  have he : Function.Injective e := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro x hx
    by_cases h : ∀ i, 0 < μ (x i)
    · exact (hx ⟨fun i => ⟨x i,h i⟩,rfl⟩).elim
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (hi.antisymm (hμ (x i))),zero_mul]
  · intro y; rfl

/-- Exact pointwise test for the sign of the kernel on a right shell. -/
theorem kernel_nonpos_iff {k p : ℕ} (hp : 0 < p) {Q : KM k} {R S : Mat p k}
    (hR : OnShell (p:ℝ) Q R) (hS : OnShell (p:ℝ) Q S) (A : KM k) :
    frob A (symPart (cg (p:ℝ) R S) - Q) ≤ 0 ↔
      0 ≤ frob A ((1 / (2 * (p:ℝ))) • ((R - S)ᵀ * (R - S))) := by
  have e : (1 / (2 * (p:ℝ))) • ((R - S)ᵀ * (R - S)) = Q - symPart (cg (p:ℝ) R S) := by
    have h : (0:ℝ) < p := by exact_mod_cast hp
    simp only [symPart,cg,transpose_smul,transpose_mul,transpose_transpose,transpose_sub,
      Matrix.sub_mul,Matrix.mul_sub,show Rᵀ * R = (p:ℝ) • Q from hR,show Sᵀ * S = (p:ℝ) • Q from hS]
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp
    ring
  rw [e,frob_sub_right,frob_sub_right]
  constructor <;> intro <;> linarith

end GaussianComparison.Cascade
