import GaussianComparison.Cascade.IsingConvex

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Cascade

/-- Fixed-type convexity for any two-point set, by reduction to Ising spins. -/
theorem lem_twopoint_k_cvx {k : ℕ} {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ)
    (hU : UnitV V) : HypCtype V μ := by
  intro ν hν
  refine ⟨convex_QP, fun q hq q' hq' a b ha hb hab => ?_⟩
  obtain ⟨T, hT⟩ := QP.wpath hq
  obtain ⟨T', hT'⟩ := QP.wpath hq'
  have hG := (bmConvFact (numean (ν 1 - ν 0)) (by rw [numean_eq hν.1]; exact hν)).2 (qdP_mem V hq) (qdP_mem V hq')
    ha hb hab
  rw [← qdP_comb] at hG
  simp only [smul_eq_mul] at hG ⊢
  rw [gnu_two hV hU hν.1 (convex_QP hq hq' ha hb hab), gnu_two hV hU hν.1 hq, gnu_two hV hU hν.1 hq',
    Ib_comb hT hT', Ib_comb hT hT']
  have : a * ∑ x, ν x * log (2 * μ x) + b * ∑ x, ν x * log (2 * μ x) = ∑ x, ν x * log (2 * μ x) := by
    rw [← add_mul, hab, one_mul]
  nlinarith

end GaussianComparison.Cascade
