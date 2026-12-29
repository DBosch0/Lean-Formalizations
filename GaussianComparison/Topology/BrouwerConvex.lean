/-
Brouwer's fixed-point theorem for nonempty compact convex sets in a finite-dimensional real normed space, from the
closed-ball case `GaussianComparison.Brouwer.brouwer` (`Topology/Brouwer.lean`): compose with the metric projection onto the
set (`cproj`) on a ball containing it, after a linear change of norm to a Euclidean one (`toEuclidean`).
-/
import GaussianComparison.Topology.Brouwer

open Metric Set

namespace GaussianComparison.Brouwer

/-- **Brouwer** for compact convex sets in a finite-dimensional inner product space. -/
theorem brouwer_convex_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K)
    (hmap : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_le
  set P := cproj hne hK.isClosed hc
  have hPc : Continuous P := continuous_cproj hne hK.isClosed hc
  have hPK : ∀ x, P x ∈ K := cproj_mem hne hK.isClosed hc
  have hball : ∀ y ∈ K, y ∈ closedBall (0 : E) R := fun y hy => by simpa using hRK y hy
  obtain ⟨x, -, hx⟩ := brouwer (f := fun x => f (P x)) (c := 0) hR.le
    (hf.comp_continuous hPc hPK).continuousOn fun x _ => hball _ (hmap (hPK x))
  have hxK : x ∈ K := hx ▸ hmap (hPK x)
  refine ⟨x, hxK, ?_⟩
  have hPx : P x = x := cproj_eq hne hK.isClosed hc hxK
  rwa [hPx] at hx

/-- **Brouwer's fixed-point theorem**: a continuous self-map of a nonempty compact convex subset of a
finite-dimensional real normed space has a fixed point. -/
theorem brouwer_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K)
    (hmap : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  let e := (toEuclidean : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  have hmap' : MapsTo (fun x => e (f (e.symm x))) (e '' K) (e '' K) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hmap hx, by simp⟩
  have hcont : ContinuousOn (fun x => e (f (e.symm x))) (e '' K) :=
    e.continuous.comp_continuousOn (hf.comp e.symm.continuous.continuousOn (by
      rintro _ ⟨x, hx, rfl⟩; simpa using hx))
  obtain ⟨_, ⟨x, hx, rfl⟩, hfix⟩ := brouwer_convex_inner (hK.image e.continuous)
    (hc.linear_image e.toLinearMap) (hne.image _) hcont hmap'
  refine ⟨x, hx, e.injective ?_⟩
  simpa using hfix

end GaussianComparison.Brouwer
