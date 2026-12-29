import GaussianComparison.Cascade.FunctionalsC
import GaussianComparison.Cascade.GType

/-! Paper V, extension of bounded replica averages. A test of the tree indices is
specified on a fixed grid. Its extension need not coincide with a different
test on a finer grid, even if the two step paths are identical. -/
open Finset Real MeasureTheory Matrix
open scoped MatrixOrder
noncomputable section
namespace GaussianComparison.Cascade
variable {k : ℕ}

private theorem extend_paths {ι : Type} [Nonempty ι] (q : ι → ℝ → KM k)
    (hq : ∀ i, q i ∈ QP k) (v : ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hv : ∀ i j, |v i - v j| ≤ C * L1d (q i) (q j)) :
    ∃ F : (ℝ → KM k) → ℝ, (∀ i, F (q i) = v i) ∧
      ∀ a ∈ QP k, ∀ b ∈ QP k, |F a - F b| ≤ C * L1d a b := by
  let g := fun a i => v i + C * L1d a (q i)
  let F := fun a => sInf (Set.range (g a))
  have tri {a b d : ℝ → KM k} (ha : a ∈ QP k) (hb : b ∈ QP k) (hd : d ∈ QP k) :
      C * L1d a d ≤ C * L1d a b + C * L1d b d := by
    obtain ⟨_,ha'⟩ := QP.wpath ha
    obtain ⟨_,hb'⟩ := QP.wpath hb
    obtain ⟨_,hd'⟩ := QP.wpath hd
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ha'.L1d_tri hb' hd') hc
  have bd (a) (ha : a ∈ QP k) : BddBelow (Set.range (g a)) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨v i - C * L1d (q i) a, ?_⟩
    rintro _ ⟨j,rfl⟩
    unfold g
    linarith only [(abs_le.mp (hv i j)).2, tri (hq i) ha (hq j)]
  have le (a) (ha : a ∈ QP k) (i) : F a ≤ g a i :=
    csInf_le (bd a ha) (Set.mem_range_self i)
  have diff (a) (ha : a ∈ QP k) (b) (hb : b ∈ QP k) :
      F a - C * L1d a b ≤ F b := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    have h := le a ha i
    unfold g at h ⊢
    linarith only [h, tri ha hb (hq i)]
  refine ⟨F, fun i => le_antisymm ?_ ?_, fun a ha b hb => ?_⟩
  · simpa [g,L1d,nF,Static.frob] using le (q i) (hq i) i
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    unfold g
    linarith only [(abs_le.mp (hv i j)).2]
  · have h := diff b hb a ha
    rw [L1d_comm b a] at h
    exact abs_le.mpr ⟨by linarith only [h], by linarith only [diff a ha b hb]⟩

/-- Part (b) with the explicit constant, for any bounded test of the spins and leaves. -/
theorem lem_functionals_b_extension {m r s : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}
    (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) (hr : 1 ≤ r)
    (φ : (Fin s → Leaf r × Fin m) → ℝ) {M : ℝ} (hM : ∀ c, |φ c| ≤ M) :
    ∃ F : (ℝ → KM k) → ℝ, (∀ q, MonoT r q → F (stp r q) =
      repE (treeLaw (gK k)) (gibbsT (r := r) (muM μ) (Hq V f q)) s (fun _ => φ)) ∧
      ∀ a ∈ QP k, ∀ b ∈ QP k, |F a - F b| ≤ 2 * π * s * (s + 1) * M * L1d a b := by
  let I := {q : ℕ → KM k // MonoT r q}
  have : Nonempty I := ⟨⟨0, Matrix.PosSemidef.zero, fun l _ => by simpa using Matrix.PosSemidef.zero⟩⟩
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => (fun _ => 0, ⟨0, hV.ne⟩))
  obtain ⟨F,hF,hL⟩ := extend_paths (fun q : I => stp r q.val) (fun q => stp_QP q.property)
    (fun q => repE (treeLaw (gK k)) (gibbsT (r := r) (muM μ) (Hq V f q.val)) s (fun _ => φ))
    (C := 2 * π * s * (s + 1) * M) (by positivity) (fun a b => by
      have h := lem_functionals_b_explicit (f := f) hV hU hr φ hM a.property b.property
      rw [← integral_floor (fun l => nF (a.val l - b.val l)) r] at h
      exact h)
  exact ⟨F, fun q h => hF ⟨q,h⟩, hL⟩

end GaussianComparison.Cascade
