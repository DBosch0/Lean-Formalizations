/-
Paper III, `sec:spectral`: the conditional first- and second-moment bounds behind `thm:spectral` (ii).

For measurable events `A_1, …, A_M`, `E = ⋃ A_i` and a sub-σ-algebra `𝔖`, almost surely
`P_𝔖(E) ≤ N := Σ_i P_𝔖(A_i)` and, when `N > 0`, `N²/S ≤ P_𝔖(E)` with `S := Σ_{i,j} P_𝔖(A_i ∩ A_j)`
(`condP_union_bounds`). The second bound is the conditional Paley–Zygmund inequality. It is proved from
`E_𝔖[(Z − t 1_E)²] ≥ 0` for every rational `t`, with `Z = Σ_i 1_{A_i}`, which gives `S − 2tN + t²P_𝔖(E) ≥ 0`
simultaneously for all real `t` on one almost-sure event.

**Status: proved** (no `sorry`).
-/
import GaussianComparison.Limit.SecMom

open Finset Real MeasureTheory Filter Topology Set

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianComparison.Limit

/-- Matrices over `ℝ` are second countable (needed for Borel σ-algebras on products of matrix spaces). -/
instance secondCountable_matrix {m l : ℕ} : SecondCountableTopology (Matrix (Fin m) (Fin l) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin l → ℝ))

/-- If `S − 2tN + t²P ≥ 0` for every rational `t` and `N > 0`, then `N²/S ≤ P`. -/
lemma pz_of_quadratic {S N Pr : ℝ} (hq : ∀ t : ℚ, 0 ≤ S - 2 * t * N + t ^ 2 * Pr) (hN : 0 < N) :
    N ^ 2 / S ≤ Pr := by
  have hall : ∀ t : ℝ, 0 ≤ S - 2 * t * N + t ^ 2 * Pr := fun t =>
    Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) fun r => hq r
  have hP : 0 < Pr := by
    by_contra h; push Not at h
    have := hall ((S + 1) / (2 * N))
    have e : 2 * ((S + 1) / (2 * N)) * N = S + 1 := by field_simp
    have h2 : ((S + 1) / (2 * N)) ^ 2 * Pr ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
    linarith
  have h1 := hall (N / Pr)
  have e : S - 2 * (N / Pr) * N + (N / Pr) ^ 2 * Pr = S - N ^ 2 / Pr := by field_simp; ring
  rw [e] at h1
  have hNP : 0 < N ^ 2 / Pr := by positivity
  have hS : 0 < S := by linarith
  rw [div_le_iff₀ hS]
  have : N ^ 2 ≤ S * Pr := by rwa [sub_nonneg, div_le_iff₀ hP] at h1
  linarith

/-- The indicator of `A` with value `1`. -/
abbrev ind1 {Ω : Type*} (A : Set Ω) : Ω → ℝ := A.indicator fun _ => (1 : ℝ)

/-- **Conditional first and second moment.** -/
theorem condP_union_bounds {Ω β : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] (G : Ω → β) {ι : Type*} [Fintype ι] (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) :
    let m := MeasurableSpace.comap G inferInstance
    ∀ᵐ ω ∂P, P[ind1 (⋃ i, A i) | m] ω ≤ ∑ i, P[ind1 (A i) | m] ω ∧
      (0 < ∑ i, P[ind1 (A i) | m] ω →
        (∑ i, P[ind1 (A i) | m] ω) ^ 2 / (∑ i, ∑ j, P[ind1 (A i ∩ A j) | m] ω) ≤
          P[ind1 (⋃ i, A i) | m] ω) := by
  intro m
  set E := ⋃ i, A i
  have hE : MeasurableSet[mΩ] E := MeasurableSet.iUnion hA
  have hint : ∀ B : Set Ω, MeasurableSet[mΩ] B → Integrable (ind1 B) P := fun B hB =>
    (integrable_const (1 : ℝ)).indicator hB
  set Z : Ω → ℝ := ∑ i, ind1 (A i)
  have hZi : Integrable Z P := integrable_finsetSum' _ fun i _ => hint _ (hA i)
  have hZZ : Z * Z = ∑ i, ∑ j, ind1 (A i ∩ A j) := by
    funext ω
    simp only [Z, Pi.mul_apply, Finset.sum_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [ind1, Set.indicator, Set.mem_inter_iff]
    split_ifs <;> simp_all
  have hZZi : Integrable (Z * Z) P := by
    rw [hZZ]
    exact integrable_finsetSum' _ fun i _ => integrable_finsetSum' _ fun j _ => hint _ ((hA i).inter (hA j))
  have hZE : ∀ ω, Z ω * ind1 E ω = Z ω := fun ω => by
    by_cases hω : ω ∈ E
    · simp [ind1, Set.indicator_of_mem hω]
    · have : ∀ i, ω ∉ A i := fun i hi => hω (Set.mem_iUnion.2 ⟨i, hi⟩)
      simp [Z, ind1, Set.indicator_of_notMem hω, Set.indicator_of_notMem (this _)]
  have hEZ : ∀ ω, ind1 E ω ≤ Z ω := fun ω => by
    by_cases hω : ω ∈ E
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hω
      have h1 : ind1 (A i) ω = 1 := Set.indicator_of_mem hi _
      have h2 : ind1 (A i) ω ≤ Z ω := by
        simp only [Z, Finset.sum_apply]
        exact Finset.single_le_sum (f := fun j => ind1 (A j) ω)
          (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (mem_univ i)
      simp only [ind1, Set.indicator_of_mem hω]; linarith
    · simp only [ind1, Set.indicator_of_notMem hω, Z, Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  -- linearity of the conditional expectation
  have hN : P[Z | m] =ᵐ[P] ∑ i, P[ind1 (A i) | m] :=
    condExp_finsetSum (fun i _ => hint _ (hA i)) m
  have hS : P[Z * Z | m] =ᵐ[P] ∑ i, ∑ j, P[ind1 (A i ∩ A j) | m] := by
    rw [hZZ]
    refine (condExp_finsetSum (fun i _ => integrable_finsetSum' _ fun j _ =>
      hint _ ((hA i).inter (hA j))) m).trans ?_
    refine eventuallyEq_sum fun i _ => ?_
    exact condExp_finsetSum (fun j _ => hint _ ((hA i).inter (hA j))) m
  have hmono : P[ind1 E | m] ≤ᵐ[P] P[Z | m] :=
    condExp_mono (hint _ hE) hZi (Eventually.of_forall hEZ)
  -- the quadratic in `t`
  have hquad : ∀ t : ℚ, ∀ᵐ ω ∂P,
      0 ≤ P[Z * Z | m] ω - 2 * t * P[Z | m] ω + t ^ 2 * P[ind1 E | m] ω := by
    intro t
    have hsq : (fun ω => (Z ω - t * ind1 E ω) ^ 2) =
        Z * Z + ((-2 * t : ℝ) • Z + ((t : ℝ) ^ 2) • ind1 E) := by
      funext ω
      have hEE : ind1 E ω * ind1 E ω = ind1 E ω := by
        by_cases hω : ω ∈ E <;> simp [ind1, hω]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      have := hZE ω
      linear_combination (-2 * (t : ℝ)) * this + (t : ℝ) ^ 2 * hEE
    have h0 : 0 ≤ᵐ[P] P[fun ω => (Z ω - t * ind1 E ω) ^ 2 | m] :=
      condExp_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
    rw [hsq] at h0
    have hlin : P[Z * Z + ((-2 * t : ℝ) • Z + ((t : ℝ) ^ 2) • ind1 E) | m] =ᵐ[P]
        P[Z * Z | m] + ((-2 * t : ℝ) • P[Z | m] + ((t : ℝ) ^ 2) • P[ind1 E | m]) := by
      refine (condExp_add hZZi ((hZi.smul _).add ((hint _ hE).smul _)) m).trans ?_
      refine EventuallyEq.add (EventuallyEq.refl _ _) ?_
      refine (condExp_add (hZi.smul _) ((hint _ hE).smul _) m).trans ?_
      exact (condExp_smul _ _ m).add (condExp_smul _ _ m)
    filter_upwards [h0, hlin] with ω h1 h2
    rw [h2] at h1
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    linarith
  have hquad' := ae_all_iff.2 hquad
  filter_upwards [hN, hS, hmono, hquad'] with ω hNω hSω hmω hqω
  simp only [Finset.sum_apply] at hNω hSω
  refine ⟨by rw [← hNω]; exact hmω, fun hpos => ?_⟩
  rw [← hNω, ← hSω]
  refine pz_of_quadratic (fun t => hqω t) ?_
  rwa [hNω]

end GaussianComparison.Limit
