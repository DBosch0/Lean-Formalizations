import GaussianComparison.Static.Synchronization

/-! Synchronization for weak limits of Gram arrays, including the diagonal. -/
open MeasureTheory Matrix Finset Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Static
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {r : ℕ} {Λ : Fin r → ℕ → ℕ → Ω → ℝ}

theorem sync_diagonal (h : ScalarGG P Λ) :
    ∃ L : Fin r → ℝ → ℝ, (∀ j, Monotone (L j) ∧ LipschitzWith 1 (L j)) ∧
      ∀ j i l, ∀ᵐ ω ∂P, Λ j i l ω = L j (∑ k, Λ k i l ω) := by
  obtain ⟨L,hl,he⟩ := syncFact P r Λ h
  choose c _ hc using h.diag
  let C := ∑ k, c k
  refine ⟨fun j x => min (c j) (max (L j x) (c j + (x-C))), fun j => ⟨?_,?_⟩, ?_⟩
  · intro x y hxy
    exact min_le_min le_rfl (max_le_max ((hl j).1 hxy) (by linarith))
  · have h1 : LipschitzWith 1 (fun _ : ℝ => c j) := by
      apply LipschitzWith.of_dist_le_mul
      simp
    have h2 : LipschitzWith 1 (fun x : ℝ => c j + (x-C)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp [Real.dist_eq]
    simpa using h1.min ((hl j).2.max h2)
  intro j i l
  by_cases e : i = l
  · subst l
    exact ae_of_all _ fun ω => by simp [hc,C]
  filter_upwards [he j i l e] with ω hw
  have hb : ∀ k, Λ k i l ω ≤ c k := by
    intro k
    let a : Fin (i+l+1) := ⟨i,by omega⟩
    let b : Fin (i+l+1) := ⟨l,by omega⟩
    have hp := (posSemidef_iff_dotProduct_mulVec.mp (h.psd k (i+l+1) ω)).2 (Pi.single a 1 - Pi.single b 1)
    simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, mulVec_single_one,
      single_dotProduct, one_mul, col_apply, of_apply, a,b,hc,h.symm k l i ω] at hp
    linarith
  have hj : c j - Λ j i l ω ≤ C - ∑ k, Λ k i l ω := by
    unfold C
    rw [← sum_sub_distrib]
    exact single_le_sum (f := fun k => c k - Λ k i l ω)
      (fun k _ => sub_nonneg.mpr (hb k)) (mem_univ j)
  rw [← hw, max_eq_left (by linarith), min_eq_right (hb j)]

def gramSet (m : ℕ) (c : ℝ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  {M | M.PosSemidef} ∩ {M | ∀ i, M i i = c}

theorem gram_limit {m : ℕ} {c : ℝ} {μ : ProbabilityMeasure (Matrix (Fin m) (Fin m) ℝ)}
    {ν : ℕ → ProbabilityMeasure (Matrix (Fin m) (Fin m) ℝ)}
    (ht : Tendsto ν atTop (𝓝 μ)) (hg : ∀ n, (ν n : Measure _) (gramSet m c) = 1) :
    ∀ᵐ M ∂(μ : Measure _), M ∈ gramSet m c := by
  have hc : IsClosed (gramSet m c) := by
    refine isClosed_setOfPred_posSemidef.inter ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin m) (Fin m) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin m → Fin m → ℝ))
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hc
  simp only [hg, limsup_const] at h
  exact mem_ae_iff.mpr ((prob_compl_eq_one_sub hc.measurableSet).trans (tsub_eq_zero_of_le h))

/-- Each finite section is a distributional limit of Gram laws with the given diagonal. -/
theorem sync_limit (c : Fin r → ℝ) (hc : ∀ j, 0 < c j)
    (hm : ∀ j i l, Measurable (Λ j i l))
    (hlim : ∀ j m, ∃ μ : ProbabilityMeasure (Matrix (Fin m) (Fin m) ℝ),
      P.map (fun ω => Matrix.of fun i l : Fin m => Λ j i l ω) = (μ : Measure _) ∧
      ∃ ν : ℕ → ProbabilityMeasure (Matrix (Fin m) (Fin m) ℝ),
        Tendsto ν atTop (𝓝 μ) ∧ ∀ n, (ν n : Measure _) (gramSet m (c j)) = 1)
    (he : ∀ a b : ℕ, P.map (fun ω j i i' => Λ j (Equiv.swap a b i) (Equiv.swap a b i') ω) =
    P.map (fun ω j i i' => Λ j i i' ω))
    (hg : ∀ s, 2 ≤ s → ∀ Φ : (Fin r → Fin s → Fin s → ℝ) → ℝ, Measurable Φ → (∃ C, ∀ w, |Φ w| ≤ C) →
    ∀ φ : (Fin r → ℝ) → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      ∫ ω, Φ (resArrs Λ s ω) * φ (fun j => Λ j 0 s ω) ∂P =
        1 / s * (∫ ω, Φ (resArrs Λ s ω) ∂P) * (∫ ω, φ (fun j => Λ j 0 1 ω) ∂P) +
          1 / s * ∑ ℓ ∈ Ico 1 s, ∫ ω, Φ (resArrs Λ s ω) * φ (fun j => Λ j 0 ℓ ω) ∂P) :
    ∃ L : Fin r → ℝ → ℝ, (∀ j, Monotone (L j) ∧ LipschitzWith 1 (L j)) ∧
      ∀ j i l, ∀ᵐ ω ∂P, Λ j i l ω = L j (∑ k, Λ k i l ω) := by
  classical
  let good := fun ω => ∀ j m, (Matrix.of fun i l : Fin m => Λ j i l ω) ∈ gramSet m (c j)
  have ha : ∀ᵐ ω ∂P, good ω := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun m => ?_
    obtain ⟨μ,e,ν,ht,hν⟩ := hlim j m
    have hu := gram_limit ht hν
    rw [← e] at hu
    exact ae_of_ae_map (by fun_prop) hu
  obtain ⟨ω₀,h₀⟩ := ha.exists
  let D := toMeasurable P {ω | ¬good ω}
  have hz : P D = 0 := (measure_toMeasurable _).trans (ae_iff.mp ha)
  let p : Ω → Ω := D.piecewise (fun _ => ω₀) id
  have hp : Measurable p := Measurable.piecewise (measurableSet_toMeasurable _ _) measurable_const measurable_id
  have ep : ∀ᵐ ω ∂P, p ω = ω := by
    filter_upwards [show ∀ᵐ ω ∂P, ω ∉ D by simpa [ae_iff] using hz] with ω hω
    exact Set.piecewise_eq_of_notMem _ _ _ hω
  have hgood : ∀ ω, good (p ω) := by
    intro ω
    by_cases h : ω ∈ D
    · simpa [p,h] using h₀
    · rw [show p ω = ω from Set.piecewise_eq_of_notMem _ _ _ h]
      exact of_not_not fun hn => h (subset_toMeasurable P _ hn)
  let X := fun j i l ω => Λ j i l (p ω)
  have hx : ScalarGG P X := by
    refine ⟨fun j i l => (hm j i l).comp hp, ?_, ?_, fun j m ω => (hgood ω j m).1,
      fun j => ⟨c j,hc j,fun i ω => (hgood ω j (i+1)).2 (Fin.last i)⟩, ?_⟩
    · intro j i l ω
      have hh := (hgood ω j (i+l+1)).1.isHermitian.apply ⟨l,by omega⟩ ⟨i,by omega⟩
      simpa [X] using hh
    · intro a b
      refine (Measure.map_congr ?_).trans ((he a b).trans (Measure.map_congr ?_))
      all_goals filter_upwards [ep] with ω hw; simp only [X,hw]
    · intro s hs Φ hΦ bΦ φ hφ bφ
      have eq : ∀ F : Ω → ℝ, (∫ ω, F (p ω) ∂P) = ∫ ω, F ω ∂P := by
        intro F
        exact integral_congr_ae (ep.mono fun ω hw => congrArg F hw)
      have er : ∀ ω, resArrs X s ω = resArrs Λ s (p ω) := fun _ => rfl
      simp only [er,X]
      convert hg s hs Φ hΦ bΦ φ hφ bφ using 1
      · exact eq (fun ω => Φ (resArrs Λ s ω) * φ (fun j => Λ j 0 s ω))
      · rw [eq (fun ω => Φ (resArrs Λ s ω)), eq (fun ω => φ (fun j => Λ j 0 1 ω))]
        congr 2
        exact sum_congr rfl fun i _ => eq (fun ω => Φ (resArrs Λ s ω) * φ (fun j => Λ j 0 i ω))
  obtain ⟨L,hl,h⟩ := sync_diagonal hx
  refine ⟨L,hl,fun j i l => ?_⟩
  filter_upwards [ep,h j i l] with ω hw hh
  simpa only [X,hw] using hh
end GaussianComparison.Static
