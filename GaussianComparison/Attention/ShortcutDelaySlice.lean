import GaussianComparison.Attention.ShortcutDelayBlock
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module
open scoped InnerProductSpace
noncomputable section

theorem slice_except {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (A × B)} (hs : MeasurableSet s) {r : ℝ} (hr : 0 ≤ r) (D : Set A)
    (h : ∀ a ∉ D, ν.real (Prod.mk a ⁻¹' s) ≤ r) :
    (μ.prod ν).real s ≤ μ.real D+r := by
  let T := toMeasurable μ D
  have ht : MeasurableSet T := measurableSet_toMeasurable μ D
  have he : (μ.prod ν).real (Prod.fst ⁻¹' T) = μ.real D := by
    rw [Measure.real,measurePreserving_fst.measure_preimage ht.nullMeasurableSet]
    exact congrArg ENNReal.toReal (measure_toMeasurable D)
  have hi : s ⊆ (Prod.fst ⁻¹' T) ∪ (s \ (Prod.fst ⁻¹' T)) := by tauto_set
  apply (measureReal_mono hi).trans
  apply (measureReal_union_le _ _).trans
  rw [he]
  apply add_le_add le_rfl
  apply slice_upper (hs.diff (ht.preimage measurable_fst)) hr
  intro a
  by_cases ha : a ∈ T
  · have hh : Prod.mk a ⁻¹' (s \ (Prod.fst ⁻¹' T)) = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ h => h.2 ha)
    rwa [hh,measureReal_empty]
  exact le_trans (measureReal_mono (Set.preimage_mono Set.sdiff_subset))
    (h a (fun hd => ha (subset_toMeasurable μ D hd)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} (P : Submodule ℝ E)
  (Q : Submodule ℝ (Channel n)) (A : ChannelMap E n)

def blockRisk (P : Submodule ℝ E) (Q : Submodule ℝ (Channel n)) (A : ChannelMap E n)
    (S : Set (ChannelMap E n)) := (channelNoise E n).real (freeBlock P Q A ⁻¹' S)

set_option synthInstance.maxHeartbeats 100000 in
theorem block_column_risk {S : Set (ChannelMap E n)} (hs : MeasurableSet S)
    (w : E) (D : Set (Channel n)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∉ D, blockRisk (enlarge P w) Q (addColumn P Q A w z) S ≤ r) :
    blockRisk P Q A S ≤ (stdGaussian (Channel n)).real D + r := by
  have hp : MeasurePreserving (fun p : Channel n × ChannelMap E n =>
      replaceColumn (freshAxis P w) p.1 p.2)
      ((stdGaussian (Channel n)).prod (channelNoise E n)) (channelNoise E n) := by
    rcases fresh_norm P w with he|he
    · simpa [he,replaceColumn] using (measurePreserving_snd (μ := stdGaussian (Channel n))
        (ν := channelNoise E n))
    exact replace_column_law he _
  have hm : Measurable (freeBlock P Q A) := by unfold freeBlock; fun_prop
  rw [blockRisk,Measure.real,← hp.measure_preimage (hs.preimage hm).nullMeasurableSet]
  apply slice_except ((hs.preimage hm).preimage hp.measurable) hr D
  intro z hz
  simpa only [blockRisk,Set.preimage,Set.mem_ofPred_eq,block_column] using h z hz

set_option synthInstance.maxHeartbeats 100000 in
theorem block_row_risk {S : Set (ChannelMap E n)} (hs : MeasurableSet S)
    (a : Channel n) (D : Set E) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∉ D, blockRisk P (enlarge Q a) (addRow P Q A a z) S ≤ r) :
    blockRisk P Q A S ≤ (stdGaussian E).real D + r := by
  have hp : MeasurePreserving (fun p : E × ChannelMap E n =>
      replaceRow (freshAxis Q a) p.1 p.2)
      ((stdGaussian E).prod (channelNoise E n)) (channelNoise E n) := by
    rcases fresh_norm Q a with he|he
    · simpa [he,replaceRow] using (measurePreserving_snd (μ := stdGaussian E)
        (ν := channelNoise E n))
    exact replace_row_law he
  have hm : Measurable (freeBlock P Q A) := by unfold freeBlock; fun_prop
  rw [blockRisk,Measure.real,← hp.measure_preimage (hs.preimage hm).nullMeasurableSet]
  apply slice_except ((hs.preimage hm).preimage hp.measurable) hr D
  intro z hz
  simpa only [blockRisk,Set.preimage,Set.mem_ofPred_eq,block_row] using h z hz

end
end GaussianComparison.Attention.Shortcut
