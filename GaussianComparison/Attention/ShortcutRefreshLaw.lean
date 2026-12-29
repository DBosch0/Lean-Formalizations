import GaussianComparison.Attention.ShortcutReturnMeans

/-! Paper VII, Section 6. Coupling both the refreshed rows and the five independent averages. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def safeRows (z : Fin n → ℝ × ℝ) (p : E × TrainingPairs E n) :=
  if 0 < energySum z then refreshRows (unitRows z) p.1 p.2 else p.2

def safeAxis (v y : E) :=
  if 0 < ‖transversePart v y‖ then noiseDirection v y else v

def freshFields (v : E) (p : E × TrainingPairs E n) := readPair (safeAxis v p.1) ∘ p.2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev refreshLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) :=
  (sampleLaw (pairLaw (1/4)) m).prod ((stdGaussian E).prod (sampleLaw (tokenLaw E) m))

theorem safeRows_law (m : ℕ) :
    MeasurePreserving (fun p => (p.1,safeRows p.1 p.2)) (refreshLaw E m) (splitLaw E m) := by
  refine (MeasurePreserving.id _).skew_product (g := safeRows) ?_ (ae_of_all _ fun z => ?_)
  · unfold Function.uncurry safeRows
    have hm : Measurable (energySum (n := m)) := by
      change Measurable (fun z : Fin m → ℝ × ℝ => energySum z)
      unfold energySum blockEnergy blockMul teacherField teacherLogit deviationAt
      fun_prop
    refine Measurable.ite (measurableSet_lt measurable_const (hm.comp measurable_fst)) ?_
      (measurable_snd.comp measurable_snd)
    unfold refreshRows liftRows alongRows unitRows blockMul teacherField teacherLogit deviationAt
    fun_prop
  · change Measure.map (fun p => safeRows z p) _ = _
    by_cases hz : 0 < energySum z
    · simpa only [safeRows,hz,ite_true] using
        (refresh_law (E := E) (unitRows_mass hz)).map_eq
    · simpa only [safeRows,hz,ite_false] using
        (measurePreserving_snd (μ := stdGaussian E) (ν := sampleLaw (tokenLaw E) m)).map_eq

theorem freshFields_law {v : E} (hv : ‖v‖ = 1) (m : ℕ) :
    MeasurePreserving (freshFields v) ((stdGaussian E).prod (sampleLaw (tokenLaw E) m))
      (sampleLaw (pairLaw (1/4)) m) := by
  have h : Measurable (safeAxis v) := by
    unfold safeAxis noiseDirection transversePart
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have ht : MeasurePreserving (fun p => (p.1,freshFields v p))
      ((stdGaussian E).prod (sampleLaw (tokenLaw E) m))
      ((stdGaussian E).prod (sampleLaw (pairLaw (1/4)) m)) := by
    refine (MeasurePreserving.id _).skew_product
      (g := fun y X => readPair (safeAxis v y) ∘ X) ?_ (ae_of_all _ fun y => ?_)
    · apply Measurable.of_eval
      intro i
      simp only [Function.uncurry,Function.comp_apply,readPair,field,innerSL_apply_apply]
      fun_prop
    · have hw : ‖safeAxis v y‖ = 1 := by
        unfold safeAxis
        split
        · exact noise_unit (by assumption)
        · exact hv
      exact (measurePreserving_pi (fun _ : Fin m => tokenLaw E)
        (fun _ => pairLaw (1/4)) (fun _ => readPair_law hw)).map_eq
  exact measurePreserving_snd.comp ht

theorem mixedRows_law {v : E} (hv : ‖v‖ = 1) (m : ℕ) :
    MeasurePreserving (fun p => mixedRows p.1 (freshFields v p.2))
      (refreshLaw E m) (sampleLaw fourLaw m) :=
  (zip_samples (pairLaw (1/4)) (pairLaw (1/4)) m).comp
    ((MeasurePreserving.id _).prod (freshFields_law hv m))

theorem refresh_vector_law (m : ℕ) :
    MeasurePreserving (fun p => p.2.1) (refreshLaw E m) (stdGaussian E) :=
  measurePreserving_fst.comp measurePreserving_snd

theorem refreshed_probability {v : E} (hv : ‖v‖ = 1) (d ρ : ℝ) (m : ℕ)
    {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) :
    (sampleLaw (tokenLaw E) m).real {X | contractions (halfOperator v d ρ X) v ∈ S} =
    (refreshLaw E m).real {p | residualStats v ρ p.1 (safeRows p.1 p.2) ∈ S} := by
  have ht := hs.preimage (continuous_contractions v d ρ m).measurable
  have h := ((injectDesign_law hv m).comp (safeRows_law m)).measure_preimage ht.nullMeasurableSet
  simp only [Set.preimage,Set.mem_ofPred_eq,Function.comp_apply,injected_contractions hv] at h
  exact congrArg ENNReal.toReal h.symm


theorem contraction_transfer {v : E} (hv : ‖v‖ = 1) (m : ℕ) (d ρ s ε δ : ℝ)
    (h : ∀ (z : Fin m → ℝ × ℝ) (y : E) (X : TrainingPairs E m),
      |‖transversePart v y‖^2/d-1| < δ → returnBox δ (mixedRows z (freshFields v (y,X))) →
      |(residualStats v ρ z (safeRows z (y,X))).2-s| < ε) :
    (splitLaw E m).real {p | ε ≤ |(residualStats v ρ p.1 p.2).2-s|} ≤
      (stdGaussian E).real {y | δ ≤ |‖transversePart v y‖^2/d-1|} +
      (sampleLaw fourLaw m).real {q | ¬returnBox δ q} := by
  let S := {x : ℝ × ℝ | ε ≤ |x.2-s|}
  have hs : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have he := (split_probability hv d ρ m hs).symm.trans (refreshed_probability hv d ρ m hs)
  let U := {y | δ ≤ |‖transversePart v y‖^2/d-1|}
  let V := {q : Fin m → Quad | ¬returnBox δ q}
  have hu := (refresh_vector_law (E := E) m).measure_preimage_le U
  have hw := (mixedRows_law hv m).measure_preimage_le V
  refine he.le.trans ((measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (ENNReal.toReal_mono (measure_ne_top _ _) hu)
      (ENNReal.toReal_mono (measure_ne_top _ _) hw))))
  intro p hp
  simp only [Set.mem_union,Set.mem_preimage,Set.mem_ofPred_eq,U,V]
  by_contra! hc
  exact (not_le_of_gt (h p.1 p.2.1 p.2.2 hc.1 hc.2)) hp

end
end GaussianComparison.Attention.Shortcut
