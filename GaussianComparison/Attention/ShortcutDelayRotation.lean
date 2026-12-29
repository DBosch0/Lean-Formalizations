import GaussianComparison.Attention.ShortcutDelayBorel
namespace GaussianComparison.Attention.Shortcut
open Module Metric ContinuousLinearMap Real MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def rotateRows (X : TrainingPairs E n) := fun i => rotatePair (X i)

theorem rotate_dual (T X : TrainingPairs E n) :
    arrayPair T (rotateRows X) = arrayPair (rotateRows T) X := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [rotateRows,rotatePair,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_sub_left,inner_add_right,inner_sub_right]
  ring

theorem rotate_twice (X : TrainingPairs E n) : rotateRows (rotateRows X) = X := by
  have h : (√2)⁻¹ * (√2)⁻¹ = (1/2:ℝ) := by rw [← mul_inv,mul_self_sqrt (by norm_num),one_div]
  funext i
  apply Prod.ext <;> simp only [rotateRows,rotatePair,smul_add,smul_sub,smul_smul,h] <;> module

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rotation_law :
    MeasurePreserving (rotateRows (E := E) (n := n)) (sampleLaw (tokenLaw E) n)
      (sampleLaw (tokenLaw E) n) := by
  have hm : Measurable (rotateRows (E := E) (n := n)) := by unfold rotateRows rotatePair; fun_prop
  refine ⟨hm,Measure.ext_of_charFunDual ?_⟩
  funext L
  obtain ⟨T,ht⟩ := array_dual L
  rw [charFunDual_apply,integral_map hm.aemeasurable (by fun_prop),charFunDual_apply]
  simp_rw [ht,rotate_dual]
  rw [array_characteristic,array_characteristic,rotate_dual,rotate_twice]

theorem channelPairs_law :
    MeasurePreserving (fun p : (Fin n → E) × ChannelMap E n => channelPairs p.2 p.1)
      ((sampleLaw (stdGaussian E) n).prod (channelNoise E n)) (sampleLaw (tokenLaw E) n) := by
  apply law_cancel ((MeasurePreserving.id (sampleLaw (stdGaussian E) n)).prod channel_law)
  · unfold channelPairs rotatePair channelRow
    fun_prop
  · have hz := rotation_law.comp ((zip_samples (stdGaussian E) (stdGaussian E) n).comp
      (Measure.measurePreserving_swap (μ := sampleLaw (stdGaussian E) n) (ν := sampleLaw (stdGaussian E) n)))
    have he (X Y : Fin n → E) : channelPairs (channel X) Y = rotateRows (fun j => (X j,Y j)) := by
      unfold channelPairs; rw [channel_inverse]; rfl
    simpa only [Function.comp_def,Prod.map,he,id_eq,Prod.swap] using hz

set_option synthInstance.maxHeartbeats 100000 in
theorem sample_trial_risk {v : E} {d C β ζ : ℝ} {t : ℕ} (h : E) (r : ℝ) (U : ℕ → E)
    {G : Set (TrainingPairs E n)} (hm : MeasurableSet G)
    (hx : ∀ X ∈ G, SparseDesign (sampleDesign v d X) 0)
    (hd : 4 ≤ d) (he : (finrank ℝ E:ℝ) = d) (hl : d ≤ n) (hu : (n:ℝ) ≤ 9*d)
    (hc : 1 ≤ C) (hp : 0 < β) (hb : β ≤ 0.0000000001)
    (hz : 2*β ≤ ζ) (hn : 100 ≤ β*d) (ht : (t:ℝ) ≤ β/100*d) :
    (sampleLaw (tokenLaw E) n).real (G ∩ {X | delayTrial v d C β ζ h r U t X}) ≤
      exp (-5*n)+exp (-5*d) := by
  have hs := hm.inter (trial_measurable v h r d C β ζ U t)
  have hf := channelPairs_law (E := E) (n := n)
  rw [Measure.real,← hf.measure_preimage hs.nullMeasurableSet]
  apply slice_upper (hs.preimage hf.measurable) (by positivity)
  intro Y
  let S := Prod.mk Y ⁻¹' ((fun p : (Fin n → E) × ChannelMap E n => channelPairs p.2 p.1) ⁻¹' (G ∩ {X | delayTrial v d C β ζ h r U t X}))
  have hmy : Measurable (Prod.mk Y : ChannelMap E n → _) := by fun_prop
  have hms := (hs.preimage hf.measurable).preimage hmy
  change (channelNoise E n).real S ≤ _
  rcases S.eq_empty_or_nonempty with hem|⟨M,hM⟩
  · rw [hem,measureReal_empty]
    positivity
  · exact trial_risk (S := S) Y h r U M (hx _ hM.1) hd he hl hu hc hp hb hz hn ht
      hms
      (fun _ hN => hN.2)
end
end GaussianComparison.Attention.Shortcut
