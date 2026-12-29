import GaussianComparison.Attention.ShortcutBulkLaw

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory GaussianComparison.Gauss Filter Topology
noncomputable section

abbrev bulkLaw (n p : ℕ) :=
  (sampleLaw axisLaw2 n).prod (gaussPi ((n+n)*p+p+(n+n)+1))

def auxBad (n p : ℕ) :=
  {a : (Fin n → Fields) × GordonNoise (n+n) p | 0.0572*n ≤ auxTotal a.1 a.2}

theorem aux_bad_measurable (n p : ℕ) : MeasurableSet (auxBad n p) := by
  have h := split_mom.cont
  have hc : Continuous (fun a : (Fin n → Fields) × GordonNoise (n+n) p => auxTotal a.1 a.2) := by
    have hi (i : Fin n) : Continuous (fun a : (Fin n → Fields) × GordonNoise (n+n) p =>
        Function.uncurry splitCost (a.1 i,auxFields a.2 i)) :=
      h.comp (f := fun a : (Fin n → Fields) × GordonNoise (n+n) p => (a.1 i,auxFields a.2 i)) (by unfold auxFields splitFields; fun_prop)
    unfold auxTotal enrm
    have hg : Continuous (fun a : (Fin n → Fields) × GordonNoise (n+n) p => (0.505/4)*(enrm (fun j : Fin p => a.2 (ig (n+n) j)))^2) := by unfold enrm; fun_prop
    exact hg.add (continuous_finsetSum Finset.univ fun i _ => hi i)
  exact measurableSet_le measurable_const hc.measurable

variable {N : ℕ → ℕ}

theorem aux_average (hn : Tendsto N atTop atTop) :
    Tendsto (fun w => (∑ i, splitCost (w.2.1 i) (auxFields w.2.2 i)) / (N w.1:ℝ))
      (probable (fun d => bulkLaw (N d) d))
      (𝓝 ((∫ z, edgeFunction true z ∂axisLaw2) + 0.00008)) := by
  have h (d : ℕ) := (zip_samples axisLaw2 (pairLaw 1) (N d)).comp
    ((MeasurePreserving.id (sampleLaw axisLaw2 (N d))).prod (aux_fields_law (N d) d))
  rw [← split_mean]
  have ht := (probable_average hn (split_mom.lp 2 (by norm_num))).comp
    (probable_pull (fun d => bulkLaw (N d) d) (Q := fun d => sampleLaw (axisLaw2.prod (pairLaw 1)) (N d)) (g := fun d w => fun i =>
      (w.1 i,auxFields w.2 i)) (Eventually.of_forall h))
  exact ht

theorem aux_length :
    Tendsto (fun w => (enrm (fun j : Fin w.1 => w.2.2 (ig (N w.1+N w.1) j)))^2 / (w.1:ℝ))
      (probable (fun d => bulkLaw (N d) d)) (𝓝 1) := by
  have h (d : ℕ) := (aux_vector_law (N d) d).comp
    (measurePreserving_snd (μ := sampleLaw axisLaw2 (N d)))
  have hm : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) := by
    have hi : Moments (gaussianReal 0 1) id := ⟨continuous_id,IsGaussian.memLp_id _⟩
    exact (hi.powers 2).lp 2 (by norm_num)
  have ht := (probable_average (N := id) tendsto_id hm).comp
    (probable_pull (fun d => bulkLaw (N d) d) (g := fun d w => fun j : Fin d =>
      w.2 (ig (N d+N d) j)) (Eventually.of_forall h))
  norm_num [(gaussian_moments 0 1).1] at ht
  apply ht.congr
  intro w
  rw [enrm,sq_sqrt (by positivity)]
  rfl


theorem aux_bad_limit {α : ℝ} (ha : 3.9 ≤ α)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (he : (∫ z, edgeFunction true z ∂axisLaw2) < 0.024649) :
    Tendsto (fun d => (bulkLaw (N d) d).real (auxBad (N d) d)) atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  have hn := positive_sample_limit hα hN
  have hi := probable_index (fun d => bulkLaw (N d) d)
  have ht := ((aux_length (N := N)).div (hN.comp hi) hα.ne').const_mul (0.505/4)
  have hb : 0.505/4*(1/α) + ((∫ z, edgeFunction true z ∂axisLaw2)+0.00008) < 0.0572 := by
    have h : 1/α ≤ 1/3.9 := one_div_le_one_div_of_le (by norm_num) ha
    linarith
  have hh : ∀ᶠ w in probable (fun d => bulkLaw (N d) d), w.2 ∉ auxBad (N w.1) w.1 := by
    filter_upwards [(ht.add (aux_average hn)).eventually (gt_mem_nhds hb),
      hi.eventually (eventually_gt_atTop 0),hi.eventually (hn.eventually (eventually_gt_atTop 0))]
      with w hw hd hs
    have hd' : (0:ℝ) < w.1 := by exact_mod_cast hd
    have hs' : (0:ℝ) < N w.1 := by exact_mod_cast hs
    simp only [Pi.div_apply,Function.comp_apply] at hw
    rw [div_div_div_cancel_right₀ hd'.ne',← mul_div_assoc,← add_div,div_lt_iff₀ hs'] at hw
    exact not_le.mpr hw
  simp only [probable_event,not_not] at hh
  exact hh


theorem prod_section_twice {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s t : Set (A × B)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ a, ν.real (Prod.mk a ⁻¹' s) ≤ 2*ν.real (Prod.mk a ⁻¹' t)) :
    (μ.prod ν).real s ≤ 2*(μ.prod ν).real t := by
  have he : μ.prod ν s ≤ μ.prod ν t + μ.prod ν t := by
    rw [Measure.prod_apply hs,Measure.prod_apply ht,← lintegral_add_left (measurable_measure_prodMk_left ht)]
    apply lintegral_mono
    intro a
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _,measure_ne_top _ _⟩),ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    simpa only [two_mul,Measure.real] using h a
  rw [two_mul,Measure.real,Measure.real,← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩) he

end
end GaussianComparison.Attention.Shortcut
