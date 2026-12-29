import GaussianComparison.Attention.ShortcutDelayStack
import GaussianComparison.Attention.ShortcutGaussianRough
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section

theorem teacher_mass : ∃ M : ℝ, 1 ≤ M ∧ 0.995 < (pairLaw (1/4)).real {z | teacherBox M z} := by
  let S := fun n : ℕ => {z | teacherBox n z}
  let μ := pairLaw (1/4)
  have hi : Monotone S := by
    intro i j hij z hz
    have he : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact ⟨hz.1.trans he,hz.2.1.trans he,hz.2.2.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))⟩
  have hs : (⋃ i, S i)ᶜ = {z : ℝ × ℝ | z.1 = z.2} := by
    ext z
    constructor
    · intro h
      by_contra hn
      have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
      obtain ⟨i,hi⟩ := exists_nat_gt (max (max |z.1| |z.2|) (1/|z.1-z.2|))
      obtain ⟨hx,hy⟩ := max_lt_iff.mp hi
      exact h (Set.mem_iUnion.mpr ⟨i,(max_lt_iff.mp hx).1.le,(max_lt_iff.mp hx).2.le,
        ((div_lt_iff₀ hp).mp hy).le⟩)
    · intro he h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      have hh := hi.2.2
      change z.1 = z.2 at he
      norm_num [he] at hh
  have hd : μ (⋃ i, S i)ᶜ = 0 := by
    rw [hs,Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hz (x : ℝ) : (gaussianReal 0 (1/4)) (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0 :=
      gaussianReal_absolutelyContinuous 0 (by norm_num : (1/4:ℝ≥0) ≠ 0) (by simp [Set.preimage])
    simp only [hz,lintegral_zero]
  have he : μ (⋃ i, S i) = 1 := by
    have he : ∀ᵐ z ∂μ, z ∈ ⋃ i, S i := ae_iff.mpr hd
    exact (measure_congr (he.mono fun z hz => iff_of_true hz (Set.mem_univ z))).trans measure_univ
  have ht := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hi)
  rw [he,ENNReal.toReal_one] at ht
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (ht.eventually (lt_mem_nhds (by norm_num : (0.995:ℝ) < 1)))).exists
  exact ⟨n,by exact_mod_cast hn,h⟩

theorem teacher_open {S : Set (ℝ × ℝ)} (ho : IsOpen S) (hs : S.Nonempty) :
    0 < (pairLaw (1/4)).real S := by
  have : (gaussianReal 0 (1/4)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/4:ℝ≥0) ≠ 0)).isOpenPosMeasure
  exact ENNReal.toReal_pos (ho.measure_pos (pairLaw (1/4)) hs).ne' (measure_ne_top _ _)


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {V : ∀ d, F d}

open Finset

open scoped Classical in
theorem teacher_frequency (hv : ∀ᶠ d in atTop, ‖V d‖ = 1) (hn : Tendsto N atTop atTop)
    {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) :
    Tendsto (fun s : Σ d, TrainingPairs (F d) (N d) =>
      ((univ.filter (fun i => readPair (V s.1) (s.2 i) ∈ S)).card:ℝ)/N s.1)
      (trainingFilter F N) (𝓝 ((pairLaw (1/4)).real S)) := by
  let Z := fun d (X : TrainingPairs (F d) (N d)) i => readPair (V d) (X i)
  have hz : ∀ᶠ d in atTop, MeasurePreserving (Z d) (sampleLaw (tokenLaw (F d)) (N d))
      (sampleLaw (pairLaw (1/4)) (N d)) := by
    filter_upwards [hv] with d h
    exact measurePreserving_pi (fun _ => tokenLaw (F d)) (fun _ => pairLaw (1/4))
      (fun _ => readPair_law h)
  have hi := probable_sample (fun d => sampleLaw (tokenLaw (F d)) (N d)) hn hz
    ((memLp_const (1:ℝ) (p := 2)).indicator hs.nullMeasurableSet)
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at hi
  convert hi using 1
  funext s
  simp [average,Z,Set.indicator]

theorem teacher_exceptions (hv : ∀ᶠ d in atTop, ‖V d‖ = 1) (hn : Tendsto N atTop atTop)
    {M : ℝ} (hm : 0.995 < (pairLaw (1/4)).real {z | teacherBox M z}) :
    ∀ᶠ s in trainingFilter F N,
      ¬ManyIn {p | ¬teacherBox M (readPair (V s.1) p)} 0.01 s.2 := by
  classical
  have hs : MeasurableSet {z | teacherBox M z} := by
    simp only [teacherBox,Set.ofPred_and]
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le measurable_const (by fun_prop)))
  have he := teacher_frequency hv hn hs.compl
  rw [measureReal_compl hs,probReal_univ] at he
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [he.eventually (gt_mem_nhds (by linarith : 1-(pairLaw (1/4)).real
    {z | teacherBox M z} < 0.01)),(hn.comp hi).eventually (eventually_gt_atTop 0)] with s hh hp
  rintro ⟨I,hI,hx⟩
  have hh' := (div_lt_iff₀ (by exact_mod_cast (show 0 < N s.1 from hp) : 0 < (N s.1:ℝ))).mp hh
  apply hh'.not_ge
  apply hI.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i h
  exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem_univ _,hx i h⟩


theorem teacher_fraction (hv : ∀ᶠ d in atTop, ‖V d‖ = 1) (hn : Tendsto N atTop atTop)
    {S : Set (ℝ × ℝ)} (ho : IsOpen S) (hs : S.Nonempty) :
    ∀ᶠ s in trainingFilter F N, ManyIn {p | readPair (V s.1) p ∈ S}
      ((pairLaw (1/4)).real S/2) s.2 := by
  classical
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have he := teacher_frequency hv hn ho.measurableSet
  filter_upwards [he.eventually (lt_mem_nhds (half_lt_self (teacher_open ho hs))),
    (hn.comp hi).eventually (eventually_gt_atTop 0)] with s hh hp
  have hh' := (lt_div_iff₀ (by exact_mod_cast (show 0 < N s.1 from hp) : 0 < (N s.1:ℝ))).mp hh
  refine ⟨_,hh'.le,fun i hi => ?_⟩
  exact (mem_filter.mp hi).2

end
end GaussianComparison.Attention.Shortcut
