import GaussianComparison.Attention.ShortcutSubsetEntropy
import GaussianComparison.Attention.ShortcutBulkLaw

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory GaussianComparison.Gauss
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {A : Type*} [MeasurableSpace A]

def spliceRows (s : Finset (Fin n)) (X Y : Fin n → A) :=
  fun i => if i ∈ s then Y i else X i

theorem splice_law (μ : Measure A) [IsProbabilityMeasure μ] (s : Finset (Fin n)) :
    MeasurePreserving (fun a => spliceRows s a.1 a.2)
      ((sampleLaw μ n).prod (sampleLaw μ n)) (sampleLaw μ n) := by
  have h (i : Fin n) : MeasurePreserving (fun a : A × A => if i ∈ s then a.2 else a.1)
      (μ.prod μ) μ := by
    by_cases hi : i ∈ s
    · simpa only [ite_eq_left hi] using (measurePreserving_snd (μ := μ) (ν := μ))
    · simpa only [ite_eq_right hi] using (measurePreserving_fst (μ := μ) (ν := μ))
  exact (measurePreserving_pi _ _ h).comp (zip_samples μ μ n)

theorem splice_bound (μ : Measure A) [IsProbabilityMeasure μ] (s : Finset (Fin n))
    {S : Set (Fin n → A)} (hs : MeasurableSet S) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ X, (sampleLaw μ n).real {Y | spliceRows s X Y ∈ S} ≤ r) :
    (sampleLaw μ n).real S ≤ r := by
  have ht := splice_law μ s
  rw [← ht.measureReal_preimage hs.nullMeasurableSet,Measure.real,
    Measure.prod_apply (hs.preimage ht.measurable)]
  apply ENNReal.toReal_le_of_le_ofReal hr
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal r) ?_).trans (by simp)
  intro X
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr).mpr (h X)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem subset_read (s : Finset (Fin n)) (w : E) (hw : ‖w‖ = 1)
    {T : ℝ} (ht : 1 ≤ T) :
    (sampleLaw (stdGaussian E) n).real {X | 32*T*s.card < ∑ i ∈ s, ⟪w,X i⟫_ℝ^2} ≤
      exp (-7*s.card*T) := by
  have he : MeasurePreserving (fun y => ⟪w,y⟫_ℝ) (stdGaussian E) (gaussianReal 0 1) := by
    have h := field_law ((2:ℝ) • w)
    have hi : fieldVar ((2:ℝ) • w) = 1 := by
      ext
      rw [fieldVar_coe,norm_smul,hw]
      norm_num
    rw [hi] at h
    simpa [field,smul_smul] using h
  let e := s.equivFin.symm
  have hi := row_extract (stdGaussian E) (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective)
  have h := (measurePreserving_pi (fun _ : Fin s.card => stdGaussian E)
    (fun _ => gaussianReal 0 1) (fun _ => he)).comp hi
  have hm : MeasurableSet {x : Fin s.card → ℝ | 32*T*s.card < ∑ i, (x i)^2} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine le_trans ?_ (subset_chi s.card ht)
  rw [← h.measureReal_preimage hm.nullMeasurableSet]
  refine measureReal_mono ?_
  intro X hx
  change 32*T*s.card < ∑ i, ⟪w,X (e i).val⟫_ℝ^2
  rw [Equiv.sum_comp e (fun i => ⟪w,X i.val⟫_ℝ^2)]
  change 32*T*s.card < ∑ i ∈ s.attach, ⟪w,X i.val⟫_ℝ^2
  rw [Finset.sum_attach s (fun i => ⟪w,X i⟫_ℝ^2)]
  exact hx


theorem subset_scaled (s : Finset (Fin n)) (w : E) {T : ℝ} (ht : 1 ≤ T) :
    (sampleLaw (stdGaussian E) n).real
      {X | 32*T*s.card*‖w‖^2 < ∑ i ∈ s, ⟪w,X i⟫_ℝ^2} ≤ exp (-7*s.card*T) := by
  by_cases hw : w = 0
  · simp [hw]; positivity
  have hp := norm_pos_iff.mpr hw
  refine le_trans (measureReal_mono ?_) (subset_read s (‖w‖⁻¹ • w)
    (by simp [norm_smul,hp.ne']) ht)
  intro X hx
  simp only [Set.mem_ofPred_eq,real_inner_smul_left,div_pow,← Finset.sum_div,
    ← div_eq_inv_mul,lt_div_iff₀ (sq_pos_of_pos hp)]
  exact hx

theorem subset_tokens (s : Finset (Fin n)) (w : E) {T : ℝ} (ht : 1 ≤ T) :
    (sampleLaw (tokenLaw E) n).real
      {X | 16*T*s.card*‖w‖^2 < ∑ i ∈ s, fieldEnergy (readPair w (X i))} ≤
    2 * exp (-7*s.card*T) := by
  have hf : MeasurePreserving (fun X : TrainingPairs E n => fun i => (X i).1)
      (sampleLaw (tokenLaw E) n) (sampleLaw (stdGaussian E) n) :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_fst)
  have hs : MeasurePreserving (fun X : TrainingPairs E n => fun i => (X i).2)
      (sampleLaw (tokenLaw E) n) (sampleLaw (stdGaussian E) n) :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_snd)
  have hm : MeasurableSet {X : Fin n → E | 32*T*s.card*‖w‖^2 < ∑ i ∈ s, ⟪w,X i⟫_ℝ^2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h := subset_scaled s w ht
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add ((hf.measureReal_preimage hm.nullMeasurableSet).le.trans h)
      ((hs.measureReal_preimage hm.nullMeasurableSet).le.trans h)))
  intro X hx
  simp only [Set.mem_ofPred_eq,fieldEnergy,readPair,field,innerSL_apply_apply,
    real_inner_smul_left,mul_pow,Finset.sum_add_distrib,← Finset.mul_sum] at hx
  simp only [Set.mem_union,Set.mem_preimage,Set.mem_ofPred_eq]
  by_contra! hh
  linarith [hh.1,hh.2]


def subsetException (s : Finset (Fin n)) (w : TrainingPairs E n → E) :=
  {X | 16*deleteLog ((s.card:ℝ)/n)*s.card*‖w X‖^2 <
    ∑ i ∈ s, fieldEnergy (readPair (w X) (X i))}

theorem conditional_subset (s : Finset (Fin n)) (hs : s.Nonempty)
    (w : TrainingPairs E n → E) (hw : Measurable w)
    (hi : ∀ X Y, w (spliceRows s X Y) = w X) :
    (sampleLaw (tokenLaw E) n).real (subsetException s w) ≤
      2 * exp (-7*s.card*deleteLog ((s.card:ℝ)/n)) := by
  have hp := Finset.card_pos.mpr hs
  have hl := card_finset_fin_le s
  have hn := hp.trans_le hl
  apply splice_bound _ s _ (by positivity)
  · intro X
    apply le_trans (measureReal_mono ?_) (subset_tokens s (w X) (delete_log_ge
      (show 0 < (s.card:ℝ)/n by positivity) ((div_le_one (by positivity)).mpr
        (by exact_mod_cast hl))))
    intro Y hY
    have he : ∑ i ∈ s, fieldEnergy (readPair (w X) (spliceRows s X Y i)) =
        ∑ i ∈ s, fieldEnergy (readPair (w X) (Y i)) :=
      Finset.sum_congr rfl fun i h => by simp [spliceRows,h]
    simpa only [subsetException,Set.mem_ofPred_eq,hi,he] using hY
  · apply measurableSet_lt (by fun_prop)
    unfold fieldEnergy readPair field
    simp only [innerSL_apply_apply]
    fun_prop

def ReadPrefix (w : Finset (Fin n) → ℕ → TrainingPairs E n → E) (X : TrainingPairs E n) :=
  ∀ s : Finset (Fin n), s.Nonempty → ∀ i ≤ deletePrefix ((s.card:ℝ)/n),
    ∑ j ∈ s, fieldEnergy (readPair (w s i X) (X j)) ≤
      16*deleteLog ((s.card:ℝ)/n)*s.card*‖w s i X‖^2

theorem deleted_prefix_probability (hn : 0 < n)
    (w : Finset (Fin n) → ℕ → TrainingPairs E n → E) (hw : ∀ s i, Measurable (w s i))
    (hi : ∀ s i X Y, w s i (spliceRows s X Y) = w s i X) :
    (sampleLaw (tokenLaw E) n).real {X | ¬ ReadPrefix w X} ≤ 2004/(n:ℝ)^4 := by
  apply le_trans (measureReal_mono ?_) (subset_family _ hn
    (fun s i => subsetException s (w s i))
    (fun s hs i => conditional_subset s hs _ (hw s i) (hi s i)))
  intro X hx
  simp only [Set.mem_ofPred_eq,ReadPrefix] at hx
  push Not at hx
  exact hx

end
end GaussianComparison.Attention.Shortcut
