import GaussianComparison.Attention.ShortcutRoughAverage
namespace GaussianComparison.Attention.Shortcut
open Real Module MeasureTheory ProbabilityTheory Filter Topology GaussianComparison.Gauss
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d : ℕ}

abbrev TokenIndex (n : ℕ) := Fin n ⊕ Fin n

def unpairRows (X : TrainingPairs E n) : TokenIndex n → E :=
  Sum.elim (fun i => (X i).1) (fun i => (X i).2)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem unpair_law (n : ℕ) : MeasurePreserving (unpairRows (E := E))
    (sampleLaw (tokenLaw E) n) (Measure.pi fun _ : TokenIndex n => stdGaussian E) := by
  have hm : Measurable (unpairRows (n := n) (E := E)) := by
    apply Measurable.of_eval
    rintro (i|i)
    · exact (measurable_pi_apply i).fst
    · exact (measurable_pi_apply i).snd
  have hp := (zip_samples (stdGaussian E) (stdGaussian E) n).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : TokenIndex n => stdGaussian E))
  refine ⟨hm,?_⟩
  unfold tokenLaw
  rw [← hp.map_eq,Measure.map_map hm hp.measurable]
  convert Measure.map_id using 2
  ext X i
  cases i <;> rfl

theorem two_row_law {i j : TokenIndex n} (h : i ≠ j) :
    MeasurePreserving (fun X : TrainingPairs E n => (unpairRows X i,unpairRows X j))
      (sampleLaw (tokenLaw E) n) (tokenLaw E) := by
  let m := fun _ : TokenIndex n => stdGaussian E
  have hi := (iIndepFun_pi (μ := m) (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun h
  have hh := (indepFun_iff_map_prod_eq_prod_map_map
    (measurePreserving_eval m i).measurable.aemeasurable
    (measurePreserving_eval m j).measurable.aemeasurable).mp hi
  rw [(measurePreserving_eval m i).map_eq,(measurePreserving_eval m j).map_eq] at hh
  have hp : MeasurePreserving (fun X : TokenIndex n → E => (X i,X j)) (Measure.pi m) (tokenLaw E) :=
    ⟨by fun_prop,hh⟩
  exact hp.comp (unpair_law n)

theorem single_norm_tail (b : OrthonormalBasis (Fin d) ℝ E) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) :
    (stdGaussian E).real {x | ε*d < |‖x‖^2-(d:ℝ)|} ≤ 2*exp (-(d:ℝ)*ε^2/16) := by
  have hp : MeasurePreserving (decodeVector b) (gaussPi d) (stdGaussian E) :=
    ⟨by unfold decodeVector; fun_prop,(stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  have hm : MeasurableSet {x : E | ε*d < |‖x‖^2-(d:ℝ)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hh (x : Fin d → ℝ) : ‖decodeVector b x‖^2 = ∑ i, x i^2 := by
    simpa [decodeVector] using decode_vector_sq b x 0
  rw [← hp.measureReal_preimage hm.nullMeasurableSet,Set.preimage_ofPred_eq]
  simp_rw [hh]
  exact chisq_two_sided_tail d he he'


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def rowCheck (d ε : ℝ) (X : TrainingPairs E n) (i j : TokenIndex n) :=
  (i = j → |‖unpairRows X i‖^2-d| ≤ ε*d) ∧
  (i ≠ j → |gramWeight d (unpairRows X i,unpairRows X j)-1/2| ≤ ε/2)

theorem all_row_tail (b : OrthonormalBasis (Fin d) ℝ E) (hd : 0 < d)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    (sampleLaw (tokenLaw E) n).real {X | ¬∀ i j, rowCheck d ε X i j} ≤
      (2*n:ℝ)^2*(2*exp (-(d:ℝ)*ε^2/16)) := by
  let μ := sampleLaw (tokenLaw E) n
  let t := 2*exp (-(d:ℝ)*ε^2/16)
  have hi (i j : TokenIndex n) : μ.real {X | ¬rowCheck d ε X i j} ≤ t := by
    by_cases h : i = j
    · subst j
      have hm : MeasurableSet {x : E | ε*d < |‖x‖^2-(d:ℝ)|} :=
        measurableSet_lt measurable_const (by fun_prop)
      have hp := (measurePreserving_eval (fun _ : TokenIndex n => stdGaussian E) i).comp (unpair_law n)
      refine le_trans (measureReal_mono ?_) ((hp.measureReal_preimage hm.nullMeasurableSet).le.trans
        (single_norm_tail b he he'))
      intro x hx
      simpa [rowCheck] using hx
    · have hm : MeasurableSet {x : E × E | ε/2 < |gramWeight d x-1/2|} :=
        measurableSet_lt measurable_const (by unfold gramWeight; fun_prop)
      refine le_trans (measureReal_mono ?_) (((two_row_law h).measureReal_preimage hm.nullMeasurableSet).le.trans
        (single_gram_tail b hd he he'))
      intro x hx
      simpa [rowCheck,h] using hx
  simp only [not_forall,Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ =>
    (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => hi i j)).trans ?_)
  simp [TokenIndex,t]
  exact le_of_eq (by ring)


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ}

theorem gaussian_row_checks (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hn : ∀ᶠ d in atTop, (N d:ℝ) ≤ 5*d)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ s in trainingFilter F N, ∀ i j, rowCheck s.1 ε s.2 i j := by
  let k := ε^2/16
  have hk : 0 < k := by unfold k; positivity
  have ht : Tendsto (fun d : ℕ => k*(d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hk
  have hg := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).const_mul (200/k^2)
  rw [mul_zero] at hg
  rw [probable_event]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd,hn,eventually_gt_atTop 0] with d hf h₁ h₂
  refine (all_row_tail ((stdOrthonormalBasis ℝ (F d)).reindex (finCongr hf)) h₂ he he').trans ?_
  simp only [Function.comp_apply]
  rw [show -(d:ℝ)*ε^2/16 = -(k*d) by unfold k; ring]
  calc
    _ ≤ (2*(5*d:ℝ))^2*(2*exp (-(k*d))) := by gcongr
    _ = _ := by field_simp; ring

end
end GaussianComparison.Attention.Shortcut
