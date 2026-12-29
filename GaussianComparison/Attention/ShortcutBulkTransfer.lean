import GaussianComparison.Attention.ShortcutBulkLimit

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory GaussianComparison.Gauss Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n p : ℕ}

def largeBulk (v : E) (n : ℕ) :=
  {X : TrainingPairs E n | ∃ w : E, ‖w‖ = 1 ∧ ⟪v,w⟫_ℝ = 0 ∧
    ∃ b : Fin n → Bool, sparseMask b ∧
      0.05725*n < ∑ i, bulkCost (readPair v (X i)) (b i) (readPair w (X i))}

theorem bulk_cost_cont (b : Bool) :
    Continuous (fun a : Fields × Fields => bulkCost a.1 b a.2) := by
  have hc : Continuous teacherField := by unfold teacherField deviationAt teacherLogit; fun_prop
  have ht := top_proj_cont
  cases b <;> simp only [bulkCost,Bool.false_eq_true,↓reduceIte,fieldEnergy,topWeight,edgeLambda] <;>
    fun_prop

theorem large_bulk_open (v : E) (n : ℕ) : IsOpen (largeBulk v n) := by
  rw [isOpen_iff_forall_mem_open]
  rintro X ⟨w,hw,hv,b,hb,h⟩
  refine ⟨{Y : TrainingPairs E n | 0.05725*n <
    ∑ i, bulkCost (readPair v (Y i)) (b i) (readPair w (Y i))},
    fun Y hy => ⟨w,hw,hv,b,hb,hy⟩,isOpen_lt continuous_const ?_,h⟩
  refine continuous_finsetSum _ fun i _ => ?_
  exact (bulk_cost_cont (b i)).comp (f := fun Y : TrainingPairs E n =>
    (readPair v (Y i),readPair w (Y i))) (by unfold readPair field; fun_prop)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem bulk_transfer {v : E} (hv : ‖v‖ = 1) (n : ℕ) (b : OrthonormalBasis (Fin p) ℝ E) :
    (sampleLaw (tokenLaw E) n).real (largeBulk v n) ≤
      2*(bulkLaw n p).real (auxBad n p) := by
  have h := (injectDesign_law hv n).comp
    ((MeasurePreserving.id (sampleLaw axisLaw2 n)).prod (primary_law b n))
  have hm := (large_bulk_open v n).measurableSet
  rw [← h.measureReal_preimage hm.nullMeasurableSet]
  refine prod_section_twice _ _ (hm.preimage h.measurable) (aux_bad_measurable n p) fun z => ?_
  refine le_trans (measureReal_mono ?_) (bulk_comparison z p)
  rintro x ⟨w,hw,ho,c,hc,hx⟩
  refine ⟨fun j => ⟪b j,w⟫_ℝ,c,?_,hc,?_⟩
  · have he := b.sum_sq_norm_inner_right w
    simp only [Real.norm_eq_abs,sq_abs,hw] at he
    rw [enrm,he]
    norm_num
  · change 0.05725*n < ∑ i, bulkCost (readPair v (injectPair v (z i)
        (pairRows (decodeRows b x) i))) (c i)
        (readPair w (injectPair v (z i) (pairRows (decodeRows b x) i))) at hx
    simp only [read_injected hv,read_injected_orthogonal ho,primary_read] at hx
    exact hx


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {v : ∀ d, F d}

theorem gaussian_bulk_transfer {α : ℝ} (ha : 3.9 ≤ α)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (he : (∫ z, edgeFunction true z ∂axisLaw2) < 0.024649) :
    ∀ᶠ x in trainingFilter F N, x.2 ∉ largeBulk (v x.1) (N x.1) := by
  have h := (aux_bad_limit ha hN he).const_mul (2:ℝ)
  rw [mul_zero] at h
  simp only [trainingFilter,probable_event,not_not]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd,hv] with d hdim hw
  exact bulk_transfer hw (N d) ((stdOrthonormalBasis ℝ (F d)).reindex (finCongr hdim))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bulk_cost_scale (z : Fields) (b : Bool) (w : E) (a : ℝ) (x : E × E) :
    bulkCost z b (readPair (a • w) x) = a^2*bulkCost z b (readPair w x) := by
  cases b <;> simp only [bulkCost,topProj,fieldEnergy,readPair,field,innerSL_apply_apply,
    real_inner_smul_left,Bool.false_eq_true,↓reduceIte] <;> ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bulk_control {v w : E} {X : TrainingPairs E n} (hx : X ∉ largeBulk v n)
    (hw : ⟪v,w⟫_ℝ = 0) {b : Fin n → Bool} (hb : sparseMask b) :
    ∑ i, bulkCost (readPair v (X i)) (b i) (readPair w (X i)) ≤ 0.05725*n*‖w‖^2 := by
  by_cases h : w = 0
  · subst w
    have he (i : Fin n) := bulk_cost_scale (readPair v (X i)) (b i) (0:E) 0 (X i)
    simp only [zero_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at he
    simp [he]
  have hp := norm_pos_iff.mpr h
  have hn : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul,hp.ne']
  have ht : ∑ i, bulkCost (readPair v (X i)) (b i) (readPair (‖w‖⁻¹ • w) (X i))
      ≤ 0.05725*n := le_of_not_gt fun hh => hx ⟨_,hn,by rw [real_inner_smul_right,hw,mul_zero],b,hb,hh⟩
  simp only [bulk_cost_scale,← Finset.sum_div,inv_pow,← div_eq_inv_mul] at ht
  exact (div_le_iff₀ (by positivity)).mp ht

end
end GaussianComparison.Attention.Shortcut
