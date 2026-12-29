import GaussianComparison.Attention.ShortcutExposureCoords
import GaussianComparison.Attention.ShortcutResidualNorm

/-! Theorem 6.2. Exact one-dimensional conditional law of the discarded projection. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {n : ℕ}

theorem unit_projection_law {q : ExposureRows n} (hq : rowMass q = 1) :
    MeasurePreserving (rowDot q) (sampleLaw (pairLaw (1/4)) n) teacherLaw := by
  have h := field_law (1:ℝ)
  have he : fieldVar (1:ℝ) = 1/4 := by
    ext
    rw [fieldVar_coe,norm_one]
    norm_num
  rw [he] at h
  have hc : MeasurePreserving (fun X : TrainingPairs ℝ n => colMap X 1)
      (sampleLaw (tokenLaw ℝ) n) (sampleLaw (pairLaw (1/4)) n) := by
    have hf := measurePreserving_pi (fun _ : Fin n => tokenLaw ℝ)
      (fun _ => pairLaw (1/4)) (fun _ => h.prod h)
    convert hf using 1
    funext X i
    rw [colMap_apply]
    rfl
  have hp := hc.comp (refresh_law (E := ℝ) hq)
  have hm : Measurable (rowDot q) := by unfold rowDot; fun_prop
  refine ⟨hm,?_⟩
  have eq : rowDot q ∘ ((fun X : TrainingPairs ℝ n => colMap X 1) ∘
      (fun p : ℝ × TrainingPairs ℝ n => refreshRows q p.1 p.2)) = field (1:ℝ) ∘ Prod.fst := by
    funext p
    simp only [Function.comp_apply,colMap_dot,along_refresh hq,field,innerSL_apply_apply,
      real_inner_smul_left]
    rw [real_inner_comm]
  rw [← hp.map_eq,Measure.map_map hm hp.measurable,eq]
  exact (h.comp measurePreserving_fst).map_eq


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem adaptive_projection_law {q : Ω → ExposureRows n} (hm : Measurable q)
    (hq : ∀ᵐ w ∂μ, rowMass (q w) = 1) :
    MeasurePreserving (fun p : Ω × ExposureRows n => (p.1,rowDot (q p.1) p.2))
      (μ.prod (sampleLaw (pairLaw (1/4)) n)) (μ.prod teacherLaw) := by
  refine (MeasurePreserving.id μ).skew_product (g := fun w b => rowDot (q w) b) ?_ ?_
  · unfold Function.uncurry rowDot
    fun_prop
  · exact hq.mono fun _ hw => (unit_projection_law hw).map_eq

theorem projection_tail {q : Ω → ExposureRows n} (hm : Measurable q)
    (hq : ∀ᵐ w ∂μ, rowMass (q w) = 1) (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    (μ.prod (sampleLaw (pairLaw (1/4)) n)).real
      {p | ε ≤ |rowDot (q p.1) p.2 / √(n:ℝ)|} ≤ (1/4)/((n:ℝ)*ε^2) := by
  have hp : MeasurePreserving (fun p : Ω × ExposureRows n => rowDot (q p.1) p.2)
      (μ.prod (sampleLaw (pairLaw (1/4)) n)) teacherLaw :=
    measurePreserving_snd.comp (adaptive_projection_law hm hq)
  have hi : Integrable (fun x : ℝ => x^2) teacherLaw :=
    (IsGaussian.memLp_id _ 2 (by norm_num)).integrable_sq
  have hx : (∫ x, x^2 ∂teacherLaw) = (1/4 : ℝ) := by
    have hh := variance_eq_integral (μ := gaussianReal 0 (1/4)) (X := fun x => x)
      measurable_id.aemeasurable
    rw [variance_fun_id_gaussianReal,integral_id_gaussianReal] at hh
    simpa [teacherLaw] using hh.symm
  let S := {x : ℝ | (n:ℝ)*ε^2 ≤ x^2}
  have hs : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  refine (measureReal_mono (s₂ := (fun p => rowDot (q p.1) p.2) ⁻¹' S) ?_).trans ?_
  · intro p h
    change ε ≤ |rowDot (q p.1) p.2 / √(n:ℝ)| at h
    rw [abs_div,abs_of_pos (by positivity : 0 < √(n:ℝ)),le_div_iff₀ (by positivity)] at h
    have hb := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,sq_sqrt (by positivity),sq_abs,mul_comm] at hb
    exact hb
  rw [Measure.real,hp.measure_preimage hs.nullMeasurableSet,le_div_iff₀ (by positivity),
    mul_comm,← hx]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => sq_nonneg x)) hi _

theorem projection_limit {A : ℕ → Type*} [∀ d, MeasurableSpace (A d)]
    {P : ∀ d, Measure (A d)} [∀ d, IsProbabilityMeasure (P d)]
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) {q : ∀ d, A d → ExposureRows (N d)}
    (hm : ∀ᶠ d in atTop, Measurable (q d))
    (hq : ∀ᶠ d in atTop, ∀ᵐ w ∂P d, rowMass (q d w) = 1) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => ((P d).prod (sampleLaw (pairLaw (1/4)) (N d))).real
      {p | ε ≤ |rowDot (q d p.1) p.2 / √(N d:ℝ)|}) atTop (𝓝 0) := by
  have ht : Tendsto (fun d => (N d:ℝ)*ε^2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const (by positivity)
  have hg := tendsto_const_nhds (x := (1/4:ℝ)) |>.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hm,hq,hn.eventually (eventually_gt_atTop 0)] with d hm' hq' hd
  exact projection_tail hm' hq' hd he

end
end GaussianComparison.Attention.Shortcut
