import GaussianComparison.Attention.ShortcutDelayDensity
import GaussianComparison.Attention.ShortcutResidual
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace
noncomputable section

theorem slice_upper {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (A × B)} (hs : MeasurableSet s) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a, ν.real (Prod.mk a ⁻¹' s) ≤ r) : (μ.prod ν).real s ≤ r := by
  rw [Measure.real,← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr,Measure.prod_apply hs]
  apply le_trans (b := ∫⁻ _ : A, ENNReal.ofReal r ∂μ)
  · apply lintegral_mono
    intro a
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr).mpr (h a)
  simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e v w : E}

def replaceDir (e : E) (X Y : E × E) := injectPair e (readPair e Y) X

theorem replace_law (he : ‖e‖ = 1) :
    MeasurePreserving (fun p : (E × E) × E × E => replaceDir e p.1 p.2)
      ((tokenLaw E).prod (tokenLaw E)) (tokenLaw E) := by
  have h := field_law e
  rw [show fieldVar e = 1/4 by ext; rw [fieldVar_coe,he]; norm_num] at h
  exact (injectPair_law he).comp (((h.prod h).prod (MeasurePreserving.id (tokenLaw E))).comp
    (Measure.measurePreserving_swap (μ := tokenLaw E) (ν := tokenLaw E)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem replace_teacher (v e x y : E) :
    field v (injectField e (field e y) x) =
      field (⟪v,e⟫_ℝ • e) y + field v (transversePart e x) := by
  simp only [field,injectField,innerSL_apply_apply,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem replace_teacher_law (v e : E) (X : E × E) :
    MeasurePreserving (fun Y => readPair v (replaceDir e X Y)) (tokenLaw E)
      ((gaussianReal (field v (transversePart e X.1)) (fieldVar (⟪v,e⟫_ℝ • e))).prod
        (gaussianReal (field v (transversePart e X.2)) (fieldVar (⟪v,e⟫_ℝ • e)))) := by
  simp only [readPair,replaceDir,injectPair,replace_teacher]
  exact (shifted_law _ _).prod (shifted_law _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem replace_sigma {σ : ℝ} (he : ‖e‖ = 1) (hs : 0 < σ)
    (hv : 2*σ ≤ |⟪v,e⟫_ℝ|) : σ^2 ≤ (fieldVar (⟪v,e⟫_ℝ • e):ℝ) := by
  rw [fieldVar_coe,norm_smul,he,mul_one,Real.norm_eq_abs]
  linarith [pow_le_pow_left₀ (by positivity) hv 2]


def sumRead (q : ℝ × ℝ) := (q.1+q.2)/√2
def diffRead (q : ℝ × ℝ) (b : ℝ) := (q.1-q.2+2*b)/√2

def flatRow (v w : E) (b M B h : ℝ) :=
  {X : E × E | |sumRead (readPair w X)| ≤ B ∧ |diffRead (readPair w X) b| ≤ B ∧
    teacherBox M (readPair v X) ∧
    flatScores (sumRead (readPair w X)) (diffRead (readPair w X) b) h (readPair v X)}

theorem flat_measurable {Ω : Type*} [MeasurableSpace Ω] {x y : Ω → ℝ} {z : Ω → ℝ × ℝ}
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) (M h : ℝ) :
    MeasurableSet {a | teacherBox M (z a) ∧ flatScores (x a) (y a) h (z a)} := by
  simp only [teacherBox,flatScores,Set.ofPred_and,Set.ofPred_forall]
  refine (((measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le measurable_const (by fun_prop))))).inter (MeasurableSet.iInter ?_)
  intro g
  apply measurableSet_le _ measurable_const
  cases g <;> simp only [sumScoreD,scoreTermD,teacherDiag,teacherField,teacherLogit,
    deviationAt,logisticFactor,logisticSlope,Real.sigmoid_def] <;> fun_prop

omit [FiniteDimensional ℝ E] in
theorem flat_row_measurable (v w : E) (b M B h : ℝ) : MeasurableSet (flatRow v w b M B h) := by
  have hx : Measurable (fun X => sumRead (readPair w X)) := by unfold sumRead readPair; fun_prop
  have hy : Measurable (fun X => diffRead (readPair w X) b) := by unfold diffRead readPair; fun_prop
  have hz : Measurable (readPair v) := by unfold readPair; fun_prop
  exact (measurableSet_le hx.abs measurable_const).inter
    ((measurableSet_le hy.abs measurable_const).inter (flat_measurable hx hy hz M h))


theorem flat_row_probability {σ B M h : ℝ} (he : ‖e‖ = 1) (hs : 0 < σ)
    (hv : 2*σ ≤ |⟪v,e⟫_ℝ|) (hw : ⟪e,w⟫_ℝ = 0) (hm : 1 ≤ M) (hb : 1 ≤ B)
    (hh : 0 < h) (b : ℝ) :
    (tokenLaw E).real (flatRow v w b M B h) ≤ flatCost σ M*exp (5*B^2)*h := by
  have hS := flat_row_measurable v w b M B h
  have hμ := replace_law he
  rw [Measure.real,← hμ.measure_preimage hS.nullMeasurableSet]
  refine slice_upper (hS.preimage hμ.measurable) (by unfold flatCost stripCost; positivity) ?_
  intro X
  let x := sumRead (readPair w X)
  let y := diffRead (readPair w X) b
  let S := Prod.mk X ⁻¹' ((fun p => replaceDir e p.1 p.2) ⁻¹' flatRow v w b M B h)
  have hi (Y) (hY : Y ∈ S) : |x| ≤ B ∧ |y| ≤ B ∧ teacherBox M (readPair v (replaceDir e X Y)) ∧
      flatScores x y h (readPair v (replaceDir e X Y)) := by
    change replaceDir e X Y ∈ flatRow v w b M B h at hY
    simp only [flatRow,Set.mem_ofPred_eq,replaceDir,read_injected_orthogonal hw] at hY
    exact hY
  rcases S.eq_empty_or_nonempty with h₀|⟨Y,hY⟩
  · change (tokenLaw E).real S ≤ _
    rw [h₀,measureReal_empty]
    unfold flatCost stripCost
    positivity
  obtain ⟨hx,hy,_⟩ := hi Y hY
  have ht := normal_flat (field v (transversePart e X.1)) (field v (transversePart e X.2))
    hs (replace_sigma he hs hv) hm hh hb hx hy
  have hmeas : MeasurableSet {z | teacherBox M z ∧ flatScores x y h z} :=
    flat_measurable (measurable_const (a := x)) (measurable_const (a := y)) measurable_id M h
  rw [Measure.real,← (replace_teacher_law v e X).measure_preimage hmeas.nullMeasurableSet] at ht
  exact (measureReal_mono (μ := tokenLaw E) (s₁ := S) (fun Y hY => (hi Y hY).2.2)).trans ht

end
end GaussianComparison.Attention.Shortcut
