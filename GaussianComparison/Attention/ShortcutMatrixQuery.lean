import GaussianComparison.Attention.ShortcutConditional

/-! Theorem 6.2. A measurable choice of adaptive query valid on every good history. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem matrixQuery_cont (u v : E) (r g : ℝ) :
    Continuous (fun p : (E →L[ℝ] ExposureRows n) × E => matrixQuery p.1 u v p.2 r g) := by
  have hc : Continuous (fun p : FieldPair × FieldPair => normalizedScore r p.1 p.2) := by
    unfold normalizedScore planeSlope score residual teacherField teacherLogit deviationAt
    fun_prop
  apply continuous_pi
  intro j
  unfold matrixQuery
  simpa only [Function.comp_def] using hc.comp (show Continuous (fun p : (E →L[ℝ] ExposureRows n) × E =>
    (p.1 v j,matrixField p.1 u p.2 g j)) from by unfold matrixField; fun_prop)

variable [FiniteDimensional ℝ E]

theorem matrixIter_cont (u v w : E) (r ρ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    Continuous (fun M : E →L[ℝ] ExposureRows n => matrixIter M u v w r ρ g t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    have hq : Continuous (fun M : E →L[ℝ] ExposureRows n =>
        matrixQuery M u v (matrixIter M u v w r ρ g t) r (g t)) :=
      by simpa only [Function.comp_def,id_eq] using (matrixQuery_cont (n := n) u v r (g t)).comp (continuous_id.prodMk ih)
    have hr := rowFunctional_cont (n := n)
    have ha : Continuous (fun M : E →L[ℝ] ExposureRows n =>
        answerVector (transposeAnswer M (matrixQuery M u v (matrixIter M u v w r ρ g t) r (g t)))) := by
      apply (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      unfold transposeAnswer
      fun_prop
    simp only [matrixIter,matrixStep,matrixUpdate,rowDot]
    fun_prop

def matrixValues (u v w : E) (r ρ : ℝ) (g : ℕ → ℝ) (t : ℕ) (M : E →L[ℝ] ExposureRows n) :=
  let x := matrixIter M u v w r ρ g t
  (⟪u,x⟫_ℝ,⟪v,x⟫_ℝ,‖x‖)

theorem matrixValues_cont (u v w : E) (r ρ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    Continuous (matrixValues (n := n) u v w r ρ g t) := by
  have h := matrixIter_cont (n := n) u v w r ρ g t
  unfold matrixValues
  fun_prop

def historyQuery (u v w : E) (r ρ : ℝ) (g : ℕ → ℝ) (t : ℕ) (s : ExposureState E n) :=
  let M := completeExposure s 0
  matrixQuery M u v (matrixIter M u v w r ρ g t) r (g t)

theorem historyQuery_meas [MeasurableSpace E] [BorelSpace E]
    (u v w : E) (r ρ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    Measurable (historyQuery (n := n) u v w r ρ g t) := by
  have hm : Measurable (fun s : ExposureState E n => completeExposure s 0) :=
    complete_measurable measurable_id measurable_const
  unfold historyQuery
  simpa only [Function.comp_def] using (matrixQuery_cont (n := n) u v r (g t)).measurable.comp (hm.prodMk
    ((matrixIter_cont (n := n) u v w r ρ g t).measurable.comp hm))

theorem ArrayPath.history {t : ℕ} {s : ExposureState E n} {e : Fin (t+3) → E}
    {D : ArrayState n t} {k l : Fin (t+3)} {u v w : E} {r ρ : ℝ} {g : ℕ → ℝ}
    (h : ArrayPath s e D k l u v w r ρ g) :
    historyQuery u v w r ρ g t s = D.query k r (g t) := by
  unfold historyQuery
  dsimp only
  rw [h.path,← h.pos,← h.sem,h.valid.query]


abbrev firstSpace (n : ℕ) := ((Unit × ExposureRows n) × ExposureRows n) × ExposureRows n

abbrev firstLaw (n : ℕ) :=
  (((Measure.dirac ()).prod (sampleLaw (pairLaw (1/4)) n)).prod
    (sampleLaw (pairLaw (1/4)) n)).prod (sampleLaw (pairLaw (1/4)) n)

def firstRows (p : firstSpace n) (i : Fin n) := ((p.1.2 i,p.1.1.2 i),p.2 i)

theorem firstRows_law (n : ℕ) : MeasurePreserving firstRows (firstLaw n)
    (sampleLaw (fourLaw.prod (pairLaw (1/4))) n) := by
  let ν := sampleLaw (pairLaw (1/4)) n
  have h : MeasurePreserving (fun p : (Unit × ExposureRows n) × ExposureRows n =>
      (p.2,p.1.2)) (((Measure.dirac ()).prod ν).prod ν) (ν.prod ν) :=
    Measure.measurePreserving_swap.comp (measurePreserving_snd.prod (MeasurePreserving.id ν))
  exact (zip_samples fourLaw (pairLaw (1/4)) n).comp
    (((zip_samples (pairLaw (1/4)) (pairLaw (1/4)) n).comp h).prod (MeasurePreserving.id ν))

theorem three_law [MeasurableSpace E] [BorelSpace E] {e : Fin 3 → E}
    (he : Orthonormal ℝ e) (n : ℕ) :
    ExposureLaw (firstLaw n) (Measure.dirac ()) (fun _ => ())
      (fun p => exposeThree e (firstRows p)) := by
  have h₂ := (exposure_start (Measure.dirac ()) E n).axis (W := fun _ => e 2)
    measurable_const (ae_of_all _ fun _ => ⟨rfl,he.1 _⟩)
  have h₁ := h₂.axis (W := fun _ => e 1) measurable_const
    (ae_of_all _ fun p => ⟨by
      simp [axisNext,exposeAxis,appendExposure,initialExposure,dropWeight,orthonormal_iff_ite.mp he],
      he.1 _⟩)
  exact h₁.axis (W := fun _ => e 0) measurable_const (ae_of_all _ fun p => ⟨by
    simp [axisNext,exposeAxis,appendExposure,initialExposure,dropWeight,orthonormal_iff_ite.mp he],
    he.1 _⟩)

end
end GaussianComparison.Attention.Shortcut
