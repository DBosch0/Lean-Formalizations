import GaussianComparison.Attention.ShortcutExposureStep

/-! Paper VII, Proposition C.1. Induction on the revealed information.
Ω carries all random choices so far, I is the original independent seed. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    {Ω ι D : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSpace D]

abbrev matrixLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) :=
  (sampleLaw (tokenLaw E) n).map colMap

structure ExposureLaw (μ : Measure Ω) (ν : Measure ι) (I : Ω → ι)
    (S : Ω → ExposureState E n) : Prop where
  seed : Measurable I
  state : Measurable S
  valid : ∀ᵐ o ∂μ, exposed (S o)
  joint : MeasurePreserving (fun x => (I x.1,completeExposure (S x.1) x.2))
    (μ.prod (sampleLaw (tokenLaw E) n)) (ν.prod (matrixLaw E n))

variable {μ : Measure Ω} {ν : Measure ι} {I : Ω → ι} {S : Ω → ExposureState E n}

theorem exposure_start (ν : Measure ι) [IsProbabilityMeasure ν] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m : ℕ) :
    ExposureLaw ν ν id (fun _ => initialExposure E m) := by
  refine ⟨measurable_id,measurable_const,ae_of_all _ fun _ => initial_exposed,?_⟩
  simp only [initial_complete]
  have h : MeasurePreserving colMap (sampleLaw (tokenLaw E) m) (matrixLaw E m) :=
    ⟨colMap_cont.measurable,rfl⟩
  exact (MeasurePreserving.id _).prod h

variable [IsProbabilityMeasure μ]

theorem ExposureLaw.extend (hs : ExposureLaw μ ν I S) (τ : Measure D) [IsProbabilityMeasure τ]
    (T : Ω × D → ExposureState E n) (ht : Measurable T)
    (R : Ω → D → TrainingPairs E n → TrainingPairs E n)
    (hm : Measurable (fun p : Ω × D × TrainingPairs E n => R p.1 p.2.1 p.2.2))
    (hl : ∀ᵐ o ∂μ, MeasurePreserving (fun x => R o x.1 x.2)
      (τ.prod (sampleLaw (tokenLaw E) n)) (sampleLaw (tokenLaw E) n))
    (hv : ∀ᵐ p ∂μ.prod τ, exposed (T p) ∧
      ∀ X, completeExposure (T p) X = completeExposure (S p.1) (R p.1 p.2 X)) :
    ExposureLaw (μ.prod τ) ν (I ∘ Prod.fst) T := by
  refine ⟨hs.seed.comp measurable_fst,ht,hv.mono fun _ h => h.1,?_⟩
  let γ := sampleLaw (tokenLaw E) n
  have hh : MeasurePreserving (fun p => (p.1,R p.1 p.2.1 p.2.2))
      (μ.prod (τ.prod γ)) (μ.prod γ) :=
    (MeasurePreserving.id μ).skew_product (g := fun o (p : D × TrainingPairs E n) =>
      R o p.1 p.2) hm (hl.mono fun _ h => h.map_eq)
  apply (hs.joint.comp (hh.comp (measurePreserving_prodAssoc μ τ γ))).congr
  · exact ((hs.seed.comp measurable_fst).comp measurable_fst).prodMk
      (complete_measurable (ht.comp measurable_fst) measurable_snd)
  · filter_upwards [(measurePreserving_fst (μ := μ.prod τ) (ν := γ)).quasiMeasurePreserving.ae hv]
      with p hp
    exact congrArg (Prod.mk (I p.1.1)) (hp.2 p.2).symm

def axisNext (S : Ω → ExposureState E n) (W : Ω → E) (p : Ω × ExposureRows n) :=
  exposeAxis (S p.1) (W p.1) p.2

def queryNext (S : Ω → ExposureState E n) (A : Ω → ExposureRows n)
    (p : Ω × E × ExposureRows n) := queryStep (S p.1) (A p.1) p.2.1 p.2.2

theorem ExposureLaw.axis (hs : ExposureLaw μ ν I S) {W : Ω → E} (hm : Measurable W)
    (hw : ∀ᵐ o ∂μ, (S o).1 (W o) = W o ∧ ‖W o‖ = 1) :
    ExposureLaw (μ.prod (sampleLaw (pairLaw (1/4)) n)) ν (I ∘ Prod.fst) (axisNext S W) := by
  refine hs.extend _ _ (axis_measurable (hs.state.comp measurable_fst)
    (hm.comp measurable_fst) measurable_snd) (fun o => injectDesign (W o)) ?_ ?_ ?_
  · unfold injectDesign injectPair injectField transversePart
    fun_prop
  · filter_upwards [hw] with o ho
    exact injectDesign_law ho.2 n
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (hs.valid.and hw)] with p hp
    exact ⟨append_valid hp.1 hp.2.1 hp.2.2 hp.1.2.1 _,exposeAxis_complete hp.1 hp.2.1 _⟩


omit [IsProbabilityMeasure μ] in
theorem ExposureLaw.nonzero (hs : ExposureLaw μ ν I S) :
    ∀ᵐ p ∂μ.prod (innovationLaw E n), (S p.1).1 = 0 ∨ (S p.1).1 p.2.1 ≠ 0 := by
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [hs.valid] with o ho
    by_cases h : (S o).1 = 0
    · exact ae_of_all _ fun _ => Or.inl h
    exact (innovation_ae ho.1 h n).mono fun _ hy => Or.inr hy
  · have hm := hs.state
    exact (measurableSet_eq_fun (hm.fst.comp measurable_fst) measurable_const).union
      (measurableSet_eq_fun (by fun_prop) measurable_const).compl

theorem ExposureLaw.query (hs : ExposureLaw μ ν I S) {A : Ω → ExposureRows n} (ha : Measurable A) :
    ExposureLaw (μ.prod (innovationLaw E n)) ν (I ∘ Prod.fst) (queryNext S A) := by
  refine hs.extend _ _ (query_measurable (hs.state.comp measurable_fst) (ha.comp measurable_fst)
    measurable_snd.fst measurable_snd.snd)
    (fun o p => queryRebuild (S o) (A o) p.1 p.2) ?_ ?_ ?_
  · exact rebuild_measurable (hs.state.comp measurable_fst) (ha.comp measurable_fst)
      measurable_snd.fst.fst measurable_snd.fst.snd measurable_snd.snd
  · exact hs.valid.mono fun _ h => step_rebuild_law h _
  · filter_upwards [hs.nonzero,measurePreserving_fst.quasiMeasurePreserving.ae hs.valid] with p hy hv
    unfold queryNext queryStep queryRebuild
    split
    · exact ⟨hv,fun _ => rfl⟩
    · rename_i h
      have ha' := (not_or.mp h).2
      have hp := hy.resolve_left (not_or.mp h).1
      exact ⟨exposeQuery_valid hv ha' hp _,exposeQuery_complete hv ha' hp _⟩

/-- Any stored transcript can be replayed on *every* completion of the current block. -/
def Recorded {B : Type*} (μ : Measure Ω) (I : Ω → ι) (S : Ω → ExposureState E n)
    (H : Ω → B) (f : ι → (E →L[ℝ] ExposureRows n) → B) :=
  ∀ᵐ o ∂μ, ∀ X, H o = f (I o) (completeExposure (S o) X)

variable {B C : Type*} {H : Ω → B} {f : ι → (E →L[ℝ] ExposureRows n) → B}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ]
    [MeasurableSpace ι] in
theorem recorded_seed (μ : Measure Ω) (I : Ω → ι) (S : Ω → ExposureState E n) :
    Recorded μ I S I (fun i _ => i) := ae_of_all _ fun _ _ => rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ]
    [MeasurableSpace ι] in
theorem Recorded.post (hh : Recorded μ I S H f) (g : B → C) :
    Recorded μ I S (g ∘ H) (fun i X => g (f i X)) :=
  hh.mono fun _ h X => congrArg g (h X)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ]
    [MeasurableSpace ι] in
theorem Recorded.field (hh : Recorded μ I S H f) (w : B → E)
    (hw : ∀ᵐ o ∂μ, (S o).1 (w (H o)) = 0) :
    Recorded μ I S (fun o => (H o,(S o).2.2 (w (H o))))
      (fun i X => (f i X,X (w (f i X)))) := by
  filter_upwards [hh,hw] with o h h'
  intro X
  rw [← h X,complete_old _ _ h']

omit [IsProbabilityMeasure μ] in
theorem Recorded.axis (hh : Recorded μ I S H f) (hs : ExposureLaw μ ν I S)
    {W : Ω → E} (hw : ∀ᵐ o ∂μ, (S o).1 (W o) = W o) :
    Recorded (μ.prod (sampleLaw (pairLaw (1/4)) n)) (I ∘ Prod.fst) (axisNext S W)
      (H ∘ Prod.fst) f := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ((hs.valid.and hw).and hh)]
    with p h
  intro X
  rw [axisNext,exposeAxis_complete h.1.1 h.1.2]
  exact h.2 _

def transposeAnswer (Z : E →L[ℝ] ExposureRows n) (a : ExposureRows n) :=
  (rowFunctional a).comp Z

omit [IsProbabilityMeasure μ] in
theorem Recorded.query (hh : Recorded μ I S H f) (hs : ExposureLaw μ ν I S)
    (a : B → ExposureRows n) :
    Recorded (μ.prod (innovationLaw E n)) (I ∘ Prod.fst) (queryNext S (a ∘ H))
      (fun p => (H p.1,transposeAnswer (queryNext S (a ∘ H) p).2.2 (a (H p.1))))
      (fun i X => (f i X,transposeAnswer X (a (f i X)))) := by
  filter_upwards [hs.nonzero,measurePreserving_fst.quasiMeasurePreserving.ae (hs.valid.and hh)]
    with p hy h
  intro X
  let b := a (H p.1)
  have he : H p.1 = f (I p.1) (completeExposure (queryNext S (a ∘ H) p) X) := by
    unfold queryNext queryStep
    split
    · exact h.2 _
    · rename_i hn
      rw [exposeQuery_complete h.1 (not_or.mp hn).2 (hy.resolve_left (not_or.mp hn).1)]
      exact h.2 _
  simp only [Function.comp_apply] at he ⊢
  rw [← he]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  change rowDot b _ = rowDot b _
  unfold queryNext queryStep
  split
  · rename_i hn
    exact (redundant_query h.1 hn X x).symm
  · rename_i hn
    have ha := (not_or.mp hn).2
    have hp := hy.resolve_left (not_or.mp hn).1
    exact (redundant_query (exposeQuery_valid h.1 ha hp p.2.2)
      (Or.inr (dropRow_query h.1.2.1 ha).2.2) X x).symm

omit [IsProbabilityMeasure μ] in
theorem Recorded.law [MeasurableSpace B] (hh : Recorded μ I S H f) (hs : ExposureLaw μ ν I S)
    (hm : Measurable (Function.uncurry f)) (hH : Measurable H) :
    μ.map H = (ν.prod (matrixLaw E n)).map (Function.uncurry f) := by
  have h := (show MeasurePreserving (Function.uncurry f) (ν.prod (matrixLaw E n))
      ((ν.prod (matrixLaw E n)).map (Function.uncurry f)) from ⟨hm,rfl⟩).comp hs.joint
  have h' := h.congr (hH.comp measurable_fst) (by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hh] with p hp
    exact (hp p.2).symm)
  rw [← h'.map_eq,← Measure.map_map hH measurable_fst,
    (measurePreserving_fst (μ := μ) (ν := sampleLaw (tokenLaw E) n)).map_eq]

end
end GaussianComparison.Attention.Shortcut
