import GaussianComparison.Attention.ShortcutExposureRank

/-! Paper VII, Proposition C.1. A state stores the unseen projections P,Q
and the already revealed map Z in ambient coordinates. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

abbrev ExposureState (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :=
  (E →L[ℝ] E) × (ExposureRows n →L[ℝ] ExposureRows n) × (E →L[ℝ] ExposureRows n)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def exposed (s : ExposureState E n) : Prop :=
  WeightProj s.1 ∧ RowProj s.2.1 ∧ ∀ x, s.2.2 (s.1 x) = 0

def initialExposure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    ExposureState E n := (ContinuousLinearMap.id ℝ _,ContinuousLinearMap.id ℝ _,0)

def completeExposure (s : ExposureState E n) (X : TrainingPairs E n) :=
  s.2.2 + unseen s.1 s.2.1 X

def appendExposure (s : ExposureState E n) (w : E)
    (Q : ExposureRows n →L[ℝ] ExposureRows n) (z : ExposureRows n) : ExposureState E n :=
  (dropWeight s.1 w,Q,s.2.2+(innerSL ℝ w).smulRight z)

def exposeAxis (s : ExposureState E n) (w : E) (b : ExposureRows n) :=
  appendExposure s w s.2.1 (s.2.1 b)

def exposeQuery (s : ExposureState E n) (a : ExposureRows n) (y : E) (b : ExposureRows n) :=
  let q := rowDir (s.2.1 a)
  appendExposure s (weightDir s.1 y) (dropRow s.2.1 q)
    (addedColumn s.2.1 q (‖s.1 y‖/2) b)

theorem initial_exposed : exposed (initialExposure E n) :=
  ⟨⟨fun _ => rfl,fun _ _ => rfl⟩,⟨fun _ => rfl,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem initial_complete (X : TrainingPairs E n) :
    completeExposure (initialExposure E n) X = colMap X := by
  rw [completeExposure,initialExposure]
  exact zero_add _

variable {s : ExposureState E n} {w y : E} {a : ExposureRows n}

theorem append_valid (hs : exposed s) (hw : s.1 w = w) (hu : ‖w‖ = 1)
    {Q : ExposureRows n →L[ℝ] ExposureRows n} (hQ : RowProj Q) (z : ExposureRows n) :
    exposed (appendExposure s w Q z) := by
  have hd := weight_drop hs.1 hw hu
  refine ⟨hd.1,hQ,fun x => ?_⟩
  have hz : ⟪w,dropWeight s.1 w x⟫_ℝ = 0 := by rw [hd.1.2,hd.2,inner_zero_left]
  have he : s.2.2 w = 0 := hw ▸ hs.2.2 w
  simp only [appendExposure,add_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,hz,
    zero_smul,add_zero]
  simp [dropWeight_apply,hs.2.2,he]

theorem append_old (hs : exposed s) (hw : s.1 w = w)
    (Q : ExposureRows n →L[ℝ] ExposureRows n) (z : ExposureRows n)
    {x : E} (hx : s.1 x = 0) :
    (appendExposure s w Q z).1 x = 0 ∧ (appendExposure s w Q z).2.2 x = s.2.2 x := by
  have ho : ⟪w,x⟫_ℝ = 0 := by
    have h := hs.1.2 w x
    rw [hx,hw,inner_zero_right] at h
    exact h.symm
  simp [appendExposure,dropWeight_apply,hx,ho]

theorem append_new (hs : exposed s) (hw : s.1 w = w) (hu : ‖w‖ = 1)
    (Q : ExposureRows n →L[ℝ] ExposureRows n) (z : ExposureRows n) :
    (appendExposure s w Q z).1 w = 0 ∧ (appendExposure s w Q z).2.2 w = z := by
  have he : s.2.2 w = 0 := hw ▸ hs.2.2 w
  simp [appendExposure,(weight_drop hs.1 hw hu).2,he,hu]

theorem complete_old (s : ExposureState E n) (X : TrainingPairs E n)
    {x : E} (hx : s.1 x = 0) : completeExposure s X x = s.2.2 x := by
  simp [completeExposure,unseen,hx]

theorem exposeAxis_complete (hs : exposed s) (hw : s.1 w = w) (b : ExposureRows n)
    (X : TrainingPairs E n) :
    completeExposure (exposeAxis s w b) X = completeExposure s (injectDesign w b X) := by
  simp only [completeExposure,exposeAxis,appendExposure,initial_block hs.1 hw,add_assoc]

theorem exposeQuery_valid (hs : exposed s) (ha : s.2.1 a ≠ 0) (hy : s.1 y ≠ 0)
    (b : ExposureRows n) : exposed (exposeQuery s a y b) := by
  obtain ⟨hw,hu,_⟩ := weightDir_props hs.1 hy
  exact append_valid hs hw hu (row_drop hs.2.1 (dropRow_query hs.2.1 ha).1 (rowDir_unit ha)).1 _

theorem exposeQuery_complete (hs : exposed s) (ha : s.2.1 a ≠ 0) (hy : s.1 y ≠ 0)
    (b : ExposureRows n) (X : TrainingPairs E n) :
    completeExposure (exposeQuery s a y b) X =
      completeExposure s (reconstruct s.1 (rowDir (s.2.1 a)) y b X) := by
  obtain ⟨hw,_,he⟩ := weightDir_props hs.1 hy
  simp only [completeExposure,exposeQuery,appendExposure,reconstruct,
    expose_block hs.1 (dropRow_query hs.2.1 ha).1 hw he,add_assoc]

theorem exposeQuery_answer (hs : exposed s) (ha : s.2.1 a ≠ 0) (hy : s.1 y ≠ 0)
    (b : ExposureRows n) (X : TrainingPairs E n) (x : E) :
    rowDot a (completeExposure (exposeQuery s a y b) X x) =
    rowDot a (s.2.2 x) + ⟪weightDir s.1 y,x⟫_ℝ * (‖s.1 y‖/2*rowLength (s.2.1 a)) := by
  have hq := dropRow_query hs.2.1 ha
  have hd := (exposeQuery_valid hs ha hy b).2.1
  rw [completeExposure,add_apply,rowDot_add,column_query_zero hd hq.2.2,add_zero]
  simp only [exposeQuery,appendExposure,add_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,rowDot_add,rowDot_scale,query_coordinate hs.2.1 ha]


open scoped Classical in
def queryStep (s : ExposureState E n) (a : ExposureRows n) (y : E) (b : ExposureRows n) :=
  if s.1 = 0 ∨ s.2.1 a = 0 then s else exposeQuery s a y b

open scoped Classical in
def queryRebuild (s : ExposureState E n) (a : ExposureRows n) (y : E) (b : ExposureRows n)
    (X : TrainingPairs E n) :=
  if s.1 = 0 ∨ s.2.1 a = 0 then X else reconstruct s.1 (rowDir (s.2.1 a)) y b X

theorem redundant_query (hs : exposed s) (ha : s.1 = 0 ∨ s.2.1 a = 0)
    (X : TrainingPairs E n) (x : E) :
    rowDot a (completeExposure s X x) = rowDot a (s.2.2 x) := by
  rcases ha with h|h
  · rw [complete_old s X (by rw [h]; rfl : s.1 x = 0)]
  · rw [completeExposure,add_apply,rowDot_add,column_query_zero hs.2.1 h,add_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem step_rebuild_law (hs : exposed s) (a : ExposureRows n) :
    MeasurePreserving (fun p => queryRebuild s a p.1.1 p.1.2 p.2)
      ((innovationLaw E n).prod (sampleLaw (tokenLaw E) n)) (sampleLaw (tokenLaw E) n) := by
  classical
  by_cases h : s.1 = 0 ∨ s.2.1 a = 0
  · simp only [queryRebuild,h,ite_true]
    exact measurePreserving_snd
  · simp only [queryRebuild,h,ite_false]
    exact reconstruct_law hs.1 (not_or.mp h).1 (rowDir_unit (not_or.mp h).2)

theorem step_rebuild_ae (hs : exposed s) (a : ExposureRows n) :
    ∀ᵐ p ∂innovationLaw E n, exposed (queryStep s a p.1 p.2) ∧
      ∀ X, completeExposure (queryStep s a p.1 p.2) X =
        completeExposure s (queryRebuild s a p.1 p.2 X) := by
  classical
  by_cases h : s.1 = 0 ∨ s.2.1 a = 0
  · simp only [queryStep,queryRebuild,h,ite_true]
    exact ae_of_all _ fun _ => ⟨hs,fun _ => trivial⟩
  simp only [queryStep,queryRebuild,h,ite_false]
  obtain ⟨hp,ha⟩ := not_or.mp h
  filter_upwards [innovation_ae hs.1 hp n] with p hy
  exact ⟨exposeQuery_valid hs ha hy _,exposeQuery_complete hs ha hy _⟩



variable {Ω : Type*} [MeasurableSpace Ω] {S : Ω → ExposureState E n} {A B : Ω → ExposureRows n}
    {Y : Ω → E} {T : Ω → TrainingPairs E n}

theorem complete_measurable (hs : Measurable S) (ht : Measurable T) :
    Measurable (fun x => completeExposure (S x) (T x)) := by
  exact hs.snd.snd.add (unseen_cont.measurable.comp (hs.fst.prodMk (hs.snd.fst.prodMk ht)))

@[fun_prop] private theorem smulRight_measurable
    {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {f : Ω → (G →L[ℝ] ℝ)} {g : Ω → H} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => (f x).smulRight (g x)) := by
  change Measurable (fun x => ContinuousLinearMap.smulRightL ℝ ℝ ℝ G H (f x) (g x))
  fun_prop

theorem axis_measurable (hs : Measurable S) (hy : Measurable Y) (hb : Measurable B) :
    Measurable (fun x => exposeAxis (S x) (Y x) (B x)) := by
  unfold exposeAxis appendExposure dropWeight
  fun_prop

theorem rowDir_measurable (ha : Measurable A) : Measurable (fun x => rowDir (A x)) := by
  unfold rowDir rowLength rowMass
  fun_prop

theorem query_measurable (hs : Measurable S) (ha : Measurable A) (hy : Measurable Y) (hb : Measurable B) :
    Measurable (fun x => queryStep (S x) (A x) (Y x) (B x)) := by
  have hq : Measurable (fun x => (S x).2.1 (A x)) := by fun_prop
  have hd := rowDir_measurable hq
  have hf : Measurable (fun x => rowFunctional (rowDir ((S x).2.1 (A x)))) := rowFunctional_cont.measurable.comp hd
  unfold queryStep
  apply Measurable.ite ((measurableSet_eq_fun hs.fst measurable_const).union
    (measurableSet_eq_fun hq measurable_const)) hs
  have hw : Measurable (fun x => weightDir (S x).1 (Y x)) := by unfold weightDir; fun_prop
  have hi : Measurable (fun x => innerSL ℝ (weightDir (S x).1 (Y x))) := (innerSL ℝ (E := E)).continuous.measurable.comp hw
  have hr := hs.snd.fst.sub (smulRight_measurable hf hd)
  have hg : Measurable (fun x => ‖(S x).1 (Y x)‖/2) := by fun_prop
  have hc : Continuous (fun p : (ExposureRows n →L[ℝ] ExposureRows n) × ExposureRows n => p.1 p.2) := by fun_prop
  have hz := (hg.smul hd).add (hc.measurable.comp (hr.prodMk hb))
  exact (hs.fst.sub (smulRight_measurable hi hw)).prodMk
    (hr.prodMk (hs.snd.snd.add (smulRight_measurable hi hz)))

theorem rebuild_measurable (hs : Measurable S) (ha : Measurable A) (hy : Measurable Y)
    (hb : Measurable B) (ht : Measurable T) :
    Measurable (fun x => queryRebuild (S x) (A x) (Y x) (B x) (T x)) := by
  have hq : Measurable (fun x => (S x).2.1 (A x)) := by fun_prop
  have hd := rowDir_measurable hq
  unfold queryRebuild
  apply Measurable.ite ((measurableSet_eq_fun hs.fst measurable_const).union
    (measurableSet_eq_fun hq measurable_const)) ht
  unfold reconstruct refreshRows liftRows alongRows injectDesign injectPair injectField transversePart weightDir
  fun_prop

end
end GaussianComparison.Attention.Shortcut
