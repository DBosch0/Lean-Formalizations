import GaussianComparison.Attention.ShortcutExposureLaw

/-! Paper VII, Proposition C.1. A finite adaptive oracle simulator.
A query returns both the transpose action and its forward image. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section
universe u

structure ExposureSim (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (ι B : Type u) where
  Ω : Type u
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  seed : Ω → ι
  state : Ω → ExposureState E n
  output : Ω → B

attribute [local instance] ExposureSim.space ExposureSim.prob

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {ι B C : Type u}
    [MeasurableSpace ι] [MeasurableSpace B] [MeasurableSpace C]

structure SimCorrect (s : ExposureSim E n ι B) (ν : Measure ι)
    (f : ι → (E →L[ℝ] ExposureRows n) → B) : Prop where
  law : ExposureLaw s.μ ν s.seed s.state
  recorded : Recorded s.μ s.seed s.state s.output f
  observed : Measurable s.output
  replay : Measurable (Function.uncurry f)

def startSim (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ)
    (ν : Measure ι) [IsProbabilityMeasure ν] : ExposureSim E n ι ι where
  Ω := ι
  μ := ν
  seed := id
  output := id
  state := fun _ => initialExposure E n

theorem start_correct (ν : Measure ι) [IsProbabilityMeasure ν] :
    SimCorrect (startSim E n ν) ν (fun i _ => i) :=
  ⟨exposure_start ν E n,recorded_seed _ _ _,measurable_id,measurable_fst⟩

variable {s : ExposureSim E n ι B} {ν : Measure ι} {f : ι → (E →L[ℝ] ExposureRows n) → B}

theorem SimCorrect.output_law (h : SimCorrect s ν f) :
    s.μ.map s.output = (ν.prod (matrixLaw E n)).map (Function.uncurry f) :=
  h.recorded.law h.law h.replay h.observed

def postSim (s : ExposureSim E n ι B) (g : B → C) : ExposureSim E n ι C where
  Ω := s.Ω
  μ := s.μ
  state := s.state
  seed := s.seed
  output := g ∘ s.output

theorem SimCorrect.post (h : SimCorrect s ν f) {g : B → C} (hg : Measurable g) :
    SimCorrect (postSim s g) ν (fun i X => g (f i X)) :=
  ⟨h.law,h.recorded.post g,hg.comp h.observed,hg.comp h.replay⟩

def readSim (s : ExposureSim E n ι B) (w : B → E) : ExposureSim E n ι (B × ExposureRows n) where
  Ω := s.Ω
  μ := s.μ
  seed := s.seed
  state := s.state
  output := fun o => (s.output o,(s.state o).2.2 (w (s.output o)))

theorem SimCorrect.read (h : SimCorrect s ν f) {w : B → E} (hm : Measurable w)
    (hw : ∀ᵐ o ∂s.μ, (s.state o).1 (w (s.output o)) = 0) :
    SimCorrect (readSim s w) ν (fun i X => (f i X,X (w (f i X)))) := by
  have hc : Continuous (fun p : (E →L[ℝ] ExposureRows n) × E => p.1 p.2) := by fun_prop
  exact ⟨h.law,h.recorded.field w hw,h.observed.prodMk (hc.measurable.comp
    (h.law.state.snd.snd.prodMk (hm.comp h.observed))),
    h.replay.prodMk (hc.measurable.comp (measurable_snd.prodMk (hm.comp h.replay)))⟩

def axisSim (s : ExposureSim E n ι B) (w : B → E) : ExposureSim E n ι B where
  Ω := s.Ω × ExposureRows n
  μ := s.μ.prod (sampleLaw (pairLaw (1/4)) n)
  seed := s.seed ∘ Prod.fst
  state := axisNext s.state (w ∘ s.output)
  output := s.output ∘ Prod.fst

theorem SimCorrect.axis (h : SimCorrect s ν f) {w : B → E} (hm : Measurable w)
    (hw : ∀ᵐ o ∂s.μ, (s.state o).1 (w (s.output o)) = w (s.output o) ∧ ‖w (s.output o)‖ = 1) :
    SimCorrect (readSim (axisSim s w) w) ν (fun i X => (f i X,X (w (f i X)))) := by
  have ha : SimCorrect (axisSim s w) ν f :=
    ⟨h.law.axis (hm.comp h.observed) hw,h.recorded.axis h.law (hw.mono fun _ t => t.1),
      h.observed.comp measurable_fst,h.replay⟩
  apply ha.read hm
  change ∀ᵐ p ∂s.μ.prod (sampleLaw (pairLaw (1/4)) n), _
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (h.law.valid.and hw)] with p hp
  exact (weight_drop hp.1.1 hp.2.1 hp.2.2).2


def answerVector (L : StrongDual ℝ E) : E := (InnerProductSpace.toDual ℝ E).symm L

omit [MeasurableSpace E] [BorelSpace E] in
theorem answer_inner (L : StrongDual ℝ E) (x : E) : ⟪answerVector L,x⟫_ℝ = L x := by
  rw [← InnerProductSpace.toDual_apply_apply,answerVector,LinearIsometryEquiv.apply_symm_apply]

omit [MeasurableSpace E] [BorelSpace E] in
theorem answer_visible {t : ExposureState E n} (ht : exposed t) (a : ExposureRows n) :
    t.1 (answerVector (transposeAnswer t.2.2 a)) = 0 := by
  apply ext_inner_right ℝ
  intro x
  rw [← ht.1.2,answer_inner,inner_zero_left]
  change rowDot a (t.2.2 (t.1 x)) = 0
  simp [ht.2.2,rowDot]

def dualSim (s : ExposureSim E n ι B) (a : B → ExposureRows n) :
    ExposureSim E n ι (B × StrongDual ℝ E) where
  Ω := s.Ω × E × ExposureRows n
  μ := s.μ.prod (innovationLaw E n)
  seed := s.seed ∘ Prod.fst
  state := queryNext s.state (a ∘ s.output)
  output := fun p => (s.output p.1,
    transposeAnswer (queryNext s.state (a ∘ s.output) p).2.2 (a (s.output p.1)))

private theorem binary_measurable {X Y Z Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace Ω] (f : X → Y → Z)
    (hf : Measurable (fun p : X × Y => f p.1 p.2))
    {x : Ω → X} {y : Ω → Y} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun i => f (x i) (y i)) :=
  hf.comp (hx.prodMk hy)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem transpose_meas {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → E →L[ℝ] ExposureRows n} {A : Ω → ExposureRows n}
    (hz : Measurable Z) (ha : Measurable A) :
    Measurable (fun x => transposeAnswer (Z x) (A x)) := by
  have hc : Continuous (fun p : (E →L[ℝ] ExposureRows n) × ExposureRows n =>
      transposeAnswer p.1 p.2) := by
    have hr := rowFunctional_cont (n := n)
    unfold transposeAnswer
    fun_prop
  exact binary_measurable transposeAnswer hc.measurable hz ha

private theorem dual_output {Ω : Type u} [MeasurableSpace Ω]
    {H : Ω → B} {S : Ω → ExposureState E n} {a : B → ExposureRows n}
    (hh : Measurable H) (hs : Measurable S) (ha : Measurable a) :
    Measurable (fun p : Ω × E × ExposureRows n =>
      (H p.1,transposeAnswer (queryNext S (a ∘ H) p).2.2 (a (H p.1)))) := by
  have ho : Measurable (fun x : Ω × E × ExposureRows n => H x.1) := hh.comp measurable_fst
  have hz : Measurable (queryNext S (a ∘ H)) :=
    query_measurable (hs.comp measurable_fst) (ha.comp ho) measurable_snd.fst measurable_snd.snd
  exact ho.prodMk (transpose_meas hz.snd.snd (ha.comp ho))

private theorem dual_observed (h : SimCorrect s ν f) {a : B → ExposureRows n} (hm : Measurable a) :
    Measurable (dualSim s a).output :=
  dual_output h.observed h.law.state hm

private theorem dual_replay (h : SimCorrect s ν f) {a : B → ExposureRows n} (hm : Measurable a) :
    Measurable (Function.uncurry (fun i X => (f i X,transposeAnswer X (a (f i X))))) :=
  h.replay.prodMk (transpose_meas measurable_snd (hm.comp h.replay))

theorem SimCorrect.dual (h : SimCorrect s ν f) {a : B → ExposureRows n} (hm : Measurable a) :
    SimCorrect (dualSim s a) ν (fun i X => (f i X,transposeAnswer X (a (f i X)))) :=
  ⟨h.law.query (hm.comp h.observed),h.recorded.query h.law a,dual_observed h hm,dual_replay h hm⟩

def querySim (s : ExposureSim E n ι B) (a : B → ExposureRows n) :=
  readSim (dualSim s a) (fun p => answerVector p.2)

def queryReplay (a : B → ExposureRows n) (b : B) (X : E →L[ℝ] ExposureRows n) :=
  ((b,transposeAnswer X (a b)),X (answerVector (transposeAnswer X (a b))))

theorem SimCorrect.query (h : SimCorrect s ν f) {a : B → ExposureRows n} (hm : Measurable a) :
    SimCorrect (querySim s a) ν (fun i X => queryReplay a (f i X) X) := by
  apply (h.dual hm).read (w := fun p => answerVector p.2)
  · exact ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp measurable_snd)
  · filter_upwards [(h.dual hm).law.valid] with o ho
    exact answer_visible ho _

/-- The memory B may store the full transcript and any number of schedules. -/
structure ExposureProgram (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (B : Type u) [MeasurableSpace B] where
  ask : ℕ → B → ExposureRows n
  save : ℕ → (B × StrongDual ℝ E) × ExposureRows n → B
  ask_meas : ∀ k, Measurable (ask k)
  save_meas : ∀ k, Measurable (save k)

def simulate (s : ExposureSim E n ι B) (A : ExposureProgram E n B) : ℕ → ExposureSim E n ι B
  | 0 => s
  | k+1 => postSim (querySim (simulate s A k) (A.ask k)) (A.save k)

def replayExposure (f : ι → (E →L[ℝ] ExposureRows n) → B) (A : ExposureProgram E n B) :
    ℕ → ι → (E →L[ℝ] ExposureRows n) → B
  | 0 => f
  | k+1 => fun i X => A.save k (queryReplay (A.ask k) (replayExposure f A k i X) X)

theorem SimCorrect.iterate (h : SimCorrect s ν f) (A : ExposureProgram E n B) (k : ℕ) :
    SimCorrect (simulate s A k) ν (replayExposure f A k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact (ih.query (A.ask_meas k)).post (A.save_meas k)

theorem adaptive_exposure (h : SimCorrect s ν f) (A : ExposureProgram E n B) (k : ℕ) :
    (simulate s A k).μ.map (simulate s A k).output =
      (ν.prod (matrixLaw E n)).map (Function.uncurry (replayExposure f A k)) :=
  (h.iterate A k).output_law

end
end GaussianComparison.Attention.Shortcut
