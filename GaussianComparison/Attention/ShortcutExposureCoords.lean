import GaussianComparison.Attention.ShortcutSimulator

/-! Proposition C.1. Elimination of the auxiliary ambient directions.
New coordinates are prepended, a fixed reversal of the paper's convention. -/
namespace GaussianComparison.Attention.Shortcut
open Real Module MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n j : ℕ}

def synthesize {G : Type*} [AddCommGroup G] [Module ℝ G] (e : Fin j → G) (p : Fin j → ℝ) :=
  ∑ i, p i • e i

structure ExposureChart (s : ExposureState E n) (e : Fin j → E)
    (Z : Fin j → ExposureRows n) : Prop where
  valid : exposed s
  ortho : Orthonormal ℝ e
  known : ∀ i, s.1 (e i) = 0
  columns : ∀ i, s.2.2 (e i) = Z i
  rank_eq : unseenRank s.1 + j = finrank ℝ E
  expansion : ∀ x, s.2.2 x = synthesize Z (fun i => ⟪e i,x⟫_ℝ)

variable {s : ExposureState E n} {e : Fin j → E} {Z : Fin j → ExposureRows n}

theorem chart_empty (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :
    ExposureChart (initialExposure E n) (Fin.elim0 : Fin 0 → E) Fin.elim0 := by
  refine ⟨initial_exposed,orthonormal_iff_ite.mpr (by intro i; exact Fin.elim0 i),
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,fun x => ?_⟩
  · change finrank ℝ (LinearMap.range (LinearMap.id : E →ₗ[ℝ] E)) + 0 = _
    rw [LinearMap.range_id,finrank_top,add_zero]
  · simp [initialExposure,synthesize]

omit [FiniteDimensional ℝ E] in
theorem synthesize_cons {G : Type*} [AddCommGroup G] [Module ℝ G]
    (v : G) (e : Fin j → G) (r : ℝ) (p : Fin j → ℝ) :
    synthesize (Fin.cons v e) (Fin.cons r p) = r • v+synthesize e p := by
  simp [synthesize,Fin.sum_univ_succ]

theorem ExposureChart.append (h : ExposureChart s e Z)
    {w : E} (hw : s.1 w = w) (hu : ‖w‖ = 1)
    {Q : ExposureRows n →L[ℝ] ExposureRows n} (hQ : RowProj Q) (b : ExposureRows n) :
    ExposureChart (appendExposure s w Q b) (Fin.cons w e) (Fin.cons b Z) := by
  have he (i : Fin j) : ⟪w,e i⟫_ℝ = 0 := by
    have ht := h.valid.1.2 w (e i)
    rw [hw,h.known,inner_zero_right] at ht
    exact ht.symm
  have hf (i : Fin j) : ⟪e i,w⟫_ℝ = 0 := (real_inner_comm _ _).trans (he i)
  refine ⟨append_valid h.valid hw hu hQ b,?_,?_,?_,?_,?_⟩
  · apply orthonormal_iff_ite.mpr
    intro i k
    cases i using Fin.cases <;> cases k using Fin.cases <;>
      simp [he,hf,hu,Ne.symm (Fin.succ_ne_zero _),orthonormal_iff_ite.mp h.ortho]
  · intro i
    cases i using Fin.cases with
    | zero => exact (append_new h.valid hw hu Q b).1
    | succ i => exact (append_old h.valid hw Q b (h.known i)).1
  · intro i
    cases i using Fin.cases with
    | zero => exact (append_new h.valid hw hu Q b).2
    | succ i => exact (append_old h.valid hw Q b (h.known i)).2.trans (h.columns i)
  · change unseenRank (dropWeight s.1 w) + (j+1) = _
    have ht := unseenRank_drop h.valid.1 hw hu
    have hr := h.rank_eq
    omega
  · intro x
    simp [appendExposure,synthesize,h.expansion,Fin.sum_univ_succ,add_comm]

omit [FiniteDimensional ℝ E] in
theorem ExposureChart.forward (h : ExposureChart s e Z) (p : Fin j → ℝ)
    (X : TrainingPairs E n) :
    completeExposure s X (synthesize e p) = synthesize Z p := by
  simp [synthesize,map_sum,complete_old s X (h.known _),h.columns]

omit [FiniteDimensional ℝ E] in
theorem ExposureChart.overlap (h : ExposureChart s e Z) (p r : Fin j → ℝ) :
    ⟪synthesize e p,synthesize e r⟫_ℝ = ∑ i, p i*r i := by
  simp [synthesize,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    orthonormal_iff_ite.mp h.ortho]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def transposeCoords (Z : Fin j → ExposureRows n) (a : ExposureRows n) :=
  fun i => rowDot a (Z i)

theorem ExposureChart.transpose (h : ExposureChart s e Z) (a : ExposureRows n) :
    answerVector (transposeAnswer s.2.2 a) = synthesize e (transposeCoords Z a) := by
  apply ext_inner_right ℝ
  intro x
  rw [answer_inner]
  change rowFunctional a (s.2.2 x) = _
  rw [h.expansion]
  simp only [synthesize,map_sum,map_smul,sum_inner,real_inner_smul_left,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _


theorem ExposureChart.exhausted (h : ExposureChart s e Z) :
    s.1 = 0 ↔ j = finrank ℝ E := by
  have hh : unseenRank s.1 = 0 ↔ s.1 = 0 := by
    rw [unseenRank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
    exact ⟨fun h => ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x,
      fun h => by rw [h]; rfl⟩
  rw [← hh]
  have hr := h.rank_eq
  omega

theorem ExposureChart.axis (h : ExposureChart s e Z) {w : E} (hw : s.1 w = w)
    (hu : ‖w‖ = 1) (b : ExposureRows n) :
    ExposureChart (exposeAxis s w b) (Fin.cons w e) (Fin.cons (s.2.1 b) Z) :=
  h.append hw hu h.valid.2.1 _

theorem ExposureChart.skip (h : ExposureChart s e Z) (a : ExposureRows n)
    (hz : j = finrank ℝ E ∨ s.2.1 a = 0) (y : E) (b : ExposureRows n) :
    queryStep s a y b = s ∧ ∀ X, answerVector (transposeAnswer (completeExposure s X) a) =
      synthesize e (transposeCoords Z a) := by
  have hf := hz.imp_left h.exhausted.mpr
  refine ⟨by simp [queryStep,hf],fun X => ?_⟩
  rw [← h.transpose a]
  apply ext_inner_right ℝ
  intro x
  rw [answer_inner,answer_inner]
  exact redundant_query h.valid hf X x

theorem ExposureChart.reveal (h : ExposureChart s e Z)
    {a : ExposureRows n} (ha : s.2.1 a ≠ 0) {y : E} (hy : s.1 y ≠ 0)
    (b : ExposureRows n) :
    let q := rowDir (s.2.1 a)
    let γ := ‖s.1 y‖/2
    let z := addedColumn s.2.1 q γ b
    let w := weightDir s.1 y
    let t := queryStep s a y b
    ExposureChart t (Fin.cons w e) (Fin.cons z Z) ∧
      t.2.1 = dropRow s.2.1 q ∧
      ∀ X, answerVector (transposeAnswer (completeExposure t X) a) =
        synthesize (Fin.cons w e) (Fin.cons (γ*rowLength (s.2.1 a)) (transposeCoords Z a)) := by
  have hp : s.1 ≠ 0 := fun hz => hy (by rw [hz]; rfl)
  obtain ⟨hw,hu,_⟩ := weightDir_props h.valid.1 hy
  have hq := (row_drop h.valid.2.1 (dropRow_query h.valid.2.1 ha).1 (rowDir_unit ha)).1
  simp only [queryStep,not_or.mpr ⟨hp,ha⟩,ite_false]
  refine ⟨h.append hw hu hq _,rfl,fun X => ?_⟩
  apply ext_inner_right ℝ
  intro x
  rw [answer_inner,synthesize_cons,inner_add_left,real_inner_smul_left,← h.transpose a,answer_inner]
  have ht := exposeQuery_answer h.valid ha hy b X x
  rw [mul_comm (‖s.1 y‖/2*rowLength (s.2.1 a)),add_comm]
  exact ht

variable [MeasurableSpace E] [BorelSpace E]

theorem ExposureChart.fresh (h : ExposureChart s e Z) (hj : j ≠ finrank ℝ E) :
    MeasurePreserving (fun p => (‖s.1 p.1‖/2,p.2)) (innovationLaw E n)
      ((halfChi (finrank ℝ E-j)).prod (sampleLaw (pairLaw (1/4)) n)) ∧
    ∀ᵐ p ∂innovationLaw E n, s.1 p.1 ≠ 0 := by
  have hr := h.rank_eq
  rw [show finrank ℝ E-j = unseenRank s.1 by omega]
  exact ⟨radius_column_law h.valid.1 n,innovation_ae h.valid.1 (mt h.exhausted.mp hj) n⟩


omit [MeasurableSpace E] [BorelSpace E] in
theorem chart_step (h : ExposureChart s e Z) (a : ExposureRows n) {y : E}
    (hy : s.1 = 0 ∨ s.1 y ≠ 0) (b : ExposureRows n) :
    let t := queryStep s a y b
    ∃ (k : ℕ) (d : Fin k → E) (W : Fin k → ExposureRows n),
      ExposureChart t d W ∧
      (∀ X, answerVector (transposeAnswer (completeExposure t X) a) =
        synthesize d (transposeCoords W a)) ∧
      t.2.2 (answerVector (transposeAnswer t.2.2 a)) = synthesize W (transposeCoords W a) := by
  intro t
  have hf {k : ℕ} {d : Fin k → E} {W : Fin k → ExposureRows n} (ht : ExposureChart t d W) :
      t.2.2 (answerVector (transposeAnswer t.2.2 a)) = synthesize W (transposeCoords W a) := by
    rw [ht.transpose,synthesize,map_sum]
    simp only [map_smul,ht.columns,synthesize]
  by_cases hz : j = finrank ℝ E ∨ s.2.1 a = 0
  · have h' := h.skip a hz y b
    have ht : ExposureChart t e Z := by rw [show t = s from h'.1]; exact h
    refine ⟨_,_,_,ht,?_,hf ht⟩
    rw [show t = s from h'.1]
    exact h'.2
  obtain ⟨hj,ha⟩ := not_or.mp hz
  have hw := hy.resolve_left (mt h.exhausted.mp hj)
  obtain ⟨ht,_,hx⟩ := h.reveal ha hw b
  refine ⟨_,_,_,ht,?_,hf ht⟩
  intro X
  rw [hx X]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => exact (query_coordinate h.valid.2.1 ha _ _).symm
  | succ i => rfl

attribute [local instance] ExposureSim.space ExposureSim.prob

def Charted {ι B : Type u} (sim : ExposureSim E n ι B) :=
  ∀ᵐ o ∂sim.μ, ∃ (j : ℕ) (e : Fin j → E) (Z : Fin j → ExposureRows n),
    ExposureChart (sim.state o) e Z

variable {ι B : Type u} [MeasurableSpace ι] [MeasurableSpace B]
    {sim : ExposureSim E n ι B} {ν : Measure ι} {f : ι → (E →L[ℝ] ExposureRows n) → B}

omit [MeasurableSpace E] [BorelSpace E] in
theorem charted_start (ν : Measure ι) [IsProbabilityMeasure ν] :
    Charted (startSim E n ν) :=
  ae_of_all _ fun _ => ⟨_,_,_,chart_empty E n⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [MeasurableSpace B] in
theorem Charted.axis (hs : Charted sim) {w : B → E}
    (hw : ∀ᵐ o ∂sim.μ, (sim.state o).1 (w (sim.output o)) = w (sim.output o) ∧
      ‖w (sim.output o)‖ = 1) :
    Charted (readSim (axisSim sim w) w) := by
  unfold Charted
  change ∀ᵐ p ∂sim.μ.prod (sampleLaw (pairLaw (1/4)) n), _
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (hs.and hw)] with p hp
  obtain ⟨j,e,Z,h⟩ := hp.1
  exact ⟨_,_,_,h.axis hp.2.1 hp.2.2 p.2⟩

theorem Charted.iterate (hs : Charted sim) (h : SimCorrect sim ν f) (A : ExposureProgram E n B)
    (k : ℕ) : Charted (simulate sim A k) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    let t := simulate sim A k
    unfold Charted
    change ∀ᵐ p ∂t.μ.prod (innovationLaw E n), ∃ j e Z,
      ExposureChart (queryNext t.state (A.ask k ∘ t.output) p) (e : Fin j → E) Z
    filter_upwards [(h.iterate A k).law.nonzero,
      measurePreserving_fst.quasiMeasurePreserving.ae ih] with p hy ht
    obtain ⟨j,e,Z,hc⟩ := ht
    obtain ⟨_,_,_,hw,_⟩ := chart_step hc (A.ask k (t.output p.1)) hy p.2.2
    exact ⟨_,_,_,hw⟩

theorem conditional_exposure (hs : Charted sim) (h : SimCorrect sim ν f)
    (A : ExposureProgram E n B) (k : ℕ) :
    Charted (simulate sim A k) ∧
    (simulate sim A k).μ.map (simulate sim A k).output =
      (ν.prod (matrixLaw E n)).map (Function.uncurry (replayExposure f A k)) :=
  ⟨hs.iterate h A k,adaptive_exposure h A k⟩


/-- The coordinate-only transition. The fresh column input already has variance 1/4. -/
def coordinateDraw (Z : Fin j → ExposureRows n)
    (Q : ExposureRows n →L[ℝ] ExposureRows n) (a : ExposureRows n) (p : ℝ × ExposureRows n) :=
  let z := addedColumn Q (rowDir (Q a)) p.1 p.2
  let r := p.1*rowLength (Q a)
  (z,r,synthesize (Fin.cons z Z) (Fin.cons r (transposeCoords Z a)))

def observedDraw (s : ExposureState E n) (a : ExposureRows n) (p : E × ExposureRows n) :=
  let t := queryStep s a p.1 p.2
  let z := t.2.2 (weightDir s.1 p.1)
  (z,rowDot a z,t.2.2 (answerVector (transposeAnswer t.2.2 a)))

theorem ExposureChart.draw (h : ExposureChart s e Z) (hj : j ≠ finrank ℝ E)
    {a : ExposureRows n} (ha : s.2.1 a ≠ 0) :
    (innovationLaw E n).map (observedDraw s a) =
      ((halfChi (finrank ℝ E-j)).prod (sampleLaw (pairLaw (1/4)) n)).map
        (coordinateDraw Z s.2.1 a) := by
  have hm : Measurable (coordinateDraw Z s.2.1 a) := by
    have hc : Continuous (coordinateDraw Z s.2.1 a) := by
      unfold coordinateDraw
      simp only [synthesize_cons]
      unfold addedColumn
      fun_prop
    exact hc.measurable
  obtain ⟨hl,hp⟩ := h.fresh hj
  rw [← hl.map_eq,Measure.map_map hm hl.measurable]
  apply Measure.map_congr
  filter_upwards [hp] with p hy
  let q := rowDir (s.2.1 a)
  let γ := ‖s.1 p.1‖/2
  let z := addedColumn s.2.1 q γ p.2
  let t := queryStep s a p.1 p.2
  let w := weightDir s.1 p.1
  obtain ⟨ht,_,_⟩ := h.reveal ha hy p.2
  have hz : t.2.2 w = z := ht.columns 0
  have ht' : answerVector (transposeAnswer t.2.2 a) =
      synthesize (Fin.cons w e) (Fin.cons (γ*rowLength (s.2.1 a)) (transposeCoords Z a)) := by
    rw [ht.transpose]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => exact query_coordinate h.valid.2.1 ha _ _
    | succ i => rfl
  change (t.2.2 w,rowDot a (t.2.2 w),t.2.2 (answerVector (transposeAnswer t.2.2 a))) =
    (z,γ*rowLength (s.2.1 a),synthesize (Fin.cons z Z)
      (Fin.cons (γ*rowLength (s.2.1 a)) (transposeCoords Z a)))
  rw [hz,show rowDot a z = _ from query_coordinate h.valid.2.1 ha γ p.2,ht']
  have hh (r : Fin (j+1) → ℝ) :
      t.2.2 (synthesize (Fin.cons w e) r) = synthesize (Fin.cons z Z) r := by
    rw [synthesize,synthesize,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact congrArg (fun y => r i • y) (ht.columns i)
  rw [hh]

end
end GaussianComparison.Attention.Shortcut
