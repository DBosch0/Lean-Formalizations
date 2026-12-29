import GaussianComparison.Attention.ShortcutMatrixQuery

/-! Theorem 6.2. A common probability space for the coordinate and matrix inductions. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {u v w : ∀ d, F d} {r : ℕ → ℝ} {ρ : ℝ} {g : ℕ → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω} {t : ℕ}
  {S : LimitState μ t}

structure JointLaw (N : ℕ → ℕ) (u v w : ∀ d, F d) (r : ℕ → ℝ) (ρ : ℝ) (g : ℕ → ℝ)
    (S : LimitState μ t) where
  A : ℕ → Type
  [space : ∀ d, MeasurableSpace (A d)]
  P : ∀ d, Measure (A d)
  [prob : ∀ d, IsProbabilityMeasure (P d)]
  state : ∀ d, A d → ExposureState (F d) (N d)
  Z : ∀ d, A d → Fin (N d) → Ω × FieldPair
  D : ∀ d, A d → ArrayState (N d) t
  exposedLaw : ∀ᶠ d in atTop, ExposureLaw (P d) (Measure.dirac ()) (fun _ => ()) (state d)
  rows : ∀ᶠ d in atTop, MeasurePreserving (Z d) (P d)
    (sampleLaw (μ.prod (pairLaw (1/4))) (N d))
  approx : StateApprox (probable P) (n := fun x => N x.1) (fun x => Z x.1 x.2)
    (fun x => D x.1 x.2) S
  path : ∀ᶠ x in probable P, ∃ e, ArrayPath (state x.1 x.2) e (D x.1 x.2) S.pos S.sem
    (u x.1) (v x.1) (w x.1) (r x.1) ρ g

attribute [local instance] JointLaw.space JointLaw.prob

def jointStart (N : ℕ → ℕ) (e : ∀ d, Fin 3 → F d)
    (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d)) (a b l : ℝ) (ha : a ≠ 0)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 l)) (r : ℕ → ℝ) (ρ : ℝ) (g : ℕ → ℝ) :
    JointLaw N (fun d => e d 0) (fun d => e d 1) (fun d => synthesize (e d) ![a,b,c d])
      r ρ g (startLimit a b l ha) where
  A d := firstSpace (N d)
  P d := firstLaw (N d)
  state d x := exposeThree (e d) (firstRows x)
  Z _ := firstRows
  D d x := startArray a b (c d) (firstRows x)
  exposedLaw := he.mono fun _ hd => three_law hd _
  rows := Eventually.of_forall fun _ => firstRows_law _
  approx := start_approx ha (a := fun x : Σ d, firstSpace (N d) => c x.1) (hc.comp (probable_index _)) _
  path := ((probable_index _).eventually he).mono fun x hx =>
    ⟨e x.1,arrayPath_start hx (firstRows x.2) _ _ _ _ _ _⟩

theorem JointLaw.limit (J : JointLaw N u v w r ρ g S) :
    Tendsto (fun x : Σ d, TrainingPairs (F d) (N d) =>
      matrixValues (u x.1) (v x.1) (w x.1) (r x.1) ρ g t (colMap x.2))
      (probable (fun d => sampleLaw (tokenLaw (F d)) (N d))) (𝓝 S.overlaps) := by
  let Q := fun d => sampleLaw (tokenLaw (F d)) (N d)
  let M := fun d => matrixLaw (F d) (N d)
  have hM : ∀ d, MeasurePreserving colMap (Q d) (M d) := fun _ => ⟨colMap_cont.measurable,rfl⟩
  have : ∀ d, IsProbabilityMeasure (M d) := fun d => by
    rw [← (hM d).map_eq]
    exact ⟨by rw [Measure.map_apply (hM d).measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let f := fun d => matrixValues (n := N d) (u d) (v d) (w d) (r d) ρ g t
  let C := fun d (p : J.A d × TrainingPairs (F d) (N d)) => completeExposure (J.state d p.1) p.2
  have hc : ∀ᶠ d in atTop, MeasurePreserving (C d) ((J.P d).prod (Q d)) (M d) := by
    filter_upwards [J.exposedLaw] with d hd
    exact measurePreserving_snd.comp hd.joint
  have hp := probable_fst J.P Q
  have ht : Tendsto (fun x : Σ d, J.A d × TrainingPairs (F d) (N d) =>
      f x.1 (C x.1 x.2)) (probable (fun d => (J.P d).prod (Q d))) (𝓝 S.overlaps) := by
    apply (J.approx.overlaps.comp hp).congr'
    filter_upwards [hp.eventually J.path] with x hx
    obtain ⟨e,he⟩ := hx
    exact (he.observe x.2.2).symm
  have hf : ∀ᶠ d in atTop, Measurable (f d) :=
    Eventually.of_forall fun d => (matrixValues_cont _ _ _ _ _ _ _).measurable
  have hl := probable_push (g := C) hc hf ht
  exact hl.comp (probable_pull Q (g := fun _ => colMap) (Q := M) (Eventually.of_forall hM))


abbrev JointLaw.fresh (J : JointLaw N u v w r ρ g S) (d : ℕ) :=
  (J.P d).prod (innovationLaw (F d) (N d))

def JointLaw.rad (J : JointLaw N u v w r ρ g S) (d : ℕ)
    (p : J.A d × F d × ExposureRows (N d)) := ‖(J.state d p.1).1 p.2.1‖/2

theorem JointLaw.radius (J : JointLaw N u v w r ρ g S)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) {α : ℝ} (hα : 0 < α)
    (hrat : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    Tendsto (fun x : Σ d, J.A d × F d × ExposureRows (N d) =>
      J.rad x.1 x.2 / √(N x.1:ℝ)) (probable J.fresh) (𝓝 (1/2/√α)) := by
  refine conditional_chi (P := J.P) (Q := fun d => innovationLaw (F d) (N d))
    (γ := J.rad) (t+3) hα hrat ?_ ?_
  · filter_upwards [J.exposedLaw] with d he
    have hm := he.state
    unfold JointLaw.rad
    fun_prop
  · filter_upwards [J.path,(probable_index J.P).eventually hd] with x hx hx'
    obtain ⟨e,he⟩ := hx
    have hr := he.valid.chart.rank_eq
    change finrank ℝ (F x.1) = x.1 at hx'
    have h : x.1-(t+3) = unseenRank (J.state x.1 x.2).1 := by omega
    rw [h]
    exact (innovation_radius_law he.valid.chart.valid.1).comp measurePreserving_fst

def JointLaw.newRows (J : JointLaw N u v w r ρ g S) (d : ℕ)
    (p : J.A d × F d × ExposureRows (N d)) (i : Fin (N d)) := (J.Z d p.1 i,p.2.2 i)

theorem JointLaw.rowExtension [IsProbabilityMeasure μ] (J : JointLaw N u v w r ρ g S) :
    ∀ᶠ d in atTop, MeasurePreserving (J.newRows d) (J.fresh d)
      (sampleLaw ((μ.prod (pairLaw (1/4))).prod (pairLaw (1/4))) (N d)) := by
  filter_upwards [J.rows] with d hd
  exact (zip_samples _ _ _).comp (hd.prod measurePreserving_snd)


def JointLaw.updated (J : JointLaw N u v w r ρ g S) (d : ℕ)
    (p : J.A d × F d × ExposureRows (N d)) :=
  (J.D d p.1).advance S.pos (r d) (g t) ρ (J.rad d p/√(N d:ℝ)) p.2.2

def JointLaw.uncover (J : JointLaw N u v w r ρ g S) (d : ℕ) :=
  queryNext (J.state d) (historyQuery (u d) (v d) (w d) (r d) ρ g t ∘ J.state d)

variable [IsProbabilityMeasure μ] [OpensMeasurableSpace Ω]

theorem StateApprox.success {I : Type*} {L : Filter I} {n : I → ℕ}
    {z : ∀ i, Fin (n i) → Ω × FieldPair} {D : ∀ i, ArrayState (n i) t}
    (h : StateApprox L z D S) (hl : RowsLLN L (μ.prod (pairLaw (1/4))) z)
    {a : I → ℝ} {r₀ : ℝ} (hr : Tendsto a L (𝓝 r₀)) (b : ℝ) :
    ∀ᶠ i in L, (D i).resid S.pos (a i) b ≠ 0 := by
  have hp := ((h.query hr b).residual h.scores hl).nonzero (S.positive r₀ b) hl
  simpa only [ArrayState.resid] using hp

theorem JointLaw.scoreSuccess (J : JointLaw N u v w r ρ g S) (hn : Tendsto N atTop atTop)
    {r₀ : ℝ} (hr : Tendsto r atTop (𝓝 r₀)) :
    ∀ᶠ x in probable J.P, (J.D x.1 x.2).resid S.pos (r x.1) (g t) ≠ 0 := by
  have hl := sample_rows_lln (P := J.P) (Z := J.Z) hn J.rows
  exact J.approx.success hl (a := fun x => r x.1) (hr.comp (probable_index J.P)) (g t)

theorem JointLaw.good (J : JointLaw N u v w r ρ g S)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hn : Tendsto N atTop atTop)
    {r₀ : ℝ} (hr : Tendsto r atTop (𝓝 r₀)) :
    ∀ᶠ x in probable J.fresh, ∃ e, ArrayPath (J.uncover x.1 x.2) e (J.updated x.1 x.2)
      S.pos.succ S.sem.succ (u x.1) (v x.1) (w x.1) (r x.1) ρ g := by
  have hp := probable_fst J.P (fun d => innovationLaw (F d) (N d))
  have hz : ∀ᶠ x in probable J.fresh, (J.state x.1 x.2.1).1 = 0 ∨
      (J.state x.1 x.2.1).1 x.2.2.1 ≠ 0 := by
    apply probable_ae
    filter_upwards [J.exposedLaw] with d he using he.nonzero
  filter_upwards [hp.eventually J.path,hp.eventually (J.scoreSuccess hn hr),hz,
    (probable_index J.fresh).eventually hd,(probable_index J.fresh).eventually
      (eventually_gt_atTop (t+3)),(probable_index J.fresh).eventually
      (hn.eventually (eventually_gt_atTop 0))] with x hx hq hy hf hg hn'
  obtain ⟨e,he⟩ := hx
  change finrank ℝ (F x.1) = x.1 at hf
  change t+3 < x.1 at hg
  have hnz : (J.state x.1 x.2.1).1 ≠ 0 := fun h =>
    hg.ne ((he.valid.chart.exhausted.mp h).trans hf)
  refine ⟨Fin.cons (weightDir (J.state x.1 x.2.1).1 x.2.2.1) e,?_⟩
  simp only [JointLaw.uncover,queryNext,Function.comp_apply]
  have heq : historyQuery (u x.1) (v x.1) (w x.1) (r x.1) ρ g t (J.state x.1 x.2.1) =
      (J.D x.1 x.2.1).query S.pos (r x.1) (g t) := he.history
  rw [heq]
  exact he.step hn' hq (hy.resolve_left hnz) x.2.2.2



theorem JointLaw.approxNext (J : JointLaw N u v w r ρ g S)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hn : Tendsto N atTop atTop)
    {r₀ α : ℝ} (hr : Tendsto r atTop (𝓝 r₀)) (hα : 0 < α)
    (hrat : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    StateApprox (probable J.fresh) (n := fun x => N x.1) (fun x => J.newRows x.1 x.2)
      (fun x => J.updated x.1 x.2) (S.advance r₀ (g t) ρ (1/2/√α) (by positivity)) := by
    have hp := probable_fst J.P (fun d => innovationLaw (F d) (N d))
    have h := J.approx.pull hp
    have hprev := sample_rows_lln (P := J.P) (Z := J.Z) hn J.rows
    have hll := fun f hf => (hprev f hf).comp hp
    have hl := sample_rows_lln (P := J.fresh) (Z := J.newRows) hn J.rowExtension
    have hc := J.radius hd hα hrat
    unfold JointLaw.newRows at hl ⊢
    unfold JointLaw.fresh at hl hc ⊢
    simp only [Function.comp_def] at hll h
    have hr' := hr.comp (probable_index J.fresh)
    unfold JointLaw.fresh at hr'
    simp only [Function.comp_def] at hr'
    unfold JointLaw.updated
    refine StateApprox.advance (L := probable J.fresh) (S := S) (r₀ := r₀) (d := 1/2/√α)
      (n := fun x : Σ d, J.A d × F d × ExposureRows (N d) => N x.1)
      (z := fun x => J.Z x.1 x.2.1) (X := fun x => J.D x.1 x.2.1)
      (r := fun x => r x.1) (c := fun x => J.rad x.1 x.2 / √(N x.1:ℝ))
      ?_ ?_ ?_ (by positivity) (g t) ρ ?_ (fun x => x.2.2.2) ?_
    · exact h
    · exact hr'
    · exact hc
    · exact hll
    · exact hl

def JointLaw.advance (J : JointLaw N u v w r ρ g S)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hn : Tendsto N atTop atTop)
    {r₀ α : ℝ} (hr : Tendsto r atTop (𝓝 r₀)) (hα : 0 < α)
    (hrat : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    JointLaw N u v w r ρ g (S.advance r₀ (g t) ρ (1/2/√α) (by positivity)) where
  A d := J.A d × F d × ExposureRows (N d)
  P := J.fresh
  state := J.uncover
  Z := J.newRows
  D := J.updated
  exposedLaw := by
    filter_upwards [J.exposedLaw] with d he
    exact he.query ((historyQuery_meas (u d) (v d) (w d) (r d) ρ g t).comp he.state)
  rows := J.rowExtension
  approx := J.approxNext hd hn hr hα hrat
  path := J.good hd hn hr


def LimitRun.Coupled (R : LimitRun t) (N : ℕ → ℕ) (u v w : ∀ d, F d)
    (r : ℕ → ℝ) (ρ : ℝ) (g : ℕ → ℝ) :=
  letI := R.measurable
  letI := R.topology
  Nonempty (JointLaw N u v w r ρ g R.state)

theorem LimitRun.Coupled.next {R : LimitRun t} (h : R.Coupled N u v w r ρ g)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hn : Tendsto N atTop atTop)
    {r₀ α : ℝ} (hr : Tendsto r atTop (𝓝 r₀)) (hα : 0 < α)
    (hrat : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    (R.next r₀ (g t) ρ (1/2/√α) (by positivity)).Coupled N u v w r ρ g := by
  let := R.measurable
  let := R.topology
  let := R.opens
  let := R.prob
  obtain ⟨J⟩ := h
  exact ⟨J.advance hd hn hr hα hrat⟩

theorem gaussian_matrix_limit (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    (a b : ℝ) (ha : a ≠ 0) {l r₀ α : ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 l))
    (hr : Tendsto r atTop (𝓝 r₀)) (hα : 0 < α) (hn : Tendsto N atTop atTop)
    (hrat : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ρ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun x : Σ d, TrainingPairs (F d) (N d) =>
      matrixValues (e x.1 0) (e x.1 1) (synthesize (e x.1) ![a,b,c x.1])
        (r x.1) ρ g k (colMap x.2))
      (probable (fun d => sampleLaw (tokenLaw (F d)) (N d)))
      (𝓝 (limitRun a b l r₀ ρ α ha hα g k).values) := by
  have h : (limitRun a b l r₀ ρ α ha hα g k).Coupled N
      (fun d => e d 0) (fun d => e d 1) (fun d => synthesize (e d) ![a,b,c d]) r ρ g := by
    induction k with
    | zero => exact ⟨jointStart N e he a b l ha hc r ρ g⟩
    | succ k ih =>
      rw [limitRun]
      exact ih.next hd hn hr hα hrat
  generalize limitRun a b l r₀ ρ α ha hα g k = R at h ⊢
  let := R.measurable
  let := R.topology
  obtain ⟨J⟩ := h
  exact J.limit

end
end GaussianComparison.Attention.Shortcut
