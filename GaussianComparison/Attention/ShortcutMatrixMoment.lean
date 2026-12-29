import GaussianComparison.Attention.ShortcutJointLaw

/-! Theorem 6.2. Sixth moments of fields along the reused constant-Gram path. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

def sixthField (x : FieldPair) := (x.1^2+x.2^2)^3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}

def matrixMoment (u v w : E) (r ρ : ℝ) (g : ℕ → ℝ) (t : ℕ)
    (M : E →L[ℝ] ExposureRows n) :=
  average sixthField (matrixField M u (matrixIter M u v w r ρ g t) (g t))

theorem matrixMoment_cont (u v w : E) (r ρ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    Continuous (matrixMoment (n := n) u v w r ρ g t) := by
  have h := matrixIter_cont (n := n) u v w r ρ g t
  unfold matrixMoment average sixthField matrixField
  fun_prop

theorem ArrayPath.moment {t : ℕ} {s : ExposureState E n} {e : Fin (t+3) → E}
    {D : ArrayState n t} {k l : Fin (t+3)} {u v w : E} {r ρ : ℝ} {g : ℕ → ℝ}
    (h : ArrayPath s e D k l u v w r ρ g) (X : TrainingPairs E n) :
    matrixMoment u v w r ρ g t (completeExposure s X) =
      average sixthField (D.field k (g t)) := by
  unfold matrixMoment matrixField
  rw [h.path,← h.pos,h.valid.chart.forward,synthesize_inner h.valid.chart.ortho]
  rfl

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {u v w : ∀ d, F d} {r : ℕ → ℝ} {ρ : ℝ} {g : ℕ → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω} {t : ℕ}
  {S : LimitState μ t}
attribute [local instance] JointLaw.space JointLaw.prob

theorem StateApprox.sixth [IsProbabilityMeasure μ] {I : Type*} {L : Filter I} {n : I → ℕ}
    {z : ∀ i, Fin (n i) → Ω × FieldPair} {D : ∀ i, ArrayState (n i) t}
    (h : StateApprox L z D S) (hl : RowsLLN L (μ.prod (pairLaw (1/4))) z) (b : ℝ) :
    Tendsto (fun i => average sixthField ((D i).field S.pos b)) L
      (𝓝 (∫ x, sixthField (S.base b x.1 + S.p 0 • x.2) ∂μ.prod (pairLaw (1/4)))) := by
  have hf := h.field b
  exact ((((hf.1.powers 2).plus (hf.2.powers 2)).powers 3).mean hl)

theorem JointLaw.transfer (J : JointLaw N u v w r ρ g S)
    (f : ∀ d, (F d →L[ℝ] ExposureRows (N d)) → ℝ) (hf : ∀ᶠ d in atTop, Measurable (f d))
    {b : ℝ} {a : (Σ d, J.A d) → ℝ} (hlim : Tendsto a (probable J.P) (𝓝 b))
    (heq : ∀ d x e, ArrayPath (J.state d x) e (J.D d x) S.pos S.sem (u d) (v d) (w d)
      (r d) ρ g → ∀ X, f d (completeExposure (J.state d x) X) = a ⟨d,x⟩) :
    Tendsto (fun x : Σ d, TrainingPairs (F d) (N d) => f x.1 (colMap x.2))
      (probable (fun d => sampleLaw (tokenLaw (F d)) (N d))) (𝓝 b) := by
  let Q := fun d => sampleLaw (tokenLaw (F d)) (N d)
  let M := fun d => matrixLaw (F d) (N d)
  have hM : ∀ d, MeasurePreserving colMap (Q d) (M d) := fun _ => ⟨colMap_cont.measurable,rfl⟩
  have : ∀ d, IsProbabilityMeasure (M d) := fun d => by
    rw [← (hM d).map_eq]
    exact ⟨by rw [Measure.map_apply (hM d).measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let C := fun d (p : J.A d × TrainingPairs (F d) (N d)) => completeExposure (J.state d p.1) p.2
  have hc : ∀ᶠ d in atTop, MeasurePreserving (C d) ((J.P d).prod (Q d)) (M d) := by
    filter_upwards [J.exposedLaw] with d hd
    exact measurePreserving_snd.comp hd.joint
  have hp := probable_fst J.P Q
  have ht : Tendsto (fun x : Σ d, J.A d × TrainingPairs (F d) (N d) =>
      f x.1 (C x.1 x.2)) (probable (fun d => (J.P d).prod (Q d)))
      (𝓝 b) := by
    apply (hlim.comp hp).congr'
    filter_upwards [hp.eventually J.path] with x hx
    obtain ⟨e,he⟩ := hx
    exact (heq x.1 x.2.1 e he x.2.2).symm
  have hl := probable_push (g := C) hc hf ht
  exact hl.comp (probable_pull Q (g := fun _ => colMap) (Q := M) (Eventually.of_forall hM))

theorem JointLaw.moment [IsProbabilityMeasure μ] (J : JointLaw N u v w r ρ g S)
    (hn : Tendsto N atTop atTop) :
    Tendsto (fun x : Σ d, TrainingPairs (F d) (N d) =>
      matrixMoment (u x.1) (v x.1) (w x.1) (r x.1) ρ g t (colMap x.2))
      (probable (fun d => sampleLaw (tokenLaw (F d)) (N d)))
      (𝓝 (∫ x, sixthField (S.base (g t) x.1 + S.p 0 • x.2) ∂μ.prod (pairLaw (1/4)))) := by
  have hll := sample_rows_lln (P := J.P) (Z := J.Z) hn J.rows
  exact J.transfer (fun d => matrixMoment (u d) (v d) (w d) (r d) ρ g t)
    (Eventually.of_forall fun _ => (matrixMoment_cont _ _ _ _ _ _ _).measurable)
    (J.approx.sixth hll (g t)) (fun _ _ _ h X => h.moment X)


theorem gaussian_matrix_sixth (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    (a b : ℝ) (ha : a ≠ 0) {l r₀ α : ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 l))
    (hr : Tendsto r atTop (𝓝 r₀)) (hα : 0 < α) (hn : Tendsto N atTop atTop)
    (hrat : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ρ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in probable (fun d => sampleLaw (tokenLaw (F d)) (N d)),
      matrixMoment (e x.1 0) (e x.1 1) (synthesize (e x.1) ![a,b,c x.1])
        (r x.1) ρ g k (colMap x.2) ≤ B^2 := by
  have h : (limitRun a b l r₀ ρ α ha hα g k).Coupled N
      (fun d => e d 0) (fun d => e d 1) (fun d => synthesize (e d) ![a,b,c d]) r ρ g := by
    induction k with
    | zero => exact ⟨jointStart N e he a b l ha hc r ρ g⟩
    | succ k ih =>
      rw [limitRun]
      exact ih.next hd hn hr hα hrat
  generalize limitRun a b l r₀ ρ α ha hα g k = R at h
  let := R.measurable
  let := R.topology
  let := R.prob
  obtain ⟨J⟩ := h
  have aux {I : Type} {L : Filter I} {f : I → ℝ} {m : ℝ} (hx : Tendsto f L (𝓝 m)) :
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in L, f x ≤ B^2 :=
    ⟨|m|+1,by positivity,hx.eventually (ge_mem_nhds (by nlinarith [le_abs_self m,abs_nonneg m]))⟩
  exact aux (J.moment hn)

end
end GaussianComparison.Attention.Shortcut
