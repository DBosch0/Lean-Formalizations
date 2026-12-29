import GaussianComparison.Attention.ShortcutSampling

/-! Theorem 6.2. Convergence in probability across changing sample spaces.
The filter uses outer probabilities, so intermediate failure sets need no measurability. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

variable {A : ℕ → Type*} [∀ d, MeasurableSpace (A d)] (P : ∀ d, Measure (A d))
  [∀ d, IsProbabilityMeasure (P d)]

def probable : Filter (Σ d, A d) where
  sets := {s | Tendsto (fun d => (P d).real {w | (⟨d,w⟩ : Σ d, A d) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => measureReal_nonneg) ?_
    exact fun d => measureReal_mono fun _ hw he => hw (h he)
  inter_sets := by
    intro s t hs ht
    change Tendsto (fun d => (P d).real {w | (⟨d,w⟩ : Σ d, A d) ∉ s}) atTop (𝓝 0) at hs
    change Tendsto (fun d => (P d).real {w | (⟨d,w⟩ : Σ d, A d) ∉ t}) atTop (𝓝 0) at ht
    have hg := hs.add ht
    rw [add_zero] at hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun _ => measureReal_nonneg) ?_
    intro d
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro w hw
    exact not_and_or.mp hw

theorem probable_event {p : (Σ d, A d) → Prop} :
    (∀ᶠ w in probable P, p w) ↔
      Tendsto (fun d => (P d).real {w | ¬ p ⟨d,w⟩}) atTop (𝓝 0) := Iff.rfl

theorem probable_index : Tendsto Sigma.fst (probable P) atTop := by
  apply tendsto_atTop.2
  intro n
  rw [probable_event]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with d hd
  simp [hd]

theorem probable_iff {X : Type*} [PseudoMetricSpace X] {f : (Σ d, A d) → X} {x : X} :
    Tendsto f (probable P) (𝓝 x) ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun d => (P d).real {w | ε ≤ dist (f ⟨d,w⟩) x}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simp only [probable_event,not_lt]

theorem probable_simultaneous {ι : Type*} {X : Type*} [TopologicalSpace X]
    {f : ι → (Σ d, A d) → X} {x : ι → X}
    (h : ∀ i, Tendsto (f i) (probable P) (𝓝 (x i))) :
    Tendsto (fun w i => f i w) (probable P) (𝓝 x) :=
  tendsto_pi_nhds.mpr h


theorem probable_pull {B : ℕ → Type*} [∀ d, MeasurableSpace (B d)]
    {Q : ∀ d, Measure (B d)} [∀ d, IsProbabilityMeasure (Q d)]
    {g : ∀ d, A d → B d} (hg : ∀ᶠ d in atTop, MeasurePreserving (g d) (P d) (Q d)) :
    Tendsto (fun w : Σ d, A d => (⟨w.1,g w.1 w.2⟩ : Σ d, B d)) (probable P) (probable Q) := by
  intro s hs
  change Tendsto (fun d => (Q d).real {w | (⟨d,w⟩ : Σ d, B d) ∉ s}) atTop (𝓝 0) at hs
  change Tendsto (fun d => (P d).real {w | (⟨d,g d w⟩ : Σ d, B d) ∉ s}) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hg] with d hd
  let t := {w | (⟨d,w⟩ : Σ d, B d) ∉ s}
  refine (measureReal_mono (s₂ := g d ⁻¹' toMeasurable (Q d) t)
    (Set.preimage_mono (subset_toMeasurable _ t))).trans ?_
  rw [Measure.real,hd.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
    measure_toMeasurable]
  exact le_rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : ℕ → ℕ}

theorem probable_average (hn : Tendsto N atTop atTop) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun w : Σ d, Fin (N d) → Ω => average f w.2)
      (probable (fun d => sampleLaw μ (N d))) (𝓝 (∫ z, f z ∂μ)) := by
  rw [probable_iff]
  intro ε he
  have ht : Tendsto (fun d => (N d:ℝ)*(ε/2)^2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const (by positivity)
  have hg := tendsto_const_nhds (x := Var[f;μ]) |>.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with d hd
  have h := average_tail (ι := Unit) (F := fun _ => f) (fun _ => hf) hd (half_pos he)
    (A := {z | ε ≤ dist (average f z) (∫ z, f z ∂μ)}) (by
      intro z hz hc
      rw [Set.mem_ofPred_eq,Real.dist_eq] at hz
      linarith [hc ()])
  simpa using h


theorem probable_finite {ι : Type*} [Finite ι] {X : Type*} [PseudoMetricSpace X]
    {f : ι → (Σ d, A d) → X} {x : ι → X}
    (h : ∀ i, Tendsto (f i) (probable P) (𝓝 (x i))) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (P d).real {w | ∃ i, ε ≤ dist (f i ⟨d,w⟩) (x i)}) atTop (𝓝 0) := by
  have hall := eventually_all.mpr fun i => Metric.tendsto_nhds.mp (h i) ε he
  rw [probable_event] at hall
  simpa only [not_forall,not_lt] using hall

theorem probable_sample (hn : Tendsto N atTop atTop)
    {z : ∀ d, A d → Fin (N d) → Ω}
    (hz : ∀ᶠ d in atTop, MeasurePreserving (z d) (P d) (sampleLaw μ (N d)))
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun w : Σ d, A d => average f (z w.1 w.2)) (probable P)
      (𝓝 (∫ a, f a ∂μ)) :=
  by
  have h := probable_pull (B := fun d => Fin (N d) → Ω) (Q := fun d => sampleLaw μ (N d))
    (g := z) P hz
  change Tendsto ((fun w : Σ d, Fin (N d) → Ω => average f w.2) ∘
    (fun w : Σ d, A d => (⟨w.1,z w.1 w.2⟩ : Σ d, Fin (N d) → Ω))) _ _
  apply Tendsto.comp _ h
  exact probable_average hn hf
end
end GaussianComparison.Attention.Shortcut
