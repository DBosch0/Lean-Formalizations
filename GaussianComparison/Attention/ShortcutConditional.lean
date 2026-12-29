import GaussianComparison.Attention.ShortcutChartStep

/-! Conditional convergence in probability for the adaptive exposure construction. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
noncomputable section

theorem conditional_tail {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {μ : Measure Ω} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : Ω → Prop) {s : Set (Ω × B)} (hs : MeasurableSet s) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x, p x → ν.real {b | (x,b) ∈ s} ≤ δ) :
    (μ.prod ν).real s ≤ μ.real {x | ¬ p x} + δ := by
  let bad := toMeasurable μ {x | ¬ p x}
  have hb : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hm : μ.real bad = μ.real {x | ¬ p x} := by
    rw [Measure.real,Measure.real,measure_toMeasurable]
  let u := bad ×ˢ (Set.univ : Set B)
  have hu : MeasurableSet u := hb.prod MeasurableSet.univ
  refine (measureReal_mono (s₂ := u ∪ (s \ u)) (by grind)).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · simp [u,measureReal_prod_prod,hm]
  · rw [Measure.real,Measure.prod_apply (hs.diff hu)]
    apply (ENNReal.toReal_le_of_le_ofReal hd)
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal δ) ?_).trans (by simp)
    intro x
    by_cases hx : x ∈ bad
    · have he : Prod.mk x ⁻¹' (s \ u) = ∅ := by ext; simp [u,hx]
      simp [he]
    have hp : p x := by
      by_contra hn
      exact hx (subset_toMeasurable μ {x | ¬ p x} hn)
    exact (measure_mono (Set.preimage_mono Set.sdiff_subset)).trans
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd).mpr (h x hp))

variable {A B : ℕ → Type*} [∀ d, MeasurableSpace (A d)] [∀ d, MeasurableSpace (B d)]
  {P : ∀ d, Measure (A d)} {Q : ∀ d, Measure (B d)}
  [∀ d, IsProbabilityMeasure (P d)] [∀ d, IsProbabilityMeasure (Q d)]

theorem probable_ae {p : (Σ d, A d) → Prop}
    (h : ∀ᶠ d in atTop, ∀ᵐ w ∂P d, p ⟨d,w⟩) : ∀ᶠ w in probable P, p w := by
  rw [probable_event]
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with d hd
  rw [Measure.real,ae_iff.mp hd,ENNReal.toReal_zero]

theorem probable_fst (P : ∀ d, Measure (A d)) (Q : ∀ d, Measure (B d))
    [∀ d, IsProbabilityMeasure (P d)] [∀ d, IsProbabilityMeasure (Q d)] :
    Tendsto (fun w : Σ d, A d × B d => (⟨w.1,w.2.1⟩ : Σ d, A d))
      (probable (fun d => (P d).prod (Q d))) (probable P) :=
  probable_pull (g := fun _ => Prod.fst) _ (Eventually.of_forall fun _ => measurePreserving_fst)

theorem conditional_chi {α : ℝ} {N : ℕ → ℕ} (j : ℕ) (hα : 0 < α)
    (hrat : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    {γ : ∀ d, A d × B d → ℝ} (hm : ∀ᶠ d in atTop, Measurable (γ d))
    (hγ : ∀ᶠ w in probable P,
      MeasurePreserving (fun b => γ w.1 (w.2,b)) (Q w.1) (halfChi (w.1-j))) :
    Tendsto (fun w : Σ d, A d × B d => γ w.1 w.2 / √(N w.1:ℝ))
      (probable (fun d => (P d).prod (Q d))) (𝓝 (1/2/√α)) := by
  rw [probable_iff]
  intro ε he
  rw [probable_event] at hγ
  have ht := hγ.add (halfChi_exposed j hrat hα he)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hm] with d hd
  simp only [Real.dist_eq]
  apply conditional_tail (fun x => MeasurePreserving (fun b => γ d (x,b)) (Q d) (halfChi (d-j)))
    (measurableSet_le measurable_const (by fun_prop)) measureReal_nonneg
  intro x hx
  have hs : MeasurableSet {y : ℝ | ε ≤ |y/√(N d:ℝ)-1/2/√α|} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [Measure.real,Measure.real,← hx.measure_preimage hs.nullMeasurableSet]
  exact le_rfl


theorem probable_push {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x : X} {f : ∀ d, B d → X}
    {g : ∀ d, A d → B d} (hg : ∀ᶠ d in atTop, MeasurePreserving (g d) (P d) (Q d))
    (hf : ∀ᶠ d in atTop, Measurable (f d))
    (ht : Tendsto (fun w : Σ d, A d => f w.1 (g w.1 w.2)) (probable P) (𝓝 x)) :
    Tendsto (fun w : Σ d, B d => f w.1 w.2) (probable Q) (𝓝 x) := by
  rw [probable_iff] at ht ⊢
  intro ε he
  apply (ht ε he).congr'
  filter_upwards [hg,hf] with d hd hm
  have hs : MeasurableSet {w | ε ≤ dist (f d w) x} :=
    measurableSet_le measurable_const ((continuous_id.dist (continuous_const (y := x))).measurable.comp hm)
  rw [Measure.real,Measure.real,← hd.measure_preimage hs.nullMeasurableSet]
  rfl

variable {I J : Type*} {L : Filter I} {K : Filter J} {n : I → ℕ} {Ω : Type*}
  [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω} {idx : J → I}

theorem ArrayApprox.pull {z : ∀ i, Fin (n i) → Ω} {X : ∀ i, Fin (n i) → ℝ} {f : Ω → ℝ}
    (h : ArrayApprox L μ z X f) (hp : Tendsto idx K L) :
    ArrayApprox K μ (n := n ∘ idx) (fun j => z (idx j)) (fun j => X (idx j)) f := by
  obtain ⟨hf,e,he,ha,hx⟩ := h
  exact ⟨hf,e,he,ha,fun δ hd => hp.eventually (hx δ hd)⟩

theorem StateApprox.pull {F : Type} [TopologicalSpace F] [MeasurableSpace F]
    {ν : Measure F} {z : ∀ i, Fin (n i) → F × FieldPair} {t : ℕ}
    {D : ∀ i, ArrayState (n i) t} {S : LimitState ν t}
    (h : StateApprox L z D S) (hp : Tendsto idx K L) :
    StateApprox K (n := n ∘ idx) (fun j => z (idx j)) (fun j => D (idx j)) S :=
  ⟨fun j => h.teacher (idx j),fun k => (h.p k).comp hp,
   fun k => ⟨(h.columns k).1.pull hp,(h.columns k).2.pull hp⟩,
   fun k => ⟨(h.scores k).1.pull hp,(h.scores k).2.pull hp⟩⟩

end
end GaussianComparison.Attention.Shortcut
