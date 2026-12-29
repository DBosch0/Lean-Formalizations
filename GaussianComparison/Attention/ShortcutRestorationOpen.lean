import GaussianComparison.Attention.ShortcutSampleOpen

/-! Paper VII. Simultaneous perturbation of a whole duration band and reversed schedules. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set MeasureTheory
noncomputable section

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : P} {F G : P → E → E} {w x y z : E} {q T D : ℝ}
    {K : ℕ} {J₀ : ℝ} {X : P → E}

omit [NormedSpace ℝ P] [InnerProductSpace ℝ E] in
theorem iterate_family (hc : Continuous (Function.uncurry G)) (k : ℕ) :
    Continuous (fun t : P × E => (G t.1)^[k] t.2) := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact hc.comp (continuous_fst.prodMk ih)

omit [NormedSpace ℝ P] [InnerProductSpace ℝ E] in
theorem Continues.after_iterate (h : Continues F a x q X)
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hy : reaches (F a) ((G a)^[K] y) x) :
    ∀ᶠ t in 𝓝 (a,y), reaches (F t.1) ((G t.1)^[K] t.2) (X t.1) := by
  have ht := (continuous_fst.prodMk (iterate_family hg K)).tendsto (a,y)
  exact ht.eventually (h.basin_near hf hy)

def ReverseAll (F G : E → E) (w x : E) (K : ℕ) (J₀ : ℝ) :=
  ∀ J : ℕ, J₀ ≤ (J:ℝ) → reaches F (G^[K] (F^[J] w)) x

theorem StrongSink.reverse_open (h : StrongSink (F a) x)
    (hf : ContDiff ℝ 1 (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hx : Continues F a x q X) (hw : reaches (F a) w x)
    (hy : reaches (F a) ((G a)^[K] x) x)
    (hs : ReverseAll (F a) (G a) w x K J₀) :
    ∀ᶠ t in 𝓝 a, ReverseAll (F t) (G t) w (X t) K J₀ := by
  obtain ⟨N,hN⟩ := h.uniform_late hf hw
    (R := fun t u => reaches (F t) ((G t)^[K] u) (X t))
    (hx.after_iterate hf.continuous hg hy)
  have he : ∀ᶠ t in 𝓝 a, ∀ J ∈ Finset.range N, J₀ ≤ (J:ℝ) →
      reaches (F t) ((G t)^[K] ((F t)^[J] w)) (X t) := by
    apply (eventually_all_finset _).mpr
    intro J _
    by_cases hj : J₀ ≤ (J:ℝ)
    · have ht := tendsto_id.prodMk_nhds ((parametric_iterate hf.continuous w J).tendsto a)
      exact (ht.eventually (hx.after_iterate hf.continuous hg (hs J hj))).mono fun _ hz _ => hz
    exact Eventually.of_forall fun _ hp => (hj hp).elim
  filter_upwards [hN,he] with t ht he' J hJ
  rcases lt_or_ge J N with h₁|h₁
  · exact he' J (Finset.mem_range.mpr h₁) hJ
  · exact ht J h₁

structure TwoSchedules (F G : E → E) (w x y : E) (T D : ℝ) (K : ℕ) (J₀ : ℝ) : Prop where
  band : EmpiricalBand F G w x y T D
  forward : reaches F (G^[K] w) y
  reverse : ReverseAll F G w x K J₀

theorem StrongBand.open_schedules [CompleteSpace E] (h : StrongBand (F a) (G a) w x y z T D)
    (hf : ContDiff ℝ 1 (Function.uncurry F)) (hg : ContDiff ℝ 1 (Function.uncurry G))
    (hw : reaches (F a) w x) (hy : reaches (F a) ((G a)^[K] x) x)
    (hb : reaches (F a) ((G a)^[K] w) y)
    (hs : ReverseAll (F a) (G a) w x K J₀) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 a, ∃ x' y', dist x' x < ε ∧ dist y' y < ε ∧
      StrongSink (F t) x' ∧ StrongSink (F t) y' ∧
      TwoSchedules (F t) (G t) w x' y' T D K J₀ := by
  obtain ⟨_,X,hx,hX⟩ := h.fast.branch hf
  obtain ⟨_,Y,hc,hY⟩ := h.slow.branch hf
  have ht := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (hc.after_iterate hf.continuous hg.continuous hb)
  filter_upwards [h.persists hf hg hx hc,hX,hY,hx.limit.eventually (ball_mem_nhds x he),
    hc.limit.eventually (ball_mem_nhds y he),ht,h.fast.reverse_open hf hg.continuous hx hw hy hs]
    with t h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨X t,Y t,h₄,h₅,h₂,h₃,h₁,h₆,h₇⟩


theorem StrongBand.raw_schedules [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m pad : ℕ} {Q : Fin m → E} {B J d l : ℝ} {u v : E}
    (h : StrongBand (update (simplexDesign pad v Q B J d) l u)
      (update (simplexDesign pad v Q B J d) l 0) w x y z T D)
    (hw : reaches (update (simplexDesign pad v Q B J d) l u) w x)
    (hy : reaches (update (simplexDesign pad v Q B J d) l u)
      ((update (simplexDesign pad v Q B J d) l 0)^[K] x) x)
    (hb : reaches (update (simplexDesign pad v Q B J d) l u)
      ((update (simplexDesign pad v Q B J d) l 0)^[K] w) y)
    (hs : ReverseAll (update (simplexDesign pad v Q B J d) l u)
      (update (simplexDesign pad v Q B J d) l 0) w x K J₀) {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 (tokenDesign pad v Q B J), IsOpen U ∧
      0 < Measure.pi (fun _ : PairSlots m pad => tokenLaw E) U ∧ ∀ Y ∈ U,
      let F' := rawUpdate v d l u Y
      let G' := rawUpdate v d l 0 Y
      ∃ x' y', dist x' x < ε ∧ dist y' y < ε ∧
        StrongSink F' x' ∧ StrongSink F' y' ∧ TwoSchedules F' G' w x' y' T D K J₀ := by
  simp only [← raw_design] at h hw hy hb hs
  exact raw_open_positive (h.open_schedules (raw_smooth _ _ _ _) (raw_smooth _ _ _ _)
    hw hy hb hs he)

end
end GaussianComparison.Attention.Shortcut
