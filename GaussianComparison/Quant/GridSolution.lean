import GaussianComparison.Quant.ActiveInterval
import GaussianComparison.Quant.SpreadBound

namespace GaussianComparison.Quant.GridSolution
open Set Filter Topology Real Moving DriftFields FieldDiscs FeatureState GridFlow
open ActiveInterval DiagonalDrift ShiftUnique
open scoped NNReal
noncomputable section
variable {p : ℕ → ℕ} {U V M B H a W c : ℝ} {f : ℝ → ℝ} {Y g : ℕ → ℕ → Values}
    {F : ℕ → Times U → State} {P : Times U → State} {v : Times U → ℝ≥0}
    {x : ℕ → Times U → ℝ≥0} {w : ℕ → Times U → ℝ}

structure Estimates (F : ℕ → Times U → State) (p : ℕ → ℕ)
    (w : ℕ → Times U → ℝ) (a H W : ℝ) : Prop where
  spread : ∀ t, Tendsto (fun n => w n t) atTop (𝓝 (exp (-t.val)*W))
  lower : ∀ n t, 1/H ≤ ((F n t).R 0).re
  slope : ∀ n t, w n t/H^2 ≤ (deriv (D (F n t)) 0).re-1
  upper : ∀ n t, ‖deriv (G (F n t) (finite p n t)) 0‖ ≤
    (variance (F n t) (finite p n t)).re/a

structure Solves (f : ℝ → ℝ) (U : ℝ) (Q : ℝ → State) (y : ℝ → ℝ≥0) : Prop where
  along : Along Q U
  eqn : ∃ r M, 0 < r ∧ 1 ≤ M ∧ Path f frac y Q U r M

variable (h : Tracks p U V M f Y g F P x)
include h

theorem bounds (he : Estimates F p w a H W) (hh : 0 < H) (hw : 0 < W)
    (t : Times U) :
    1/H ≤ ((P t).R 0).re ∧ (P t).R 0 ≠ 0 ∧ exp (-U)*W/H^2 ≤ (deriv (D (P t)) 0).re-1 ∧
      ‖deriv (G (P t) (frac t)) 0‖ ≤ (variance (P t) (frac t)).re/a := by
  obtain ⟨h1,h2,h3⟩ := SpreadBound.pass (GridFlow.converge h t) hh (he.spread t)
    (Eventually.of_forall fun n => he.lower n t) (Eventually.of_forall fun n => he.slope n t)
  have hs : Tendsto (fun n => finite p n t) atTop (𝓝 (frac t)) :=
    Moving.along (GridLimit.scales h.grows) tendsto_id (tendsto_const_nhds (x:=t))
  refine ⟨h1,h2,le_trans ?_ h3,PassSlope.estimate (GridFlow.converge h t) hs
    (GridFlow.nz _) (Eventually.of_forall fun n => he.upper n t)⟩
  gcongr
  exact t.property.2

theorem solve (he : Estimates F p w a H W) (hu : 0 ≤ U) (hh : 0 < H) (hw : 0 < W)
    (ha : 0 < a) (hV : V < a/2) (hM : 1 ≤ M)
    (hf : Measurable f) (hb : ∀ u, |f u| ≤ B) (hc : 0 < c) (hl : ∀ u, c ≤ f u^2)
    (hm : Moves x v) (hv : ∀ t, variance (P t) (frac t) = (v t : ℝ))
    (hi : 0 < v (projIcc 0 U hu 0))
    {Z : Times U → Values} {L : ℝ} (hz : PathExtract.Matches P Z a L) :
    Solves f U (P ∘ projIcc 0 U hu) (v ∘ projIcc 0 U hu) := by
  let r := projIcc 0 U hu
  have hr (t) (ht : t ∈ Icc 0 U) : (r t).val = t := by simp [r,projIcc_of_mem hu ht]
  have h1 (t) := bounds h he hh hw (r t)
  have h2 (t) := h.paths.limit (r t)
  have h3 : Base (P ∘ r) (v ∘ r) U V M := by
    refine ⟨⟨fun t _ => (h2 t).cap,fun t _ => (h2 t).left,fun t _ => (h2 t).right⟩,
      ?_,?_,fun t _ => (h1 t).2.1,?_,h.paths.pos,hM⟩
    · exact fun t _ z hZ y hY => (hz (r t)).2.2.2 z (FeatureRegular.discRegion hV hZ)
        y (FeatureRegular.discRegion hV hY)
    · intro j z hz hz' y hy hy'
      exact ((Moving.continuity (h.paths.real j z hz hz' y hy hy')).comp
        continuous_projIcc).continuousOn
    intro t ht
    simpa only [hr t ht,Function.comp_apply] using hv (r t)
  have h4 : 0 < exp (-U)*W/H^2 := by positivity
  refine ⟨?_,?_⟩
  · intro t _ j y hy
    exact ⟨fun z hZ => ((hz (r t)).2.2.1 j z (FeatureRegular.realRegion ha hZ) y
      (FeatureRegular.realRegion ha hy)).1,fun z hZ =>
      ((hz (r t)).2.2.1 j y (FeatureRegular.realRegion ha hy) z
        (FeatureRegular.realRegion ha hZ)).2⟩
  obtain ⟨R,hR,_,hP⟩ := ActiveInterval.solve h3 hu hf hb hc hl ha hh h4 hi
    (fun t _ => (h1 t).1) (fun t _ => (h1 t).2.2.1)
    (fun t ht => by
      have h5 := (h1 t).2.2.2
      rw [hv,Complex.ofReal_re,hr t ht] at h5
      exact h5)
    (fun _ ht hp _ _ hR hn => rational h hu ht.2 hR hf hb hm hp hn)
  exact ⟨R,M,hR,hM,hP⟩

end
end GaussianComparison.Quant.GridSolution
