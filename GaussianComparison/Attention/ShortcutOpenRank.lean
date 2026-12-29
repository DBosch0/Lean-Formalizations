import GaussianComparison.Attention.ShortcutCaptureTable
import GaussianComparison.Attention.ShortcutSampleOpen
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set
open scoped InnerProductSpace
noncomputable section
variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {u v w x y : E} {F : E → E}
    {s : Bool} {R e q B : ℝ} {b : BallTrace E} {N : ℕ}

theorem EndCheck.sink [CompleteSpace E] (h : EndCheck F x y R e q B)
    (hd : ContDiff ℝ 1 F) :
    ∃ z ∈ closedBall x R, StrongSink F z ∧ ∀ w ∈ closedBall x R, reaches F w z := by
  obtain ⟨z,hz,hf,_,ht⟩ := h.step.capture (by linarith [h.slope,h.curve]) (by
    linarith [h.move,mul_le_mul_of_nonneg_right h.curve h.pos.le,
      mul_pos (sub_pos.mpr h.slope) h.pos])
  have hb := trap_derivative h.trap hd hz
  exact ⟨z,hz,⟨hf,attracts_of_deriv hf (hd.differentiable one_ne_zero z).hasFDerivAt
    (norm_nonneg _) hb (ContinuousLinearMap.le_opNorm _),hb⟩,ht⟩

def StableRank (F : E → E) (u v : E) (s : Bool) (w : E) :=
  ∃ z, StrongSink F z ∧ ranked u v s z ∧ reaches F w z

theorem BallTrace.Finish.sink [CompleteSpace E] (h : b.Finish N F u v s)
    (hd : ContDiff ℝ 1 F) (ha : Axes u v) (hw : w ∈ closedBall (b.center N) (b.rad N)) :
    StableRank F u v s w := by
  obtain ⟨y,R,e,q,B,hc,hr,hg⟩ := h
  obtain ⟨z,hz,hs,ht⟩ := hc.sink hd
  exact ⟨z,hs,hg.sound ha hz,ht _ (closedBall_subset_closedBall hr hw)⟩

theorem StableRank.pull (h : StableRank F u v s (F^[N] w)) : StableRank F u v s w := by
  obtain ⟨z,hz,hr,ht⟩ := h
  refine ⟨z,hz,hr,(tendsto_add_atTop_iff_nat N).mp ?_⟩
  simpa only [reaches,Function.iterate_add_apply] using ht

theorem ranked.near (h : ranked u v s x) : ∀ᶠ y in 𝓝 x, ranked u v s y := by
  have h₁ : Continuous (fun y => |⟪u,y⟫_ℝ|) := (continuous_const.inner continuous_id).abs
  have h₂ : Continuous (fun y => |⟪v,y⟫_ℝ|) := (continuous_const.inner continuous_id).abs
  cases s
  · exact h₂.continuousAt.eventually_lt h₁.continuousAt h
  · exact h₁.continuousAt.eventually_lt h₂.continuousAt h

theorem StableRank.near [CompleteSpace E] {G : P → E → E} {a : P}
    (h : StableRank (G a) u v s w) (hg : ContDiff ℝ 1 (Function.uncurry G)) :
    ∀ᶠ t in 𝓝 (a,w), StableRank (G t.1) u v s t.2 := by
  obtain ⟨z,hz,hr,ht⟩ := h
  obtain ⟨q,Z,hc,hs⟩ := hz.branch hg
  have hi : Tendsto Prod.fst (𝓝 (a,w)) (𝓝 a) := continuous_fst.tendsto _
  filter_upwards [hi.eventually hs,hi.eventually (hc.limit.eventually hr.near),
    hc.basin_near hg.continuous ht] with t h₁ h₂ h₃
  exact ⟨Z t.1,h₁,h₂,h₃⟩

theorem StableRank.uniform [CompleteSpace E] {G H : P → E → E} {a : P}
    (hg : ContDiff ℝ 1 (Function.uncurry G)) (hh : ContDiff ℝ 1 (Function.uncurry H))
    (hx : StrongSink (H a) x) (hw : reaches (H a) w x)
    (hr : StableRank (G a) u v s x)
    (h : ∀ k ≥ N, StableRank (G a) u v s ((H a)^[k] w)) :
    ∀ᶠ t in 𝓝 a, ∀ k ≥ N, StableRank (G t) u v s ((H t)^[k] w) := by
  obtain ⟨m,hm⟩ := hx.uniform_late hh hw
    (R := fun t y => StableRank (G t) u v s y) (hr.near hg)
  have hf : ∀ᶠ t in 𝓝 a, ∀ k ∈ Finset.range m, N ≤ k →
      StableRank (G t) u v s ((H t)^[k] w) := by
    apply (eventually_all_finset _).mpr
    intro k _
    by_cases hk : N ≤ k
    · have hl := tendsto_id.prodMk_nhds ((parametric_iterate hh.continuous w k).tendsto a)
      exact (hl.eventually ((h k hk).near hg)).mono fun _ he _ => he
    · exact Eventually.of_forall fun _ he => (hk he).elim
  filter_upwards [hm,hf] with t ht hf' k hk
  rcases lt_or_ge k m with hj|hj
  · exact hf' k (Finset.mem_range.mpr hj) hk
  · exact ht k hj
end
end GaussianComparison.Attention.Shortcut
