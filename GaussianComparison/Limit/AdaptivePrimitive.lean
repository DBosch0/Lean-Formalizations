import GaussianComparison.Limit.AdaptiveFixed
open Set MeasureTheory Topology
noncomputable section
namespace GaussianComparison.Limit.Adaptive
abbrev Path := C(unitInterval, ℝ)

private theorem compact_paths :
    ∃ K : Set Path, IsCompact K ∧ K.Nonempty ∧
      ∀ f : Path, (∀ t, ‖f t‖ ≤ 1) → LipschitzWith 1 f → f ∈ K := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact unitInterval ℝ
  let S : Set (BoundedContinuousFunction unitInterval ℝ) := {f | (∀ t, ‖f t‖ ≤ 1) ∧ LipschitzWith 1 f}
  have hc : IsCompact (closure S) := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall 0 1) (isCompact_closedBall _ _) S
    (fun f t h => mem_closedBall_zero_iff.mpr (h.1 t))
    (LipschitzWith.uniformEquicontinuous _ 1 (fun i : S => i.property.2)).equicontinuous
  refine ⟨_,hc.image e.symm.continuous,?_,?_⟩
  · exact ⟨_,0,subset_closure (show (0 : BoundedContinuousFunction unitInterval ℝ) ∈ S from
      ⟨by simp, by exact (LipschitzWith.const (0:ℝ)).weaken (by norm_num)⟩),rfl⟩
  · exact fun f hb hl => ⟨e f,subset_closure ⟨hb,hl⟩,e.symm_apply_apply _⟩

/-- A continuous bounded response has a measurable family of consistent primitives. -/
theorem primitive {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (G : Ω × Path × ℝ → ℝ) (hg : Continuous G) (hb : ∀ z, ‖G z‖ ≤ 1) :
    ∃ x : Ω → Path, Measurable x ∧ ∀ ω (t : unitInterval), x ω t = ∫ s in (0:ℝ)..(t:ℝ), G (ω,x ω,s) := by
  let F (ω : Ω) (x : Path) : Path :=
    ⟨fun t => ∫ s in (0:ℝ)..(t:ℝ), G (ω,x,s),
      (intervalIntegral.continuous_primitive
        (fun a b => (show Continuous (fun s => G (ω,x,s)) by fun_prop).intervalIntegrable a b) 0).comp
          continuous_subtypeVal⟩
  have hc : Continuous (Function.uncurry F) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z : (Ω × Path) × unitInterval => fun s => G (z.1.1,z.1.2,s))
      (by unfold Function.uncurry; fun_prop) (continuous_subtypeVal.comp continuous_snd)
  obtain ⟨K,hk,hn,hm⟩ := compact_paths
  have hr (ω : Ω) (x : Path) : F ω x ∈ K := by
    apply hm
    · intro t
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (t:ℝ)) (f := fun s => G (ω,x,s)) (fun s _ => hb _)).trans ?_
      simpa [abs_of_nonneg t.property.1] using t.property.2
    · apply LipschitzWith.of_dist_le_mul
      intro t u
      rw [Real.dist_eq,Subtype.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,← Real.norm_eq_abs]
      change ‖(∫ s in (0:ℝ)..(t:ℝ), G (ω,x,s)) - (∫ s in (0:ℝ)..(u:ℝ), G (ω,x,s))‖ ≤ _
      have hi (a b : ℝ) := (show Continuous (fun s => G (ω,x,s)) by fun_prop).intervalIntegrable a b (μ := volume)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u t),add_sub_cancel_left]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hb _)).trans (one_mul _).le
  obtain ⟨x,hx,he⟩ := select_fixed hk hn F hc hr
  exact ⟨x,hx,fun ω t => congrArg (fun y : Path => y t) (he ω).symm⟩
end GaussianComparison.Limit.Adaptive
