import GaussianComparison.Attention.ShortcutSimplexLift

/-! Paper VII. Uniform late restoration around a strict sink under smooth perturbation. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set
noncomputable section

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {a : P} {F : P → E → E} {x w : E}

theorem parametric_derivative (hc : ContDiff ℝ 1 (Function.uncurry F)) :
    Continuous (fun t : P × E => fderiv ℝ (F t.1) t.2) := by
  let I := ContinuousLinearMap.inr ℝ P E
  have he : (fun t : P × E => fderiv ℝ (F t.1) t.2) =
      fun t => (fderiv ℝ (Function.uncurry F) t).comp I := by
    apply funext
    rintro ⟨a,x⟩
    have hi : HasFDerivAt (fun y => (a,y)) I x :=
      (hasFDerivAt_const (𝕜 := ℝ) a x).prodMk (hasFDerivAt_id _)
    exact ((hc.differentiable one_ne_zero _).hasFDerivAt.comp x hi).fderiv
  rw [he]
  exact (hc.continuous_fderiv one_ne_zero).clm_comp continuous_const

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem parametric_iterate (hc : Continuous (Function.uncurry F)) (w : E) (n : ℕ) :
    Continuous (fun t => (F t)^[n] w) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact hc.comp (continuous_id.prodMk ih)

theorem StrongSink.local_bound (h : StrongSink (F a) x)
    (hc : ContDiff ℝ 1 (Function.uncurry F)) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ᶠ t in 𝓝 (a,x),
      DifferentiableAt ℝ (F t.1) t.2 ∧ ‖fderiv ℝ (F t.1) t.2‖ ≤ q := by
  obtain ⟨q,hq,hq'⟩ := exists_between h.bound
  refine ⟨q,(norm_nonneg _).trans hq.le,hq',?_⟩
  filter_upwards [(parametric_derivative hc).norm.continuousAt.eventually
    (gt_mem_nhds hq)] with t ht
  have hs : ContDiff ℝ 1 (F t.1) := hc.comp (f := fun z => (t.1,z)) (by fun_prop)
  exact ⟨hs.differentiable one_ne_zero _,ht.le⟩

theorem StrongSink.branch [CompleteSpace E] (h : StrongSink (F a) x)
    (hc : ContDiff ℝ 1 (Function.uncurry F)) :
    ∃ q z, Continues F a x q z ∧ ∀ᶠ t in 𝓝 a, StrongSink (F t) (z t) := by
  obtain ⟨q,hq,hq',hb⟩ := h.local_bound hc
  obtain ⟨z,hz⟩ := continue_at hc.continuous h.fixed hq hq' hb
  refine ⟨q,z,hz,?_⟩
  filter_upwards [hz.fixed,hz.stable,(tendsto_id.prodMk_nhds hz.limit).eventually hb]
    with t ht hs hd
  exact ⟨ht,hs,hd.2.trans_lt hq'⟩

theorem StrongSink.uniform_late (h : StrongSink (F a) x)
    (hc : ContDiff ℝ 1 (Function.uncurry F)) (hw : reaches (F a) w x)
    {R : P → E → Prop} (hr : ∀ᶠ t in 𝓝 (a,x), R t.1 t.2) :
    ∃ N : ℕ, ∀ᶠ t in 𝓝 a, ∀ k ≥ N, R t ((F t)^[k] w) := by
  obtain ⟨q,hq,hq',hb⟩ := h.local_bound hc
  have ht := hb.and hr
  rw [nhds_prod_eq] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp ht
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hV
  obtain ⟨N,hN⟩ := (Metric.tendsto_nhds.mp hw r hr).exists
  refine ⟨N,?_⟩
  have hm : Tendsto (fun t => dist (F t x) x) (𝓝 a) (𝓝 0) := by
    have he : Continuous (fun t => dist (F t x) x) :=
      (hc.continuous.comp (continuous_id.prodMk continuous_const)).dist continuous_const
    simpa [h.fixed] using he.tendsto a
  filter_upwards [hU,hm.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hq') hr)),
    (parametric_iterate hc.continuous w N).continuousAt.eventually
      (isOpen_ball.eventually_mem (mem_ball.mpr hN))] with t hu hs hi
  have hd (y : E) (hy : y ∈ closedBall x r) :
      (DifferentiableAt ℝ (F t) y ∧ ‖fderiv ℝ (F t) y‖ ≤ q) ∧ R t y :=
    hUV (a := (t,y)) ⟨hu,hsub hy⟩
  let L : NNReal := ⟨q,hq⟩
  have hl : LipschitzOnWith L (F t) (closedBall x r) := by
    apply (convex_closedBall x r).lipschitzOnWith_of_nnNorm_fderiv_le
      (𝕜 := ℝ) (fun y hy => (hd y hy).1.1)
    exact fun y hy => (hd y hy).1.2
  have hinv : MapsTo (F t) (closedBall x r) (closedBall x r) := by
    intro y hy
    have he : dist (F t y) (F t x) ≤ q*r :=
      (hl.dist_le_mul y hy x (mem_closedBall_self hr.le)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hq)
    change dist (F t x) x < (1-q)*r at hs
    exact mem_closedBall.mpr ((dist_triangle _ (F t x) _).trans (by linarith))
  intro k hk
  rw [← Nat.sub_add_cancel hk,Function.iterate_add_apply]
  exact (hd _ (hinv.iterate _ (ball_subset_closedBall hi))).2


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : P → V → V} {x w : V}
variable {G : P → V → V} {y b : V} {T D : ℝ} {X Y : P → V} {q r : ℝ}

theorem StrongBand.persists (h : StrongBand (F a) (G a) w x y b T D)
    (hf : ContDiff ℝ 1 (Function.uncurry F)) (hg : ContDiff ℝ 1 (Function.uncurry G))
    (hx : Continues F a x q X) (hy : Continues F a y r Y) :
    ∀ᶠ t in 𝓝 a, EmpiricalBand (F t) (G t) w (X t) (Y t) T D := by
  obtain ⟨N,hN⟩ := h.off.uniform_late hg h.off_limit
    (R := fun t z => reaches (F t) z (Y t)) (hy.basin_near hf.continuous h.restored)
  obtain ⟨M,hM⟩ := exists_nat_gt (T-D)
  let B := max N M
  have he : ∀ᶠ t in 𝓝 a, ∀ k ∈ Finset.range B,
      ((k:ℝ) ≤ T-D → reaches (F t) ((G t)^[k] w) (X t)) ∧
      (T+D ≤ (k:ℝ) → reaches (F t) ((G t)^[k] w) (Y t)) := by
    apply (eventually_all_finset _).mpr
    intro k _
    have ht := tendsto_id.prodMk_nhds ((parametric_iterate hg.continuous w k).tendsto a)
    apply Eventually.and
    · by_cases hk : (k:ℝ) ≤ T-D
      · exact (ht.eventually (hx.basin_near hf.continuous ((h.selection k).1 hk))).mono
          fun _ hz _ => hz
      · exact Eventually.of_forall fun _ hp => (hk hp).elim
    · by_cases hk : T+D ≤ (k:ℝ)
      · exact (ht.eventually (hy.basin_near hf.continuous ((h.selection k).2 hk))).mono
          fun _ hz _ => hz
      · exact Eventually.of_forall fun _ hp => (hk hp).elim
  filter_upwards [hN,he] with t ht he' k
  rcases lt_or_ge k B with hk|hk
  · exact he' k (Finset.mem_range.mpr hk)
  · have hu : M ≤ k := (le_max_right N M).trans hk
    have hl : (M:ℝ) ≤ k := by exact_mod_cast hu
    exact ⟨fun he'' => (hM.not_ge (hl.trans he'')).elim,
      fun _ => ht k ((le_max_left N M).trans hk)⟩

theorem StrongBand.open_band [CompleteSpace V] (h : StrongBand (F a) (G a) w x y b T D)
    (hf : ContDiff ℝ 1 (Function.uncurry F)) (hg : ContDiff ℝ 1 (Function.uncurry G))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 a, ∃ x' y', dist x' x < ε ∧ dist y' y < ε ∧
      StrongSink (F t) x' ∧ StrongSink (F t) y' ∧ EmpiricalBand (F t) (G t) w x' y' T D := by
  obtain ⟨_,X,hx,hX⟩ := h.fast.branch hf
  obtain ⟨_,Y,hy,hY⟩ := h.slow.branch hf
  filter_upwards [h.persists hf hg hx hy,hX,hY,hx.limit.eventually (ball_mem_nhds x he),
    hy.limit.eventually (ball_mem_nhds y he)] with t ht hf' hg' h₁ h₂
  exact ⟨X t,Y t,h₁,h₂,hf',hg',ht⟩

end
end GaussianComparison.Attention.Shortcut
