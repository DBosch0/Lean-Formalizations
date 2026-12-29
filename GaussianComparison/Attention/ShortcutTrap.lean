import GaussianComparison.Attention.ShortcutCluster
import GaussianComparison.Attention.ShortcutTube

/-! Paper VII, Section 10. The prescribed-start derivative test. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : E → E} {x : E} {r : ℝ}

structure GateTrap (D : E → E) (x : E) (r : ℝ) : Prop where
  radius : 0 < r
  inv : MapsTo D (closedBall x r) (closedBall x r)
  lip : ∃ L : NNReal, L < 1 ∧ LipschitzOnWith L D (closedBall x r)

def entersTrap (D : E → E) (w : ℕ → E) :=
  ∃ n x r, GateTrap D x r ∧ w n ∈ closedBall x r

theorem trap_derivative (h : GateTrap D x r) (hd : ContDiff ℝ 1 D)
    {w : E} (hw : w ∈ closedBall x r) : ‖fderiv ℝ D w‖ < 1 := by
  obtain ⟨L,hl,hlip⟩ := h.lip
  have hi : ball x r ⊆ {z | ‖fderiv ℝ D z‖ ≤ (L:ℝ)} := fun z hz =>
    norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall) hlip
  have he := closure_minimal hi (isClosed_le (hd.continuous_fderiv one_ne_zero).norm continuous_const)
  rw [closure_ball x h.radius.ne'] at he
  exact lt_of_le_of_lt (he hw) hl

theorem trap_at_fixed (hd : ContDiff ℝ 1 D) (hx : D x = x)
    (hg : ‖fderiv ℝ D x‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, r < ε ∧ GateTrap D x r := by
  obtain ⟨q,hq,hq'⟩ := exists_between hg
  have hp := (norm_nonneg _).trans hq.le
  let L : NNReal := ⟨q,hp⟩
  have hm : {z | ‖fderiv ℝ D z‖ < q} ∩ ball x ε ∈ 𝓝 x :=
    inter_mem (((hd.continuous_fderiv one_ne_zero).norm.continuousAt).eventually
      (gt_mem_nhds hq)) (ball_mem_nhds x hε)
  obtain ⟨a,ha,hh⟩ := nhds_basis_closedBall.mem_iff.mp hm
  let r := min a (ε/2)
  have hr : 0 < r := lt_min ha (by positivity)
  have hl : LipschitzOnWith L D (closedBall x r) := by
    apply (convex_closedBall x r).lipschitzOnWith_of_nnNorm_fderiv_le
      (𝕜 := ℝ) (fun z _ => hd.differentiable one_ne_zero z)
    intro z hz
    exact (show ‖fderiv ℝ D z‖ < q from
      (hh (closedBall_subset_closedBall (min_le_left a (ε/2)) hz)).1).le
  refine ⟨r,lt_of_le_of_lt (min_le_right _ _) (by linarith),hr,?_,L,hq',hl⟩
  intro y hy
  have hb := hl.dist_le_mul y hy x (mem_closedBall_self hr.le)
  rw [hx] at hb
  exact mem_closedBall.mpr (hb.trans ((mul_le_of_le_one_left dist_nonneg
    (show (L:ℝ) ≤ 1 from hq'.le)).trans (mem_closedBall.mp hy)))

omit [InnerProductSpace ℝ E] in
theorem trap_limit [CompleteSpace E] (h : GateTrap D x r) {y : E}
    (hy : y ∈ closedBall x r) :
    ∃ z ∈ closedBall x r, D z = z ∧ Tendsto (fun n : ℕ => D^[n] y) atTop (𝓝 z) := by
  obtain ⟨L,hl,hlip⟩ := h.lip
  have hc : ContractingWith L (h.inv.restrict D (closedBall x r) (closedBall x r)) :=
    ⟨hl,LipschitzWith.of_dist_le_mul fun a b => hlip.dist_le_mul a a.property b b.property⟩
  obtain ⟨z,hz,hf,ht,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete h.inv hc hy (edist_ne_top y (D y))
  exact ⟨z,hz,hf,ht⟩

def captureScore (D : E → E) (z : E) :=
  ‖D z-z‖ + max (‖fderiv ℝ D z‖-1) 0

theorem score_continuous (hd : ContDiff ℝ 1 D) : Continuous (captureScore D) :=
  (hd.continuous.sub continuous_id).norm.add
    (((hd.continuous_fderiv one_ne_zero).norm.sub continuous_const).max continuous_const)

theorem score_lower (D : E → E) (z : E) : ‖D z-z‖ ≤ captureScore D z :=
  le_add_of_nonneg_right (le_max_right _ _)

variable {w : ℕ → E}

theorem trap_convergence [CompleteSpace E] (hd : ContDiff ℝ 1 D)
    (hw : ∀ n, w (n+1) = D (w n)) (h : entersTrap D w) :
    ∃ z, D z = z ∧ ‖fderiv ℝ D z‖ < 1 ∧ Tendsto w atTop (𝓝 z) := by
  obtain ⟨m,c,r,hc,hm⟩ := h
  obtain ⟨z,hz,hf,ht⟩ := trap_limit hc hm
  refine ⟨z,hf,trap_derivative hc hd hz,(tendsto_add_atTop_iff_nat m).mp ?_⟩
  have he (n : ℕ) : w (n+m) = D^[n] (w m) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_add,hw,ih,Function.iterate_succ_apply']
  simpa only [he] using (show Tendsto (fun n => D^[n] (w m)) atTop (𝓝 z) from ht)

theorem trap_score_zero [CompleteSpace E] (hd : ContDiff ℝ 1 D)
    (hw : ∀ n, w (n+1) = D (w n)) (h : entersTrap D w) :
    (⨅ n, captureScore D (w n)) = 0 := by
  obtain ⟨z,hz,hg,ht⟩ := trap_convergence hd hw h
  have hp (n : ℕ) := (norm_nonneg _).trans (score_lower D (w n))
  have hb : BddBelow (range fun n => captureScore D (w n)) :=
    ⟨0,forall_mem_range.mpr hp⟩
  have he : captureScore D z = 0 := by
    simp [captureScore,hz, max_eq_right (sub_nonpos.mpr hg.le)]
  have hl := ((score_continuous hd).tendsto z).comp ht
  rw [he] at hl
  exact le_antisymm (ge_of_tendsto hl (Eventually.of_forall fun n => ciInf_le hb n)) (le_ciInf hp)

theorem zero_score_cluster [FiniteDimensional ℝ E] (hd : ContDiff ℝ 1 D)
    {ρ C : ℝ} (hr : 0 < ρ) (hb : ∀ y, ⟪D y-y,y⟫_ℝ ≤ -2*ρ*‖y‖^2+C)
    (h : (⨅ n, captureScore D (w n)) = 0) :
    ∃ z ∈ closure (range w), D z = z ∧ ‖fderiv ℝ D z‖ ≤ 1 := by
  have hp (n : ℕ) := (norm_nonneg _).trans (score_lower D (w n))
  obtain ⟨u,_,hu,hm⟩ := exists_seq_tendsto_sInf
    (range_nonempty (fun n => captureScore D (w n))) ⟨0,forall_mem_range.mpr hp⟩
  change Tendsto u atTop (𝓝 (⨅ n, captureScore D (w n))) at hu
  rw [h] at hu
  choose f hf using hm
  let y := fun i => w (f i)
  have hy : Tendsto (fun i => captureScore D (y i)) atTop (𝓝 0) := by
    simpa only [show (fun i => captureScore D (y i)) = u from funext hf] using hu
  have he : ∀ᶠ i in atTop, y i ∈ closedBall (0:E) (max (1/ρ) C) := by
    filter_upwards [hy.eventually (gt_mem_nhds zero_lt_one)] with i hi
    rw [mem_closedBall,dist_zero_right]
    by_contra! hn
    obtain ⟨hl,hc⟩ := max_lt_iff.mp hn
    rw [div_lt_iff₀ hr] at hl
    have hv : ‖D (y i)-y i‖ < 1 := lt_of_le_of_lt (score_lower _ _) hi
    have ha := (abs_le.mp (abs_real_inner_le_norm (D (y i)-y i) (y i))).1
    linarith [hb (y i),mul_le_mul_of_nonneg_right hv.le (norm_nonneg (y i)),
      mul_le_mul_of_nonneg_right hl.le (norm_nonneg (y i))]
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).exists_mapClusterPt_of_frequently he.frequently
  obtain ⟨ψ,hψ,hl⟩ := hz.tendsto_subseq
  have h0 := tendsto_nhds_unique (((score_continuous hd).tendsto z).comp hl)
    (hy.comp hψ.tendsto_atTop)
  have hfz := score_lower D z
  rw [h0] at hfz
  have fix := sub_eq_zero.mp (norm_le_zero_iff.mp hfz)
  refine ⟨z,isClosed_closure.mem_of_tendsto hl
    (Eventually.of_forall fun i => subset_closure (mem_range_self (f (ψ i)))),fix,?_⟩
  unfold captureScore at h0
  linarith [le_max_left (‖fderiv ℝ D z‖-1) (0:ℝ),norm_nonneg (D z-z)]

theorem trap_score_iff [FiniteDimensional ℝ E] (hd : ContDiff ℝ 1 D)
    {ρ C : ℝ} (hr : 0 < ρ) (hb : ∀ y, ⟪D y-y,y⟫_ℝ ≤ -2*ρ*‖y‖^2+C)
    (hw : ∀ n, w (n+1) = D (w n))
    (hg : ∀ z ∈ closure (range w), D z = z → ‖fderiv ℝ D z‖ ≠ 1) :
    entersTrap D w ↔ (⨅ n, captureScore D (w n)) = 0 := by
  constructor
  · exact trap_score_zero hd hw
  intro h
  obtain ⟨z,hz,hf,hn⟩ := zero_score_cluster hd hr hb h
  obtain ⟨r,_,ht⟩ := trap_at_fixed hd hf (lt_of_le_of_ne hn (hg z hz hf)) zero_lt_one
  obtain ⟨y,⟨n,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp hz r ht.radius
  exact ⟨n,z,r,ht,mem_closedBall.mpr (by rw [dist_comm]; exact hy.le)⟩

theorem smooth_gate {ι : Type*} [Fintype ι] (X : ι → Example E) (ρ : ℝ) (u : E) :
    ContDiff ℝ 1 (update X ρ u) := by
  unfold update empGrad Example.grad rowGrad score residual logit
  simp only [← innerSL_apply_apply,Real.sigmoid_def]
  fun_prop (disch := intros; positivity)

theorem empirical_trap_score [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {X : ι → Example E} {ρ : ℝ} {u : E} (hx : ∀ i, teacherPair (X i)) (hr : 0 < ρ)
    (hw : ∀ n, w (n+1) = update X ρ u (w n))
    (hg : ∀ z ∈ closure (range w), update X ρ u z = z → ‖fderiv ℝ (update X ρ u) z‖ ≠ 1) :
    entersTrap (update X ρ u) w ↔ (⨅ n, captureScore (update X ρ u) (w n)) = 0 :=
  trap_score_iff (smooth_gate X ρ u) hr (update_radial hx ρ u) hw hg


theorem fixed_isolated [FiniteDimensional ℝ E] (hd : ContDiff ℝ 1 D)
    (hf : ∀ y, D y = y → ∀ v, fderiv ℝ D y v = v → v = 0) :
    IsDiscrete {y | D y = y} := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro y hy
  change D y = y at hy
  let A := fderiv ℝ D y - ContinuousLinearMap.id ℝ E
  have hk : A.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    intro v h
    exact hf y hy v (sub_eq_zero.mp h)
  have hr := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
  let B : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective A hk hr
  have ht : HasStrictFDerivAt (fun z => D z - z) (B : E →L[ℝ] E) y :=
    (hd.sub contDiff_id).contDiffAt.hasStrictFDerivAt
      (((hd.differentiable one_ne_zero y).hasFDerivAt).sub (hasFDerivAt_id y)) one_ne_zero
  let e := ht.toOpenPartialHomeomorph _
  have hm : y ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source,e.open_source,Set.ext fun z => ?_⟩
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hz,he⟩
    apply e.injOn hz hm
    change D z-z = D y-y
    rw [show D z = z from he,hy,sub_self,sub_self]
  · rintro rfl
    exact ⟨hm,hy⟩

theorem radial_finite [FiniteDimensional ℝ E] (hd : ContDiff ℝ 1 D)
    {ρ C : ℝ} (hr : 0 < ρ) (hb : ∀ y, ⟪D y-y,y⟫_ℝ ≤ -2*ρ*‖y‖^2+C)
    (hf : ∀ y, D y = y → ∀ v, fderiv ℝ D y v = v → v = 0) :
    Set.Finite {y | D y = y} := by
  have hc : IsClosed {y | D y = y} := isClosed_eq hd.continuous continuous_id
  refine IsCompact.finite ((isCompact_closedBall (0:E) (max (1/ρ) C)).of_isClosed_subset
    hc ?_) (fixed_isolated hd hf)
  intro z hz
  have he := hb z
  rw [show D z = z from hz,sub_self,inner_zero_left] at he
  rw [mem_closedBall,dist_zero_right]
  by_contra! hn
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ hr] at hl
  linarith [norm_nonneg z, mul_le_mul_of_nonneg_right hl.le (norm_nonneg z)]

end
end GaussianComparison.Attention.Shortcut
