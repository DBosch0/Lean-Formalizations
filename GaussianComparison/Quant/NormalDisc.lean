import GaussianComparison.Quant.DiscEstimate

/-! Compactness on smaller discs and determination by positive real shifts. -/
namespace GaussianComparison.Quant.NormalDisc
open DiscEstimate Metric Set Filter Topology BoundedContinuousFunction
noncomputable section

theorem extract {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : ℕ → X → ℂ} {M C : ℝ} (hc : 0 < C)
    (hb : ∀ n x, ‖F n x‖ ≤ M)
    (hl : ∀ n x y, dist (F n x) (F n y) ≤ C * dist x y) :
    ∃ (φ : ℕ → ℕ) (g : X → ℂ), StrictMono φ ∧ TendstoUniformly (F ∘ φ) g atTop := by
  let G : ℕ → X →ᵇ ℂ := fun n => mkOfCompact ⟨F n,
    (LipschitzWith.of_dist_le_mul (K:=⟨C,hc.le⟩) (hl n)).continuous⟩
  have h : IsCompact (closure (range G)) := by
    refine arzela_ascoli (closedBall 0 M) (isCompact_closedBall ..) _ ?_ ?_
    · rintro _ x ⟨n,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      exact hb n x
    intro x
    refine Metric.equicontinuousAt_iff.mpr (fun ε he => ⟨ε/C,by positivity,?_⟩)
    rintro y hy ⟨_,n,rfl⟩
    exact (hl n x y).trans_lt (by rw [dist_comm,mul_comm]; exact (lt_div_iff₀ hc).mp hy)
  obtain ⟨g,_,φ,hφ,ht⟩ := h.tendsto_subseq (x:=G) (fun n => subset_closure (mem_range_self n))
  exact ⟨φ,g,hφ,BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht⟩

variable {F : ℕ → ℂ → ℂ} {f g : ℂ → ℂ} {r R M : ℝ}

theorem compact (hr : r < R) (hm : 0 < M)
    (hf : ∀ n z, z ∈ disc R → DifferentiableAt ℂ (F n) z)
    (hb : ∀ n z, z ∈ disc R → ‖F n z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧
      TendstoUniformlyOn (F ∘ φ) g atTop (disc r) := by
  have : CompactSpace (disc r) := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  have hs : disc r ⊆ disc R := closedBall_subset_closedBall hr.le
  obtain ⟨φ,G,hφ,ht⟩ := extract (F:=fun n (x : disc r) => F n x)
    (div_pos hm (sub_pos.mpr hr)) (fun n x => hb n x (hs x.property)) (by
      intro n x y
      rw [dist_eq_norm_sub,Subtype.dist_eq,dist_eq_norm_sub]
      exact Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hf n z (hs hz)) (fun _ hz => derivative hr (hf n) (hb n) hz)
        (convex_closedBall _ _) y.property x.property)
  classical
  refine ⟨φ,fun x => if h : x ∈ disc r then G ⟨x,h⟩ else 0,hφ,?_⟩
  rw [tendstoUniformlyOn_iff_restrict]
  simp
  exact ht

theorem identity (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hg : DifferentiableOn ℂ g (ball 0 r))
    (he : ∀ x : ℝ, 0 < x → x < r → f x = g x) : EqOn f g (ball 0 r) := by
  have ht : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  refine (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
    (mem_ball_self hr) (ht.frequently (Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with x hx hx'
  exact he x hx hx'

theorem lift {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {U : I → ℂ → ℂ} (hm : 0 < M)
    (hu : ∀ n z, z ∈ disc R → DifferentiableAt ℂ (U n) z)
    (hb : ∀ n z, z ∈ disc R → ‖U n z‖ ≤ M)
    (hf : ∀ z ∈ disc R, DifferentiableAt ℂ f z)
    (ht : ∀ x : ℝ, 0 < x → x < R → Tendsto (fun n => U n x) l (𝓝 (f x)))
    {z : ℂ} (hz : z ∈ ball 0 R) :
    Tendsto (fun n => (U n z,deriv (U n) z)) l (𝓝 (f z,deriv f z)) := by
  obtain ⟨r,hz',hr⟩ := exists_between (mem_ball.mp hz)
  have hs : ball (0:ℂ) r ⊆ disc R := ball_subset_closedBall.trans (closedBall_subset_closedBall hr.le)
  have hp : 0 < r := dist_nonneg.trans_lt hz'
  refine tendsto_of_subseq_tendsto (fun ns hn => ?_)
  obtain ⟨φ,g,hφ,hg⟩ := compact (F:=U ∘ ns) hr hm (fun n => hu (ns n)) (fun n => hb (ns n))
  have h := (hg.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hd : ∀ᶠ n in atTop, DifferentiableOn ℂ ((U ∘ ns ∘ φ) n) (ball 0 r) :=
    Eventually.of_forall (fun n x hx => (hu _ x (hs hx)).differentiableWithinAt)
  have he : EqOn g f (ball 0 r) := by
    refine identity hp (h.differentiableOn hd isOpen_ball)
      (fun x hx => (hf x (hs hx)).differentiableWithinAt) ?_
    intro x hx hx'
    have hx0 : (x:ℂ) ∈ ball 0 r := by
      simpa [mem_ball,Real.norm_eq_abs,abs_of_pos hx] using hx'
    exact tendsto_nhds_unique (h.tendsto_at hx0) ((ht x hx (hx'.trans hr)).comp
      (hn.comp hφ.tendsto_atTop))
  have hze : g =ᶠ[𝓝 z] f := he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz')
  refine ⟨φ,?_⟩
  rw [← hze.deriv_eq,← hze.eq_of_nhds]
  exact (h.tendsto_at hz').prodMk_nhds ((h.deriv hd isOpen_ball).tendsto_at hz')

end
end GaussianComparison.Quant.NormalDisc
