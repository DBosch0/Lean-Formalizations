import GaussianComparison.Topology.Brouwer

/-! Compact fixed points with a measurable choice of solution. -/
open Set Metric MeasureTheory Topology
noncomputable section
namespace GaussianComparison.Limit.Adaptive
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem approx {K : Set E} (hk : IsCompact K) (f : E → E) (hf : Continuous f)
    (h : ∀ x, f x ∈ K) {ε : ℝ} (he : 0 < ε) : ∃ y, ‖y - f y‖ ≤ ε := by
  classical
  obtain ⟨s,_,hs,hs'⟩ := hk.finite_cover_balls he
  let : Fintype s := hs.fintype
  let w (x : E) (y : s) := max (ε - dist x (y : E)) 0
  let d (x : E) := ∑ y, w x y
  have hw (y : s) : Continuous fun x => w x y := by unfold w; fun_prop
  have hd : Continuous d := continuous_finsetSum _ fun i _ => hw i
  have hp (x : E) : 0 < d (f x) := by
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs' (h x))
    exact Finset.sum_pos' (fun i _ => le_max_right _ _)
      ⟨⟨y,hy⟩, Finset.mem_univ _, lt_max_of_lt_left (sub_pos.mpr (mem_ball.mp hy'))⟩
  let W (x : E) : EuclideanSpace ℝ s := WithLp.toLp 2 (fun y => w x y)
  have hc : Continuous W := by
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hw)
  let L (v : EuclideanSpace ℝ s) := ∑ y, v y • (y : E)
  have hl : Continuous L := by unfold L; fun_prop
  let g (x : E) := (d (f x))⁻¹ • W (f x)
  have hg : Continuous g := ((hd.comp hf).inv₀ (fun x => (hp x).ne')).smul (hc.comp hf)
  -- Bound the normalized weights on the compact image.
  have hdc : ∀ x ∈ K, 0 < d x := by
    intro x hx
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs' hx)
    exact Finset.sum_pos' (fun i _ => le_max_right _ _)
      ⟨⟨y,hy⟩, Finset.mem_univ _, lt_max_of_lt_left (sub_pos.mpr (mem_ball.mp hy'))⟩
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn
    ((hd.continuousOn.inv₀ (fun x hx => (hdc x hx).ne')).smul hc.continuousOn)
  obtain ⟨v,_,hv⟩ := GaussianComparison.Brouwer.brouwer (c := 0) (R := max R 0)
    (le_max_right _ _) (hg.comp hl).continuousOn (fun v _ =>
      mem_closedBall_zero_iff.mpr ((hR _ (h (L v))).trans (le_max_left _ _)))
  let x := f (L v)
  have hx : x ∈ K := h _
  refine ⟨L v,?_⟩
  have heq : L v = (d x)⁻¹ • ∑ y : s, w x y • (y : E) := by
    change g (L v) = v at hv
    conv_lhs => rw [← hv]
    simp [L,g,W,Finset.smul_sum,smul_smul,x]
  change ‖L v - x‖ ≤ ε
  have ee : (d x)⁻¹ • (∑ y : s, w x y • (y : E)) - x =
      (d x)⁻¹ • (∑ y : s, w x y • ((y : E) - x)) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [show (∑ y, w x y) = d x from rfl, smul_sub, inv_smul_smul₀ (hdc x hx).ne']
  rw [heq, ee, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hdc x hx)),
    inv_mul_le_iff₀ (hdc x hx)]
  unfold d
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ w x y from le_max_right _ _)]
  by_cases hh : dist x (y : E) ≤ ε
  · rw [dist_comm,dist_eq_norm] at hh
    exact mul_le_mul_of_nonneg_left hh (le_max_right _ _)
  · simp [w,max_eq_right (sub_nonpos.mpr (not_le.mp hh).le)]

theorem compact_fixed {K : Set E} (hk : IsCompact K) (f : E → E) (hf : Continuous f)
    (h : ∀ x, f x ∈ K) : ∃ x ∈ K, f x = x := by
  obtain ⟨u,hu,hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y hy using fun i => approx hk f hf h (hu'.1 i)
  obtain ⟨x,hx,φ,hφ,ht⟩ := hk.tendsto_subseq (fun i => h (y i))
  have hs : Filter.Tendsto (fun i => y i - f (y i)) Filter.atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => hy i) hu'.2
  have ht' : Filter.Tendsto (y ∘ φ) Filter.atTop (𝓝 x) := by
    simpa [Function.comp_def] using (hs.comp hφ.tendsto_atTop).add ht
  exact ⟨x,hx,tendsto_nhds_unique ((hf.tendsto x).comp ht') ht⟩

/-- Select the least Cantor parameter in each compact fixed point fibre. -/
theorem select_fixed {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hk : IsCompact K) (hn : K.Nonempty)
    (F : Ω → E → E) (hf : Continuous (Function.uncurry F)) (h : ∀ ω x, F ω x ∈ K) :
    ∃ b : Ω → E, Measurable b ∧ ∀ ω, F ω (b ω) = b ω := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let : Nonempty K := hn.to_subtype
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  obtain ⟨g,hg,hg'⟩ := exists_nat_bool_continuous_surjective_of_compact K
  let q : cantorSet → E := fun t => (g (cantorSetHomeomorphNatToBool t)).val
  have hq : Continuous q := continuous_subtypeVal.comp (hg.comp cantorSetHomeomorphNatToBool.continuous)
  let S (ω : Ω) : Set cantorSet := {t | F ω (q t) = q t}
  have hc : IsClosed {z : Ω × cantorSet | z.2 ∈ S z.1} :=
    isClosed_eq (hf.comp (continuous_fst.prodMk (hq.comp continuous_snd))) (hq.comp continuous_snd)
  have he (ω : Ω) : (S ω).Nonempty := by
    obtain ⟨x,hx,hfx⟩ := compact_fixed hk (F ω) (hf.comp (continuous_const.prodMk continuous_id)) (h ω)
    obtain ⟨t,ht⟩ := (hg'.comp cantorSetHomeomorphNatToBool.surjective) ⟨x,hx⟩
    have e : q t = x := congrArg Subtype.val ht
    exact ⟨t,by change F ω (q t) = q t; rw [e,hfx]⟩
  have hs (ω : Ω) : IsCompact (S ω) :=
    (hc.preimage (continuous_const (y := ω) |>.prodMk (continuous_id (X := cantorSet)))).isCompact
  choose b hb hmin using fun ω => (hs ω).exists_isMinOn (he ω) continuous_subtypeVal.continuousOn
  have hm : Measurable (fun ω => (b ω : ℝ)) := by
    apply measurable_of_Iic
    intro x
    have hh := isClosedMap_fst_of_compactSpace _ (hc.inter (isClosed_le
      (continuous_subtypeVal.comp continuous_snd) (continuous_const (y := x))))
    have eq : (fun ω => (b ω : ℝ)) ⁻¹' Iic x =
        Prod.fst '' {z : Ω × cantorSet | z.2 ∈ S z.1 ∧ (z.2 : ℝ) ≤ x} := by
      ext ω
      constructor
      · exact fun hz => ⟨(ω,b ω),⟨hb ω,hz⟩,rfl⟩
      · rintro ⟨⟨ω,t⟩,⟨ht,hl⟩,rfl⟩
        exact (hmin ω ht).trans hl
    rw [eq]
    exact hh.measurableSet
  exact ⟨q ∘ b,hq.measurable.comp (show Measurable b from hm.subtype_mk),hb⟩

end GaussianComparison.Limit.Adaptive
