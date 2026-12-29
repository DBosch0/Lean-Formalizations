import GaussianComparison.Attention.ShortcutSinkFamily

/-! Paper VII. Uniform entry and rates from compact subsets of a parameterised basin. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set Metric
noncomputable section
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {a : P} {F : P → E → E} {x : E}
  {S : Set E}

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem compact_entry (hc : Continuous (Function.uncurry F)) (hs : IsCompact S)
    (hb : ∀ y ∈ S, reaches (F a) y x) {r : ℝ} (hr : 0 < r)
    (hi : MapsTo (F a) (ball x r) (ball x r)) :
    ∃ N : ℕ, ∃ e > 0, ∀ᶠ t in 𝓝 a, ∀ y ∈ S, ∀ w, dist w y < e →
      dist ((F t)^[N] w) x < r := by
  let U (n : ℕ) := ((F a)^[n]) ⁻¹' ball x r
  have ho : Continuous (F a) := hc.comp (continuous_const.prodMk continuous_id)
  have hm : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n y hy
    change (F a)^[n+1] y ∈ ball x r
    rw [Function.iterate_succ_apply']
    exact hi hy
  have hu : S ⊆ ⋃ n, U n := by
    intro y hy
    obtain ⟨n,hn⟩ := ((hb y hy).eventually (ball_mem_nhds x hr)).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨N,hN⟩ := hs.elim_directed_cover U (fun n => isOpen_ball.preimage (ho.iterate n))
    hu hm.directed_le
  have ht (n : ℕ) : Continuous (fun t : P × E => (F t.1)^[n] t.2) := by
    induction n with
    | zero => exact continuous_snd
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact hc.comp (continuous_fst.prodMk ih)
  have hx : ({a} : Set P) ×ˢ S ⊆ (fun t : P × E => (F t.1)^[N] t.2) ⁻¹' ball x r := by
    rintro ⟨t,y⟩ ⟨ht',hy⟩
    change t = a at ht'
    subst t
    exact hN hy
  obtain ⟨V,W,hv,hw,ha,hS,hT⟩ := generalized_tube_lemma isCompact_singleton hs
    (isOpen_ball.preimage (ht N)) hx
  obtain ⟨e,he,he'⟩ := hs.exists_thickening_subset_open hw hS
  refine ⟨N,e,he,?_⟩
  filter_upwards [hv.mem_nhds (ha (mem_singleton _))] with t h₁ y hy w h₂
  exact hT (a := (t,w)) ⟨h₁,he' (mem_thickening_iff.mpr ⟨y,hy,h₂⟩)⟩

theorem StrongSink.compact_rate (h : StrongSink (F a) x)
    (hc : ContDiff ℝ 1 (Function.uncurry F)) (hs : IsCompact S)
    (hb : ∀ y ∈ S, reaches (F a) y x) :
    ∃ N : ℕ, ∃ e q : ℝ, 0 < e ∧ 0 < q ∧ q < 1 ∧
      ∀ᶠ t in 𝓝 a, ∀ y ∈ S, ∀ w, dist w y < e → ∀ k : ℕ,
        dist ((F t)^[k+N] w) x ≤ q^k + dist (F t x) x/(1-q) := by
  obtain ⟨q₀,hq₀,hq₁,hd⟩ := h.local_bound hc
  obtain ⟨q,hq,hq'⟩ := exists_between hq₁
  have hp := hq₀.trans_lt hq
  rw [nhds_prod_eq] at hd
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hd
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hV (closedBall_mem_nhds x (by norm_num : (0:ℝ) < 1)))
  have step (t : P) (ht : t ∈ U) (w : E) (hw : dist w x < r) :
      dist (F t w) x ≤ q*dist w x+dist (F t x) x := by
    have hf (y : E) (hy : y ∈ closedBall x r) :
        DifferentiableAt ℝ (F t) y ∧ ‖fderiv ℝ (F t) y‖ ≤ q₀ :=
      hUV (a := (t,y)) ⟨ht,(hsub hy).1⟩
    have hl : LipschitzOnWith (⟨q,hp.le⟩ : NNReal) (F t) (closedBall x r) := by
      apply (convex_closedBall x r).lipschitzOnWith_of_nnNorm_fderiv_le
        (𝕜 := ℝ) (fun y hy => (hf y hy).1)
      exact fun y hy => (hf y hy).2.trans hq.le
    exact (dist_triangle _ (F t x) _).trans (add_le_add
      (hl.dist_le_mul w (mem_closedBall.mpr hw.le) x (mem_closedBall_self hr.le)) le_rfl)
  have inv : MapsTo (F a) (ball x r) (ball x r) := by
    intro y hy
    have he := step a (mem_of_mem_nhds hU) y hy
    rw [h.fixed,dist_self,add_zero] at he
    exact he.trans_lt ((mul_le_of_le_one_left dist_nonneg hq'.le).trans_lt hy)
  obtain ⟨N,e,he,hen⟩ := compact_entry hc.continuous hs hb hr inv
  have hm : Tendsto (fun t => dist (F t x) x) (𝓝 a) (𝓝 0) := by
    have hu : Continuous (fun t => dist (F t x) x) :=
      (hc.continuous.comp (continuous_id.prodMk continuous_const)).dist continuous_const
    simpa [h.fixed] using hu.tendsto a
  refine ⟨N,e,q,he,hp,hq',?_⟩
  filter_upwards [hU,hen,hm.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hq') hr))] with
    t ht hentry hsmall y hy w hw k
  change dist (F t x) x < (1-q)*r at hsmall
  have hi (i : ℕ) : dist ((F t)^[i+N] w) x < r ∧
      dist ((F t)^[i+N] w) x ≤ q^i + dist (F t x) x/(1-q) := by
    induction i with
    | zero =>
      rw [zero_add,pow_zero]
      have hj := hentry y hy w hw
      exact ⟨hj,(mem_closedBall.mp (hsub (mem_closedBall.mpr hj.le)).2).trans
        (le_add_of_nonneg_right (div_nonneg dist_nonneg (by linarith)))⟩
    | succ i ih =>
      rw [Nat.succ_add,Function.iterate_succ_apply',pow_succ']
      have hj := step t ht _ ih.1
      refine ⟨hj.trans_lt ?_,hj.trans ?_⟩
      · nlinarith [mul_lt_mul_of_pos_left ih.1 hp]
      · have hx := mul_le_mul_of_nonneg_left ih.2 hp.le
        linarith [div_mul_cancel₀ (dist (F t x) x) (by linarith : 1-q ≠ 0)]
  exact (hi k).2

end
end GaussianComparison.Attention.Shortcut
