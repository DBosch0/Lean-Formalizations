import GaussianComparison.Attention.ShortcutBasin

/-! Paper VII. Continuation of a locally attracting branch with a common basin ball. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set
noncomputable section

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : P → E → E} {a : P} {x y : E} {z : P → E} {q : ℝ}

structure Continues (F : P → E → E) (a : P) (x : E) (q : ℝ) (z : P → E) : Prop where
  base : z a = x
  limit : Tendsto z (𝓝 a) (𝓝 x)
  fixed : ∀ᶠ t in 𝓝 a, F t (z t) = z t
  stable : ∀ᶠ t in 𝓝 a, attracts (F t) (z t)
  drift : ∀ᶠ t in 𝓝 a, (1-q)*dist (z t) x ≤ dist (F t x) x
  basin : ∀ᶠ t in 𝓝 (a,x), reaches (F t.1) t.2 (z t.1)

omit [NormedSpace ℝ E] in
theorem Continues.basin_near (h : Continues F a x q z)
    (hc : Continuous (Function.uncurry F)) (hy : reaches (F a) y x) :
    ∀ᶠ t in 𝓝 (a,y), reaches (F t.1) t.2 (z t.1) := by
  have ht : Tendsto (fun n : ℕ => (a,(F a)^[n] y)) atTop (𝓝 (a,x)) :=
    tendsto_const_nhds.prodMk_nhds hy
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_eventually_nhds.mpr h.basin)).exists
  have hi : Continuous (fun t : P × E => (t.1,(F t.1)^[n] t.2)) := by
    clear hn
    induction n with
    | zero => exact continuous_id
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact continuous_fst.prodMk (hc.comp ih)
  filter_upwards [hi.continuousAt.eventually hn] with t hty
  exact (shift_reaches _ _ _ n).mp hty

omit [NormedSpace ℝ E] in
private theorem eventually_choose {R : P → E → Prop} (h : ∀ᶠ t in 𝓝 a, ∃ w, R t w) :
    ∃ z : P → E, ∀ᶠ t in 𝓝 a, R t (z t) := by
  classical
  refine ⟨fun t => if ht : ∃ w, R t w then ht.choose else 0,?_⟩
  filter_upwards [h] with t ht
  rw [dite_eq_left ht]
  exact ht.choose_spec

theorem continue_at [CompleteSpace E] (hc : Continuous (Function.uncurry F))
    (hx : F a x = x) (hq : 0 ≤ q) (hq' : q < 1)
    (hder : ∀ᶠ t in 𝓝 (a,x), DifferentiableAt ℝ (F t.1) t.2 ∧
      ‖fderiv ℝ (F t.1) t.2‖ ≤ q) :
    ∃ z, Continues F a x q z := by
  rw [nhds_prod_eq] at hder
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hder
  obtain ⟨r,hr,hV'⟩ := nhds_basis_closedBall.mem_iff.mp hV
  let L : NNReal := ⟨q,hq⟩
  let S := closedBall x r
  have hm : Tendsto (fun t => dist (F t x) x) (𝓝 a) (𝓝 0) := by
    have he : Continuous (fun t => dist (F t x) x) :=
      (hc.comp (continuous_id.prodMk continuous_const)).dist continuous_const
    simpa [hx] using he.tendsto a
  have hh : ∀ᶠ t in 𝓝 a, ∃ w ∈ ball x r, F t w = w ∧ attracts (F t) w ∧
      (1-q)*dist w x ≤ dist (F t x) x ∧ ∀ y ∈ S, reaches (F t) y w := by
    filter_upwards [hU,hm.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hq') hr))] with t ht hb
    have hd (y : E) (hy : y ∈ S) :
        DifferentiableAt ℝ (F t) y ∧ ‖fderiv ℝ (F t) y‖ ≤ q := hUV (a := (t,y)) ⟨ht,hV' hy⟩
    have hl : LipschitzOnWith L (F t) S := by
      apply (convex_closedBall x r).lipschitzOnWith_of_nnNorm_fderiv_le
        (𝕜 := ℝ) (fun y hy => (hd y hy).1)
      exact fun y hy => (hd y hy).2
    have hs : x ∈ S := mem_closedBall_self hr.le
    have hi : MapsTo (F t) S S := by
      intro y hy
      have he : dist (F t y) (F t x) ≤ q*r :=
        (hl.dist_le_mul y hy x hs).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hq)
      exact mem_closedBall.mpr ((dist_triangle _ (F t x) _).trans (by
        change dist (F t x) x < (1-q)*r at hb
        linarith))
    have hc' : ContractingWith L (hi.restrict (F t) S S) :=
      ⟨hq',LipschitzWith.of_dist_le_mul fun b c => hl.dist_le_mul b b.property c c.property⟩
    obtain ⟨w,hw,hf,_⟩ := ContractingWith.exists_fixedPoint'
      isClosed_closedBall.isComplete hi hc' hs (edist_ne_top _ _)
    change F t w = w at hf
    have step (y : E) (hy : y ∈ S) : dist (F t y) w ≤ q*dist y w := by
      have hle := hl.dist_le_mul y hy w hw
      rw [hf] at hle
      exact hle
    have he : (1-q)*dist w x ≤ dist (F t x) x := by
      have hp := step x hs
      rw [dist_comm (F t x),dist_comm x] at hp
      linarith [dist_triangle w (F t x) x]
    have hw' : dist w x < r := lt_of_mul_lt_mul_left (he.trans_lt hb) (by linarith : 0 ≤ 1-q)
    refine ⟨w,mem_ball.mpr hw',hf,⟨r-dist w x,q,by linarith,hq,hq',fun y hy =>
      step y (mem_closedBall.mpr (by linarith [dist_triangle y w x]))⟩,he,?_⟩
    intro y hy
    apply tendsto_iff_dist_tendsto_zero.mpr
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (dist y w)
    rw [zero_mul] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => dist_nonneg) ?_
    intro n
    change dist ((F t)^[n] y) w ≤ q^n * dist y w
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (step _ (hi.iterate n hy)).trans (mul_le_mul_of_nonneg_left ih hq)
  obtain ⟨z,hz⟩ := eventually_choose hh
  have ht : Tendsto z (𝓝 a) (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hp := hm.div_const (1-q)
    rw [zero_div] at hp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hp (Eventually.of_forall fun _ => dist_nonneg)
    filter_upwards [hz] with t ht
    rw [le_div_iff₀ (by linarith : 0 < 1-q),mul_comm]
    exact ht.2.2.2.1
  refine ⟨z,?_,ht,hz.mono fun _ h => h.2.1,
    hz.mono fun _ h => h.2.2.1,hz.mono fun _ h => h.2.2.2.1,?_⟩
  · have he := hz.self_of_nhds.2.2.2.1
    rw [hx,dist_self] at he
    exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right he (by linarith : 0 < 1-q)) dist_nonneg)
  · filter_upwards [continuous_fst.continuousAt.eventually hz,
      continuous_snd.continuousAt.eventually (closedBall_mem_nhds x hr)] with t h₁ h₂
    exact h₁.2.2.2.2 _ h₂


omit [NormedSpace ℝ E] in
theorem Continues.compact_basin (h : Continues F a x q z)
    (hc : Continuous (Function.uncurry F)) {S : Set E} (hs : IsCompact S)
    (hb : ∀ y ∈ S, reaches (F a) y x) :
    ∃ r > 0, ∀ᶠ t in 𝓝 a, ∀ y ∈ S, ∀ w, dist w y < r → reaches (F t) w (z t) := by
  let T := {t : P × E | reaches (F t.1) t.2 (z t.1)}
  have hi : ({a} : Set P) ×ˢ S ⊆ interior T := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t = a at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h.basin_near hc (hb y hy))
  obtain ⟨U,V,hU,hV,ha,hS,hT⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior hi
  obtain ⟨r,hr,hr'⟩ := hs.exists_thickening_subset_open hV hS
  refine ⟨r,hr,?_⟩
  filter_upwards [hU.mem_nhds (ha (mem_singleton a))] with t ht y hy w hw
  have hw' := hr' (mem_thickening_iff.mpr ⟨y,hy,hw⟩)
  exact interior_subset (hT (a := (t,w)) ⟨ht,hw'⟩)

end
end GaussianComparison.Attention.Shortcut
