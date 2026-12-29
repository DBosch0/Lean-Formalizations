import GaussianComparison.Limit.QRadial

/-! Sharpness in Paper I, lemma gedge. We use Paper III's counting estimates.
At aspect ratio one we restrict to a slightly narrower Gaussian matrix. -/
open Matrix Finset MeasureTheory Real Filter Topology
noncomputable section
namespace GaussianComparison.Limit

private lemma no_small_eig_gt {α t : ℝ} (ha : 1 < α) {n p : ℕ → ℕ} (hs : Sizes α n p)
    (ht : (√α - 1)^2 < t) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun _ => {X | cntX X t = 0} := by
  have ha0 : 0 < α := by linarith
  let δ := t / α - wm α
  have hd : 0 < δ := sub_pos.mpr ((lt_div_iff₀ ha0).mpr (by
    rw [mul_comm, alpha_wm ha0]; exact ht))
  have hg := PhiM_gap (e := wm α) ha
    ⟨le_rfl, (lt_trans (wm_lt_one ha) (one_lt_wp ha)).le⟩ hd
  have hp : 0 < PhiM α (wm α + δ) := lt_of_le_of_lt (by unfold PhiM; exact measureReal_nonneg) hg
  have h := cnt_lower ha hs (lam := wm α + δ) (add_pos (wm_pos ha) hd) hp
  rw [show α * (wm α + δ) = t by unfold δ; field_simp; ring] at h
  refine probTo0_of_subset (Eventually.of_forall fun j X hx => ?_) h
  change cntX X t = 0 at hx
  simp [hx]

private lemma no_small_eig_one {t : ℝ} (ht : 0 < t) {n p : ℕ → ℕ} (hs : Sizes 1 n p) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun _ => {X | cntX X t = 0} := by
  obtain ⟨q,hq,hqt⟩ : ∃ q : ℝ, 1 < q ∧ (√q - 1)^2 < t := by
    have hc : Continuous (fun x : ℝ => (√x - 1)^2) := by fun_prop
    have h1 : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
    have h2 : ∀ᶠ x : ℝ in 𝓝[>] 1, (√x - 1)^2 < t :=
      (hc.continuousWithinAt (s := Set.Ioi 1) (x := 1)).eventually (gt_mem_nhds (by simpa using ht))
    exact (h1.and h2).exists
  have hq0 : 0 < q := by linarith
  let M := fun j => max 1 ⌊q⁻¹ * (p j : ℝ)⌋₊
  have hm : ∀ j, 0 < M j := fun j => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hmp : ∀ j, M j ≤ p j := fun j => max_le (hs.pos j).2 (Nat.floor_le_of_le
    (by simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hq.le) (Nat.cast_nonneg (α := ℝ) (p j))))
  have tp : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  have tf := (tendsto_nat_floor_atTop.comp (tp.const_mul_atTop (inv_pos.mpr hq0)))
  have he : ∀ᶠ j in atTop, M j = ⌊q⁻¹ * (p j : ℝ)⌋₊ :=
    (tf.eventually_ge_atTop 1).mono fun _ h => max_eq_right h
  have tr : Tendsto (fun j => (M j : ℝ) / p j) atTop (𝓝 q⁻¹) := by
    refine ((tendsto_nat_floor_mul_div_atTop (inv_pos.mpr hq0).le).comp tp).congr' ?_
    filter_upwards [he] with j hj
    simp [hj]
  have hs' : Sizes q n M := by
    refine ⟨fun j => ⟨(hs.pos j).1, hm j⟩, tf.congr' (he.mono fun _ h => h.symm), ?_⟩
    have h := hs.ratio.div tr (inv_ne_zero hq0.ne')
    rw [one_div, inv_inv] at h
    exact h.congr' (Eventually.of_forall fun j => div_div_div_cancel_right₀
      (by exact_mod_cast (hs.pos j).2.ne' : (p j : ℝ) ≠ 0) _ _)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) (no_small_eig_gt hq hs' hqt)
  rw [measureReal_def, measureReal_def, Xlaw_apply _ _ (hs.pos j).2, Xlaw_apply _ _ (hm j)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (le_trans (measure_mono fun G hG => ?_)
    (Ridge.mp_preimage_le (mp_restr (le_refl (n j)) (hmp j)) _))
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hG ⊢
  have h := cnt_lower_step (le_refl (n j)) (hmp j) (hm j) G t
  rw [hG, Nat.cast_zero, sub_self, add_zero] at h
  have ht' : t ≤ t * p j / M j := (le_div_iff₀ (by exact_mod_cast hm j : (0 : ℝ) < M j)).mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmp j)) ht.le)
  exact Nat.eq_zero_of_le_zero ((cntX_mono _ ht').trans (by exact_mod_cast h))

/-- The constant-diagonal example of Paper I: the least eigenvalue of XᵀX
converges in probability to the Gordon edge, including the square limit. -/
theorem gedge_sharp {α : ℝ} (ha : 1 ≤ α) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    ConvProb (fun j => Xlaw (n j) (p j))
      (fun _ X => sInf (Set.range (isHermitian_conjTranspose_mul_self X).eigenvalues))
      ((√α - 1)^2) := by
  intro ε hε
  let a := (√α - 1)^2
  have hu : ProbTo0 (fun j => Xlaw (n j) (p j)) fun _ => {X | cntX X (a + ε) = 0} := by
    rcases ha.eq_or_lt with h|h
    · subst α; exact no_small_eig_one (by simpa [a] using hε) hs
    exact no_small_eig_gt h hs (lt_add_of_pos_right _ hε)
  have hl : ProbTo0 (fun j => Xlaw (n j) (p j)) fun _ => {X | cntX X (a - ε) ≠ 0} := by
    rcases ha.eq_or_lt with h|h
    · subst α
      have hn : a - ε < 0 := by simp [a, hε]
      have hz : ∀ j (X : Matrix (Fin (n j)) (Fin (p j)) ℝ), cntX X (a - ε) = 0 := by
        intro j X
        rw [cntX_eq, Finset.card_eq_zero]
        exact Finset.filter_eq_empty_iff.mpr fun k _ =>
          not_le.mpr (hn.trans_le ((posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg k))
      simp [ProbTo0, hz]
    have h0 : 0 < α := by linarith
    have hl := edge_low h hs (δ := ε / α) (by positivity)
    rw [mul_sub, alpha_wm h0, mul_div_cancel₀ _ h0.ne'] at hl
    exact hl
  refine probTo0_of_subset (Eventually.of_forall fun j X hx => ?_) (probTo0_union hl hu)
  let f := (isHermitian_conjTranspose_mul_self X).eigenvalues
  change ε < |sInf (Set.range f) - a| at hx
  have : Nonempty (Fin (p j)) := ⟨⟨0, (hs.pos j).2⟩⟩
  obtain ⟨k,hk⟩ := (Set.range_nonempty f).csInf_mem (Set.finite_range f)
  rcases lt_abs.mp hx with h|h
  · right
    rw [Set.mem_ofPred_eq, cntX_eq, Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff.mpr fun i _ => not_le.mpr
      (lt_of_lt_of_le (by linarith : a + ε < sInf (Set.range f))
        (csInf_le (Set.finite_range f).bddBelow (Set.mem_range_self i)))
  · left
    rw [Set.mem_ofPred_eq, cntX_eq]
    exact (Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change f k ≤ a - ε; linarith⟩⟩).ne'

end GaussianComparison.Limit
