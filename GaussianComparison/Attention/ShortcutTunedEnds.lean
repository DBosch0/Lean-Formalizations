import GaussianComparison.Attention.ShortcutTunedScale

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

variable {ρ M S x p γ B : ℝ} {f s : ℝ → Plane} {D : ℝ → ℝ}

theorem shrink_controls (hp : 0 < p) (hg : 0 < γ)
    (hb : ∀ᶠ L in atTop, |D L| ≤ B*shrinkBy γ L) :
    Tendsto D atTop (𝓝 0) ∧ ∀ᶠ L in atTop, ∀ δ : ℝ, |δ| ≤ |D L| →
      ∀ z : Plane, shrinkBy p L ≤ ‖z‖ → ‖z‖ < 0.01 → ShortStart δ z := by
  have ht := (shrinkBy_zero hg).const_mul B
  rw [mul_zero] at ht
  have hu := (shrink_cost p hg).const_mul (B^2)
  rw [mul_zero] at hu
  refine ⟨squeeze_zero_norm' hb ht,?_⟩
  have hv := mul_pos (by norm_num : (0:ℝ) < 0.45) (log_pos (by norm_num : (1:ℝ) < 1.08))
  filter_upwards [hb,eventually_ge_atTop (0:ℝ),hu.eventually (gt_mem_nhds hv)] with
    L ha hl he δ hd z hz hs
  refine ⟨(shrinkBy_pos _ _).trans_le hz,hs,?_⟩
  have hi := log_le_log (shrinkBy_pos _ _) hz
  rw [shrinkBy_log] at hi
  have hw := pow_le_pow_left₀ (abs_nonneg δ) (hd.trans ha) 2
  rw [sq_abs,mul_pow] at hw
  change B^2*(p*L*shrinkBy γ L^2) < _ at he
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg δ),
    mul_le_mul_of_nonneg_left hw (mul_nonneg hp.le hl),he]

theorem SignedBranches.first_switch (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hg : 0 < γ) (hb : ∀ᶠ L in atTop, |D L| ≤ B*shrinkBy γ L) :
    ∀ᶠ L in atTop, reaches (signedPlane ρ (D L) 1)
      (shrinkBy p L,shrinkBy p L) (f (D L)) := by
  obtain ⟨e,_,ht⟩ := h.basins
  obtain ⟨hd,hz⟩ := shrink_controls hp hg hb
  have hu : Tendsto (fun L : ℝ => ((fastRate ρ-slowRate ρ)*p)*L) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos (sub_pos.mpr h.rates.triple.gap) hp)
  filter_upwards [hd.eventually ht,hz,(shrinkBy_zero hp).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 0.01)),hu.eventually
    (eventually_gt_atTop (-fastRate ρ*log (e/4)))] with L ha hs he hi
  have hl := shrinkBy_pos p L
  have hn : ‖(shrinkBy p L,shrinkBy p L)‖ = shrinkBy p L := by
    simp [Prod.norm_def,abs_of_pos hl]
  apply ha.signed (hs _ le_rfl _ hn.ge (hn.trans_lt he)) hl hl (abs_of_pos hl).le
  · dsimp only
    rw [abs_of_pos hl]
    exact mul_le_of_le_one_left hl.le (by linarith [ha.mix,ha.small])
  · dsimp only
    rw [signedClock,shrinkBy_log]
    linarith


theorem SignedBranches.last_switch (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hd : Tendsto D atTop (𝓝 0)) :
    ∀ᶠ L in atTop, ∀ k : ℕ, p*L+log 2 ≤ k*slowRate ρ →
      reaches (signedPlane ρ (D L) 1) (restoreAt ρ (D L) (shrinkBy p L) k) (s (D L)) := by
  obtain ⟨e,he,ht⟩ := h.basins
  filter_upwards [hd.eventually ht,(shrinkBy_zero hp).eventually (gt_mem_nhds he)]
    with L ha hu k hk
  have hl := shrinkBy_pos p L
  have hs : simplexA*shrinkBy p L ≤ S := by unfold simplexA; linarith [ha.small,h.slow.lower]
  obtain ⟨hc,hc',_,_⟩ := h.slow.suppressed_bounds hl hs k
  have hr : 0 < ρ := by linarith [h.rates.low]
  rw [restoreAt,off_coordinates]
  apply ha.slow _ _ hc'
  · dsimp only
    rw [abs_of_pos (by positivity : 0 < ρ^k*shrinkBy p L)]
    exact (mul_le_of_le_one_left hl.le (pow_le_one₀ hr.le h.rates.high.le)).trans_lt hu
  · dsimp only
    by_contra! hn
    have hw := (h.slow.suppressed_log hl hs hn.le).1
    rw [shrinkBy_log] at hw
    linarith [log_neg (hl.trans_le hc) (hn.trans (by norm_num))]

theorem SignedBranches.ceil_switch (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hd : Tendsto D atTop (𝓝 0)) :
    ∀ᶠ L in atTop, reaches (signedPlane ρ (D L) 1)
      (restoreAt ρ (D L) (shrinkBy p L) ⌈(p/slowRate ρ+1)*L⌉₊) (s (D L)) := by
  have hh := h.rates.triple.slow
  filter_upwards [h.last_switch hp hd,eventually_ge_atTop (log 2/slowRate ρ)] with L ha hl
  apply ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hh.le)
  linarith [(div_le_iff₀ hh).mp hl,congrArg (fun a => a*L) (div_mul_cancel₀ p hh.ne')]

end
end GaussianComparison.Attention.Shortcut
