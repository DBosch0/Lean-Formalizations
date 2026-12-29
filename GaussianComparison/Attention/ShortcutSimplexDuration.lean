import GaussianComparison.Attention.ShortcutSimplexScales
import GaussianComparison.Attention.ShortcutSimplexCapture
import GaussianComparison.Attention.ShortcutSimplexOff

/-! Paper VII. The full planar duration law, including all late switches. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def restoreAt (ρ δ ε : ℝ) (k : ℕ) := (signedPlane ρ δ 0)^[k] (ε,ε)

def SwitchBand (ρ δ ε t D : ℝ) (x y : Plane) :=
  ∀ k : ℕ, ((k:ℝ) ≤ t-D → reaches (signedPlane ρ δ 1) (restoreAt ρ δ ε k) x) ∧
    (t+D ≤ (k:ℝ) → reaches (signedPlane ρ δ 1) (restoreAt ρ δ ε k) y)

variable {ρ M S δ ε e D p γ : ℝ} {f s : ℝ → Plane}

theorem BranchBasin.duration (h : BranchBasin ρ M S δ e f s)
    (hD : ScaleMargin (fastRate ρ) (slowRate ρ) e D)
    (hd : 0 < δ) (hp : 0 < ε) (he : ε < e)
    (ht : (-log ε)*δ^2 ≤ 0.45*log 1.08) :
    SwitchBand ρ δ ε (mainScale (fastRate ρ) (slowRate ρ) (log ρ) (-log ε) (-log δ))
      D (f δ) (s δ) := by
  intro k
  have hr := h.pair.rates
  have ha : 0 < ρ := by linarith [hr.low]
  have hh : simplexA*ε ≤ S := by unfold simplexA; linarith [h.small,h.pair.slow.lower]
  let m := ρ^k*ε
  let c := suppressed ρ ε k
  have hm : 0 < m := by unfold m; positivity
  have hm' : m ≤ ε := mul_le_of_le_one_left hp.le (pow_le_one₀ ha.le hr.high.le)
  have hm'' : log m = -(-log ε)+(k:ℝ)*log ρ := by
    unfold m
    rw [log_mul (by positivity) hp.ne',log_pow]
    ring
  obtain ⟨hc,hs,hu,_⟩ := h.pair.slow.suppressed_bounds hp hh k
  have hc' : 0 < c := hp.trans_le hc
  have hl : log c ≤ -(-log ε)+k*slowRate ρ := by
    have ht' := log_le_log hc' hu
    rw [log_mul (pow_ne_zero _ hr.slow_pos.ne') hp.ne',log_pow] at ht'
    unfold slowRate
    linarith
  have hT := neg_nonneg.mpr (log_nonpos hp.le (by linarith [h.small]))
  have hG := neg_nonneg.mpr (log_nonpos hd.le (by linarith [h.mix,h.small,le_abs_self δ]))
  rw [restoreAt,off_coordinates]
  by_cases hsmall : c < 0.01
  · have hz : ShortStart δ (m,c) := by
      have heq : ‖(m,c)‖ = c := by
        rw [Prod.norm_def]
        simp only [Real.norm_eq_abs,abs_of_pos hm,abs_of_pos hc']
        exact max_eq_right (hm'.trans hc)
      refine ⟨by rw [heq]; exact hc',by rw [heq]; exact hsmall,?_⟩
      rw [heq]
      exact (mul_le_mul_of_nonneg_right (neg_le_neg (log_le_log hp hc)) (sq_nonneg _)).trans ht
    have hlog := (h.pair.slow.suppressed_log hp hh hsmall.le).1
    have hb := hr.triple.band hD hm hc' hd hm'' (G := -log δ) (neg_neg _).symm
      (by rw [neg_neg]; exact hlog) hl
    have hw := h.positive hz hd.le hm hc'
    exact ⟨fun hk => hw.1 (hb.1 hk),fun hk => hw.2 (hb.2 hk)⟩
  · refine ⟨fun hk => (hsmall (hr.triple.early_small hD hT hG hl hk)).elim,fun _ =>
      h.slow (m,c) (le_of_not_gt hsmall) hs ?_⟩
    exact (abs_of_pos hm).le.trans_lt (hm'.trans_lt he)


def shrinkBy (p L : ℝ) := exp (-(p*L))

theorem shrinkBy_pos (p L : ℝ) : 0 < shrinkBy p L := exp_pos _

theorem shrinkBy_zero (hp : 0 < p) : Tendsto (shrinkBy p) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hp)

theorem shrinkBy_log (p L : ℝ) : log (shrinkBy p L) = -(p*L) := log_exp _

theorem shrinkBy_power (p : ℝ) {d : ℝ} (hd : 0 < d) : shrinkBy p (log d) = d^(-p) := by
  rw [rpow_def_of_pos hd,shrinkBy]
  congr 1
  ring

theorem shrink_cost (p : ℝ) (hg : 0 < γ) :
    Tendsto (fun L : ℝ => (p*L)*shrinkBy γ L^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℝ => 2*γ*L) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity : 0 < 2*γ)
  have hi := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul (p/(2*γ))
  rw [mul_zero] at hi
  refine hi.congr' (Eventually.of_forall fun L => ?_)
  simp only [Function.comp_apply,pow_one,shrinkBy,sq,← exp_add]
  rw [show -(γ*L)+-(γ*L) = -(2*γ*L) by ring]
  field_simp

theorem SignedBranches.duration_log (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hg : 0 < γ) :
    ∃ D > 0, ∀ᶠ L : ℝ in atTop,
      SwitchBand ρ (shrinkBy γ L) (shrinkBy p L)
        (mainScale (fastRate ρ) (slowRate ρ) (log ρ) p γ*L)
        D (f (shrinkBy γ L)) (s (shrinkBy γ L)) := by
  obtain ⟨e,he,hb⟩ := h.basins
  obtain ⟨D,hD⟩ := h.rates.triple.margin e
  refine ⟨D,hD.pos,?_⟩
  have ht := mul_pos (by norm_num : (0:ℝ) < 0.45) (log_pos (by norm_num : (1:ℝ) < 1.08))
  filter_upwards [(shrinkBy_zero hg).eventually hb,(shrinkBy_zero hp).eventually
    (gt_mem_nhds he),(shrink_cost p hg).eventually (gt_mem_nhds ht),
    eventually_ge_atTop (0:ℝ)] with L h₁ h₂ h₃ h₄
  have hi := h₁.duration hD (shrinkBy_pos _ _) (shrinkBy_pos _ _) h₂
    (by rw [shrinkBy_log,neg_neg]; exact h₃.le)
  rw [shrinkBy_log,shrinkBy_log,neg_neg,neg_neg,mainScale_linear _ _ _ _ _ h₄] at hi
  exact hi

theorem SignedBranches.duration_dimension (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hg : 0 < γ) :
    ∃ D > 0, ∀ᶠ d : ℕ in atTop,
      SwitchBand ρ ((d:ℝ)^(-γ)) ((d:ℝ)^(-p))
        (mainScale (fastRate ρ) (slowRate ρ) (log ρ) p γ*log d)
        D (f ((d:ℝ)^(-γ))) (s ((d:ℝ)^(-γ))) := by
  obtain ⟨D,hd,ht⟩ := h.duration_log hp hg
  refine ⟨D,hd,?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually ht,
    eventually_gt_atTop (0:ℕ)] with d h₁ h₂
  have hh : 0 < (d:ℝ) := by exact_mod_cast h₂
  simpa only [Function.comp_apply,shrinkBy_power _ hh] using h₁

end
end GaussianComparison.Attention.Shortcut
