import GaussianComparison.Attention.ShortcutTunedCapture

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def offRatio (ρ ε : ℝ) (k : ℕ) := ρ^k*ε / suppressed ρ ε k
def ratioFactor (ρ : ℝ) := exp (slowRate ρ-log ρ+log 2)
def mixPower (ρ x : ℝ) := x*(slowRate ρ-log ρ)

variable {ρ M S x p : ℝ} {f s : ℝ → Plane}

theorem SimplexRates.mix_pos (h : SimplexRates ρ) (hx : 0 < x) :
    0 < mixPower ρ x := mul_pos hx (sub_pos.mpr (h.triple.decay.trans h.triple.slow))

theorem SignedBranches.floor_bounds (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hx : 0 < x) (hu : x < p/slowRate ρ) :
    ∀ᶠ L : ℝ in atTop, let ε := shrinkBy p L
                       let k := ⌊x*L⌋₊
                       let c := suppressed ρ ε k
                       let r := offRatio ρ ε k
                       ε ≤ c ∧ c ≤ shrinkBy (p-x*slowRate ρ) L ∧ c ≤ 0.0005 ∧
                       shrinkBy (mixPower ρ x) L ≤ r ∧
                       r ≤ ratioFactor ρ * shrinkBy (mixPower ρ x) L := by
  have hh := h.rates.triple.slow
  have hg := sub_pos.mpr ((lt_div_iff₀ hh).mp hu)
  have ht : (0:ℝ) < 0.0005 := by norm_num
  filter_upwards [eventually_ge_atTop (0:ℝ),(shrinkBy_zero hp).eventually (gt_mem_nhds ht),
    (shrinkBy_zero hg).eventually (gt_mem_nhds ht)] with L hl he ha
  let ε := shrinkBy p L
  let k := ⌊x*L⌋₊
  let c := suppressed ρ ε k
  have hk : (k:ℝ) ≤ x*L := Nat.floor_le (by positivity)
  have hi : x*L < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hd := sub_pos.mpr (h.rates.triple.decay.trans hh)
  have hr : 0 < ρ := by linarith [h.rates.low]
  have hε : 0 < ε := shrinkBy_pos _ _
  have hs : simplexA*ε ≤ S := by unfold simplexA ε; linarith [h.slow.lower]
  obtain ⟨hc,_,hb,_⟩ := h.slow.suppressed_bounds hε hs k
  have hc' : 0 < c := hε.trans_le hc
  have hy : c ≤ shrinkBy (p-x*slowRate ρ) L := by
    apply hb.trans
    apply (log_le_log_iff (mul_pos (pow_pos h.rates.slow_pos _) hε) (shrinkBy_pos _ _)).mp
    rw [log_mul (pow_ne_zero _ h.rates.slow_pos.ne') hε.ne',log_pow,shrinkBy_log]
    change k*slowRate ρ + -(p*L) ≤ _
    rw [shrinkBy_log]
    linarith [mul_le_mul_of_nonneg_right hk hh.le]
  have hw : c ≤ 0.0005 := hy.trans ha.le
  obtain ⟨hl',hu'⟩ := h.slow.suppressed_log hε hs (hw.trans (by norm_num))
  have hm : 0 < offRatio ρ ε k := div_pos (by positivity) hc'
  have hm' : log (offRatio ρ ε k) = k*log ρ + log ε - log c := by
    rw [offRatio,log_div (by positivity) hc'.ne',log_mul (by positivity) hε.ne',log_pow]
  refine ⟨hc,hy,hw,(log_le_log_iff (shrinkBy_pos _ _) hm).mp ?_,
    (log_le_log_iff hm (mul_pos (exp_pos _) (shrinkBy_pos _ _))).mp ?_⟩
  · rw [hm',shrinkBy_log,mixPower]
    unfold c
    linarith [mul_le_mul_of_nonneg_right hk hd.le]
  · rw [hm',log_mul (exp_pos _).ne' (shrinkBy_pos _ _).ne',log_exp,
      shrinkBy_log (mixPower ρ x),mixPower]
    unfold c
    linarith [mul_lt_mul_of_pos_right hi hd]


def cancelMix (ρ p x L : ℝ) := tunedMix (offRatio ρ (shrinkBy p L) ⌊x*L⌋₊)

theorem SignedBranches.second_switch (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hx : 0 < x) (hu : x < p/slowRate ρ) :
    ∀ᶠ L : ℝ in atTop, let δ := cancelMix ρ p x L
                       let b := shrinkBy (mixPower ρ x) L
                       δ < 0 ∧ 0.5*b ≤ |δ| ∧ |δ| ≤ ratioFactor ρ*b ∧
                       reaches (signedPlane ρ δ 1)
                         (restoreAt ρ δ (shrinkBy p L) ⌊x*L⌋₊) (s δ) := by
  have hb := h.floor_bounds hp hx hu
  have ht : Tendsto (fun L => offRatio ρ (shrinkBy p L) ⌊x*L⌋₊) atTop (𝓝 0) := by
    have ha := (shrinkBy_zero (h.rates.mix_pos hx)).const_mul (ratioFactor ρ)
    rw [mul_zero] at ha
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (shrinkBy_zero (h.rates.mix_pos hx)) ha
      (hb.mono fun _ hi => hi.2.2.2.1) (hb.mono fun _ hi => hi.2.2.2.2)
  filter_upwards [hb,ht.eventually h.tuned_capture,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.05))] with L hi ha hu'
  obtain ⟨hc,_,hc',hl,hr⟩ := hi
  have hp' := (shrinkBy_pos _ _).trans_le hl
  have hz := (shrinkBy_pos _ _).trans_le hc
  obtain ⟨h₁,h₂⟩ := tuned_interval hp' hu'.le
  have hn : cancelMix ρ p x L < 0 := by unfold cancelMix; linarith
  dsimp only
  refine ⟨hn,?_,?_,?_⟩
  · rw [abs_of_neg hn,cancelMix]; linarith
  · rw [abs_of_neg hn,cancelMix]; linarith
  · rw [restoreAt,off_coordinates]
    have he := ha hp' _ hz hc'
    unfold cancelMix offRatio
    unfold offRatio at he
    rw [div_mul_cancel₀ _ hz.ne'] at he
    exact he

end
end GaussianComparison.Attention.Shortcut
