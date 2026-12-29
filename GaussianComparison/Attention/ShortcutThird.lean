import GaussianComparison.Attention.ShortcutReflect
import GaussianComparison.Attention.ShortcutTunedEnds

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

variable {ρ M S x y p γ B e δ L a : ℝ} {f s : ℝ → Plane} {z : Plane}

def thirdSlope (ρ a γ : ℝ) := (fastRate ρ-slowRate ρ)*a-slowRate ρ*γ

theorem SimplexRates.third_clock (h : SimplexRates ρ) (hm : 0 < z.1) (hc : 0 < z.2)
    (hd : 0.5*shrinkBy γ L ≤ δ) (hu : z.2 ≤ 2*shrinkBy a L) :
    thirdSlope ρ a γ*L + slowRate ρ*log 0.5 - (fastRate ρ-slowRate ρ)*log 2 ≤
    signedClock ρ (z.1+δ*z.2) z.2 := by
  have hh := h.triple.slow
  have hg := sub_pos.mpr h.triple.gap
  have hp := mul_pos (by norm_num : (0:ℝ) < 0.5) (shrinkBy_pos γ L)
  have ht := log_le_log (mul_pos hp hc)
    ((mul_le_mul_of_nonneg_right hd hc.le).trans (le_add_of_nonneg_left hm.le))
  rw [log_mul hp.ne' hc.ne',log_mul (by norm_num) (shrinkBy_pos _ _).ne',shrinkBy_log] at ht
  have hi := log_le_log hc hu
  rw [log_mul (by norm_num) (shrinkBy_pos _ _).ne',shrinkBy_log] at hi
  unfold thirdSlope signedClock
  linarith only [mul_le_mul_of_nonneg_left ht hh.le,mul_le_mul_of_nonneg_left hi hg.le]

theorem BranchBasin.third_capture (h : BranchBasin ρ M S (-δ) e f s)
    (hn : δ < 0) (hd : 0.5*shrinkBy γ L ≤ |δ|)
    (hm : 0 ≤ z.1) (hc : shrinkBy p L ≤ z.2) (hu : z.2 ≤ 0.0005)
    (ht : z.1 ≤ 0.01*|δ| *z.2) (hw : z.2 ≤ shrinkBy a L)
    (hs : ∀ w : Plane, shrinkBy p L ≤ ‖w‖ → ‖w‖ < 0.01 → ShortStart (-δ) w)
    (hk : -fastRate ρ*log (e/4) < thirdSlope ρ a γ*L + slowRate ρ*log 0.5 -
      (fastRate ρ-slowRate ρ)*log 2) :
    reaches (signedPlane ρ δ 1) z (flipPos (f (-δ))) := by
  have hv := (shrinkBy_pos _ _).trans_le hc
  have hx : |δ| ≤ 0.05 := by have hi := h.mix; rw [abs_neg] at hi; linarith [h.small]
  have ho : SmallOn ρ δ z := by
    refine ⟨h.pair.rates.low,h.pair.rates.high.le,hx,?_⟩
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hm,abs_of_pos hv]
    exact max_le (by nlinarith) (by linarith)
  obtain ⟨hl,_,hy,hy',hz⟩ := ho.flip_step hn hm hv ht
  let w := flipPos (signedPlane ρ δ 1 z)
  have hi : 0 < w.1 := lt_of_lt_of_le (by have := abs_pos.mpr hn.ne; positivity) hl
  have hj : 0 < w.2 := hv.trans_le hy
  have hp := hs w ((hc.trans hy).trans ((le_abs_self _).trans (norm_snd_le w)))
    (hz.trans_lt (by linarith))
  rw [abs_of_neg hn] at hd
  have he := (h.positive hp (neg_pos.mpr hn).le hi hj).1 (hk.trans_le
    (h.pair.rates.third_clock hi hj hd (hy'.trans (by linarith))))
  apply (shift_reaches _ _ _ 1).mp
  simpa only [w,flipPos_twice,neg_neg,Function.iterate_one] using he.flip


theorem SignedBranches.third_switch (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hx : 0 < x) (hy : x < y)
    (hu : y < secondScale (fastRate ρ) (slowRate ρ) p (mixPower ρ x)) :
    ∀ᶠ L in atTop, let δ := cancelMix ρ p x L;
                    reaches (signedPlane ρ δ 1)
                      (restoreAt ρ δ (shrinkBy p L) ⌊y*L⌋₊) (flipPos (f (-δ))) := by
  have hg := h.rates.mix_pos hx
  have hh := h.rates.triple.slow
  have hi := sub_pos.mpr h.rates.triple.gap
  have hy' : y < p/slowRate ρ := hu.trans (sub_lt_self _ (div_pos hg hi))
  have hm := h.second_switch hp hx (hy.trans hy')
  obtain ⟨hd,hc⟩ := shrink_controls hp hg (D := cancelMix ρ p x) (B := ratioFactor ρ)
    (hm.mono fun _ he => he.2.2.1)
  have hn := hd.neg
  rw [neg_zero] at hn
  obtain ⟨e,_,ht⟩ := h.basins
  let a := p-y*slowRate ρ
  have hs : 0 < thirdSlope ρ a (mixPower ρ x) := by
    unfold thirdSlope a
    linarith [mul_lt_mul_of_pos_left hu (mul_pos hh hi),
      h.rates.triple.second_identity p (mixPower ρ x)]
  have hl : Tendsto (fun L : ℝ => thirdSlope ρ a (mixPower ρ x)*L) atTop atTop :=
    tendsto_id.const_mul_atTop hs
  have hr : mixPower ρ x < mixPower ρ y :=
    mul_lt_mul_of_pos_right hy (sub_pos.mpr (h.rates.triple.decay.trans hh))
  filter_upwards [hm,hc,hn.eventually ht,h.floor_bounds hp (hx.trans hy) hy',
    shrink_negligible hr (ratioFactor ρ) (by norm_num : (0:ℝ) < 0.005),
    hl.eventually (eventually_gt_atTop (-fastRate ρ*log (e/4)-slowRate ρ*log 0.5+
      (fastRate ρ-slowRate ρ)*log 2))] with L hd' hc' hb hw hv hk
  obtain ⟨he,ha,hu',_,hr'⟩ := hw
  have hp' : 0 < ρ := by linarith [h.rates.low]
  have hz := (shrinkBy_pos _ _).trans_le he
  have hr'' := (div_le_iff₀ hz).mp (hr'.trans hv.le)
  dsimp only
  rw [restoreAt,off_coordinates]
  apply hb.third_capture hd'.1 hd'.2.1 (mul_nonneg (pow_nonneg hp'.le _) (shrinkBy_pos _ _).le)
    he hu' _ ha (hc' _ (abs_neg _).le)
  · change _ < thirdSlope ρ a (mixPower ρ x)*L + _ - _
    linarith
  · dsimp only
    linarith [mul_le_mul_of_nonneg_right hd'.2.1 hz.le]

end
end GaussianComparison.Attention.Shortcut
