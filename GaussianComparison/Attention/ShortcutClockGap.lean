import GaussianComparison.Attention.ShortcutRadiusExit
import GaussianComparison.Attention.ShortcutBeforeSwitch
import GaussianComparison.Attention.ShortcutEscapeRates
import GaussianComparison.Attention.ShortcutCertified

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

theorem logistic_clock_lower {α : ℝ} (hl : 2 ≤ α) (hu : α ≤ 4) :
    20.49 < logisticCritical (0.01/α) := by
  have h := (escape_clocks certified_box hl hu).2.2.2.2.1
  have e : positionGain (0.01/α) true = 1+(9*tau teacherLaw/4-0.02/α) := by
    simp only [positionGain,offGain,↓reduceIte]; ring
  have e' : teacherGain (0.01/α) = 1+(beta teacherLaw-0.02/α) := by unfold teacherGain; ring
  have e'' : offGain (0.01/α) = 1+(tau teacherLaw/4-0.02/α) := by unfold offGain; ring
  rw [logisticCritical,e,e',e'']
  exact h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u v x : E}
    {ρ M N S p k : ℝ}

theorem population_after_switch (h : BasinData u v ρ M N S)
    (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ)
    (hp : 0 < p) (hk : 0 ≤ k) (hk' : k < logisticCritical ρ) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ d : ℕ in atTop,
      let K := compareSwitch d p k
      let w := blockPath u v ρ K ((d:ℝ)^(-p) • x)
      (∃ t > K, ReachesRadius (fun i => ‖w i‖) b t ∧
        0.5*‖w t‖ ≤ |⟪u,w t⟫_ℝ|-|⟪v,w t⟫_ℝ|) ∧
      reaches (logisticMap u v ρ true)
        ((logisticMap u v ρ false)^[K] ((d:ℝ)^(-p) • x)) (M • u) := by
  obtain ⟨f,s,hs,_⟩ := h.order.scale u
  obtain ⟨D,_,hd⟩ := logistic_duration h hm hc
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show 0 < s/3 by linarith [hs.radius]))] with b hb hb'
  change 0 < b at hb
  change b < s/3 at hb'
  obtain ⟨D',_,hr⟩ := logistic_radius_band h.axes h.order hs hm hc (by linarith : 3*b ≤ s)
    hb (show 0 < b/10 by positivity)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : Tendsto (fun d : ℕ => (d:ℝ)^(-p)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_rpow_neg_atTop hp).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)),?_⟩
    filter_upwards [eventually_gt_atTop 0] with d hd'
    exact Real.rpow_pos_of_pos (by positivity) _
  filter_upwards [he.eventually hd,he.eventually hr,
    (ht.const_mul_atTop (mul_pos (sub_pos.mpr hk') hp)).eventually (eventually_ge_atTop (max D D')),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with d hd' hr' hg h1
  change 1 < (d:ℝ) at h1
  change max D D' ≤ (logisticCritical ρ-k)*p*log (d:ℝ) at hg
  have hl := log_pos h1
  have hf : (compareSwitch d p k:ℝ) ≤ k*p*log (d:ℝ) := Nat.floor_le (by positivity)
  have e : log (1/(d:ℝ)^(-p)) = p*log d := by
    rw [one_div,log_inv,log_rpow (by linarith : 0 < (d:ℝ))]; ring
  intro K w
  obtain ⟨t,ht',m,c,lo,_,res,early,_,before⟩ := hr' K
  have hs' : (K:ℝ) ≤ logisticCritical ρ * log (1/(d:ℝ)^(-p)) - max D D' := by
    rw [e]; unfold K; linarith
  have small := early (by linarith [le_max_right D D'])
  refine ⟨⟨t,?_,ht',?_⟩,(hd' K).1 (by linarith [le_max_left D D'])⟩
  · by_contra! he'
    unfold totalSize at lo
    linarith [before he']
  · unfold w
    rw [abs_of_pos m,abs_of_pos c]
    have up := totalSize_bound h.axes m c
    unfold totalSize at up lo
    linarith
end
end GaussianComparison.Attention.Shortcut
