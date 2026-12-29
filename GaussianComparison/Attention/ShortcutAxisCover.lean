import GaussianComparison.Attention.ShortcutMeshVerify
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {L T : Fields → ℝ} {a b c gl gu dl du l r u v : ℝ}

/-- Both columns of the interval table in the logistic appendix. -/
structure AxisRange (L T : Fields → ℝ) (a b l r u v : ℝ) : Prop where
  slope : ∀ q ∈ Icc a b, axialSlope L T q ∈ Icc l r
  step : ∀ q ∈ Icc a b, ∀ δ ∈ Icc (0.005:ℝ) 0.01,
    1-δ+axialGain L T q+2*q*axialSlope L T q ∈ Icc u v

theorem AxisCell.range (h : AxisCell L T a b gl gu dl du)
    (ha : 0 ≤ a) (hd : du ≤ 0) (hl : l ≤ dl) (hr : du ≤ r)
    (hu : u ≤ 1-0.01+gl+2*b*dl) (hv : 1-0.005+gu+2*a*du ≤ v) :
    AxisRange L T a b l r u v := by
  refine ⟨fun q hq => ⟨hl.trans (h.slope q hq).1,(h.slope q hq).2.trans hr⟩,?_⟩
  intro q hq δ hδ
  obtain ⟨hg₁,hg₂⟩ := h.gain q hq
  obtain ⟨hs₁,hs₂⟩ := h.slope q hq
  have hp := ha.trans hq.1
  have hlo := (mul_le_mul_of_nonpos_right hq.2 (hs₁.trans (hs₂.trans hd))).trans
    (mul_le_mul_of_nonneg_left hs₁ hp)
  have hhi := (mul_le_mul_of_nonneg_left hs₂ hp).trans (mul_le_mul_of_nonpos_right hq.1 hd)
  constructor <;> linarith [hδ.1,hδ.2]

theorem AxisRange.join (h : AxisRange L T a b l r u v)
    (k : AxisRange L T b c l r u v) : AxisRange L T a c l r u v := by
  constructor <;> intro q hq <;> rcases le_total q b with hb|hb
  · exact h.slope q ⟨hq.1,hb⟩
  · exact k.slope q ⟨hb,hq.2⟩
  · exact h.step q ⟨hq.1,hb⟩
  · exact k.step q ⟨hb,hq.2⟩

theorem AxisRange.checks {s gl' gu' dl' du' : ℝ} (h : AxisRange L T 0 c l r u v)
    (hs : r ≤ -s) (hu : 0 < u)
    (ha : AxisCell L T a a gl gu dl du) (hb : AxisCell L T b b gl' gu' dl' du')
    (hl : 0.01 < gl) (hr : gu' < 0.005) : AxialChecks L T c s a b := by
  refine ⟨fun q hq => (h.slope q hq).2.trans hs,fun q hq => hu.trans_le ?_,
    hl.trans_le (ha.gain a ⟨le_rfl,le_rfl⟩).1,lt_of_le_of_lt (hb.gain b ⟨le_rfl,le_rfl⟩).2 hr⟩
  exact (h.step q hq 0.01 ⟨by norm_num,le_rfl⟩).1
end
end GaussianComparison.Attention.Shortcut
