import GaussianComparison.Attention.ShortcutSimplexClock

/-! Paper VII. The two competing log clocks and a uniform constant-width band. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def firstScale (P H U T : ℝ) := T*(P-H)/(H*(P-U))
def secondScale (P H T G : ℝ) := T/H-G/(P-H)
def mainScale (P H U T G : ℝ) := max (firstScale P H U T) (secondScale P H T G)

structure RateTriple (P H U : ℝ) : Prop where
  slow : 0 < H
  gap : H < P
  decay : U < 0

variable {ρ P H U T G K m c δ : ℝ}

theorem SimplexRates.triple (h : SimplexRates ρ) :
    RateTriple (fastRate ρ) (slowRate ρ) (log ρ) :=
  ⟨h.order.1,h.order.2.1,h.order.2.2.1⟩

theorem RateTriple.first_identity (h : RateTriple P H U) (T : ℝ) :
    H*(P-U)*firstScale P H U T = T*(P-H) := by
  have hh := h.slow
  have hp : 0 < P-U := by linarith [h.gap,h.decay]
  unfold firstScale
  field_simp

theorem RateTriple.second_identity (h : RateTriple P H U) (T G : ℝ) :
    H*(P-H)*secondScale P H T G = T*(P-H)-H*G := by
  have hh := h.slow
  have hp := sub_pos.mpr h.gap
  unfold secondScale
  field_simp

theorem RateTriple.before (h : RateTriple P H U) (ht : 0 ≤ T) (hg : 0 ≤ G) :
    H*mainScale P H U T G ≤ T := by
  have hh := h.slow
  have hp := h.gap
  have hu := h.decay
  unfold mainScale
  rw [mul_max_of_nonneg _ _ hh.le,max_le_iff]
  constructor
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < P-U)
    nlinarith only [h.first_identity T,mul_le_mul_of_nonneg_left (show U ≤ H by linarith) ht]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
    nlinarith only [h.second_identity T G,mul_nonneg hh.le hg]

def mixClock (P H m c δ : ℝ) := H*log (m+δ*c)-P*log c

theorem RateTriple.mixture (h : RateTriple P H U)
    (hm : 0 < m) (hc : 0 < c) (hd : 0 < δ)
    (hm' : log m = -T+K*U) (hd' : log δ = -G)
    (hl : -T+K*H-log 2 ≤ log c) (hu : log c ≤ -T+K*H) :
    let R := max (H*(P-U)*(firstScale P H U T-K))
      (H*(P-H)*(secondScale P H T G-K))
    R ≤ mixClock P H m c δ ∧ mixClock P H m c δ ≤ R + (P+H)*log 2 := by
  have hh := h.slow
  have hp := hh.trans h.gap
  have he := h.first_identity T
  have hf := h.second_identity T G
  have hdlog := log_mul hd.ne' hc.ne'
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log hm (le_add_of_nonneg_right
    (mul_nonneg hd.le hc.le))) hh.le
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log (mul_pos hd hc)
    (le_add_of_nonneg_left hm.le)) hh.le
  have h₃ := mul_le_mul_of_nonneg_left hu hp.le
  have h₄ := mul_le_mul_of_nonneg_left hu (sub_pos.mpr h.gap).le
  have h₅ := mul_le_mul_of_nonneg_left hl hp.le
  have h₆ := mul_le_mul_of_nonneg_left hl (sub_pos.mpr h.gap).le
  have ht := mul_pos hh (log_pos (by norm_num : (1:ℝ) < 2))
  dsimp only [mixClock]
  rw [hm'] at h₁
  rw [hdlog,hd'] at h₂
  constructor
  · apply max_le <;> linarith
  · rcases le_total m (δ*c) with hs|hs
    · have hx := log_le_log (by positivity : 0 < m+δ*c) (by linarith : m+δ*c ≤ 2*(δ*c))
      rw [log_mul (by norm_num) (by positivity),hdlog,hd'] at hx
      refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
      linarith [mul_le_mul_of_nonneg_left hx hh.le]
    · have hx := log_le_log (by positivity : 0 < m+δ*c) (by linarith : m+δ*c ≤ 2*m)
      rw [log_mul (by norm_num) hm.ne',hm'] at hx
      refine le_trans ?_ (add_le_add (le_max_left _ _) le_rfl)
      linarith [mul_le_mul_of_nonneg_left hx hh.le]


structure ScaleMargin (P H e D : ℝ) : Prop where
  pos : 0 < D
  early : -P*log (e/4) < H*(P-H)*D
  late : -H*(P-H)*D+(P+H)*log 2 < H*log (e/8)
  small : -log 0.01 < H*D

variable {e D : ℝ}

theorem RateTriple.margin (h : RateTriple P H U) (e : ℝ) :
    ∃ D, ScaleMargin P H e D := by
  have hh := h.slow
  have hb := mul_pos hh (sub_pos.mpr h.gap)
  obtain ⟨D,hD⟩ := exists_gt (max (max 0 (-log 0.01/H))
    (max ((-P*log (e/4))/(H*(P-H))) (((P+H)*log 2-H*log (e/8))/(H*(P-H)))))
  simp only [max_lt_iff,div_lt_iff₀ hh,div_lt_iff₀ hb] at hD
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hD
  exact ⟨D,h₁,by linarith,by linarith,by linarith⟩

theorem RateTriple.band (h : RateTriple P H U) (hD : ScaleMargin P H e D)
    (hm : 0 < m) (hc : 0 < c) (hd : 0 < δ)
    (hm' : log m = -T+K*U) (hd' : log δ = -G)
    (hl : -T+K*H-log 2 ≤ log c) (hu : log c ≤ -T+K*H) :
    (K ≤ mainScale P H U T G-D → -P*log (e/4) < mixClock P H m c δ) ∧
    (mainScale P H U T G+D ≤ K → mixClock P H m c δ < H*log (e/8)) := by
  obtain ⟨ha,hb⟩ := h.mixture hm hc hd hm' hd' hl hu
  have hh := h.slow
  have hg := mul_pos hh (sub_pos.mpr h.gap)
  have hx : H*(P-H) ≤ H*(P-U) :=
    mul_le_mul_of_nonneg_left (by linarith [h.decay]) hh.le
  have hp := hg.trans_le hx
  have he := mul_le_mul_of_nonneg_right hx hD.pos.le
  unfold mainScale
  constructor
  · intro hk
    refine hD.early.trans_le (le_trans ?_ ha)
    rcases le_max_iff.mp (le_sub_iff_add_le.mp hk) with hk'|hk'
    · exact le_max_of_le_left (he.trans (mul_le_mul_of_nonneg_left (by linarith) hp.le))
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (by linarith) hg.le)
  · intro hk
    refine lt_of_le_of_lt (hb.trans (add_le_add ?_ le_rfl)) hD.late
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (le_sub_iff_add_le.mpr hk)
    apply max_le
    · linarith [mul_le_mul_of_nonneg_left h₁ hp.le]
    · linarith [mul_le_mul_of_nonneg_left h₂ hg.le]


theorem mainScale_linear (P H U p γ : ℝ) {L : ℝ} (hl : 0 ≤ L) :
    mainScale P H U (p*L) (γ*L) = mainScale P H U p γ*L := by
  unfold mainScale firstScale secondScale
  rw [max_mul_of_nonneg _ _ hl]
  congr 1 <;> ring

theorem RateTriple.early_small (h : RateTriple P H U) (hD : ScaleMargin P H e D)
    (ht : 0 ≤ T) (hg : 0 ≤ G) (hu : log c ≤ -T+K*H)
    (hk : K ≤ mainScale P H U T G-D) : c < 0.01 := by
  by_contra! he
  have hl := log_le_log (by norm_num : (0:ℝ) < 0.01) he
  linarith [h.before ht hg,hD.small,mul_le_mul_of_nonneg_left hk h.slow.le]

end
end GaussianComparison.Attention.Shortcut
