import GaussianComparison.Attention.ShortcutTraceInterpolation

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def scoreTime (p d l : ℝ) := p*log d/log l
def scoreRate (p : ℝ) :=
  min 1 (min ((log 1.1519-log 1.070)*(p/log 1.070))
    ((log 1.05375-log 1.0525)*(p/log 1.070)))

theorem score_rate_pos {p : ℝ} (hp : 0 < p) : 0 < scoreRate p := by
  have h₁ := sub_pos.mpr (log_lt_log (by norm_num : (0:ℝ) < 1.070) (by norm_num : (1.070:ℝ) < 1.1519))
  have h₂ := sub_pos.mpr (log_lt_log (by norm_num : (0:ℝ) < 1.0525) (by norm_num : (1.0525:ℝ) < 1.05375))
  have ht := log_pos (show (1:ℝ) < 1.070 by norm_num)
  unfold scoreRate
  positivity

def RootBand (Z : ℕ → ℝ) (l L p d : ℝ) :=
  let T := scoreTime p d l
  let Q := scoreQ Z (log L) T (p*log d)
  ∃ K, ScoreRoot Q T K ∧
    scoreRate p/(2*(log 1.165-log 0.4))*log d ≤ K ∧
    scoreRate p/(2*(log 1.165-log 0.4))*log d ≤ T-K

theorem TraceLaw.root_band {Z : ℕ → ℝ} {p l L d : ℝ} (h : TraceLaw Z l d)
    (hl : 1.05375 < l) (hl' : l ≤ 1.070) (hL : 1.1519 < L) (hL' : L ≤ 1.165)
    (hp : 0 < p) (hd : 1 < d)
    (hs : 2*(log 2 + (log 1.05375-log 1.0525)) ≤ scoreRate p * log d) :
    RootBand Z l L p d := by
  let T := scoreTime p d l
  have h₁ := log_pos (show 1 < l by linarith)
  have h₂ := log_pos (show (1:ℝ) < 1.070 by norm_num)
  have h₃ := log_pos hd
  have h₄ := log_le_log (show 0 < l by linarith) hl'
  have h₅ := log_lt_log (by norm_num) hL
  have hg := log_lt_log (by norm_num : (0:ℝ) < 1.0525) (by norm_num : (1.0525:ℝ) < 1.05375)
  have hj := log_lt_log (by norm_num : (0:ℝ) < 1.070) (by norm_num : (1.070:ℝ) < 1.1519)
  have hT : 0 < T := by unfold T scoreTime; positivity
  have ht : (p/log 1.070)*log d ≤ T := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) h₁ h₄
  have he : log l*T = p*log d := mul_div_cancel₀ _ h₁.ne'
  have hc := mul_pos (score_rate_pos hp) h₃
  have hq : scoreRate p * log d ≤ scoreQ Z (log L) T (p*log d) 0 := by
    have hi : scoreRate p ≤ (log 1.1519-log 1.070)*(p/log 1.070) :=
      (min_le_right _ _).trans (min_le_left _ _)
    simp [scoreQ,betweenSteps,h.start]
    linarith only [he,mul_le_mul_of_nonneg_right hi h₃.le,
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hj.le),
      mul_le_mul_of_nonneg_right h₄ hT.le,mul_le_mul_of_nonneg_right h₅.le hT.le]
  have hr : scoreQ Z (log L) T (p*log d) T ≤ -(scoreRate p*log d)/2 := by
    have hb := h.end_bound (by linarith) (by linarith) hT.le (log L)
    rw [he] at hb
    have hi : scoreRate p ≤ (log 1.05375-log 1.0525)*(p/log 1.070) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have ha : 1 ≤ T := by
      have hh := log_pos (show (1:ℝ) < 2 by norm_num)
      nlinarith only [hs,hh,hg,mul_le_mul_of_nonneg_right hi h₃.le,
        mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hg.le)]
    refine hb.trans (le_sub_iff_add_le'.mp (max_le ?_ ?_))
    · linarith [mul_le_mul_of_nonneg_right (show scoreRate p ≤ 1 from min_le_left _ _) h₃.le]
    · linarith only [hs,mul_le_mul_of_nonneg_right hi h₃.le,
        mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hg.le),
        mul_le_mul_of_nonneg_right (log_lt_log (by norm_num) hl).le (sub_nonneg.mpr ha)]
  obtain ⟨K,hk,hk₁,hk₂⟩ := h.root (by linarith : log l < log L) hT.le (hc.trans_le hq)
    (hr.trans_lt (by linarith))
  have hb := log_le_log (by linarith : 0 < L) hL'
  have hm := sub_pos.mpr (log_lt_log (by norm_num : (0:ℝ) < 0.4) (by norm_num : (0.4:ℝ) < 1.165))
  refine ⟨K,hk,?_,?_⟩ <;> rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  · linarith only [hc,hq,hk₁,mul_le_mul_of_nonneg_right hb hk.interior.1.le]
  · linarith only [hr,hk₂,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hk.interior.2.le)]


theorem score_dimension {p : ℝ} (hp : 0 < p) :
    ∀ᶠ d : ℕ in atTop, 1 < (d:ℝ) ∧
      2*(log 2 + (log 1.05375-log 1.0525)) ≤ scoreRate p * log d := by
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
    (score_rate_pos hp)
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))).and
    (ht.eventually (eventually_ge_atTop _))

end
end GaussianComparison.Attention.Shortcut
