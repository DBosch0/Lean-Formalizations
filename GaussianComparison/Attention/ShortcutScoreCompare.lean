import GaussianComparison.Attention.ShortcutSwitchTracking

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {Z : ℕ → ℝ} {l L m d : ℝ} {K t : ℕ}

def scoreGap := log 1.1519-log 1.070
def scoreWidth (m δ : ℝ) :=
  1 + max 0 (max ((-log δ)/log 1.05375)
    (max ((1-log m-3*log δ)/scoreGap) ((log m-log δ)/scoreGap)))

theorem score_gap_pos : 0 < scoreGap :=
  sub_pos.mpr (log_lt_log (by norm_num : (0:ℝ) < 1.070) (by norm_num))

theorem score_width_bounds (m δ : ℝ) :
    0 < scoreWidth m δ ∧ -log δ < log 1.05375*scoreWidth m δ ∧
    1-log m-3*log δ < scoreGap*scoreWidth m δ ∧ log m-log δ < scoreGap*scoreWidth m δ := by
  have hp := log_pos (by norm_num : (1:ℝ) < 1.05375)
  have hg := score_gap_pos
  simp only [mul_comm _ (scoreWidth _ _),← div_lt_iff₀ hp,← div_lt_iff₀ hg]
  unfold scoreWidth
  generalize -log δ / log 1.05375 = a
  generalize (1-log m-3*log δ)/scoreGap = b
  generalize (log m-log δ)/scoreGap = c
  have hh := lt_add_of_pos_left (max 0 (max a (max b c))) (by norm_num : (0:ℝ) < 1)
  exact ⟨(le_max_left _ _).trans_lt hh,
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hh,
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hh,
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hh⟩

variable {a δ R κ : ℝ}

theorem restored_log (hz : TraceLaw Z l d) (hl : 1 < l) (hL : 1 < L)
    (ha : 0 < a) (hm : 0 < m) (hr : log a = -R) (ht : K < t) :
    log (a*restoredScale Z L m K t) = log m + scoreQ Z (log L) (R/log l) R K +
      (log L/log l)*log (a*l^t) := by
  have hp := log_pos hl
  have hx := hz.pos K
  have hy := zero_lt_one.trans hL
  have hu := zero_lt_one.trans hl
  rw [restoredScale,ite_eq_left ht,log_mul ha.ne' (by positivity),
    log_mul (by positivity) (by positivity),log_mul hm.ne' hx.ne',log_pow,Nat.cast_sub ht.le,
    log_mul ha.ne' (by positivity),log_pow,hr,scoreQ,between_nat]
  field_simp
  ring

theorem score_ratio (hl : 1 < l) (hL : l < L) (hc : L < l^3) :
    1 < log L/log l ∧ log L/log l < 3 := by
  have hp := log_pos hl
  have hh := log_lt_log (by linarith : 0 < L) hc
  rw [log_pow] at hh
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp,one_mul]
  exact ⟨log_lt_log (zero_lt_one.trans hl) hL,by simpa using hh⟩


theorem score_compare (hz : TraceLaw Z l d)
    (hl : 1.05375 < l) (hu : l ≤ 1.070) (hL : 1.1519 < L) (hc : L < l^3)
    (ha : 0 < a) (hm : 0 < m) (hr : log a = -R)
    (hq : ScoreRoot (scoreQ Z (log L) (R/log l) R) (R/log l) κ)
    (hd : 0 < δ) (hs : a*exitScale Z l L m K t ≤ 1) :
    ((K:ℝ) ≤ κ-scoreWidth m δ → a*l^t < δ) ∧
    (κ+scoreWidth m δ ≤ K → a*restoredScale Z L m K t < δ) := by
  have h1 : 1 < l := by linarith
  have h2 : 1 < L := by linarith
  have hp := zero_lt_one.trans h1
  have hp' := zero_lt_one.trans h2
  have A := log_pos h1
  have B := log_pos h2
  have hh := score_ratio h1 (by linarith) hc
  have hg : scoreGap ≤ log L-log l :=
    sub_le_sub (log_le_log (by norm_num) hL.le) (log_le_log hp hu)
  obtain ⟨hw,hw1,hw2,hw3⟩ := score_width_bounds m δ
  have ht := hz.pos K
  have hn := mul_nonneg ha.le (restored_nonneg hz hp' hm K t)
  have hx : a*l^t ≤ 1 := by unfold exitScale at hs; linarith
  have hy : a*restoredScale Z L m K t ≤ 1 := by
    unfold exitScale at hs
    linarith only [hs,show 0 ≤ a*l^t by positivity]
  have hk : 0 ≤ (K:ℝ) := by positivity
  have ha' := log_nonpos (show 0 ≤ a*l^t by positivity) hx
  have hb' := log_nonpos hn hy
  have hz' := hq.zero
  have hc' := hq.interior
  constructor
  · intro he
    have ht' : scoreWidth m δ ≤ κ-K := by linarith
    have hQ := (hz.score_slopes (log L) (R/log l) R hk (show (K:ℝ) ≤ κ by linarith)).1
    have hS := mul_le_mul hg ht' hw.le (score_gap_pos.le.trans hg)
    by_cases hi : K < t
    · rw [restored_log hz h1 h2 ha hm hr hi] at hb'
      by_contra! h
      have h' := log_le_log hd h
      linarith only [hQ,hS,hz',hw2,hb',h',mul_le_mul_of_nonpos_right hh.2.le ha']
    · have h' : (t:ℝ) ≤ K := by exact_mod_cast le_of_not_gt hi
      have h3 := (lt_div_iff₀ A).mp hc'.2
      have ht'' := mul_le_mul_of_nonneg_right (log_le_log (by norm_num) hl.le) hw.le
      rw [← log_lt_log_iff (by positivity) hd,log_mul ha.ne' (by positivity),log_pow,hr]
      linarith only [mul_le_mul_of_nonneg_right (h'.trans he) A.le,h3,ht'',hw1]
  · intro he
    by_cases hi : K < t
    · have ht' : scoreWidth m δ ≤ (K:ℝ)-κ := by linarith
      have hQ := (hz.score_slopes (log L) (R/log l) R hc'.1.le (show κ ≤ K by linarith)).1
      have hS := mul_le_mul hg ht' hw.le (score_gap_pos.le.trans hg)
      have hy' : 0 < a*restoredScale Z L m K t := by rw [restoredScale,ite_eq_left hi]; positivity
      rw [← log_lt_log_iff hy' hd,restored_log hz h1 h2 ha hm hr hi]
      linarith only [hQ,hS,hz',hw3,mul_nonpos_of_nonneg_of_nonpos
        (zero_le_one.trans hh.1.le) ha']
    · simp [restoredScale,hi,hd]

end
end GaussianComparison.Attention.Shortcut
