import GaussianComparison.Attention.ShortcutSimplexCompare

/-! Paper VII. Clock separation for the simplex comparison estimates. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def fastRate (ρ : ℝ) := log (fastGain ρ)
def slowRate (ρ : ℝ) := log (slowGain ρ)
def signedClock (ρ x y : ℝ) := slowRate ρ*log x-fastRate ρ*log y

structure SimplexRates (ρ : ℝ) : Prop where
  low : 0.99 ≤ ρ
  high : ρ < 1

variable {ρ δ x y : ℝ} {z : Plane} {n : ℕ}

theorem SimplexRates.order (h : SimplexRates ρ) :
    0 < slowRate ρ ∧ slowRate ρ < fastRate ρ ∧ log ρ < 0 ∧ -log ρ < slowRate ρ := by
  obtain ⟨ha,_,hc,_,he,_⟩ := signed_rates h.low h.high.le
  have hp : 0 < ρ := by linarith [h.low]
  unfold slowRate fastRate
  refine ⟨log_pos (by linarith),log_lt_log (by linarith) (by linarith),
    log_neg hp h.high,?_⟩
  rw [← log_inv]
  exact log_lt_log (by positivity) ((inv_lt_iff_one_lt_mul₀ hp).mpr (by nlinarith [h.low]))

theorem SimplexRates.fast_pos (h : SimplexRates ρ) : 0 < fastGain ρ := by
  linarith [(signed_rates h.low h.high.le).1]

theorem SimplexRates.slow_pos (h : SimplexRates ρ) : 0 < slowGain ρ := by
  linarith [(signed_rates h.low h.high.le).2.2.1]

theorem SimplexRates.clock_invariant (h : SimplexRates ρ) (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    signedClock ρ (fastGain ρ^n*x) (slowGain ρ^n*y) = signedClock ρ x y := by
  unfold signedClock fastRate slowRate
  rw [log_mul (pow_ne_zero _ h.fast_pos.ne') hx.ne',
    log_mul (pow_ne_zero _ h.slow_pos.ne') hy.ne',log_pow,log_pow]
  ring

theorem SimplexRates.fast_wins (h : SimplexRates ρ) (hx : 0 < x) (hy : 0 < y)
    (hb : fastGain ρ^n*x ≤ 1) {e : ℝ} (he : 0 < e)
    (hk : -fastRate ρ*log e < signedClock ρ x y) :
    slowGain ρ^n*y < e := by
  have ha := h.fast_pos
  have hc := h.slow_pos
  have ht := log_nonpos (by positivity) hb
  rw [← h.clock_invariant hx hy n] at hk
  unfold signedClock at hk
  apply lt_of_not_ge
  intro hle
  have he' := log_le_log he hle
  linarith [mul_le_mul_of_nonneg_left he' (h.order.1.trans h.order.2.1).le,
    mul_nonpos_of_nonneg_of_nonpos h.order.1.le ht]

theorem SimplexRates.slow_wins (h : SimplexRates ρ) (hx : 0 < x) (hy : 0 < y)
    (hb : slowGain ρ^n*y ≤ 1) {e : ℝ} (he : 0 < e)
    (hk : signedClock ρ x y < slowRate ρ*log e) :
    fastGain ρ^n*x < e := by
  have hc := h.slow_pos
  have ht := log_nonpos (by positivity) hb
  rw [← h.clock_invariant hx hy n] at hk
  unfold signedClock at hk
  apply lt_of_not_ge
  intro hle
  have he' := log_le_log he hle
  linarith [mul_le_mul_of_nonneg_left he' h.order.1.le,
    mul_nonpos_of_nonneg_of_nonpos (h.order.1.trans h.order.2.1).le ht]

theorem Compared.fast_exit_bound (h : Compared ρ δ z n) (hr : SimplexRates ρ)
    (hx : 0 < x) (hy : 0 < y) (hu : upperFast δ z ≤ 4*x) (hv : |z.2| ≤ y)
    (hl : 0.05*(fastGain ρ^n*x) ≤ (onOrbit ρ δ z n).1)
    (hs : ‖onOrbit ρ δ z n‖ ≤ 0.013) {e : ℝ} (he : 0 < e)
    (hd : 64*|δ| ≤ e) (hk : -fastRate ρ*log (e/4) < signedClock ρ x y) :
    0 < (onOrbit ρ δ z n).1 ∧ |(onOrbit ρ δ z n).2| < e := by
  have hp := hr.fast_pos
  have hq := hr.slow_pos
  have hm : |(onOrbit ρ δ z n).1| ≤ 0.013 := (norm_fst_le _).trans hs
  have ht : fastGain ρ^n*x ≤ 1 := by linarith [(abs_le.mp hm).2]
  have hb := hr.fast_wins hx hy ht (by positivity : 0 < e/4) hk
  have hc : fastGain ρ^n*upperFast δ z ≤ 4 := by
    linarith [mul_le_mul_of_nonneg_left hu (pow_nonneg hp.le n)]
  refine ⟨lt_of_lt_of_le (by positivity) hl,h.coordinates.2.trans_lt ?_⟩
  linarith [mul_le_mul_of_nonneg_left hv (pow_nonneg hq.le n),
    mul_le_mul_of_nonneg_left hc (abs_nonneg δ)]

theorem Compared.slow_exit_bound (h : Compared ρ δ z n) (hr : SimplexRates ρ)
    (hx : 0 < x) (hy : 0 < y) (hu : upperFast δ z ≤ 4*x)
    (hl : 0.5*(slowGain ρ^n*y) ≤ (onOrbit ρ δ z n).2)
    (hs : ‖onOrbit ρ δ z n‖ ≤ 0.013) {e : ℝ} (he : 0 < e)
    (hk : signedClock ρ x y < slowRate ρ*log (e/8)) :
    0 < (onOrbit ρ δ z n).2 ∧ |(onOrbit ρ δ z n).1| < e := by
  have hq := hr.slow_pos
  have hm : |(onOrbit ρ δ z n).2| ≤ 0.013 := (norm_snd_le _).trans hs
  have ht : slowGain ρ^n*y ≤ 1 := by linarith [(abs_le.mp hm).2]
  have hb := hr.slow_wins hx hy ht (by positivity : 0 < e/8) hk
  refine ⟨lt_of_lt_of_le (by positivity) hl,h.coordinates.1.trans_lt ?_⟩
  linarith [mul_le_mul_of_nonneg_left hu (pow_nonneg hr.fast_pos.le n)]


theorem OnPrefix.time_limit (h : OnPrefix ρ δ z n) (hz : 0 < ‖z‖)
    (hs : ‖onOrbit ρ δ z n‖ ≤ 1) :
    (n:ℝ)*log 1.08 ≤ -log ‖z‖ := by
  have ht := log_nonpos (by positivity) (h.growth.trans hs)
  rw [log_mul (by positivity) hz.ne',log_pow] at ht
  linarith

theorem SimplexRates.exits (h : SimplexRates ρ)
    (hd : |δ| ≤ 0.05) {b : ℝ} (hb : b ≤ 0.01) (hz : ‖z‖ < b)
    (hp : 0 < ‖z‖) (ht : (-log ‖z‖)*δ^2 ≤ 0.45*log 1.08) :
    ∃ n : ℕ, 0 < n ∧ Compared ρ δ z n ∧ b ≤ ‖onOrbit ρ δ z n‖ ∧
      ‖onOrbit ρ δ z n‖ ≤ 1.23*b ∧ (n:ℝ)*log 1.08 ≤ -log ‖z‖ := by
  obtain ⟨n,hn,hi,hm,hu,_⟩ :=
    simplex_exit ⟨h.low,h.high.le,hd,hz.le.trans hb⟩ hb hz hp
  have hh := hi.time_limit hp (by linarith)
  refine ⟨n,hn,hi.compared h.low h.high.le (by linarith) ?_,hm,hu,hh⟩
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ) < 1.08))
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg δ)]

end
end GaussianComparison.Attention.Shortcut
