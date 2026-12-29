import GaussianComparison.Attention.ShortcutSimplexDuration

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

variable {ρ δ e M S : ℝ} {z : Plane} {n : ℕ} {f s : ℝ → Plane}

theorem SmallOn.fixed_step (h : SmallOn ρ δ z) (hd : 0 < δ)
    (hm : 0 ≤ z.1) (hc : 0 < z.2) :
    let w := signedPlane ρ δ 1 z
    1.18*z.1+0.14*δ*z.2 ≤ w.1 ∧ 0 < w.2 ∧
      w.2-4*δ*w.1 ≤ 1.13*(z.2-4*δ*z.1) := by
  obtain ⟨A,C,u,v,hf⟩ := h.coeffs
  rw [hf.form]
  have ha := mul_le_mul_of_nonneg_right hf.upper.1 hm
  have hb := mul_le_mul_of_nonneg_right hf.right.1 (mul_pos hd hc).le
  have hi : 1.18*z.1+0.14*δ*z.2 ≤ A*z.1+δ*u*z.2 := by linarith
  refine ⟨hi,?_,?_⟩
  · dsimp only
    have hv : 0 < v := by linarith [hf.left.1]
    have hw : 0 < C := by linarith [hf.lower.1]
    positivity
  · dsimp only
    have ht : 1.18*z.1 ≤ A*z.1+δ*u*z.2 := by
      linarith [show 0 < 0.14*δ*z.2 by positivity]
    linarith only [mul_le_mul_of_nonneg_left ht hd.le,mul_le_mul_of_nonneg_right hf.lower.2 hc.le,
      mul_le_mul_of_nonneg_right hf.left.2 (mul_nonneg hd.le hm),mul_nonneg hd.le hm]

theorem OnPrefix.fixed_growth (h : OnPrefix ρ δ z (n+1)) (hd : 0 < δ)
    (hm : 0 ≤ z.1) (hc : 0 < z.2) :
    let w := onOrbit ρ δ z (n+1)
    (1.18:ℝ)^n*(0.14*δ*z.2) ≤ w.1 ∧ 0 < w.2 ∧
      w.2-4*δ*w.1 ≤ (1.13:ℝ)^(n+1)*z.2 := by
  induction n with
  | zero =>
    obtain ⟨ha,hb,ht⟩ := (h 0 (by decide)).fixed_step hd hm hc
    simp only [Nat.zero_add,onOrbit,Function.iterate_zero_apply,Function.iterate_one,pow_zero,one_mul,pow_one]
      at ha hb ht ⊢
    exact ⟨by linarith,hb,by linarith [mul_nonneg hd.le hm]⟩
  | succ n ih =>
    obtain ⟨ha,hb,ht⟩ := ih (h.cut (Nat.le_succ _))
    have hp := lt_of_lt_of_le (by positivity) ha
    obtain ⟨hx,hy,hz⟩ := (h _ (Nat.lt_succ_self _)).fixed_step hd hp.le hb
    dsimp only at *
    rw [on_succ ρ δ z (n+1),pow_succ' (1.18:ℝ),pow_succ' (1.13:ℝ) (n+1)]
    exact ⟨by linarith [mul_pos hd hb],hy,by linarith⟩


theorem fixed_tail (hd : 0 < δ) (he : 0 < e) :
    ∃ b > 0, ∀ c : ℝ, 0 < c → c < b → ∀ n : ℕ,
      (1.18:ℝ)^n*(0.14*δ*c) ≤ 0.013 → (1.13:ℝ)^(n+1)*c < e/2 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1.13/1.18)
    (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually
    (gt_mem_nhds (by positivity : 0 < e*δ)))
  refine ⟨e/2/1.13^(N+1),by positivity,?_⟩
  intro c hc hb n hn
  rcases le_total n N with h|h
  · rw [lt_div_iff₀ (by positivity),mul_comm] at hb
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.13) (Nat.succ_le_succ h)) hc.le) hb
  · have hi := hN n h
    rw [div_pow,div_lt_iff₀ (by positivity)] at hi
    rw [pow_succ]
    linarith only [mul_lt_mul_of_pos_right hi hc,mul_le_mul_of_nonneg_left hn he.le,
      he]


theorem BranchBasin.fixed_capture (h : BranchBasin ρ M S δ e f s) (hd : 0 < δ) :
    ∃ b > 0, ∀ z : Plane, 0 ≤ z.1 → 0 < z.2 → ‖z‖ < b →
      reaches (signedPlane ρ δ 1) z (f δ) := by
  obtain ⟨b,hb,ht⟩ := fixed_tail hd h.tol
  refine ⟨min b 0.01,by positivity,?_⟩
  intro z hm hc hz
  obtain ⟨ha,hs⟩ := lt_min_iff.mp hz
  have hj : z.2 ≤ ‖z‖ := (le_abs_self _).trans (norm_snd_le z)
  have ho : SmallOn ρ δ z :=
    ⟨h.pair.rates.low,h.pair.rates.high.le,by linarith [h.mix,h.small],hs.le⟩
  obtain ⟨n,hn,hi,hl,hu,_⟩ := simplex_exit ho le_rfl hs (hc.trans_le hj)
  cases n with
  | zero => omega
  | succ n =>
    have hw : ‖onOrbit ρ δ z (n+1)‖ ≤ 0.013 := by linarith
    have hx : (onOrbit ρ δ z (n+1)).1 ≤ 0.013 := (le_abs_self _).trans ((norm_fst_le _).trans hw)
    obtain ⟨he,hy,hg⟩ := hi.fixed_growth hd hm hc
    have hp := lt_of_lt_of_le (by positivity) he
    have hk := ht z.2 hc (hj.trans_lt ha) n (he.trans hx)
    apply (shift_reaches _ _ _ (n+1)).mp
    apply h.fast_capture hl hw hp
    rw [abs_of_pos hy]
    have hv := h.mix
    rw [abs_of_pos hd] at hv
    linarith [mul_le_mul_of_nonneg_left hx hd.le,h.tol]


theorem BranchBasin.fixed_duration (h : BranchBasin ρ M S δ e f s) (hd : 0 < δ) :
    ∃ D > 0, ∀ ε : ℝ, 0 < ε → ε < e →
      SwitchBand ρ δ ε (-log ε / slowRate ρ) D (f δ) (s δ) := by
  obtain ⟨b,hb,ht⟩ := h.fixed_capture hd
  have hh := h.pair.rates.triple.slow
  obtain ⟨D,hD⟩ := exists_gt (max (log 2) (-log b))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hD
  refine ⟨D/slowRate ρ,div_pos ((log_pos (by norm_num : (1:ℝ) < 2)).trans h₁) hh,?_⟩
  intro ε hp he k
  have hr : 0 < ρ := by linarith [h.pair.rates.low]
  have hs : simplexA*ε ≤ S := by unfold simplexA; linarith [h.small,h.pair.slow.lower]
  obtain ⟨hc,hu,hw,_⟩ := h.pair.slow.suppressed_bounds hp hs k
  have hz := hp.trans_le hc
  have hm : 0 < ρ^k*ε := by positivity
  have hm' : ρ^k*ε ≤ ε := mul_le_of_le_one_left hp.le (pow_le_one₀ hr.le h.pair.rates.high.le)
  rw [restoreAt,off_coordinates]
  constructor
  · intro hk
    rw [← sub_div,le_div_iff₀ hh] at hk
    have hv := log_le_log hz hw
    rw [log_mul (pow_ne_zero _ h.pair.rates.slow_pos.ne') hp.ne',log_pow] at hv
    have hi : suppressed ρ ε k < b := by
      apply (log_lt_log_iff hz hb).mp
      unfold slowRate at hk
      linarith
    apply ht _ hm.le hz
    rw [Prod.norm_def]
    simp only [Real.norm_eq_abs,abs_of_pos hm,abs_of_pos hz]
    exact max_lt ((hm'.trans hc).trans_lt hi) hi
  · intro hk
    rw [← add_div,div_le_iff₀ hh] at hk
    apply h.slow _ _ hu
    · exact (abs_of_pos hm).le.trans_lt (hm'.trans_lt he)
    · dsimp only
      by_contra! hn
      linarith [(h.pair.slow.suppressed_log hp hs hn.le).1,
        log_neg hz (hn.trans (by norm_num))]

end
end GaussianComparison.Attention.Shortcut
