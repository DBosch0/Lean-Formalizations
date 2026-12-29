import GaussianComparison.Attention.ShortcutScoreCompare

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {Z : ℕ → ℝ} {l L m d : ℝ} {K t : ℕ}

theorem teacher_log_bound : 1 < 19.3*log 1.05375 := by
  have hp := log_le_sub_one_of_pos (show 0 < (1.01315:ℝ)⁻¹ by norm_num)
  rw [log_inv] at hp
  have h := log_lt_log (show 0 < (1.01315:ℝ)^4 by norm_num)
    (show (1.01315:ℝ)^4 < 1.05375 by norm_num)
  rw [log_pow] at h
  norm_num at h hp
  linarith

theorem teacher_time {p : ℝ} (hl : 1.05375 < l) (hd : 1 < d) (hp : 0 < p) :
    scoreTime p d l < 19.3*p*log d := by
  have h := log_lt_log (by norm_num : (0:ℝ) < 1.05375) hl
  have hh := log_pos hd
  rw [scoreTime,div_lt_iff₀ (by linarith [teacher_log_bound])]
  linarith only [mul_lt_mul_of_pos_right (show 1 < 19.3*log l by linarith [teacher_log_bound])
    (mul_pos hp hh)]

def passageHorizon (d : ℕ) := ⌊6*log d⌋₊

theorem horizon_event {p b : ℝ} (hp : 0 < p) (hu : p < 6*log 1.05375) (hb : 0 < b) (J : ℕ) :
    ∀ᶠ d : ℕ in atTop, 1 < (d:ℝ) ∧ (d:ℝ)^(-p) < b ∧
      passageHorizon d + J ≤ logWindow d ∧ (passageHorizon d:ℝ) ≤ 6*log d ∧
      ∀ l : ℝ, 1.05375 < l → 1 ≤ (d:ℝ)^(-p)*l^passageHorizon d := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := ht.const_mul_atTop (sub_pos.mpr hu)
  have hh := (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(J:ℝ))),
    hg.eventually (eventually_ge_atTop (log 1.05375)),
    hh.eventually (gt_mem_nhds hb),tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (1:ℝ))] with d h1 h2 h3 h4
  change 2*(J:ℝ) ≤ log (d:ℝ) at h1
  change log 1.05375 ≤ (6*log 1.05375-p)*log (d:ℝ) at h2
  have hd : 1 < (d:ℝ) := h4
  have ha := log_pos hd
  have hf : (passageHorizon d:ℝ) ≤ 6*log d := Nat.floor_le (by positivity)
  refine ⟨hd,h3,Nat.le_floor ?_,hf,?_⟩
  · rw [Nat.cast_add]; linarith
  intro l hl
  have hl' : 0 < l := by linarith
  have hd' := zero_lt_one.trans hd
  have hi : 6*log (d:ℝ) < (passageHorizon d:ℝ)+1 := Nat.lt_floor_add_one _
  rw [← log_le_log_iff (by norm_num) (by positivity),log_one,log_mul (by positivity)
    (by positivity),log_rpow hd',log_pow]
  linarith only [h2,mul_lt_mul_of_pos_right hi (log_pos (show (1:ℝ) < 1.05375 by norm_num)),
    mul_le_mul_of_nonneg_left (log_le_log (by norm_num) hl.le)
      (Nat.cast_nonneg (α := ℝ) (passageHorizon d))]


def ReachesRadius (f : ℕ → ℝ) (b : ℝ) (t : ℕ) :=
  b ≤ f t ∧ ∀ i < t, f i < b

theorem envelope_passage {s f : ℕ → ℝ} {D b G : ℝ} {T J : ℕ}
    (hd : 1 ≤ D) (hg : 1 ≤ G)
    (h0 : s 0 < D*b) (hT : D*b ≤ s T)
    (ho : Monotone s) (hs : ∀ i, s (i+1) ≤ G*s i)
    (hu : ∀ i ≤ T, s i ≤ G*(D*b) → f i ≤ D*s i)
    (hl : ∀ i ≤ T, D*b ≤ s i → s i ≤ G*(D*b) → s i ≤ D*f i) :
    ∃ t ≤ T, ReachesRadius f b t ∧
      ∀ i, t ≤ i → i ≤ t+J → b/D ≤ s i ∧ s i ≤ G^(J+1)*(D*b) := by
  classical
  have hp := zero_lt_one.trans_le hd
  have hgp := zero_lt_one.trans_le hg
  have he : ∃ i, D*b ≤ s i := ⟨T,hT⟩
  let k := Nat.find he
  have hk : D*b ≤ s k := Nat.find_spec he
  have ht : k ≤ T := Nat.find_min' he hT
  have hu' : s k ≤ G*(D*b) := by
    have hne : k ≠ 0 := by intro h; rw [h] at hk; linarith
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hj' : s j < D*b := lt_of_not_ge (Nat.find_min he (show j < k by omega))
    rw [hj]
    exact (hs j).trans (mul_le_mul_of_nonneg_left hj'.le hgp.le)
  have hf : b ≤ f k := le_of_mul_le_mul_left (hk.trans (hl _ ht hk hu')) hp
  have ha : ∃ i, b ≤ f i := ⟨k,hf⟩
  let t := Nat.find ha
  have htk : t ≤ k := Nat.find_min' ha hf
  have hf' : b ≤ f t := Nat.find_spec ha
  have hst := (ho htk).trans hu'
  refine ⟨t,htk.trans ht,⟨hf',fun i hi => lt_of_not_ge (Nat.find_min ha hi)⟩,?_⟩
  have hm (j : ℕ) : s (t+j) ≤ G^(j+1)*(D*b) := by
    induction j with
    | zero => simpa using hst
    | succ j ih =>
      rw [← Nat.add_assoc,pow_succ' G (j+1),mul_assoc]
      exact (hs _).trans (mul_le_mul_of_nonneg_left ih hgp.le)
  intro i hi hi'
  refine ⟨le_trans ((div_le_iff₀ hp).mpr ?_) (ho hi),(ho hi').trans (hm J)⟩
  rw [mul_comm]
  exact hf'.trans (hu _ (htk.trans ht) hst)

end
end GaussianComparison.Attention.Shortcut
