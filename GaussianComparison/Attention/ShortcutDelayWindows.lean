import GaussianComparison.Attention.ShortcutDelayBudget
namespace GaussianComparison.Attention.Shortcut
open Real Metric Finset Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d p B M : ℝ} {w : ℕ → E} {T j t : ℕ}

omit [InnerProductSpace ℝ E] in
theorem after_growth (hw : ∀ i < T, ‖w i‖ ≤ 1) (hT : 0 < T)
    (hg : ∀ i, ‖w (i+1)‖ ≤ 513*‖w i‖) (j : ℕ) :
    runRadius w (T+j) ≤ 514*513^j := by
  have hh (k : ℕ) : ‖w (T+k)‖ ≤ 513*513^k := by
    induction k with
    | zero =>
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
      simpa using (hg i).trans (mul_le_mul_of_nonneg_left (hw i (Nat.lt_succ_self i))
        (by norm_num : (0:ℝ) ≤ 513))
    | succ k ih =>
      rw [← Nat.add_assoc,pow_succ]
      exact (hg _).trans (by linarith)
  have hp : (1:ℝ) ≤ 513^j := one_le_pow₀ (by norm_num)
  apply le_trans (b := 1+513*513^j) _ (by linarith)
  apply radius_iff.mpr
  intro i hi
  by_cases he : i < T
  · linarith [hw i he]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
  exact (hh k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.le_of_add_le_add_left hi)) (by norm_num))

omit [InnerProductSpace ℝ E] in
theorem after_cost (hw : ∀ i < T, ‖w i‖ ≤ 1) (hT : 0 < T)
    (hg : ∀ i, ‖w (i+1)‖ ≤ 513*‖w i‖) (j : ℕ) :
    radiusSum w (T+j+1) ≤ 4*T+514^2*1024^(2*j) := by
  have hj : (j:ℝ)+1 ≤ 2^j := by
    induction j with
    | zero => simp
    | succ i ih => rw [pow_succ,Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) i]
  apply (radiusSum_split hw).trans
  apply add_le_add le_rfl
  apply le_trans (mul_le_mul hj (pow_le_pow_left₀ (radius_positive _ _) (after_growth hw hT hg j) 2)
    (sq_nonneg _) (by positivity))
  rw [mul_pow,← pow_mul,Nat.mul_comm j, pow_mul 513, pow_mul 1024,
    show (2:ℝ)^j*(514^2*(513^2)^j) = 514^2*(2*513^2)^j by rw [mul_pow]; ring]
  gcongr
  norm_num

def slowLength (d : ℝ) := ⌊(1/4)/log 1024*log (log d)⌋₊
def boundedLength (B M d : ℝ) := ⌊B/(4*M^2)*log d⌋₊

theorem slow_cost (hd : 1 ≤ log d) (hj : j ≤ slowLength d) :
    (1024:ℝ)^(2*j) ≤ √(log d) := by
  have hp := Nat.floor_le (show 0 ≤ (1/4)/log 1024*log (log d) from
    mul_nonneg (div_nonneg (by norm_num) (log_nonneg (by norm_num))) (log_nonneg hd))
  have hh := log_horizon_size (p := 0) (by linarith : 0 < log d)
    (le_trans (Nat.cast_le.mpr hj) hp)
  simp only [neg_zero,rpow_zero,mul_one,sub_zero] at hh
  rw [Nat.mul_comm,pow_mul,sqrt_eq_rpow,show (1/2:ℝ) = 1/4*↑(2:ℕ) by norm_num,
    Real.rpow_mul_natCast (by linarith)]
  exact pow_le_pow_left₀ (by positivity) hh 2


def WindowSize (B M d : ℝ) :=
  1 ≤ log d ∧ 514^2 ≤ B/2*√(log d) ∧ M^2 ≤ B/4*log d

theorem window_eventually (hb : 0 < B) (M : ℝ) :
    ∀ᶠ d in atTop, WindowSize B M d := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    ((Real.tendsto_sqrt_atTop.comp tendsto_log_atTop).const_mul_atTop
      (by positivity : 0 < B/2)).eventually (eventually_ge_atTop (514^2)),
    (tendsto_log_atTop.const_mul_atTop (by positivity : 0 < B/4)).eventually
      (eventually_ge_atTop (M^2))] with d h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

omit [InnerProductSpace ℝ E] in
theorem window_sum (hw : ∀ i < T, ‖w i‖ ≤ 1) (hT : 0 < T)
    (hg : ∀ i, ‖w (i+1)‖ ≤ 513*‖w i‖)
    (hTime : (T:ℝ) ≤ 20*p*log d) (hp : 160*p ≤ B)
    (hb : 0 < B) (hm : 0 < M) (hs : WindowSize B M d)
    (ht : t ≤ T+slowLength d ∨ t ≤ T+boundedLength B M d ∧ runRadius w t ≤ M) :
    radiusSum w (t+1) ≤ B*log d := by
  obtain ⟨hd,hl,hM⟩ := hs
  have hd' : 0 ≤ log d := by linarith
  have hh : 4*(T:ℝ) ≤ B/2*log d := by linarith [mul_le_mul_of_nonneg_right hp hd']
  by_cases he : t ≤ T+slowLength d
  · apply (radiusSum_mono w (Nat.succ_le_succ he)).trans
    apply (after_cost hw hT hg _).trans
    have hu := mul_le_mul hl (slow_cost hd (le_refl (slowLength d))) (by positivity) (by positivity)
    rw [mul_assoc,← sq,sq_sqrt hd'] at hu
    linarith
  obtain ⟨ht,hr⟩ := ht.resolve_left he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : T ≤ t)
  have hj : j ≤ boundedLength B M d := by omega
  have hi : (j:ℝ) ≤ B/(4*M^2)*log d :=
    le_trans (Nat.cast_le.mpr hj) (Nat.floor_le (by positivity))
  have hu := (le_div_iff₀ (by positivity : 0 < 4*M^2)).mp
    (show (j:ℝ) ≤ B*log d/(4*M^2) by convert hi using 1; ring)
  apply (radiusSum_split hw).trans
  linarith only [hh,hu,hM,mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (radius_positive w (T+j)) hr 2) (by positivity : 0 ≤ (j:ℝ)+1)]

end
end GaussianComparison.Attention.Shortcut
