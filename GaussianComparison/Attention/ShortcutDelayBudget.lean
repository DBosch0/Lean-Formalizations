import GaussianComparison.Attention.ShortcutDelayGate
namespace GaussianComparison.Attention.Shortcut
open Real Metric Finset
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v h : E} {C δ d m r N p B : ℝ} {w : ℕ → E} {t n : ℕ} {X : Fin n → Example E}

theorem delay_power {S : ℝ} (hd : 1 ≤ d) (hn : d ≤ N)
    (hc : p+C*B ≤ 3/8) (hC : 0 ≤ C) (hs : S ≤ B*log d) :
    d^(1/8:ℝ) ≤ d^(-p)*exp (-C*S)*√N := by
  have hp : 0 < d := by linarith
  calc
    _ ≤ d^(-p+(-C*B)+1/2) := Real.rpow_le_rpow_of_exponent_le hd (by linarith)
    _ = d^(-p)*exp (-C*(B*log d))*√d := by
      rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_def_of_pos hp (-C*B),sqrt_eq_rpow]
      ring_nf
    _ ≤ _ := by
      apply mul_le_mul _ (sqrt_le_sqrt hn) (sqrt_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)

theorem AllFresh.budget (ha : Axes u v) (hm : ⟪u,h⟫_ℝ = m) (hm' : 0 < m)
    (hf : AllFresh X u v (d^(-p) • h) r C δ d)
    (hw : FollowsGates X r u (d^(-p) • h) w)
    (hs : ∀ g, g = 0 ∨ g = u → ∀ x R, GateTrap (update X r g) x R →
      TrapSize (update X r g) x R N)
    (hd : 1 ≤ d) (hn : d ≤ N) (hc : p+C*B ≤ 3/8) (hC : 0 ≤ C)
    (hl : log d ≤ δ*d) (hb : B ≤ 1) (hM : 10400000000 < m*d^(1/8:ℝ))
    (ht : radiusSum w (t+1) ≤ B*log d) : OutsideTraps X u r (w t) := by
  have hi := ht.trans (mul_le_of_le_one_left (log_nonneg hd) hb)
  obtain ⟨h₁,h₂⟩ := radiusSum_controls w t
  apply hf.outside hw ((h₁.trans hi).trans hl) (h₂.trans hi) hs
  apply hM.trans_le
  apply le_trans (mul_le_mul_of_nonneg_left (delay_power hd hn hc hC ht) hm'.le)
  rw [← mul_assoc,← mul_assoc,mul_comm m]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (novelty_initial ha hm hw.1) (exp_pos _).le) (sqrt_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem radiusSum_mono (w : ℕ → E) : Monotone (radiusSum w) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold radiusSum
  rw [sum_range_succ]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem radius_positive (w : ℕ → E) (i : ℕ) : 0 ≤ runRadius w i :=
  add_nonneg zero_le_one
    ((norm_nonneg _).trans (le_sup' (fun j => ‖w j‖) (mem_range.mpr (Nat.zero_lt_succ i))))

omit [InnerProductSpace ℝ E] in
theorem radiusSum_split {T j : ℕ} (hw : ∀ i < T, ‖w i‖ ≤ 1) :
    radiusSum w (T+j+1) ≤ 4*T+((j:ℝ)+1)*runRadius w (T+j)^2 := by
  have hh := sum_le_sum (s := range T) (fun i hi =>
    pow_le_pow_left₀ (radius_positive w i) (radius_iff.mpr
      (fun k hk => hw k (hk.trans_lt (mem_range.mp hi)))) 2)
  have he : radiusSum w T ≤ 4*T := by
    unfold radiusSum
    rw [sum_const,card_range,nsmul_eq_mul] at hh
    linarith
  have hu : ∑ i ∈ range (j+1), runRadius w (T+i)^2 ≤
      ((j:ℝ)+1)*runRadius w (T+j)^2 := by
    have h := sum_le_sum (s := range (j+1)) (fun i hi =>
      pow_le_pow_left₀ (radius_positive w (T+i)) (radius_mono w
        (Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hi)) T)) 2)
    simpa using h
  unfold radiusSum
  rw [Nat.add_assoc,sum_range_add]
  exact add_le_add he hu

end
end GaussianComparison.Attention.Shortcut
