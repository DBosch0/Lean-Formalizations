import GaussianComparison.Attention.ShortcutEscapeRates

/-! Paper VII, Theorem 6.4. Transfer of observed growth to a deterministic exit. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : E → E} {w : ℕ → E} {C r κ : ℝ}

/-- The observation may be the norm of a spectral projection. Only its
one-step lower estimate and domination by the norm are used. -/
theorem observed_exit (hs : ∀ x y, inner ℝ x (M y) = inner ℝ (M x) y)
    (hC : 0 ≤ C) (hr : 0 < r) (hb : 21*C*r^2 < 0.0001)
    (hdef : ∀ k, ‖w k‖ < r → ‖w (k+1) - M (w k)‖ ≤ C*‖w k‖^2*‖w k‖)
    {A : E → ℝ} (ha : ∀ x, A x ≤ ‖x‖)
    (hex : ∀ x y, 1.05375*A x ≤ A y + ‖y-M x‖)
    (hk : 0 < κ) (hc : C*r^2 ≤ 0.00005*κ) (h0 : κ*‖w 0‖ ≤ A (w 0))
    {T : ℕ} (ht : r ≤ 1.0536^T * A (w 0)) :
    ∃ k ≤ T, r ≤ ‖w k‖ := by
  by_contra! hn
  have hp : 0 < A (w 0) := pos_of_mul_pos_right (hr.trans_le ht) (by positivity)
  have aux : ∀ i ≤ T, 1.0536^i * A (w 0) ≤ A (w i) ∧ κ*‖w i‖ ≤ A (w i) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨by simp,h0⟩
    | succ i ih =>
      intro hi
      obtain ⟨grow,obs⟩ := ih (by omega)
      have hA : 0 < A (w i) := lt_of_lt_of_le (by positivity) grow
      have hw := hA.trans_le (ha (w i))
      have hz := hn i (by omega)
      have slow : ‖w (i+1)‖/‖w i‖ < 1.0537 := by
        by_contra! hg
        have ht' : r ≤ 1.0536^(T-i)*‖w i‖ := by
          apply ht.trans
          calc
            _ = 1.0536^(T-i)*(1.0536^i*A (w 0)) := by
              rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : i ≤ T)]
            _ ≤ _ := mul_le_mul_of_nonneg_left (grow.trans (ha _)) (by positivity)
        have hlog := log_le_log (div_pos hr hw) ((div_le_iff₀ hw).mpr ht')
        rw [log_pow, Nat.cast_sub (by omega : i ≤ T)] at hlog
        obtain ⟨j,hj,hj'⟩ := fast_exit hs hC hr hb hdef (by omega : i ≤ T) hw hg hlog
        exact (hn j hj).not_ge hj'
      have hd := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hz.le 2) hC).trans hc
      have he := (hdef i hz).trans (mul_le_mul_of_nonneg_right hd hw.le)
      have hnext : 1.0537*A (w i) ≤ A (w (i+1)) := by
        linarith [hex (w i) (w (i+1))]
      constructor
      · rw [pow_succ',mul_assoc]
        linarith
      · have hs' := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hw).mp slow).le hk.le
        linarith
  exact (hn T le_rfl).not_ge ((ht.trans (aux T le_rfl).1).trans (ha _))

theorem projection_step (P : E →ₗ[ℝ] E) (hc : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hg : ∀ x, 1.05375*‖P x‖ ≤ ‖P (M x)‖) (x y : E) :
    1.05375*‖P x‖ ≤ ‖P y‖ + ‖y-M x‖ := by
  have h := hc (y-M x)
  rw [map_sub,norm_sub_rev] at h
  linarith [hg x,norm_sub_norm_le (P (M x)) (P y)]


def escapeTimeBound (p d : ℝ) : ℕ := ⌈19.2 * ((p-1/2)*log d)⌉₊

theorem escape_scale {b a p : ℝ} (hb : 0 < b) (ha : 0 < a) (hp : 1/2 < p) :
    ∀ᶠ d : ℝ in atTop, b/√d ≤ 1.0536^(escapeTimeBound p d)*(a*d^(-p)) := by
  have h := tendsto_log_atTop.const_mul_atTop (sub_pos.mpr hp)
  filter_upwards [eventually_gt_atTop (0:ℝ), h.eventually (exit_budget 0 (log b - log a))]
    with d hd hd'
  have ht := (hd' 0 le_rfl).2
  rw [Nat.cast_zero,sub_zero] at ht
  rw [← log_le_log_iff (by positivity) (by positivity),log_div hb.ne' (by positivity),
    log_sqrt hd.le,log_mul (by positivity) (by positivity),log_pow,log_mul ha.ne' (by positivity),
    log_rpow hd]
  unfold escapeTimeBound
  linarith

/-- The dimension cutoff is independent of the ambient space, map and trajectory. -/
theorem projected_exit {b a p K : ℝ} (hb : 0 < b) (ha : 0 < a) (hp : 1/2 < p)
    (hC : 0 ≤ C) (hK : 0 < K) (hsmall : 21*C*b^2 < 0.0001)
    (hsmall' : C*b^2 ≤ 0.00005*(a/K)) :
    ∀ᶠ d : ℕ in atTop, ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (M : F → F) (P : F →ₗ[ℝ] F) (w : ℕ → F),
      (∀ x y, inner ℝ x (M y) = inner ℝ (M x) y) →
      (∀ x, ‖P x‖ ≤ ‖x‖) → (∀ x, 1.05375*‖P x‖ ≤ ‖P (M x)‖) →
      (∀ k, ‖w k‖ < b/√d → ‖w (k+1) - M (w k)‖ ≤ C*d*‖w k‖^2*‖w k‖) →
      ‖w 0‖ ≤ K*(d:ℝ)^(-p) → a*(d:ℝ)^(-p) ≤ ‖P (w 0)‖ →
      ∃ k ≤ escapeTimeBound p d, b/√d ≤ ‖w k‖ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (escape_scale hb ha hp),
    eventually_gt_atTop 0] with d ht hd F _ _ M P w hs hc hg hdef h0 h1
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have eq : (C*d)*(b/√d)^2 = C*b^2 := by
    rw [div_pow,sq_sqrt hd'.le]
    field_simp
  refine observed_exit hs (by positivity) (by positivity) ?_ hdef hc (projection_step P hc hg)
    (κ := a/K) (by positivity) (by rw [eq]; exact hsmall') ?_ ?_
  · rw [mul_assoc,eq,← mul_assoc]
    exact hsmall
  · apply le_trans (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ a/K))
    rw [← mul_assoc,div_mul_cancel₀ _ hK.ne']
    exact h1
  · exact ht.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

end
end GaussianComparison.Attention.Shortcut
