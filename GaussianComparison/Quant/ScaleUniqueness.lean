import Mathlib

/-! Uniqueness from an integral estimate losing one derivative on nested discs. -/
namespace GaussianComparison.Quant.ScaleUniqueness
open Filter Topology Real Set
noncomputable section

variable {D : ℝ → ℝ → ℝ} {C M T r R : ℝ}

structure Estimate (D : ℝ → ℝ → ℝ) (C M T r R : ℝ) : Prop where
  gap : r < R
  pos : 0 < C
  cap : 0 ≤ M
  continuous : ∀ u ∈ Icc r R, ContinuousOn (D u) (Icc 0 T)
  bounds : ∀ u ∈ Icc r R, ∀ t ∈ Icc 0 T, D u t ∈ Icc 0 M
  step : ∀ u ∈ Icc r R, ∀ v ∈ Icc r R, u < v → ∀ t ∈ Icc 0 T,
    D u t ≤ C/(v-u) * ∫ x in (0:ℝ)..t, D v x

theorem iterate (h : Estimate D C M T r R) {d : ℝ} (hd : 0 < d)
    (n : ℕ) (u : ℝ) (hu : r ≤ u) (hv : u+n*d ≤ R) (t : ℝ) (ht : t ∈ Icc 0 T) :
    D u t ≤ M*(C/d)^n * t^n / n.factorial := by
  induction n generalizing u t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hv
    simpa using (h.bounds u ⟨hu,hv⟩ t ht).2
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hv
    have hn : 0 ≤ (n:ℝ)*d := by positivity
    have hv' : u+d ∈ Icc r R := ⟨by linarith,by linarith⟩
    have hi := h.step u ⟨hu,by linarith⟩ (u+d) hv' (by linarith) t ht
    rw [add_sub_cancel_left] at hi
    let A := M*(C/d)^n/n.factorial
    have hc : Continuous (fun x : ℝ => A*x^n) := by fun_prop
    have he : (∫ x in (0:ℝ)..t, D (u+d) x) ≤ ∫ x in (0:ℝ)..t, A*x^n := by
      refine intervalIntegral.integral_mono_on ht.1 ?_ (hc.intervalIntegrable _ _) ?_
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le ht.1]
        exact (h.continuous _ hv').mono (Icc_subset_Icc le_rfl ht.2)
      intro x hx
      unfold A
      rw [div_mul_eq_mul_div]
      exact ih _ hv'.1 (by linarith) x ⟨hx.1,hx.2.trans ht.2⟩
    refine hi.trans ((mul_le_mul_of_nonneg_left he (div_nonneg h.pos.le hd.le)).trans_eq ?_)
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega : n+1 ≠ 0),
      sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ (C/d)]
    unfold A
    field_simp

theorem local_zero (h : Estimate D C M T r R) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hs : C*exp 1*t < R-r) : D r t = 0 := by
  have hp := h.pos
  have hg := sub_pos.mpr h.gap
  have hm := h.cap
  let q := C*exp 1*t/(R-r)
  have hq : q < 1 := (div_lt_one hg).mpr hs
  have ht' := ht.1
  have hn : 0 ≤ q := by unfold q; positivity
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hn hq).const_mul M
  rw [mul_zero] at hl
  refine le_antisymm (ge_of_tendsto hl ?_) (h.bounds r ⟨le_rfl,h.gap.le⟩ t ht).1
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hpos
  have hnp : 0 < (n:ℝ) := by positivity
  let d := (R-r)/n
  have hd : 0 < d := by unfold d; positivity
  refine (iterate h hd n r le_rfl (by unfold d; rw [mul_div_cancel₀ _ hnp.ne']; linarith)
    t ht).trans ?_
  have he := Real.pow_div_factorial_le_exp _ hnp.le n
  rw [show (n:ℝ) = n*1 from (mul_one _).symm,exp_natCast_mul,mul_one] at he
  change _ ≤ M*q^n
  calc
    _ = M*(C*t/(R-r))^n * ((n:ℝ)^n/n.factorial) := by
      unfold d
      rw [← mul_div_assoc,mul_assoc,mul_assoc,← mul_pow,← mul_pow]
      congr 3
      field_simp
    _ ≤ M*(C*t/(R-r))^n * exp 1^n := mul_le_mul_of_nonneg_left he (by positivity)
    _ = M*q^n := by rw [mul_assoc,← mul_pow]; unfold q; ring

/-- The identity theorem lets an equality on the inner disc restart
the same estimate on the full family of radii. -/
theorem restart (hp : 0 < C) (hg : r < R) (h0 : D r 0 = 0)
    (h : ∀ a ∈ Icc 0 T, D r a = 0 →
      Estimate (fun u t => D u (a+t)) C M (T-a) r R) :
    ∀ t ∈ Icc 0 T, D r t = 0 := by
  let δ := (R-r)/(2*(C*exp 1))
  have hd : 0 < δ := div_pos (sub_pos.mpr hg) (by positivity)
  have he : C*exp 1*δ < R-r := by
    unfold δ
    rw [show C*exp 1*((R-r)/(2*(C*exp 1))) = (R-r)/2 by field_simp]
    linarith
  have hi (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (hn : t ≤ n*δ) : D r t = 0 := by
    induction n generalizing t with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hn
      rw [le_antisymm hn ht.1,h0]
    | succ n ih =>
      by_cases hx : t ≤ n*δ
      · exact ih t ht hx
      have ha : (n:ℝ)*δ ∈ Icc 0 T := ⟨by positivity,(le_of_not_ge hx).trans ht.2⟩
      have hs := h _ ha (ih _ ha le_rfl)
      rw [Nat.cast_succ] at hn
      have hh : C*exp 1*(t-n*δ) < R-r :=
        (mul_le_mul_of_nonneg_left (show t-n*δ ≤ δ by linarith)
          (by positivity : 0 ≤ C*exp 1)).trans_lt he
      have hu := local_zero hs ⟨sub_nonneg.mpr (le_of_not_ge hx),
        by linarith [ht.2]⟩ hh
      simpa using hu
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (t/δ)
  exact hi n t ht ((div_lt_iff₀ hd).mp hn).le

end
end GaussianComparison.Quant.ScaleUniqueness
