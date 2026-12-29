import GaussianComparison.Attention.ShortcutSimplexClock
import GaussianComparison.Attention.ShortcutSimplexBranch

/-! Paper VII. Pure suppression as an axial orbit and finite comparison to the slow gain. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def suppressed (ρ c : ℝ) (k : ℕ) :=
  (activeMap ρ (simplexA^2))^[k] (simplexA*c)/simplexA

theorem off_coordinates (ρ δ m c : ℝ) (k : ℕ) :
    (signedPlane ρ δ 0)^[k] (m,c) = (ρ^k*m,suppressed ρ c k) := off_iter ρ δ (m,c) k

theorem suppressed_axis (ρ c : ℝ) (k : ℕ) :
    onOrbit ρ 0 (0,c) k = (0,suppressed ρ c k) := by
  have hp : simplexA ≠ 0 := by norm_num [simplexA]
  have he (t : ℝ) : signedPlane ρ 0 1 (0,t) = signedPlane ρ 0 0 (0,t) := by
    simp only [signedPlane,one_mul,zero_mul,mul_zero,zero_add,zero_sub,force_odd]
    ext <;> ring
  induction k with
  | zero => simp [onOrbit,suppressed,hp]
  | succ k ih =>
    rw [on_succ,ih,he]
    have h := off_coordinates ρ 0 0 c (k+1)
    rw [Function.iterate_succ_apply',off_coordinates,mul_zero,mul_zero] at h
    exact h

theorem suppressed_zero (ρ c : ℝ) : suppressed ρ c 0 = c := by
  simp [suppressed,show simplexA ≠ 0 by norm_num [simplexA]]

theorem suppressed_abs (ρ c : ℝ) (k : ℕ) (S : ℝ) (hr : ActiveRoot ρ (simplexA^2) S)
    (hc : simplexA*|c| ≤ S) :
    |suppressed ρ c k| = suppressed ρ |c| k := by
  have ha : 0 < simplexA := by norm_num [simplexA]
  rcases eq_or_ne c 0 with h|h
  · subst c
    have hz : (activeMap ρ (simplexA^2))^[k] 0 = 0 :=
      Function.IsFixedPt.iterate (by simp [Function.IsFixedPt,active_mul]) k
    simp [suppressed,hz]
  have ht := (hr.iterates ⟨mul_pos ha (abs_pos.mpr h),hc⟩ k).1.1
  rcases h.lt_or_gt with hn|hp
  · have he (x : ℝ) : activeMap ρ (simplexA^2) (-x) = -activeMap ρ (simplexA^2) x := by
      rw [activeMap,force_odd,activeMap]; ring
    have hi : Function.Semiconj Neg.neg (activeMap ρ (simplexA^2)) (activeMap ρ (simplexA^2)) :=
      fun x => (he x).symm
    have hj := hi.iterate_right k (simplexA*c)
    rw [abs_of_neg hn,mul_neg] at ht
    rw [← hj] at ht
    unfold suppressed
    rw [abs_of_neg hn,mul_neg,← hj]
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le),neg_div]
  · rw [abs_of_pos hp] at ht ⊢
    exact abs_of_pos (div_pos ht ha)

variable {ρ c S : ℝ} {k : ℕ}

theorem ActiveRoot.suppressed_bounds (h : ActiveRoot ρ (simplexA^2) S)
    (hc : 0 < c) (hs : simplexA*c ≤ S) (k : ℕ) :
    c ≤ suppressed ρ c k ∧ simplexA*suppressed ρ c k ≤ S ∧
    suppressed ρ c k ≤ slowGain ρ^k*c ∧ Monotone (suppressed ρ c) := by
  have ha : 0 < simplexA := by norm_num [simplexA]
  have ht := h.iterates ⟨mul_pos ha hc,hs⟩
  have hm : Monotone (suppressed ρ c) :=
    monotone_nat_of_le_succ fun i => div_le_div_of_nonneg_right (ht i).2 ha.le
  refine ⟨(suppressed_zero ρ c).symm.le.trans (hm (Nat.zero_le _)),?_,?_,hm⟩
  · rw [suppressed,mul_div_cancel₀ _ ha.ne']
    exact (ht k).1.2
  · unfold suppressed
    rw [div_le_iff₀ ha]
    induction k with
    | zero => simp [mul_comm]
    | succ k ih =>
      obtain ⟨hp,hu⟩ := (ht k).1
      have hy := sigmoid_le (show 2*((activeMap ρ (simplexA^2))^[k] (simplexA*c))^2 ≤
        2*S^2 by gcongr)
      have hl := force_decreasing le_rfl hp (hy.trans h.target.le)
      rw [ratio_zero] at hl
      have hr : SimplexRates ρ := ⟨h.decay,h.strict⟩
      rw [Function.iterate_succ_apply',active_mul,pow_succ' (slowGain ρ),mul_assoc (slowGain ρ),mul_assoc (slowGain ρ)]
      apply mul_le_mul _ ih hp.le hr.slow_pos.le
      unfold slowGain simplexGain
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl.le (sq_nonneg _))

theorem ActiveRoot.suppressed_lower (h : ActiveRoot ρ (simplexA^2) S)
    (hc : 0 < c) (hs : simplexA*c ≤ S) (hk : suppressed ρ c k ≤ 0.01) :
    0.5*(slowGain ρ^k*c) ≤ suppressed ρ c k := by
  have he (i : ℕ) (hi : i ≤ k) : ‖onOrbit ρ 0 (0,c) i‖ ≤ 0.01 := by
    have ht := h.suppressed_bounds hc hs i
    rw [suppressed_axis,Prod.norm_def]
    simp only [norm_zero,Real.norm_eq_abs,abs_of_pos (hc.trans_le ht.1)]
    exact max_le (by norm_num) ((ht.2.2.2 hi).trans hk)
  have ht : OnPrefix ρ 0 (0,c) k :=
    fun i hi => ⟨h.decay,h.strict.le,by norm_num,he i hi.le⟩
  have hd := ht.compared h.decay h.strict.le (by linarith [he k le_rfl]) (by norm_num)
  have hy := (hd.positive_lower le_rfl le_rfl hc.le).1
  rw [suppressed_axis] at hy
  exact hy


theorem ActiveRoot.suppressed_log (h : ActiveRoot ρ (simplexA^2) S)
    (hc : 0 < c) (hs : simplexA*c ≤ S) (hk : suppressed ρ c k ≤ 0.01) :
    log c + k*slowRate ρ - log 2 ≤ log (suppressed ρ c k) ∧
      log (suppressed ρ c k) ≤ log c + k*slowRate ρ := by
  have hr : SimplexRates ρ := ⟨h.decay,h.strict⟩
  have hp := hr.slow_pos
  have ht := h.suppressed_bounds hc hs k
  have hu := log_le_log (hc.trans_le ht.1) ht.2.2.1
  have hl := log_le_log (by positivity) (h.suppressed_lower hc hs hk)
  rw [show (0.5:ℝ) = 2⁻¹ by norm_num,log_mul (by norm_num) (by positivity),log_inv] at hl
  rw [log_mul (by positivity) hc.ne',log_pow] at hl hu
  unfold slowRate
  constructor <;> linarith

theorem ActiveRoot.off_signed_upper (h : ActiveRoot ρ (simplexA^2) S)
    (hc : simplexA*|c| ≤ S) (k : ℕ) : |suppressed ρ c k| ≤ slowGain ρ^k*|c| := by
  rw [suppressed_abs _ _ _ _ h hc]
  rcases (abs_nonneg c).eq_or_lt with he|he
  · rw [← he]
    have hz : (activeMap ρ (simplexA^2))^[k] 0 = 0 :=
      Function.IsFixedPt.iterate (by simp [Function.IsFixedPt,active_mul]) k
    simp [suppressed,hz]
  exact (h.suppressed_bounds he hc k).2.2.1

end
end GaussianComparison.Attention.Shortcut
