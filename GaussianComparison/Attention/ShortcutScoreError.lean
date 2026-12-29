import GaussianComparison.Attention.ShortcutCutSlopes
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
noncomputable section

variable {Z W : ℕ → ℝ} {ε p t l L a b : ℝ} {d : ℕ}

theorem between_error (ht : 0 ≤ t) (hk : ⌊t⌋₊+1 ≤ logWindow d)
    (h : ∀ k ≤ logWindow d, |Z k-W k| ≤ ε) :
    |betweenSteps Z t-betweenSteps W t| ≤ ε := by
  let u := t-⌊t⌋₊
  have hu : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le ht)
  have hv : 0 ≤ 1-u := by unfold u; linarith [Nat.lt_floor_add_one t]
  have hi := mul_le_mul_of_nonneg_left (h ⌊t⌋₊ (by omega)) hv
  have hj := mul_le_mul_of_nonneg_left (h _ hk) hu
  rw [show betweenSteps Z t-betweenSteps W t =
    (1-u)*(Z ⌊t⌋₊-W ⌊t⌋₊)+u*(Z (⌊t⌋₊+1)-W (⌊t⌋₊+1)) by unfold betweenSteps u; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
  linarith

theorem mode_log_error (hd : 4 ≤ log d) (he : 0 < ε) (he' : ε ≤ 0.001)
    (hl : 1 ≤ l) (ha : log d*|l-a| < ε) :
    |log l-log a| ≤ 0.002 ∧ log d*|log l-log a| ≤ 2*ε := by
  have hp : 0 < log d := by linarith
  have hs : ε/log d ≤ 0.001 := (div_le_iff₀ hp).mpr (by linarith)
  have hi := log_relative (zero_lt_one.trans_le hl) (div_pos he hp)
    (by linarith : ε/log d ≤ 1/2)
    (show |l-a| ≤ ε/log d*l from
      ((le_div_iff₀ hp).mpr (by linarith)).trans (le_mul_of_one_le_right (by positivity) hl))
  exact ⟨by linarith,by rw [mul_comm,← le_div_iff₀ hp,mul_div_assoc]; exact hi⟩

theorem score_error (hd : 4 ≤ log d) (he : 0 < ε) (he' : ε ≤ 0.001)
    (hp : 0 < p) (hp' : p < 6*log 1.05375)
    (hl : 1.05375 < l) (hL : 1.1519 < L) (hL' : L ≤ 1.165)
    (ha : log d*|l-a| < ε) (hb : log d*|L-b| < ε)
    (hz : ∀ k ≤ logWindow d, |log (Z k)-log (W k)| ≤ ε) :
    0.04 ≤ log b-log 1.071 ∧ |scoreTime p d l-scoreTime p d a| ≤ 350*ε ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ scoreTime p d l →
      |scoreQ Z (log L) (scoreTime p d l) (p*log d) t -
       scoreQ W (log b) (scoreTime p d a) (p*log d) t| ≤ 365*ε := by
  obtain ⟨ha₁,ha₂⟩ := mode_log_error hd he he' (by linarith : 1 ≤ l) ha
  obtain ⟨hb₁,hb₂⟩ := mode_log_error hd he he' (by linarith : 1 ≤ L) hb
  have hh := log_lt_log (by norm_num : (0:ℝ) < 1.05375) hl
  have hh' := log_lt_log (by norm_num : (0:ℝ) < 1.1519) hL
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1.1519:ℝ)⁻¹)
  rw [log_inv] at h₁
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.071)
  have h₃ := log_le_sub_one_of_pos (by linarith : 0 < L)
  have hu : 0.04 ≤ log b-log 1.071 := by linarith [(abs_le.mp hb₁).2]
  have hv : |log b| ≤ 1 := abs_le.mpr (by constructor <;> linarith [abs_le.mp hb₁])
  have hx : 0.04 ≤ log a := by linarith [teacher_log_bound,(abs_le.mp ha₁).2]
  have hy : 0 < log l := by linarith [teacher_log_bound]
  have hdp : 0 < log d := by linarith
  let T := scoreTime p d l
  let S := scoreTime p d a
  have ht : 0 ≤ T := by unfold T scoreTime; positivity
  have ht' : T ≤ 6*log d := by
    unfold T scoreTime
    rw [div_le_iff₀ hy]
    linarith only [mul_le_mul_of_nonneg_right (show p ≤ 6*log l by linarith) hdp.le]
  have hts : |T-S| ≤ 350*ε := by
    have hi : (T-S)*log a = T*(log a-log l) := by
      unfold T S scoreTime
      field_simp [hy.ne',show log a ≠ 0 by linarith]
    have hj := congrArg abs hi
    rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_pos (show 0 < log a by linarith),
      abs_sub_comm (log a)] at hj
    linarith only [hj,ha₂,mul_le_mul_of_nonneg_right ht' (abs_nonneg (log l-log a)),
      mul_le_mul_of_nonneg_left hx (abs_nonneg (T-S)),he]
  refine ⟨hu,hts,fun t ht₀ ht₁ => ?_⟩
  have hk : ⌊t⌋₊+1 ≤ logWindow d := by
    apply Nat.le_floor
    push_cast
    change t ≤ T at ht₁
    linarith [Nat.floor_le ht₀]
  have hi := between_error (Z := fun i => log (Z i)) (W := fun i => log (W i)) ht₀ hk hz
  unfold scoreQ
  rw [show log L*(scoreTime p d l-t)-p*log d+betweenSteps (fun k => log (Z k)) t -
      (log b*(scoreTime p d a-t)-p*log d+betweenSteps (fun k => log (W k)) t) =
      ((T-t)*(log L-log b)+log b*(T-S))+
      (betweenSteps (fun k => log (Z k)) t-betweenSteps (fun k => log (W k)) t) by
        unfold T S; ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) hi).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ T-t from sub_nonneg.mpr ht₁)]
  linarith only [hb₂,he,mul_le_mul_of_nonneg_right (show T-t ≤ 6*log d by linarith)
    (abs_nonneg (log L-log b)),mul_le_mul hv hts (abs_nonneg _) zero_le_one]

end
end GaussianComparison.Attention.Shortcut
