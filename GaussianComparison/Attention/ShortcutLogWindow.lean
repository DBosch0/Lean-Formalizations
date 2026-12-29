import GaussianComparison.Attention.ShortcutSafePower

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory Filter Topology
noncomputable section

def logWindow (d : ℕ) := ⌊6.5*log d⌋₊

theorem window_power {d i : ℕ} (hd : 1 ≤ (d:ℝ)) (hi : i ≤ logWindow d) :
    ((1.07:ℝ)^i)^2 ≤ (d:ℝ)^(0.91:ℝ) := by
  have hp : 0 < (d:ℝ) := by linarith
  have hh : (i:ℝ) ≤ 6.5*log d := (Nat.cast_le.mpr hi).trans
    (Nat.floor_le (mul_nonneg (by norm_num) (log_nonneg hd)))
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_rpow hp]
  norm_num
  linarith only [hh,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.07))
    (Nat.cast_nonneg (α := ℝ) i)]

theorem window_card {d : ℕ} (hd : 1 ≤ (d:ℝ)) :
    (logWindow d:ℝ)+1 ≤ 163*(d:ℝ)^(0.04:ℝ) := by
  have hp : 0 < (d:ℝ) := by linarith
  have hh : (logWindow d:ℝ) ≤ 6.5*log d :=
    Nat.floor_le (mul_nonneg (by norm_num) (log_nonneg hd))
  have h := log_le_sub_one_of_pos (show 0 < (d:ℝ)^(0.04:ℝ) by positivity)
  rw [log_rpow hp] at h
  linarith [log_nonneg hd]

theorem window_failure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ} {C ε : ℝ} {d : ℕ} (hd : 4 ≤ (d:ℝ)) (hc : 0 ≤ C) (he : 0 < ε)
    (hi : ∀ i, Integrable (fun ω => (f i ω)^2) μ)
    (hb : ∀ i, ((d:ℝ)-2)*(∫ ω, (f i ω)^2 ∂μ) ≤ C*(1.07^i)^2) :
    μ.real {ω | ¬ ∀ i ≤ logWindow d, |f i ω| < ε} ≤
      (326*C/ε^2)/(d:ℝ)^(0.05:ℝ) := by
  let S := fun i : Fin (logWindow d+1) => {ω | ε^2 ≤ (f i ω)^2}
  have hp : 0 < (d:ℝ) := by linarith
  have hu : 1 ≤ (d:ℝ) := by linarith
  have hh (i : Fin (logWindow d+1)) :
      μ.real (S i) ≤ 2*C*(d:ℝ)^(0.91:ℝ)/(ε^2*d) := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (hi i) (ε^2)
    change ε^2*μ.real (S i) ≤ _ at h
    rw [le_div_iff₀ (by positivity)]
    have ht := (hb i).trans (mul_le_mul_of_nonneg_left
      (window_power hu (Nat.le_of_lt_succ i.isLt)) hc)
    linarith only [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (d:ℝ)-2),ht,
      mul_le_mul_of_nonneg_right hd (show 0 ≤ ε^2*μ.real (S i) by positivity)]
  apply le_trans (b := μ.real (⋃ i, S i))
  · refine measureReal_mono ?_
    intro ω hω
    by_contra h
    apply hω
    intro i hI
    by_contra! he'
    apply h
    exact Set.mem_iUnion.mpr ⟨⟨i,Nat.lt_succ_of_le hI⟩,by
      have ht := pow_le_pow_left₀ he.le he' 2
      rwa [sq_abs] at ht⟩
  apply (measureReal_iUnion_fintype_le S).trans
  apply (Finset.sum_le_sum fun i _ => hh i).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_right (window_card hu) (by positivity)).trans
  have heq : (d:ℝ)^(0.04:ℝ)*(d:ℝ)^(0.91:ℝ)*(d:ℝ)^(0.05:ℝ) = d := by
    rw [← rpow_add hp,← rpow_add hp,show (0.04:ℝ)+0.91+0.05 = 1 by norm_num,rpow_one]
  field_simp
  exact le_of_eq (by linear_combination 326*C*heq)


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {C ε : ℝ}

theorem window_probable {f : ∀ d, ℕ → TrainingPairs (F d) (N d) → ℝ}
    (hc : 0 ≤ C) (he : 0 < ε)
    (h : ∀ᶠ d in atTop, ∀ i, Integrable (fun ω => (f d i ω)^2) (sampleLaw (tokenLaw (F d)) (N d)) ∧
      ((d:ℝ)-2)*(∫ ω, (f d i ω)^2 ∂sampleLaw (tokenLaw (F d)) (N d)) ≤ C*(1.07^i)^2) :
    ∀ᶠ x in trainingFilter F N, ∀ i ≤ logWindow x.1, |f x.1 i x.2| < ε := by
  have ht := (tendsto_const_nhds (x := 326*C/ε^2)).div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.05)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [trainingFilter,probable_event]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [h,eventually_ge_atTop 4] with d hd hn
  exact window_failure (f := f d) (by exact_mod_cast hn) hc he
    (fun i => (hd i).1) (fun i => (hd i).2)

end
end GaussianComparison.Attention.Shortcut
