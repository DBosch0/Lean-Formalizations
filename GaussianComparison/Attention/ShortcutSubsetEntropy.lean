import GaussianComparison.Attention.ShortcutDeleteRate
import GaussianComparison.Gaussian.OpNormExp
import Mathlib.Data.Nat.Choose.Bounds

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory GaussianComparison.Gauss
noncomputable section

variable {m n : ℕ}

theorem subset_chi (m : ℕ) {T : ℝ} (ht : 1 ≤ T) :
    (gaussPi m).real {x | 32*T*m < ∑ i, (x i)^2} ≤ exp (-7*m*T) := by
  have hp := chisq_tail_exp m (show 0 < 32*T-1 by linarith)
  rw [add_sub_cancel] at hp
  have hi : log (32*T) ≤ 16*T := by
    have he := Real.pow_div_factorial_le_exp (16*T) (by linarith) 2
    norm_num [Nat.factorial] at he
    exact (log_le_iff_le_exp (by linarith)).mpr (by nlinarith)
  exact hp.trans (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left
      (show 14*T ≤ 32*T-1-log (32*T) by linarith) (Nat.cast_nonneg (α := ℝ) m)]))

theorem subset_entropy (hm : 0 < m) (hmn : m ≤ n) :
    (n.choose m:ℝ) ≤ exp (m*deleteLog ((m:ℝ)/n)) := by
  have hn := hm.trans_le hmn
  have hp : 0 < (m:ℝ) := by positivity
  have ht : 0 < (n:ℝ) := by positivity
  have he := Real.pow_div_factorial_le_exp (m:ℝ) hp.le m
  rw [deleteLog,mul_sub,mul_one,exp_sub,exp_natCast_mul,exp_log (by positivity),div_pow]
  refine (Nat.choose_le_pow_div m n).trans ?_
  rw [le_div_iff₀ (by positivity)]
  convert he using 1
  field_simp

theorem subset_entropy_cost (hm : 0 < m) (hmn : m ≤ n) :
    (n.choose m:ℝ) * exp (-7*m*deleteLog ((m:ℝ)/n)) ≤ 1/(n:ℝ)^6 := by
  have hn := hm.trans_le hmn
  have hp : 0 < (m:ℝ) := by positivity
  have ht : 0 < (n:ℝ) := by positivity
  have hl := log_nonpos (show 0 ≤ (m:ℝ)/n by positivity)
    ((div_le_one ht).mpr (by exact_mod_cast hmn))
  have hi : log n ≤ m*deleteLog ((m:ℝ)/n) := by
    unfold deleteLog
    rw [log_div hp.ne' ht.ne'] at hl ⊢
    have hj : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [log_le_sub_one_of_pos hp]
  apply le_trans (mul_le_mul_of_nonneg_right (subset_entropy hm hmn) (exp_pos _).le)
  rw [← exp_add,one_div,← exp_log ht,← exp_natCast_mul,← exp_neg,exp_le_exp,exp_log ht]
  push_cast
  linarith


theorem prefix_count (hm : 0 < m) (hmn : m ≤ n) :
    deletePrefix ((m:ℝ)/n) + 1 ≤ 1002*n := by
  have hn := hm.trans_le hmn
  have hp : 0 < (m:ℝ) := by positivity
  have ht : 0 < (n:ℝ) := by positivity
  have h := (delete_prefix_bounds (show 0 < (m:ℝ)/n by positivity)
    ((div_le_one ht).mpr (by exact_mod_cast hmn))).2
  have he : deleteLog ((m:ℝ)/n) ≤ n := by
    have hi := log_le_sub_one_of_pos (div_pos ht hp)
    have hj := div_le_self ht.le (show (1:ℝ) ≤ m by exact_mod_cast hm)
    unfold deleteLog
    rw [log_div ht.ne' hp.ne'] at hi
    rw [log_div hp.ne' ht.ne']
    linarith
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact_mod_cast (show (deletePrefix ((m:ℝ)/n):ℝ)+1 ≤ 1002*n by linarith)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem subset_family (hn : 0 < n) (bad : Finset (Fin n) → ℕ → Set Ω)
    (hb : ∀ s : Finset (Fin n), s.Nonempty → ∀ i : ℕ,
      μ.real (bad s i) ≤ 2 * exp (-7*s.card*deleteLog ((s.card:ℝ)/n))) :
    μ.real {x | ∃ s : Finset (Fin n), s.Nonempty ∧
      ∃ i ≤ deletePrefix ((s.card:ℝ)/n), x ∈ bad s i} ≤ 2004/(n:ℝ)^4 := by
  let S (j : Fin n) := Finset.univ.powersetCard (j.val+1) (α := Fin n)
  let A (j : Fin n) := ⋃ s : ↥(S j), ⋃ i : Fin (1002*n), bad s.val i.val
  have hA (j : Fin n) : μ.real (A j) ≤ 2004*n*(1/(n:ℝ)^6) := by
    have hi : j.val+1 ≤ n := j.isLt
    have hS : Fintype.card ↥(S j) = n.choose (j.val+1) := by
      simp [S]
    let c := 2*exp (-7*((j.val+1:ℕ):ℝ)*deleteLog (((j.val+1:ℕ):ℝ)/n))
    have ht (s : ↥(S j)) (i : Fin (1002*n)) : μ.real (bad s.val i.val) ≤ c := by
      have he := (Finset.mem_powersetCard.mp s.property).2
      simpa only [he] using hb s.val (Finset.card_pos.mp (by omega)) i.val
    have hu := (measureReal_iUnion_fintype_le (μ := μ)
      (fun s : ↥(S j) => ⋃ i : Fin (1002*n), bad s.val i.val)).trans
        (Finset.sum_le_sum fun s _ => (measureReal_iUnion_fintype_le _).trans
          (Finset.sum_le_sum fun i _ => ht s i))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hS,nsmul_eq_mul] at hu
    apply hu.trans
    unfold c
    push_cast only [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left (subset_entropy_cost
      (Nat.succ_pos j.val) hi) (Nat.cast_nonneg (α := ℝ) n)]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum fun j _ => hA j).trans ?_))
  · rintro x ⟨s,hs,i,hi,hx⟩
    have hp := Finset.card_pos.mpr hs
    have hl := card_finset_fin_le s
    exact Set.mem_iUnion.mpr ⟨⟨s.card-1,by omega⟩,Set.mem_iUnion.mpr
      ⟨⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp; omega⟩⟩,
        Set.mem_iUnion.mpr ⟨⟨i,by have := prefix_count hp hl; omega⟩,hx⟩⟩⟩
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_of_eq
    field_simp

end
end GaussianComparison.Attention.Shortcut
