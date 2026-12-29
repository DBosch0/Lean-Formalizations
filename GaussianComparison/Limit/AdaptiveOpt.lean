import GaussianComparison.Limit.AdaptiveLimits
import GaussianComparison.Limit.HierZero
import GaussianComparison.Limit.HierLim

open Real MeasureTheory Filter Topology Set
noncomputable section
namespace GaussianComparison.Limit
open HierCode

theorem adaptive_optimum {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) :
    √(sq α γ) ≤ sInf {v | ∃ A t : ℝ, 0 ≤ A ∧ 0 ≤ t ∧ v = adaptiveSup α γ A t (kstar α γ)} := by
  obtain ⟨_,hk,hB,_,hi,_,_⟩ := thm_hiersupinf_closed hα hγ
  refine le_csInf ⟨_,0,0,le_rfl,le_rfl,rfl⟩ ?_
  rintro _ ⟨A,t,hA,ht,rfl⟩
  let κ := kstar α γ
  have hb : BddBelow {v | ∃ A t : ℝ, 0 ≤ A ∧ 0 ≤ t ∧ v = Pclosed α γ A t (B0star α γ) κ} := by
    by_contra hn
    unfold PinfClosed at hi
    rw [Real.sInf_of_not_bddBelow hn] at hi
    simp [kstar, ← hi] at hk
  let J := if t = 0 then √A * vgam γ / √α else Jt α γ A t κ
  have hu : BddAbove {v | ∃ B ∈ Set.Icc (0 : ℝ) 1, v = Pclosed α γ A t B κ} := by
    refine ⟨1 - J + κ / 2 * (A+t), ?_⟩
    rintro _ ⟨B,h,rfl⟩
    have hj : Jin B κ ≤ 1 := by
      rcases h.2.eq_or_lt with he|hl
      · rw [he,Jin,ite_eq_left rfl]
      exact Jin_le_one h.1 hl hk
    have hp : 0 ≤ κ / 2 * (A * B) := mul_nonneg (half_pos hk).le (mul_nonneg hA h.1)
    unfold Pclosed J
    split_ifs with he
    · subst t; linarith
    · unfold Pform; linarith
  rw [← hi]
  exact (csInf_le hb ⟨A,t,hA,ht,rfl⟩).trans
    (le_csSup hu ⟨B0star α γ,⟨hB.1,hB.2.le⟩,rfl⟩)

theorem adaptive_sequence {U c lam d : ℕ → ℝ} {S κ A : ℝ} (hk : 0 ≤ κ)
    (hc : Tendsto (fun j => max (c j) 0) atTop (𝓝 0)) (hl : Tendsto lam atTop (𝓝 κ))
    (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ j, LimsupLe U (S + κ*c j/2 + (1+A)*(lam j-κ) + 2*d j)) :
    LimsupLe U S := by
  intro ε he
  have ht : Tendsto (fun j => S + κ*max (c j) 0/2 + (1+A)*(lam j-κ) + 2*d j) atTop (𝓝 S) := by
    simpa using (((tendsto_const_nhds (x := S)).add ((hc.const_mul κ).div_const 2)).add
      ((hl.sub_const κ).const_mul (1+A))).add (hd.const_mul 2)
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (show S < S+ε/2 by linarith))).exists
  filter_upwards [h j (ε/2) (by linarith)] with n hn
  linarith [mul_le_mul_of_nonneg_left (le_max_left (c j) 0) hk]
end GaussianComparison.Limit
