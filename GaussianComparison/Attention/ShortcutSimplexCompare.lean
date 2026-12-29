import GaussianComparison.Attention.ShortcutSimplexWeights
import GaussianComparison.Attention.ShortcutAccumulation

/-! Paper VII. Explicit post-restoration comparisons to and including exit. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Set
noncomputable section

def pathLoss (ρ δ : ℝ) (z : Plane) (i : ℕ) := stepLoss δ (onOrbit ρ δ z i)

variable {ρ δ : ℝ} {z : Plane} {n : ℕ}

theorem path_nonneg (ρ δ : ℝ) (z : Plane) (i : ℕ) : 0 ≤ pathLoss ρ δ z i := by
  unfold pathLoss stepLoss
  positivity

structure Compared (ρ δ : ℝ) (z : Plane) (n : ℕ) : Prop where
  low : 0.99 ≤ ρ
  high : ρ ≤ 1
  small : OnPrefix ρ δ z n
  cost : lossSum (pathLoss ρ δ z) n ≤ 1/2

theorem OnPrefix.compared (h : OnPrefix ρ δ z n) (hl : 0.99 ≤ ρ) (hu : ρ ≤ 1)
    (hs : ‖onOrbit ρ δ z n‖ ≤ 0.013) (ht : n*δ^2 ≤ 0.45) :
    Compared ρ δ z n := by
  refine ⟨hl,hu,h,?_⟩
  simp only [lossSum,pathLoss,stepLoss,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul]
  nlinarith [h.cost,norm_nonneg (onOrbit ρ δ z n)]

theorem Compared.cut (h : Compared ρ δ z n) {i : ℕ} (hi : i ≤ n) : Compared ρ δ z i :=
  ⟨h.low,h.high,h.small.cut hi,(loss_mono (path_nonneg _ _ _) hi).trans h.cost⟩

theorem Compared.gains (h : Compared ρ δ z n) :
    1 ≤ fastGain ρ ∧ 1 ≤ slowGain ρ ∧ slowGain ρ+0.08 ≤ fastGain ρ ∧ fastGain ρ < 1.21 := by
  obtain ⟨ha,hb,hc,_,he,_⟩ := signed_rates h.low h.high
  exact ⟨by linarith,by linarith,by linarith,hb⟩

theorem Compared.upper (h : Compared ρ δ z n) :
    upperFast δ (onOrbit ρ δ z n) ≤ 2*(fastGain ρ^n*upperFast δ z) := by
  have hp : 0 ≤ fastGain ρ := by linarith [h.gains.1]
  have hu : 0 ≤ upperFast δ z := by unfold upperFast; positivity
  refine (loss_upper (x := fun i => upperFast δ (onOrbit ρ δ z i))
    h.gains.1 (path_nonneg _ _ _) h.cost hu le_rfl ?_).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.cost]) (by positivity))
  intro i hi
  rw [on_succ]
  exact (h.small i hi).upper_step

theorem Compared.coordinates (h : Compared ρ δ z n) :
    |(onOrbit ρ δ z n).1| ≤ 2*(fastGain ρ^n*upperFast δ z) ∧
    |(onOrbit ρ δ z n).2| ≤ 2*(slowGain ρ^n*|z.2|+4*|δ| *(fastGain ρ^n*upperFast δ z)) := by
  have hp : 0 ≤ fastGain ρ := by linarith [h.gains.1]
  have hc : 0 ≤ slowGain ρ := by linarith [h.gains.2.1]
  have hu : 0 ≤ upperFast δ z := by unfold upperFast; positivity
  refine ⟨le_trans (le_add_of_nonneg_right (by positivity)) h.upper,?_⟩
  refine (loss_forced (x := fun i => |(onOrbit ρ δ z i).2|) h.gains.2.1 h.gains.2.2.1
    (path_nonneg _ _ _) h.cost hu (abs_nonneg z.2) (abs_nonneg δ) le_rfl ?_).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.cost]) (by positivity))
  intro i hi
  rw [on_succ]
  refine (h.small i hi).slow_upper.trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (h.cut hi.le).upper (by positivity : 0 ≤ 0.16*|δ|)).trans
    (le_of_eq (by ring))

theorem Compared.signed_lower (h : Compared ρ δ z n) (hz : 0 ≤ lowerFast δ z) :
    0.5*(fastGain ρ^n*lowerFast δ z) ≤ (onOrbit ρ δ z n).1 := by
  have hp : 0 ≤ fastGain ρ := by linarith [h.gains.1]
  have he := loss_lower (x := fun i => lowerFast δ (onOrbit ρ δ z i))
    h.gains.1 (path_nonneg _ _ _) h.cost hz le_rfl
    (by intro i hi hpos; rw [on_succ]; exact (h.small i hi).lower_step hpos)
  exact (mul_le_mul_of_nonneg_right (by linarith [h.cost]) (by positivity)).trans
    (he.trans (sub_le_self _ (by positivity)))


theorem OnPrefix.nonnegative (h : OnPrefix ρ δ z n) (hd : 0 ≤ δ)
    (hm : 0 ≤ z.1) (hc : 0 ≤ z.2) :
    0 ≤ (onOrbit ρ δ z n).1 ∧ 0 ≤ (onOrbit ρ δ z n).2 := by
  induction n with
  | zero => exact ⟨hm,hc⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (h.cut n.le_succ)
    obtain ⟨ha,hb,_⟩ := (h n n.lt_succ_self).positive_step hd h₁ h₂
    rw [on_succ]
    exact ⟨ha,hb⟩

theorem Compared.positive_lower (h : Compared ρ δ z n) (hd : 0 ≤ δ)
    (hm : 0 ≤ z.1) (hc : 0 ≤ z.2) :
    0.5*(slowGain ρ^n*z.2) ≤ (onOrbit ρ δ z n).2 ∧
    (0 < n → 0.05*(fastGain ρ^n*(z.1+δ*z.2)) ≤ (onOrbit ρ δ z n).1) := by
  have hp : 0 ≤ fastGain ρ := by linarith [h.gains.1]
  have hq : 0 ≤ slowGain ρ := by linarith [h.gains.2.1]
  have hs (i : ℕ) (hi : i < n) :=
    (h.small i hi).positive_step hd ((h.small.cut hi.le).nonnegative hd hm hc).1
      ((h.small.cut hi.le).nonnegative hd hm hc).2
  constructor
  · have ht := loss_lower (x := fun i => (onOrbit ρ δ z i).2)
      h.gains.2.1 (path_nonneg _ _ _) h.cost hc le_rfl
      (by intro i hi _; rw [on_succ]; exact (hs i hi).2.2.2.1)
    exact (mul_le_mul_of_nonneg_right (by linarith [h.cost]) (by positivity)).trans ht
  · intro hn
    let U := 0.1*(z.1+δ*z.2)
    let x (i : ℕ) := if i = 0 then U else (onOrbit ρ δ z i).1
    have hu : 0 ≤ U := by unfold U; positivity
    have ht := loss_lower (x := x) h.gains.1 (path_nonneg _ _ _) h.cost hu
      (by simp [x]) (by
        intro i hi _
        simp only [x,Nat.succ_ne_zero,ite_false,on_succ]
        split
        · subst i
          have hf : fastGain ρ-pathLoss ρ δ z 0 ≤ 1.4 := by
            linarith [h.gains.2.2.2,path_nonneg ρ δ z 0]
          refine (mul_le_mul_of_nonneg_right hf hu).trans ?_
          change 1.4*U ≤ (signedPlane ρ δ 1 z).1
          have ht : 0.14*(z.1+δ*z.2) ≤ (signedPlane ρ δ 1 z).1 := (hs 0 hi).2.2.2.2
          unfold U
          linarith
        · exact (hs i hi).2.2.1)
    rw [show x n = (onOrbit ρ δ z n).1 from ite_eq_right hn.ne'] at ht
    refine le_trans ?_ ht
    calc
      _ = 0.5*(fastGain ρ^n*U) := by unfold U; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [h.cost]) (by positivity)

end
end GaussianComparison.Attention.Shortcut
