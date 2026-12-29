import GaussianComparison.Attention.ShortcutDelayRows
import GaussianComparison.Static.MGordon
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Finset
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {v : E}
  {σ B Z M : ℝ} {n : ℕ}

def NearResponsive (v : E) (b : E → ℝ) (σ M B Z : ℝ) (X : TrainingPairs E n) :=
  ∀ w, ‖w‖ ≤ B → SeparatedDir v w σ →
    ∃ q, ‖w-q‖ ≤ exp (-2*Z) ∧
      ¬ ManyIn (flatRow v q (b q) M B (2*exp (-Z))) 0.75 X

theorem delay_entropy (hb : 1 ≤ B) (hz : 1000*B^2 ≤ Z) :
    1+2*B/exp (-2*Z) ≤ exp (2.1*Z) := by
  have h₁ : 1 ≤ exp (2*Z) := one_le_exp_iff.mpr (by nlinarith)
  have h₂ : 1+2*B ≤ exp (0.1*Z) := by nlinarith [add_one_le_exp (0.1*Z)]
  rw [show -2*Z = -(2*Z) by ring,exp_neg,div_inv_eq_mul]
  apply le_trans (b := (1+2*B)*exp (2*Z)) (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith

theorem separated_net (hs : 0 < σ) (hm : 1 ≤ M) (hb : 1 ≤ B)
    (hz : 1000*B^2 ≤ Z) (hc : flatCost σ M ≤ exp (Z/100))
    (hn : 3.8*(finrank ℝ E:ℝ) ≤ n) (v : E) (b : E → ℝ) :
    (sampleLaw (tokenLaw E) n).real {X | ¬ NearResponsive v b σ M B Z X} ≤ exp (-0.1*Z*(n:ℝ)) := by
  classical
  let S := {w : E | ‖w‖ ≤ B ∧ SeparatedDir v w σ}
  obtain ⟨C,hs',hc',ht⟩ := GaussianComparison.Static.net_of_bounded
    (S := S) (by positivity : 0 < exp (-2*Z)) (by linarith : 0 ≤ B) (fun _ hw => hw.1)
  let D := fun q : ↥C => {X : TrainingPairs E n |
    ManyIn (flatRow v q.val (b q.val) M B (2*exp (-Z))) 0.75 X}
  have hi : {X : TrainingPairs E n | ¬ NearResponsive v b σ M B Z X} ⊆ ⋃ q, D q := by
    intro X hx
    by_contra he
    apply hx
    intro w hw hw'
    obtain ⟨q,hq,hq'⟩ := ht w ⟨hw,hw'⟩
    rw [dist_eq_norm] at hq'
    exact ⟨q,hq',fun h => he (Set.mem_iUnion.mpr ⟨⟨q,hq⟩,h⟩)⟩
  refine (measureReal_mono hi).trans ((measureReal_iUnion_fintype_le D).trans ?_)
  apply (sum_le_sum (s := univ) (fun q : ↥C => fun _ =>
    many_flat hs (hs' q.property).2 hm hb hz hc (b q.val) n)).trans
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (hc'.trans (pow_le_pow_left₀ (by have : 0 < B := (by linarith); positivity)
      (delay_entropy hb hz) _)) (exp_pos _).le)
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  have h₁ : 1000 ≤ Z := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ Z),
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) n]

end
end GaussianComparison.Attention.Shortcut
