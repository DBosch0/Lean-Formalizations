import GaussianComparison.Attention.ShortcutGramStack
import GaussianComparison.Attention.ShortcutCacheCheck
import GaussianComparison.Attention.ShortcutTubeOperator
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section
variable {s : PassageSeed} {u : PassageSpace}

theorem shifted_pair_bound {x y : PassageSpace} (hx : ‖x‖^2 ≤ 50) (hy : ‖y‖^2 ≤ 50)
    (hu : ‖u‖ ≤ 1) (z : PassageSpace) :
    ⟪x+u,z⟫_ℝ^2 + ⟪y-u,z⟫_ℝ^2 ≤ (12*‖z‖)^2 := by
  have h₁ : ‖x+u‖ ≤ 8.1 := (norm_add_le _ _).trans (by nlinarith)
  have h₂ : ‖y-u‖ ≤ 8.1 := (norm_sub_le _ _).trans (by nlinarith)
  have ha := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm (x+u) z).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm (y-u) z).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) 2
  rw [sq_abs] at ha hb
  linarith [sq_nonneg ‖z‖]

theorem GramChecks.shift_bound (h : GramChecks s 0 128) (hu : ‖u‖ ≤ 1) (z : PassageSpace) :
    ∑ i, pairFieldsSq (passageDesign s i) u z ≤ 9*(↑(512:ℕ):ℝ)*‖z‖^2 := by
  have hh (Y : Example PassageSpace) :
      pairFieldsSq Y u z ≤ 2*pairFieldsSq Y 0 z+4*‖z‖^2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm u z).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) 2
    rw [sq_abs,one_mul] at ht
    simp only [pairFieldsSq,add_zero,sub_zero,inner_add_left,inner_sub_left]
    linarith [sq_nonneg (⟪Y.x,z⟫_ℝ-⟪u,z⟫_ℝ),sq_nonneg (⟪Y.y,z⟫_ℝ+⟪u,z⟫_ℝ)]
  refine (sum_le_sum (fun i _ => hh (passageDesign s i))).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith [h.stack (cache_verified s) z]

theorem GramChecks.tube (h : GramChecks s 0 128) (hu : ‖u‖ ≤ 1) {S : ℝ} (hs : 9 ≤ S) :
    TubeDesign (passageDesign s) u 12 S := by
  refine ⟨by norm_num,by linarith,?_,?_,?_⟩
  · intro i z
    obtain ⟨hx,hy,_⟩ := (passage_bounds s).design i
    exact shifted_pair_bound hx hy hu z
  · intro z
    exact (h.shift_bound hu z).trans (by gcongr)
  · intro i
    have ht := ((passage_bounds s).design i).2.2
    have hk : 0 ≤ (passageDesign s i).k := by
      change 0 ≤ ‖(passageDesign s i).x-(passageDesign s i).y‖^2/128
      positivity
    exact ⟨by rw [abs_of_nonneg hk]; linarith,target_bound _ _,target_bound _ _⟩
end
end GaussianComparison.Attention.Shortcut
