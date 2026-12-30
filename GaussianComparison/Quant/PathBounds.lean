import GaussianComparison.Quant.Trajectory
import GaussianComparison.Quant.FeatureTest

namespace GaussianComparison.Quant.PathBounds
open Variational Trajectory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : MetricData E} {p i : ℕ} {H W B : ℝ}

structure Budget (m : MetricData E) (p : ℕ) (H W : ℝ) : Prop where
  hp : 0 < p
  hh : 0 < H
  upper : ∀ x, m.H x x ≤ H*‖x‖^2
  weight : ‖m.w‖^2 ≤ W*p
  fixed : ‖m.q‖^2 ≤ W*p

theorem constant (m : MetricData E) (f : ℝ → ℝ) (u : ℕ → E) (i : ℕ) :
    (constraints m f u i).H = m.H ∧ (constraints m f u i).a = m.a ∧
    (constraints m f u i).w = m.w := by
  induction i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ i ih => exact ih

theorem budget (hp : 0 < p) (hh : 0 < H) (hu : ∀ x, m.H x x ≤ H*‖x‖^2)
    (hw : ‖m.w‖^2 ≤ W*p) (hq : m.q = 0) {f : ℝ → ℝ} (hb : ∀ t, |f t| ≤ B)
    {u : ℕ → E} (h : Frame m u i) (hi : i ≤ p) :
    Budget (constraints m f u i) p H (max W (B^2)) := by
  obtain ⟨h1,_,h2⟩ := constant m f u i
  refine ⟨hp,hh,by rw [h1]; exact hu,?_,?_⟩
  · rw [h2]
    exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  rw [← (current m f u h).1,fixed_norm m f u h,hq,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  refine (Finset.sum_le_sum (g:=fun _ => B^2) fun j _ => ?_).trans ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 2
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul (le_max_right ..) (Nat.cast_le.mpr hi) (by positivity)
    ((sq_nonneg _).trans (le_max_right ..))

def cap (a H W : ℝ) := 8*H*W/a + 2*W

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pair {x y : E} : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
    (by nlinarith [sq_nonneg (‖x‖-‖y‖)])

theorem bounds (h : Budget m p H W) :
    |energy m p 0| ≤ 4*H*W ∧ ‖Q m 0‖^2 ≤ cap m.a H W*p := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast h.hp
  have ha := m.pos
  have hu := (minimum m le_rfl (x:=m.q) (by simp)).2.1
  simp only [obj,zero_mul,add_zero] at hu
  have h1 : m.H (Q m 0-m.w) (Q m 0-m.w) ≤ 4*H*W*p := by
    apply (hu.trans (h.upper _)).trans
    have h2 : ‖m.q-m.w‖^2 ≤ 4*(W*p) := by
      linarith [pair (x:=m.q) (y:=m.w),h.fixed,h.weight]
    exact (mul_le_mul_of_nonneg_left h2 h.hh.le).trans_eq (by ring)
  have h2 := m.lower (Q m 0-m.w)
  constructor
  · simp only [energy,obj,zero_mul,add_zero]
    rw [abs_of_nonneg (div_nonneg ((by positivity : 0 ≤ m.a*‖Q m 0-m.w‖^2).trans h2) hp.le)]
    exact (div_le_iff₀ hp).mpr h1
  have h3 : ‖Q m 0-m.w‖^2 ≤ 4*H*W*p/m.a := (le_div_iff₀ ha).mpr
    (by rw [mul_comm]; exact h2.trans h1)
  have h4 := pair (x:=Q m 0-m.w) (y:= -m.w)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h4
  apply h4.trans
  exact (mul_le_mul_of_nonneg_left (add_le_add h3 h.weight) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold cap; ring)
end
end GaussianComparison.Quant.PathBounds
