import GaussianComparison.Attention.ShortcutPassageTimes

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d K t : ℕ}
  {X : Fin n → Example E} {u v h x y : E} {r C m c ε p l L : ℝ}

def exitBudget (C : ℝ) := 1+16*pathConstant C

theorem budget_bounds (hC : 2 ≤ C) :
    1 ≤ exitBudget C ∧ C ≤ exitBudget C ∧ 16*pathConstant C ≤ exitBudget C := by
  unfold exitBudget
  have h := (path_seed_bound hC).1
  constructor <;> [linarith; constructor <;> linarith]

variable {a : ℝ}

theorem ExitInputs.teacher_error (H : ExitInputs X u v h r C m c ε p d l L x y)
    (ha : 0 < a) (t : ℕ) :
    let M := linearStep X r 0
    ‖a • M^[t] h-(a*l^t*⟪x,h⟫_ℝ) • x‖ ≤ (0.999^t*C)*(a*l^t) := by
  intro M
  have hp := zero_lt_one.trans H.off.leading.expands
  have hi := mul_le_mul_of_nonneg_left (H.off.leading.gap h t)
    (show 0 ≤ a*l^t by positivity)
  rw [← Real.norm_of_nonneg (show 0 ≤ a*l^t by positivity),← norm_smul,smul_sub,flight_linear,
    smul_smul,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one,along,smul_smul,
    Real.norm_of_nonneg (show 0 ≤ a*l^t by positivity)] at hi
  apply hi.trans
  rw [mul_comm _ (a*l^t)]
  have hq : 1.0525/l ≤ 0.999 := (div_le_iff₀ hp).mpr (by linarith [H.off.lower])
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ H.off.leading.lo hq t)
    H.seed (norm_nonneg _) (by positivity)) (by positivity)

theorem ExitInputs.scaled_correction (H : ExitInputs X u v h r C m c ε p d l L x y)
    (ha : 0 < a) (hm : 0 < m) (hC : 2 ≤ C) (K : ℕ) (ht : t ≤ logWindow d) :
    let M := linearStep X r 0
    let N := linearStep X r u
    let w := a • (switchLinear M N h K t-M^[t] h)
    let b := a*restoredScale (tracePower M) L m K t
    ‖w‖ ≤ exitBudget C*b ∧ 0.06*b ≤ ⟪y,w⟫_ℝ ∧
      ‖w-along y w‖ ≤ (t-K:ℕ)*0.20*(1.070/L)^(t-K)*b := by
  intro M N w b
  have hn := restored_nonneg H.trace (zero_lt_one.trans H.onMode.leading.expands) hm K t
  constructor
  · unfold w b
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    apply (mul_le_mul_of_nonneg_left (H.correction_fields hm hC K ht).1 ha.le).trans
    unfold M
    linarith only [mul_le_mul_of_nonneg_right (budget_bounds hC).2.2 (mul_nonneg ha.le hn)]
  by_cases hk : K < t
  · obtain ⟨hp,hq⟩ := H.linear_position hm hk ht
    have he (z : E) : along y (a • z) = a • along y z := by
      rw [along,real_inner_smul_right,along,smul_smul]
    unfold w b
    rw [real_inner_smul_right,he,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    unfold M N
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hp ha.le],
      by linarith only [mul_le_mul_of_nonneg_left hq ha.le]⟩
  · simp [w,b,restoredScale,hk,switchLinear_off M N h (le_of_not_gt hk),along]


theorem ExitInputs.orbit_shape {z : E}
    (H : ExitInputs X u v h r C m c ε p d l L x y)
    (ha : 0 < a) (hm : 0 < m) (hC : 2 ≤ C) (hc : 0 < c)
    (he : ε = exitTolerance (exitBudget C) c)
    (ht : t ≤ logWindow d) (hd : 0.999^t*C ≤ ε/2)
    (hz : ‖z-a • switchLinear (linearStep X r 0) (linearStep X r u) h K t‖ ≤
      ε/2*(a*exitScale (tracePower (linearStep X r 0)) l L m K t)) :
    let M := linearStep X r 0
    let b := a*restoredScale (tracePower M) L m K t
    let w := a • (switchLinear M (linearStep X r u) h K t-M^[t] h)
    PassageShape z x y w (a*l^t*⟪x,h⟫_ℝ) (a*l^t) b (exitBudget C) c := by
  intro M b w
  have hi := H.scaled_correction ha hm hC K ht
  have hp := zero_lt_one.trans H.off.leading.expands
  have hb : 0 ≤ b := mul_nonneg ha.le (restored_nonneg H.trace
    (zero_lt_one.trans H.onMode.leading.expands) hm K t)
  have hu : 0 < a*l^t := by positivity
  refine ⟨hu.le,hb,H.off.leading.unit,H.onMode.leading.unit,H.xy.le.trans he.le,
    ?_,?_,hi.1,hi.2.1,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left H.start.le hu.le]
  · have hq := abs_real_inner_le_norm x h
    rw [H.off.leading.unit,one_mul] at hq
    linarith only [mul_le_mul_of_nonneg_left ((le_of_abs_le hq).trans
      (H.seed.trans (budget_bounds hC).2.1)) hu.le]
  · let f := switchLinear M (linearStep X r u) h K t
    have hh : a • f-((a*l^t*⟪x,h⟫_ℝ) • x+w) = a • M^[t] h-(a*l^t*⟪x,h⟫_ℝ) • x := by
      change a • f-(_+a • (f-M^[t] h)) = _
      rw [smul_sub]
      abel
    apply (residual_triangle (z := a • f)).trans
    rw [hh,← he]
    have ht' := (H.teacher_error ha t).trans (mul_le_mul_of_nonneg_right hd hu.le)
    have he' : 0 ≤ ε := by rw [he]; exact (exit_constants (budget_bounds hC).1 hc).2.2.1.le
    unfold b f M
    unfold exitScale at hz
    have h' := mul_nonneg he' hb
    unfold b M at h'
    linarith only [h',hz,ht']

theorem ExitInputs.orbit_upper {z : E}
    (H : ExitInputs X u v h r C m c ε p d l L x y)
    (ha : 0 < a) (hm : 0 < m) (hC : 2 ≤ C) (he : ε ≤ 1)
    (ht : t ≤ logWindow d)
    (hz : ‖z-a • switchLinear (linearStep X r 0) (linearStep X r u) h K t‖ ≤
      ε/2*(a*exitScale (tracePower (linearStep X r 0)) l L m K t)) :
    ‖z‖ ≤ exitBudget C*(a*exitScale (tracePower (linearStep X r 0)) l L m K t) := by
  have hi := (norm_sub_norm_le _ _).trans hz
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha] at hi
  have hh := (H.linear_fields hm hC K ht).1
  have hs := (pow_pos (zero_lt_one.trans H.off.leading.expands) t).trans_le (H.scale hm K t).1
  unfold exitBudget
  linarith only [hi,mul_le_mul_of_nonneg_left hh ha.le,
    mul_le_mul_of_nonneg_right he (mul_pos ha hs).le,mul_pos ha hs]

end
end GaussianComparison.Attention.Shortcut
