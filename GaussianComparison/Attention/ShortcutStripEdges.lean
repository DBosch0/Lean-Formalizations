import GaussianComparison.Attention.ShortcutStripKernel
namespace GaussianComparison.Attention.Shortcut
open Complex Set
noncomputable section

def meshPoint (x y : ℝ) := (x:ℂ)+y*I
def meshEdgeWeight (y : ℝ) := (1+Complex.exp ((128:ℂ)*Real.pi*y))⁻¹

theorem mesh_edge (f : ℂ → ℂ) (c x y : ℝ) (hx : x = c-1/128 ∨ x = c+1/128) :
    meshQuot f c (meshPoint x y) = meshEdgeWeight y * (f (meshPoint x y)-f c) := by
  have he : meshPoint x y ≠ c := by
    intro h
    have ht := congrArg Complex.re h
    simp [meshPoint] at ht
    rcases hx with hx|hx <;> linarith
  have h : meshPhase c (meshPoint x y) = -Complex.exp ((128:ℂ)*Real.pi*y) := by
    unfold meshPhase meshPoint
    rcases hx with rfl|rfl
    · push_cast
      rw [show ((c:ℂ)-(c-1/128+y*I))*64*(2*Real.pi*I) =
          ↑Real.pi*I+128*Real.pi*y by linear_combination (-128*Real.pi*y)*Complex.I_sq,
        Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]
    · push_cast
      rw [show ((c:ℂ)-(c+1/128+y*I))*64*(2*Real.pi*I) =
          -(↑Real.pi*I)+128*Real.pi*y by linear_combination (-128*Real.pi*y)*Complex.I_sq,
        Complex.exp_add,Complex.exp_neg,Complex.exp_pi_mul_I]
      simp
  rw [mesh_value f he,h,sub_neg_eq_add,div_eq_inv_mul,meshEdgeWeight]

theorem edge_bound (y : ℝ) : ‖meshEdgeWeight y‖ ≤ 1 := by
  have hh : (128:ℂ)*Real.pi*y = ↑(128*Real.pi*y:ℝ) := by push_cast; rfl
  rw [meshEdgeWeight,hh,← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_add,
    norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (128*Real.pi*y)])

theorem phase_large (c x : ℝ) :
    10^17+1 ≤ ‖meshPhase c (meshPoint x (1/10))‖ := by
  rw [meshPhase,Complex.norm_exp]
  have he := Real.exp_le_exp.mpr (show (40:ℝ) ≤
    (((c:ℂ)-meshPoint x (1/10))*64*(2*Real.pi*I)).re by
      norm_num [meshPoint]; linarith [Real.pi_gt_d2])
  apply le_trans _ he
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 40
  rw [← Real.exp_natCast_mul] at hp
  norm_num at hp
  linarith

theorem phase_small (c x : ℝ) :
    ‖meshPhase c (meshPoint x (-1/10))‖ ≤ (10^17+1:ℝ)⁻¹ := by
  apply le_trans _ (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^17+1)
    (phase_large c x) |>.trans_eq (one_div _))
  rw [one_div,meshPhase,meshPhase,Complex.norm_exp,Complex.norm_exp,← Real.exp_neg]
  apply le_of_eq
  congr 1
  norm_num [meshPoint]

theorem mesh_upper {f : ℂ → ℂ} {c x : ℝ}
    (hc : ‖f c‖ ≤ 10^6) (hx : ‖f (meshPoint x (1/10))‖ ≤ 10^6) :
    ‖meshQuot f c (meshPoint x (1/10))‖ ≤ 2/10^11 := by
  have he : meshPoint x (1/10) ≠ c := by
    intro h
    have ht := congrArg Complex.im h
    norm_num [meshPoint] at ht
  have hd : 10^17 ≤ ‖1-meshPhase c (meshPoint x (1/10))‖ := by
    rw [norm_sub_rev]
    linarith [phase_large c x,norm_sub_norm_le (meshPhase c (meshPoint x (1/10))) (1:ℂ),
      norm_one (α := ℂ)]
  rw [mesh_value f he,norm_div,div_le_iff₀ (by linarith)]
  exact (norm_sub_le _ _).trans (by linarith)

theorem mesh_lower {f : ℂ → ℂ} {c x : ℝ}
    (hc : ‖f c‖ ≤ 10^6) (hx : ‖f (meshPoint x (-1/10))‖ ≤ 10^6) :
    ‖meshQuot f c (meshPoint x (-1/10))-(f (meshPoint x (-1/10))-f c)‖ ≤ 2/10^11 := by
  let z := meshPoint x (-1/10)
  have he : z ≠ c := by
    intro h
    have ht := congrArg Complex.im h
    norm_num [z,meshPoint] at ht
  have hs : ‖meshPhase c z‖ ≤ (10^17+1:ℝ)⁻¹ := phase_small c x
  have hd := norm_sub_norm_le (1:ℂ) (meshPhase c z)
  rw [norm_one] at hd
  have hp : 0 < ‖1-meshPhase c z‖ := by linarith
  have hn := norm_pos_iff.mp hp
  rw [mesh_value f he,show (f z-f c)/(1-meshPhase c z)-(f z-f c) =
    (f z-f c)*meshPhase c z/(1-meshPhase c z) by field_simp; ring,
    norm_div,norm_mul,div_le_iff₀ hp]
  apply le_trans (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hx hc)) hs
    (norm_nonneg _) (by norm_num))
  linarith
end
end GaussianComparison.Attention.Shortcut
