import GaussianComparison.Attention.ShortcutEffective

namespace GaussianComparison.Attention.Shortcut
open Real
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : E →L[ℝ] E}
  {a e : E} {L ε : ℝ}

theorem near_mode_upper (hs : M.toLinearMap.IsSymmetric)
    (ha : ‖a‖ = 1) (he : ‖e‖ = 1) (ho : 0.05 ≤ |⟪a,e⟫_ℝ|)
    (hb : ∀ z, ⟪a,z⟫_ℝ = 0 → ⟪M z,z⟫_ℝ ≤ L*‖z‖^2)
    (hr : ‖M e-L • e‖ ≤ ε) (x : E) :
    ⟪M x,x⟫_ℝ ≤ (L+440*ε)*‖x‖^2 := by
  let t := ⟪a,x⟫_ℝ/⟪a,e⟫_ℝ
  have hp : 0 < |⟪a,e⟫_ℝ| := by linarith
  have ht : |t| ≤ 20*‖x‖ := by
    unfold t
    rw [abs_div,div_le_iff₀ hp]
    linarith only [abs_real_inner_le_norm a x,
      mul_le_mul_of_nonneg_left ho (norm_nonneg x),congrArg (fun z => z*‖x‖) ha]
  have hz : ⟪a,x-t • e⟫_ℝ = 0 := by
    unfold t
    rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ (abs_pos.mp hp),sub_self]
  have hi := hb _ hz
  have hh : ⟪M x,e⟫_ℝ = ⟪e,M x⟫_ℝ := real_inner_comm _ _
  have hj : ⟪M x,e⟫_ℝ = ⟪M e,x⟫_ℝ := hh.trans (hs e x).symm
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,hj,
    norm_sub_sq_real,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs,
    real_inner_smul_right,real_inner_comm e x] at hi
  have hε := (norm_nonneg _).trans hr
  have hx := (abs_real_inner_le_norm (M e-L • e) x).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  have hy := (abs_real_inner_le_norm (M e-L • e) e).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  rw [inner_sub_left,real_inner_smul_left] at hx hy
  rw [real_inner_self_eq_norm_sq,he,one_pow,mul_one,mul_one] at hy
  have hu := (le_abs_self (t*(⟪M e,x⟫_ℝ-L*⟪e,x⟫_ℝ))).trans
    ((abs_mul _ _).le.trans (mul_le_mul ht hx (abs_nonneg _) (by positivity)))
  have hv := (sq_le_sq.mpr (ht.trans (le_abs_self _)))
  linarith only [hi,hu,mul_le_mul_of_nonneg_left (abs_le.mp hy).1 (sq_nonneg t),
    mul_le_mul_of_nonneg_right hv hε]


theorem symmetric_form_norm (hs : M.toLinearMap.IsSymmetric) (hp : 0 ≤ L)
    (hu : ∀ x, ⟪M x,x⟫_ℝ ≤ L*‖x‖^2)
    (hl : ∀ x, -L*‖x‖^2 ≤ ⟪M x,x⟫_ℝ) : ‖M‖ ≤ L := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hp
  intro x hx
  by_cases h : M x = 0
  · simpa only [h,norm_zero] using hp
  let y := ‖M x‖⁻¹ • M x
  have ht := norm_pos_iff.mpr h
  have hy : ‖y‖ = 1 := by simp [y,norm_smul,ht.ne']
  have he : ⟪M x,y⟫_ℝ = ‖M x‖ := by
    unfold y
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hh : ⟪M y,x⟫_ℝ = ‖M x‖ := (hs y x).trans ((real_inner_comm _ _).trans he)
  have h₁ := hu (x+y)
  have h₂ := hl (x-y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,norm_add_sq_real,hx,hy,he,hh] at h₁
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,norm_sub_sq_real,hx,hy,he,hh] at h₂
  linarith

theorem shifted_positive {A : E →L[ℝ] E} (hs : M.toLinearMap.IsSymmetric)
    (ha : ‖a‖ = 1) (hd : 1.1519 < ⟪A a,a⟫_ℝ)
    (hc : ∀ y, ⟪a,y⟫_ℝ = 0 → ⟪A a,y⟫_ℝ^2 ≤ 0.00115*‖y‖^2)
    (hr : ‖M a-A a‖ ≤ 0.01)
    (hl : ∀ y, ⟪a,y⟫_ℝ = 0 → 0.4*‖y‖^2 ≤ ⟪M y,y⟫_ℝ)
    (x : E) : 0.39*‖x‖^2 ≤ ⟪M x,x⟫_ℝ := by
  have hh (y : E) : |⟪M a-A a,y⟫_ℝ| ≤ 0.01*‖y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  have hk : Compression (-M.toLinearMap) a (-1.14) 0.003 (-0.4) := by
    refine ⟨?_,ha,?_,?_,?_⟩
    · intro y z; simp; exact hs y z
    · have hi := hh a
      rw [ha,inner_sub_left] at hi
      change ⟪-(M a),a⟫_ℝ ≤ _
      rw [inner_neg_left]
      linarith [(abs_le.mp hi).1]
    · intro y hy
      change ⟪-(M a),y⟫_ℝ^2 ≤ _
      rw [inner_neg_left,neg_sq]
      have hi := pow_le_pow_left₀ (abs_nonneg _) (hh y) 2
      rw [sq_abs,inner_sub_left] at hi
      linarith only [hi,hc y hy,sq_nonneg (⟪M a,y⟫_ℝ-2*⟪A a,y⟫_ℝ),sq_nonneg ‖y‖]
    · intro y hy
      simpa using neg_le_neg (hl y hy)
  simpa using hk.upper (L := -0.39) (by norm_num) (by norm_num) x

end
end GaussianComparison.Attention.Shortcut
