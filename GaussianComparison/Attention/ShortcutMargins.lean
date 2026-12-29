import GaussianComparison.Attention.ShortcutCompression
import GaussianComparison.Attention.ShortcutLeading
import GaussianComparison.Attention.ShortcutEscapeEvent

namespace GaussianComparison.Attention.Shortcut
open Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M N : E →L[ℝ] E} {v x u : E} {a b c A B r g : ℝ}

structure SeparatedMode (M : E →L[ℝ] E) (v : E) (A B c r L : ℝ) (x : E) : Prop where
  lower : A < L
  upper : L ≤ B
  leading : Leading M L (c/L) x
  overlap : r < |⟪v,x⟫_ℝ|
  bulk : ∀ y, ⟪x,y⟫_ℝ = 0 → ⟪M y,y⟫_ℝ ≤ c*‖y‖^2

theorem Compression.separated (h : Compression M.toLinearMap v a b c)
    (hc : 0 ≤ c) (hp : 1 ≤ A) (ha : a < B) (hb : b ≤ (B-a)*(B-c))
    (hg : 0 < g) (hA : c+g ≤ A) (hn : 0 ≤ b) (hr : (b+g^2)*r^2 < g^2)
    (ht : A*‖x‖^2 < ⟪M x,x⟫_ℝ)
    (hl : ∀ y, -c*‖y‖^2 ≤ ⟪M y,y⟫_ℝ) :
    ∃ L e, SeparatedMode M v A B c r L e := by
  obtain ⟨i,hi⟩ := spectral_witness h.symm ht
  let e := h.symm.eigenvectorBasis rfl
  let L := h.symm.eigenvalues rfl i
  have hu := e.orthonormal.norm_eq_one i
  have he : M.toLinearMap (e i) = L • e i := h.symm.apply_eigenvectorBasis rfl i
  have hx := h.upper ha hb (e i)
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hu] at hx
  have hL : A < L := hi
  have h₁ := hp.trans_lt hL
  have h₂ := hA.trans hL.le
  have h₃ : c < L := by linarith
  have h₄ : 0 < L := by linarith
  have hz := h.interlace hu he h₃
  refine ⟨L,e i,hL,by linarith,leading_basis h.symm i rfl h₁ (by positivity)
    ((div_lt_one h₄).mpr h₃) ?_,?_,hz⟩
  · intro j hj
    have ho : ⟪e i,e j⟫_ℝ = 0 := e.orthonormal.2 hj.symm
    have hw : M.toLinearMap (e j) = h.symm.eigenvalues rfl j • e j :=
      h.symm.apply_eigenvectorBasis rfl j
    have hhi := hz _ ho
    have hlo : -c*‖e j‖^2 ≤ ⟪M.toLinearMap (e j),e j⟫_ℝ := hl _
    rw [hw,real_inner_smul_left,real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one j] at hhi hlo
    rw [div_mul_cancel₀ _ h₄.ne',abs_le]
    constructor <;> linarith
  · have hi' := h.overlap hu he hn hg h₂
    by_contra! hn'
    have ht' := pow_le_pow_left₀ (abs_nonneg _) hn' 2
    rw [sq_abs] at ht'
    exact hr.not_ge (hi'.trans (mul_le_mul_of_nonneg_left ht' (by positivity)))


structure MarginInputs (M N : E →L[ℝ] E) (v u : E) : Prop where
  off : Compression M.toLinearMap v 1.0393 (0.023^2) 1.0525
  lower : ∀ y, 0.4*‖y‖^2 ≤ ⟪M y,y⟫_ℝ
  test : ∃ t > 0, RayleighTest M.toLinearMap v t
  symm : N.toLinearMap.IsSymmetric
  unit : ‖u‖ = 1
  diag : 1.1519 < ⟪N u,u⟫_ℝ ∧ ⟪N u,u⟫_ℝ ≤ 1.1524
  cross : ∀ y, ⟪u,y⟫_ℝ = 0 → ⟪N u,y⟫_ℝ ^ 2 ≤ 0.00115*‖y‖^2
  equal : ∀ y, ⟪u,y⟫_ℝ = 0 → ⟪N y,y⟫_ℝ = ⟪M y,y⟫_ℝ

theorem MarginInputs.off_mode (h : MarginInputs M N v u) :
    ∃ l e, SeparatedMode M v 1.05375 1.070 1.0525 0.05 l e := by
  obtain ⟨t,ht,y,K,D,H,δ,r,s,hK,hH,_,hy,hδ,_,hd⟩ := h.test
  have hp : 0 < D := by linarith [mul_pos ht hH,norm_nonneg (y - (r • v+s • M.toLinearMap v))]
  have hn : 1.05375*‖y‖^2 < ⟪M.toLinearMap y,y⟫_ℝ := by
    rw [real_inner_comm]
    linarith [mul_pos (sub_pos.mpr hK) (sq_pos_of_pos hp)]
  apply h.off.separated (g := 0.00125) _ _ _ _ _ _ _ _ hn
  all_goals first | norm_num1; done | intro z; linarith [h.lower z,sq_nonneg ‖z‖]

omit [FiniteDimensional ℝ E] in
theorem MarginInputs.on_compression (h : MarginInputs M N v u) :
    Compression N.toLinearMap u 1.1524 0.00115 1.070 := by
  refine ⟨h.symm,h.unit,h.diag.2,h.cross,?_⟩
  intro y hy
  change ⟪N y,y⟫_ℝ ≤ _
  rw [h.equal y hy]
  exact h.off.upper (by norm_num) (by norm_num) y

omit [FiniteDimensional ℝ E] in
theorem MarginInputs.on_lower (h : MarginInputs M N v u) (x : E) :
    0.398*‖x‖^2 ≤ ⟪N x,x⟫_ℝ := by
  apply h.on_compression.lower h.diag.1.le le_rfl _ x
  intro y hy
  change _ ≤ ⟪N y,y⟫_ℝ
  rw [h.equal y hy]
  exact h.lower y

theorem MarginInputs.on_mode (h : MarginInputs M N v u) :
    ∃ L e, SeparatedMode N u 1.1519 1.165 1.070 0.92 L e := by
  have hn : 1.1519*‖u‖^2 < ⟪N u,u⟫_ℝ := by simpa [h.unit] using h.diag.1
  apply h.on_compression.separated (g := 0.0819) _ _ _ _ _ _ _ _ hn
  all_goals first | norm_num1; done | intro z; linarith [h.on_lower z,sq_nonneg ‖z‖]

omit [FiniteDimensional ℝ E] in
theorem SeparatedMode.cubic {l L : ℝ} {e : E}
    (h : SeparatedMode M v 1.05375 1.070 1.0525 0.05 l x)
    (k : SeparatedMode N u 1.1519 1.165 1.070 0.92 L e) :
    L + 0.005 < l^3 := by
  linarith [pow_le_pow_left₀ (by norm_num) h.lower.le 3,k.upper]

end
end GaussianComparison.Attention.Shortcut
