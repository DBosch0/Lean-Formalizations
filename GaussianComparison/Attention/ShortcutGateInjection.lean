import GaussianComparison.Attention.ShortcutRestored

namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {X : Fin n → Example E} {B C : ℝ} {u v w : E}

variable {m z r L : ℝ} {y a : E}

theorem injection_coefficients {p q β : ℝ} (hm : 0 < m) (hz : 1 ≤ z)
    (hp : |p-m*z| < 0.01*m) (hq : |q| < 0.01*m)
    (hl : 0.139 < β) (hu : β < 0.140) :
    0 ≤ p ∧ p ≤ 1.01*m*z ∧ 0.12*m*z ≤ q+β*p ∧ q+β*p ≤ 0.16*m*z := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hp
  obtain ⟨hc,hd⟩ := abs_lt.mp hq
  have ht := mul_le_mul_of_nonneg_left hz hm.le
  have hh : 0 ≤ p := by linarith
  have h1 := mul_le_mul_of_nonneg_right hl.le hh
  have h2 := mul_le_mul_of_nonneg_right hu.le hh
  refine ⟨hh,?_,?_,?_⟩ <;> linarith

theorem gate_injection (hm : 0 < m) (hz : 1 ≤ z)
    (hp : |⟪u,a⟫_ℝ-m*z| < 0.01*m) (hq : |⟪signColumn X,a⟫_ℝ| < 0.01*m)
    (hl : 0.139 < signMean X) (hu : signMean X < 0.140) (hb : ‖signColumn X‖ < 0.034)
    (hy : ‖y‖ = 1) (ho : 0.92 < ⟪u,y⟫_ℝ) (hn : ‖u‖ = 1)
    (hL : 0 < L) (hC : 2 ≤ C) (r : ℝ)
    (hf : PowerFields X (linearStep X r u) L u C)
    (hg : PowerFields X (linearStep X r u) L (signColumn X) C) :
    let w := linearStep X r u a-linearStep X r 0 a
    0.075*m*z ≤ ⟪y,w⟫_ℝ ∧ ‖w‖ ≤ 0.20*m*z ∧
      ∀ j, FieldMoments X ((linearStep X r u)^[j] w) (1.2*m*pathConstant C*z*L^j) := by
  intro w
  let p := ⟪u,a⟫_ℝ
  let q := ⟪signColumn X,a⟫_ℝ + signMean X*p
  have he : w = p • signColumn X+q • u := by
    unfold w q
    rw [gate_split,sym_apply]
    unfold p
    module
  obtain ⟨h1,h2,h3,h4⟩ := injection_coefficients hm hz hp hq hl hu
  have h5 : 0 < z := by linarith
  have h6 : 0 ≤ q := (show 0 ≤ 0.12*m*z by positivity).trans h3
  rw [he]
  change 0 ≤ p at h1
  change p ≤ _ at h2
  change _ ≤ q at h3
  change q ≤ _ at h4
  refine ⟨?_,?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm u y]
    have hh := abs_real_inner_le_norm y (signColumn X)
    rw [hy,one_mul] at hh
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hh.trans hb.le)).1 h1,
      mul_le_mul_of_nonneg_left ho.le h6,h2,h3,mul_pos hm h5]
  · apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h1,
      abs_of_nonneg h6,hn]
    linarith only [mul_le_mul_of_nonneg_left hb.le h1,h4,h2,mul_pos hm h5]
  · intro j
    rw [iter_combo]
    apply (((hg.iter hL j).smul p).add ((hf.iter hL j).smul q)).mono
    rw [abs_of_nonneg h1,abs_of_nonneg h6]
    have h7 : 0 < pathConstant C := by linarith [(path_seed_bound hC).1]
    have hi : p+q ≤ 1.2*m*z := by linarith only [h2,h4,mul_pos hm h5]
    linarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ L^j*pathConstant C by positivity)]


structure InjectionBounds (X : Fin n → Example E) (M N : E →L[ℝ] E) (h y : E)
    (m C L : ℝ) (Z : ℕ → ℝ) (T : ℕ) : Prop where
  proj : ∀ k ≤ T, 0.075*m*Z k ≤ ⟪y,insertion M N h k⟫_ℝ
  size : ∀ k ≤ T, ‖insertion M N h k‖ ≤ 0.20*m*Z k
  fields : ∀ k ≤ T, ∀ j, FieldMoments X (N^[j] (insertion M N h k))
    (1.2*m*pathConstant C*Z k*L^j)

theorem injection_bounds {T : ℕ} {Z : ℕ → ℝ} (hm : 0 < m)
    (hz : ∀ k, 1 ≤ Z k)
    (ht : ∀ k ≤ T, let b := (linearStep X r 0).toLinearMap ^ k; |⟪u,b a⟫_ℝ-m*Z k| < 0.01*m ∧ |⟪signColumn X,b a⟫_ℝ| < 0.01*m)
    (hl : 0.139 < signMean X) (hu : signMean X < 0.140) (hb : ‖signColumn X‖ < 0.034)
    (hy : ‖y‖ = 1) (ho : 0.92 < ⟪u,y⟫_ℝ) (hn : ‖u‖ = 1)
    (hL : 0 < L) (hC : 2 ≤ C)
    (hf : PowerFields X (linearStep X r u) L u C)
    (hg : PowerFields X (linearStep X r u) L (signColumn X) C) :
    InjectionBounds X (linearStep X r 0) (linearStep X r u) a y m C L Z T := by
  have hi (k) (hk : k ≤ T) :=
    gate_injection hm (hz k) (ht k hk).1 (ht k hk).2 hl hu hb hy ho hn hL hC r hf hg
  have he (k) : ((linearStep X r 0).toLinearMap ^ k) a = (linearStep X r 0)^[k] a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',mul_apply_eq_comp,ih,Function.iterate_succ_apply']; rfl
  simp only [he] at hi
  exact ⟨fun k hk => (hi k hk).1,fun k hk => (hi k hk).2.1,fun k hk => (hi k hk).2.2⟩

end
end GaussianComparison.Attention.Shortcut
