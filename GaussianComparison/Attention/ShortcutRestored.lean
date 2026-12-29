import GaussianComparison.Attention.ShortcutFieldAlgebra

namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {X : Fin n → Example E} {B C : ℝ} {u v w : E}

variable {M N : E →L[ℝ] E} {Z : ℕ → ℝ} {l L : ℝ} {y h : E}

def correction (M N : E →L[ℝ] E) (h : E) (k j : ℕ) :=
  N^[j] (M^[k] h) - M^[k+j] h

def insertion (M N : E →L[ℝ] E) (h : E) (k : ℕ) :=
  N (M^[k] h) - M (M^[k] h)

theorem iter_sub (M : E →L[ℝ] E) (i : ℕ) (u v : E) :
    M^[i] (u-v) = M^[i] u - M^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',ih,map_sub]

theorem iter_combo (M : E →L[ℝ] E) (i : ℕ) (a b : ℝ) (u v : E) :
    M^[i] (a • u+b • v) = a • M^[i] u+b • M^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',ih,map_add,map_smul]

theorem correction_next (M N : E →L[ℝ] E) (h : E) (k j : ℕ) :
    correction M N h k (j+1) =
      N^[j] (insertion M N h k) + correction M N h (k+1) j := by
  unfold correction insertion
  rw [iter_sub,Function.iterate_succ_apply N,Function.iterate_succ_apply' M,
    show k+(j+1) = k+1+j by omega]
  abel

theorem correction_fields {d : ℝ} {T : ℕ} (hz : TraceLaw Z l d)
    (hl : l ≤ 1.070) (hL : 1.1519 < L) (hb : 0 ≤ B)
    (hi : ∀ k ≤ T, ∀ j, FieldMoments X (N^[j] (insertion M N h k)) (B*Z k*L^j))
    (k j : ℕ) (ht : k+j ≤ T) :
    FieldMoments X (correction M N h k j) (13*B*Z k*L^j) := by
  have hp : 0 < L := by linarith
  induction j generalizing k with
  | zero =>
    have hh := hz.pos k
    have hf : FieldMoments X (0:E) 0 := by simp [FieldMoments,SubsetTail,pairFieldsSq]
    simpa only [correction,Function.iterate_zero_apply,Nat.add_zero,sub_self] using
      hf.mono (show 0 ≤ 13*B*Z k*L^0 by positivity)
  | succ j ih =>
    rw [correction_next]
    apply ((hi k (by omega) j).add (ih (k+1) (by omega))).mono
    rw [pow_succ]
    have h1 := (hz.hi k).trans (mul_le_mul_of_nonneg_right hl (hz.pos k).le)
    have h2 := hz.pos k
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ B*L^j by positivity),
      mul_le_mul_of_nonneg_right hL.le (show 0 ≤ B*Z k*L^j by positivity),
      show 0 ≤ B*Z k*L^j by positivity]

theorem iter_projection (hs : N.toLinearMap.IsSymmetric) (he : N y = L • y)
    (i : ℕ) (z : E) : ⟪y,N^[i] z⟫_ℝ = L^i*⟪y,z⟫_ℝ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh : ⟪y,N (N^[i] z)⟫_ℝ = ⟪N y,N^[i] z⟫_ℝ := (hs _ _).symm
    rw [Function.iterate_succ_apply',hh,he,real_inner_smul_left,ih,pow_succ',mul_assoc]

theorem correction_projection {d : ℝ} {T : ℕ} (hz : TraceLaw Z l d)
    (hs : N.toLinearMap.IsSymmetric) (he : N y = L • y) (hL : 0 < L) (hb : 0 ≤ B)
    (hi : ∀ k ≤ T, B*Z k ≤ ⟪y,insertion M N h k⟫_ℝ)
    (k j : ℕ) (ht : k+j+1 ≤ T) :
    B*Z k*L^j ≤ ⟪y,correction M N h k (j+1)⟫_ℝ := by
  induction j generalizing k with
  | zero =>
    rw [correction_next]
    simp only [Function.iterate_zero_apply,correction,sub_self,add_zero,
      pow_zero,mul_one]
    exact hi k (by omega)
  | succ j ih =>
    rw [correction_next,inner_add_right,iter_projection hs he,mul_comm (B*Z k)]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hi k (by omega)) (by positivity))
      ((mul_nonneg (mul_nonneg hb (hz.pos _).le) (by positivity)).trans (ih (k+1) (by omega)))


theorem iter_departure_bound (hy : Leading N L (1.070/L) y) (j : ℕ) (z : E) :
    ‖N^[j] z-L^j • along y z‖ ≤ 1.070^j*‖z‖ := by
  have hp : 0 < L := zero_lt_one.trans hy.expands
  have hh := mul_le_mul_of_nonneg_left (hy.gap z j) (pow_nonneg hp.le j)
  rw [← Real.norm_of_nonneg (pow_nonneg hp.le j),← norm_smul,smul_sub,
    flight_linear,smul_smul,mul_inv_cancel₀ (by positivity),one_smul] at hh
  rw [Real.norm_of_nonneg (pow_nonneg hp.le j),← mul_assoc,← mul_pow,
    mul_div_cancel₀ _ hp.ne'] at hh
  exact hh

theorem correction_perp {d : ℝ} {T : ℕ} (hz : TraceLaw Z l d)
    (hl : l ≤ 1.070) (hy : Leading N L (1.070/L) y) (hs : N.toLinearMap.IsSymmetric)
    (hb : 0 ≤ B) (hi : ∀ k ≤ T, ‖insertion M N h k‖ ≤ B*Z k)
    (k j : ℕ) (ht : k+j ≤ T) :
    ‖correction M N h k j-along y (correction M N h k j)‖ ≤ (j:ℝ)*B*Z k*1.070^j := by
  have hp := hz.pos k
  induction j generalizing k with
  | zero => simp [correction,along]
  | succ j ih =>
    rw [correction_next]
    have he (z a : E) : N^[j] z+a-along y (N^[j] z+a) =
        (N^[j] z-L^j • along y z)+(a-along y a) := by
      rw [along,inner_add_right,iter_projection hs hy.eigen]
      unfold along
      module
    rw [he]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((iter_departure_bound hy _ _).trans
      (mul_le_mul_of_nonneg_left (hi k (by omega)) (by positivity)))
      (ih (k+1) (by omega) (hz.pos _))).trans
    have h1 := (hz.hi k).trans (mul_le_mul_of_nonneg_right hl hp.le)
    rw [pow_succ (1.070:ℝ),Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ j*B*1.070^j by positivity),
      show 0 ≤ B*Z k*1.070^j by positivity]

end
end GaussianComparison.Attention.Shortcut
