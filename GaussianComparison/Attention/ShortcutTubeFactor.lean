import GaussianComparison.Attention.ShortcutPassageDesign
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section
variable {ι : Type*} [Fintype ι] {e q : ℝ}

def tubeQuad (A : ι → ι → ℝ) (z : EuclideanSpace ℝ ι) :=
  ∑ i, ∑ j, A i j * (z i*z j)

def tupleSq (A : ι → ι → ℝ) := ∑ i, ∑ j, (A i j)^2

theorem tube_quad_bound {A : ι → ι → ℝ} (he : 0 ≤ e) (ha : tupleSq A ≤ e^2)
    (z : EuclideanSpace ℝ ι) : |tubeQuad A z| ≤ e*‖z‖^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun ij => A ij.1 ij.2) (fun ij => z ij.1*z ij.2)
  simp only [Fintype.sum_prod_type,mul_pow,← Finset.mul_sum,← Finset.sum_mul] at h
  have hz : ‖z‖^2 = ∑ i, (z i)^2 := by
    rw [EuclideanSpace.norm_eq,sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,hz,sq (∑ i, z i^2)]
  exact h.trans (mul_le_mul_of_nonneg_right ha (by positivity))

def tubeProduct (C : ι → ι → ℝ) (i j : ι) := ∑ k, C i k*C j k

theorem tube_product_nonneg (C : ι → ι → ℝ) (z : EuclideanSpace ℝ ι) :
    0 ≤ tubeQuad (tubeProduct C) z := by
  have he : tubeQuad (tubeProduct C) z = ∑ k, (∑ i, C i k*z i)^2 := by
    simp only [tubeQuad,tubeProduct,sq,Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [he]; positivity

def tubeResidual [DecidableEq ι] (J C : ι → ι → ℝ) (q s : ℝ) (i j : ι) :=
  (if i = j then q else 0) + s*J i j - tubeProduct C i j

theorem tube_factor_side [DecidableEq ι] {J C : ι → ι → ℝ} {s : ℝ} (he : 0 ≤ e)
    (hr : tupleSq (tubeResidual J C q s) ≤ e^2) (z : EuclideanSpace ℝ ι) :
    -(q+e)*‖z‖^2 ≤ s*tubeQuad J z := by
  have h := (abs_le.mp (tube_quad_bound he hr z)).1
  have ht : tubeQuad (tubeResidual J C q s) z =
      q*‖z‖^2+s*tubeQuad J z-tubeQuad (tubeProduct C) z := by
    rw [EuclideanSpace.norm_eq,sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs,sq_abs]
    simp only [tubeQuad,tubeResidual,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,
      ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,
      Finset.mul_sum,mul_assoc,sq]
  rw [ht] at h
  linarith [tube_product_nonneg C z]

theorem tube_factor_norm [DecidableEq ι] {J C D : ι → ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {a : ℝ}
    (hs : A.toLinearMap.IsSymmetric) (he : 0 ≤ e) (hq : 0 ≤ q+e+a)
    (h₁ : tupleSq (tubeResidual J C q 1) ≤ e^2)
    (h₂ : tupleSq (tubeResidual J D q (-1)) ≤ e^2)
    (h₃ : ∀ z, |⟪A z,z⟫_ℝ-tubeQuad J z| ≤ a*‖z‖^2) : ‖A‖ ≤ q+e+a := by
  apply symmetric_form_norm hs hq
  · intro z
    linarith [tube_factor_side he h₂ z,abs_le.mp (h₃ z)]
  · intro z
    linarith [tube_factor_side he h₁ z,abs_le.mp (h₃ z)]

theorem tube_factor_derivative {n : ℕ} {X : Fin n → Example PassageSpace} {u w : PassageSpace}
    {J C D : Fin 128 → Fin 128 → ℝ} {r : ℝ}
    (hq : 0 ≤ q)
    (h₁ : tupleSq (tubeResidual J C q 1) ≤ (2/10^8)^2)
    (h₂ : tupleSq (tubeResidual J D q (-1)) ≤ (2/10^8)^2)
    (h₃ : ∀ z, |stepCurve X r u w z-tubeQuad J z| ≤ 5/10^7*‖z‖^2) :
    ‖fderiv ℝ (update X r u) w‖ ≤ q+52/10^8 := by
  rw [show q+52/10^8 = q+2/10^8+5/10^7 by ring]
  apply tube_factor_norm _ (by norm_num) (by positivity) h₁ h₂
  · intro z; rw [← line_fderiv]; exact h₃ z
  · exact gate_symmetric X r u w
end
end GaussianComparison.Attention.Shortcut
