/- Polynomial local Lipschitz bounds for the field, uniform through collisions. -/
import GaussianComparison.Limit.EdgeDifferential
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

omit [NeZero p] in
theorem prod_norm {l : ℕ} (X : MatX) (Y : Matrix (Fin p) (Fin l) ℝ) :
    ‖X*Y‖ ≤ (p:ℝ)*(‖X‖*‖Y‖) := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h := sum_le_card_nsmul univ (fun k => ‖X i k * Y k j‖) (‖X‖*‖Y‖) (fun k _ =>
    (norm_mul_le _ _).trans (mul_le_mul (Matrix.norm_apply_le_norm _)
      (Matrix.norm_apply_le_norm _) (norm_nonneg _) (norm_nonneg _)))
  simpa using h

theorem sqrt_zero : √(low (0:MatX)) = 0 := by
  rw [← attained]; simp

theorem sqrt_bound (X : MatX) : √(low X) ≤ √n*p*‖X‖ := by
  simpa [sqrt_zero] using low_sqrt_sub X 0

theorem low_bound {X Y : MatX} {V : ℝ} (hx : ‖X‖ ≤ V) (hy : ‖Y‖ ≤ V) :
    |low Y-low X| ≤ 2*(√n*p)^2*V*‖Y-X‖ := by
  have ha : |√(low Y)-√(low X)| ≤ √n*p*‖Y-X‖ :=
    abs_sub_le_iff.mpr ⟨low_sqrt_sub Y X,by rw [norm_sub_rev]; exact low_sqrt_sub X Y⟩
  have hb : |√(low Y)+√(low X)| ≤ 2*(√n*p)*V := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [(sqrt_bound Y).trans (mul_le_mul_of_nonneg_left hy (by positivity)),
      (sqrt_bound X).trans (mul_le_mul_of_nonneg_left hx (by positivity))]
  have hh := mul_le_mul ha hb (abs_nonneg _) (by positivity)
  rw [← abs_mul,mul_comm (√(low Y)-√(low X)),← sq_sub_sq,Real.sq_sqrt (low_nn _),Real.sq_sqrt (low_nn _)] at hh
  exact hh.trans (le_of_eq (by ring))

def coef (n p : ℕ) := 2*n+2*(√n*p)^2*‖(1 : Matrix (Fin p) (Fin p) ℝ)‖

theorem A_bound (t : ℝ) {X Y : MatX} {V : ℝ} (hx : ‖X‖ ≤ V) (hy : ‖Y‖ ≤ V) :
    ‖A t Y-A t X‖ ≤ coef n p * V * ‖Y-X‖ := by
  have hv := (norm_nonneg X).trans hx
  have he : A t Y-A t X = (Y-X)ᵀ*Y + Xᵀ*(Y-X) - (low Y-low X) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    simp only [A,pole,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,sub_smul]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul,Real.norm_eq_abs]
  have h1 := prod_norm (Y-X)ᵀ Y
  have h2 := prod_norm Xᵀ (Y-X)
  rw [Matrix.norm_transpose] at h1 h2
  have h3 := add_le_add (add_le_add (h1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _)) (by positivity)))
    (h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (by positivity))))
    (mul_le_mul_of_nonneg_right (low_bound hx hy) (norm_nonneg (1 : Matrix (Fin p) (Fin p) ℝ)))
  exact h3.trans (le_of_eq (by unfold coef; ring))

def lip (n p : ℕ) (t : ℝ) :=
  p*(1+p*(p*(p*t⁻¹))*coef n p)*(p*t⁻¹)

theorem field_bound {t : ℝ} (ht : 0 < t) (X : MatX) :
    ‖field t X‖ ≤ p*(‖X‖*(p*t⁻¹)) :=
  (prod_norm X _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (R_norm ht X) (norm_nonneg _)) (by positivity))

theorem field_lip {t V : ℝ} (ht : 0 < t) (hv : 1 ≤ V) {X Y : MatX}
    (hx : ‖X‖ ≤ V) (hy : ‖Y‖ ≤ V) :
    ‖field t Y-field t X‖ ≤ lip n p t * V^2 * ‖Y-X‖ := by
  have hv0 : 0 ≤ V := by linarith
  have hk : 0 ≤ coef n p := by unfold coef; positivity
  have hf := (field_bound ht Y).trans (show (p:ℝ)*(‖Y‖*(p*t⁻¹)) ≤ p*(V*(p*t⁻¹)) by gcongr)
  have hh := (prod_norm (field t Y) (A t Y-A t X)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hf (A_bound t hx hy) (norm_nonneg _) (by positivity))
      (by positivity))
  have hd := (norm_sub_le (Y-X) (field t Y*(A t Y-A t X))).trans
    (add_le_add (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n:=2) hv)) hh)
  rw [field_diff ht]
  refine (prod_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul hd (R_norm ht X) (norm_nonneg _) (by positivity)) (by positivity)).trans ?_)
  exact le_of_eq (by unfold lip; ring)
end GaussianComparison.Limit.Edge
