/- Exact divergence in the original rectangular Gaussian coordinates. -/
import GaussianComparison.Limit.EdgeDifferential
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

variable {t : ℝ}

omit [NeZero p] in
private theorem through {m : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) (V : MatX)
    (i a : Fin n) (b : Fin m) (j : Fin p) :
    (U * Matrix.single b a (1:ℝ) * V) i j = U i b * V a j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single a]
  · rw [mul_single_apply_same,mul_one]
  · intro l _ hl; rw [mul_single_apply_of_ne _ _ _ _ _ hl,zero_mul]
  · simp

theorem diagonal_derivative (t : ℝ) (X : MatX) (i : Fin n) (j : Fin p) :
    dField t X (Matrix.single i j 1) i j =
      R t X j j - field t X i j ^ 2 - (field t X * Xᵀ) i i * R t X j j +
      2 * (X *ᵥ dir X) i * (dir X j * (field t X * R t X) i j) := by
  let F := field t X
  have he {U : Matrix (Fin n) (Fin n) ℝ} :
      (U * Matrix.single i j (1:ℝ) * R t X) i j = U i i * R t X j j := by
    rw [Matrix.mul_apply,Finset.sum_eq_single j]
    · rw [mul_single_apply_same,mul_one]
    · intro l _ hl; rw [mul_single_apply_of_ne _ _ _ _ _ hl,zero_mul]
    · simp
  have hd : delta X (Matrix.single i j 1) = 2*((X *ᵥ dir X) i * dir X j) := by
    simp [delta,Matrix.single_mulVec_eq,dotProduct_smul,mul_comm]
  unfold dField dA
  rw [hd,transpose_single,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    Matrix.sub_mul,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,
    ← Matrix.mul_assoc F (Matrix.single j i 1) X,Matrix.mul_assoc _ X (R t X),
    ← Matrix.mul_assoc F Xᵀ]
  simp only [Matrix.sub_apply,Matrix.add_apply,single_mul_apply_same,through,he,
    Matrix.smul_apply,smul_eq_mul]
  unfold F field
  ring

theorem correction (ht : 0 < t) (X : MatX) :
    ∑ i, ∑ j, 2 * (X *ᵥ dir X) i * (dir X j * (field t X * R t X) i j) =
    2 * low X * (t⁻¹)^2 := by
  have he : (field t X * R t X) *ᵥ dir X = t⁻¹ • t⁻¹ • (X *ᵥ dir X) := by
    rw [field,← mulVec_mulVec,R_dir ht,mulVec_smul,← mulVec_mulVec,R_dir ht,mulVec_smul]
  simp_rw [← Finset.mul_sum,mul_assoc,← Finset.mul_sum]
  have hs : ∀ i, ∑ j, dir X j * (field t X * R t X) i j =
      ((field t X * R t X) *ᵥ dir X) i := fun i => dotProduct_comm _ _
  simp_rw [hs,he]
  change 2 * ((X *ᵥ dir X) ⬝ᵥ (t⁻¹ • t⁻¹ • (X *ᵥ dir X))) = _
  rw [dotProduct_smul,dotProduct_smul,attained,smul_eq_mul,smul_eq_mul]
  ring

def tr (t : ℝ) (X : MatX) := (R t X).trace
def tr2 (t : ℝ) (X : MatX) := (R t X * R t X).trace

theorem gram_field (ht : 0 < t) (X : MatX) :
    Xᵀ * field t X = 1 + pole t X • R t X := by
  have h := AR ht X
  rw [A,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul] at h
  rw [field,← Matrix.mul_assoc]
  exact sub_eq_iff_eq_add.mp h

theorem field_trace (ht : 0 < t) (X : MatX) :
    (field t X * Xᵀ).trace = p + pole t X * tr t X := by
  rw [trace_mul_comm,gram_field ht,trace_add,trace_one,trace_smul,Fintype.card_fin,smul_eq_mul,tr]

theorem field_sq (ht : 0 < t) (X : MatX) :
    ∑ i, ∑ j, field t X i j^2 = tr t X + pole t X * tr2 t X := by
  have he : ∑ i, ∑ j, field t X i j^2 = ((field t X)ᵀ * field t X).trace := by
    rw [sum_comm]
    simp [Matrix.trace,Matrix.mul_apply,pow_two]
  have ht' : (field t X)ᵀ = R t X * Xᵀ := by rw [field,transpose_mul,R_symm]
  rw [he,ht',Matrix.mul_assoc,gram_field ht,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,
    trace_add,trace_smul,smul_eq_mul,tr,tr2]

theorem divergence (ht : 0 < t) (X : MatX) :
    ∑ i, ∑ j, dField t X (Matrix.single i j 1) i j =
    ((n:ℝ)-p-1)*tr t X -
      pole t X*(tr t X ^ 2+tr2 t X)+2*low X*(t⁻¹)^2 := by
  simp_rw [diagonal_derivative,sum_add_distrib,sum_sub_distrib]
  rw [correction ht,field_sq ht]
  simp_rw [← Finset.mul_sum]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul]
  change (n:ℝ)*tr t X - (tr t X+pole t X*tr2 t X) - (field t X * Xᵀ).trace*tr t X + _ = _
  rw [field_trace ht]
  ring
end GaussianComparison.Limit.Edge
