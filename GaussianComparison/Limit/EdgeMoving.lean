/- The resolvent at a fixed distance below the random minimum. -/
import GaussianComparison.Limit.EdgeBottom
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

def pole (t : ℝ) (X : MatX) := low X - t
def A (t : ℝ) (X : MatX) := Xᵀ*X - pole t X • (1 : Matrix (Fin p) (Fin p) ℝ)
def R (t : ℝ) (X : MatX) := (A t X)⁻¹
def field (t : ℝ) (X : MatX) := X * R t X
def weight (t : ℝ) (X : MatX) (i : Fin p) := (Ridge.eig X i - pole t X)⁻¹

variable {t : ℝ}

theorem shift_pos (ht : 0 < t) (X : MatX) (i : Fin p) :
    0 < Ridge.eig X i - pole t X := by unfold pole; linarith [low_le X i]

theorem A_pos (ht : 0 < t) (X : MatX) : (A t X).PosDef := by
  let H := isHermitian_conjTranspose_mul_self X
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨H.sub ((isHermitian_one).smul (show IsSelfAdjoint (pole t X) by rfl)),?_⟩
  intro v hv
  have hh : ∃ i, evec H i ⬝ᵥ v ≠ 0 := by
    by_contra! h
    apply hv
    rw [evec_expand H v]
    simp [h]
  obtain ⟨i,hi⟩ := hh
  rw [star_trivial,A,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,← conjTranspose_eq_transpose_of_trivial,quad_evec H,sq_evec H v,
    Finset.mul_sum,← sum_sub_distrib]
  simp_rw [← sub_mul]
  exact sum_pos' (fun k _ => mul_nonneg (shift_pos ht X k).le (sq_nonneg _))
    ⟨i,mem_univ _,mul_pos (shift_pos ht X i) (sq_pos_of_ne_zero hi)⟩

theorem RA (ht : 0 < t) (X : MatX) : R t X * A t X = 1 :=
  Matrix.nonsing_inv_mul _ (A_pos ht X).det_pos.ne'.isUnit

theorem AR (ht : 0 < t) (X : MatX) : A t X * R t X = 1 :=
  Matrix.mul_nonsing_inv _ (A_pos ht X).det_pos.ne'.isUnit

theorem R_symm (t : ℝ) (X : MatX) : (R t X)ᵀ = R t X := by
  rw [R,transpose_nonsing_inv]; simp [A]

theorem continuous_R (ht : 0 < t) : Continuous (R (n:=n) (p:=p) t) := by
  have ha : Continuous (A (n:=n) (p:=p) t) := by
    unfold A pole
    exact (continuous_id.matrix_transpose.matrix_mul continuous_id).sub
      (((continuous_low (n:=n) (p:=p)).sub continuous_const).smul continuous_const)
  have he : R (n:=n) (p:=p) t = fun X => ((A t X).det)⁻¹ • (A t X).adjugate := by
    funext X; rw [R,Matrix.inv_def,Ring.inverse_eq_inv']
  rw [he]
  exact (ha.matrix_det.inv₀ (fun X => (A_pos ht X).det_pos.ne')).smul ha.matrix_adjugate

theorem continuous_field (ht : 0 < t) : Continuous (field (n:=n) (p:=p) t) :=
  continuous_id.matrix_mul (continuous_R (n:=n) (p:=p) ht)

def ev (X : MatX) := evec (isHermitian_conjTranspose_mul_self X)

theorem R_ev (ht : 0 < t) (X : MatX) (i : Fin p) :
    R t X *ᵥ ev X i = weight t X i • ev X i := by
  have he : A t X *ᵥ ev X i = (Ridge.eig X i-pole t X) • ev X i := by
    rw [A,sub_mulVec,smul_mulVec,one_mulVec,sub_smul]
    exact congrArg (· - pole t X • ev X i) (mulVec_evec (isHermitian_conjTranspose_mul_self X) i)
  have hh := congrArg (fun v => R t X *ᵥ v) he
  simp only [mulVec_mulVec,RA ht,one_mulVec,mulVec_smul] at hh
  rw [weight,eq_comm,inv_smul_eq_iff₀ (shift_pos ht X i).ne']
  exact hh

theorem R_dir (ht : 0 < t) (X : MatX) : R t X *ᵥ dir X = t⁻¹ • dir X := by
  have he : weight t X (idx X) = t⁻¹ := by simp [weight,pole,low]
  exact (R_ev ht X (idx X)).trans (by rw [he]; rfl)

omit [NeZero p] in
theorem sum_entries {X : MatX} {M : Matrix (Fin p) (Fin p) ℝ} {a : Fin p → ℝ}
    (h : ∀ i, M *ᵥ ev X i = a i • ev X i) (j k : Fin p) :
    M j k = ∑ i, ev X i k * (a i * ev X i j) := by
  have he := evec_expand (isHermitian_conjTranspose_mul_self X) (Pi.single k (1:ℝ))
  have hh := congrArg (fun v => (M *ᵥ v) j) he
  change (M *ᵥ Pi.single k (1:ℝ)) j = (M *ᵥ ∑ i, (ev X i ⬝ᵥ Pi.single k (1:ℝ)) • ev X i) j at hh
  simp only [mulVec_sum,mulVec_smul,h,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    dotProduct_single,mul_one,mulVec_single_one] at hh
  exact hh

omit [NeZero p] in
theorem trace_of_ev {X : MatX} {M : Matrix (Fin p) (Fin p) ℝ} {a : Fin p → ℝ}
    (h : ∀ i, M *ᵥ ev X i = a i • ev X i) : M.trace = ∑ i, a i := by
  simp only [Matrix.trace,Matrix.diag_apply,sum_entries h]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have he : ∑ j, ev X i j * ev X i j = 1 := by
    change ev X i ⬝ᵥ ev X i = _
    rw [ev,evec_dot,ite_eq_left rfl]
  simp_rw [mul_left_comm (ev X i _) (a i),← Finset.mul_sum,he,mul_one]

theorem R_norm (ht : 0 < t) (X : MatX) : ‖R t X‖ ≤ (p:ℝ)*t⁻¹ := by
  have hv (i j) : |ev X i j| ≤ 1 := by
    have hh := abs_le_enrm (ev X i) j
    have hu : ev X i ⬝ᵥ ev X i = 1 := by rw [ev,evec_dot,ite_eq_left rfl]
    rw [dotProduct,← enrm_mul_self] at hu
    nlinarith [enrm_nonneg (ev X i)]
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro j k
  rw [Real.norm_eq_abs,sum_entries (R_ev ht X)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_card_nsmul univ (fun i => |ev X i k * (weight t X i * ev X i j)|)
    t⁻¹ (fun i _ => by
      have hw : |weight t X i| ≤ t⁻¹ := by
        rw [weight,abs_of_pos (inv_pos.mpr (shift_pos ht X i))]
        exact inv_anti₀ ht (by unfold pole; linarith [low_le X i])
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_left (by positivity) (hv i k)).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (hv i j)).trans hw))
  simpa using h
end GaussianComparison.Limit.Edge
