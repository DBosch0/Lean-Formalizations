import Mathlib

/-! Spectral truncation and independent-window risk for a shared contrast. -/
namespace GaussianComparison.Quant.Contrast
open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Cantelli's bound for the sum. Independence enters only in the variance. -/
theorem reversal {m : ℕ} (hm : 0 < m) {g V : ℝ} (hg : 0 < g) (hv : 0 ≤ V)
    (Z : Fin m → Ω → ℝ) (hi : ∀ i, MemLp (Z i) 2 P)
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) P)
    (mean : ∀ i, ∫ ω, Z i ω ∂P = -g) (var : ∀ i, variance (Z i) P ≤ V) :
    P.real {ω | 0 ≤ (∑ i, Z i ω) / m} ≤ V / (V + m*g^2) := by
  let S := ∑ i, Z i
  have hS : MemLp S 2 P := memLp_finsetSum' _ (fun i _ => hi i)
  have hmean : ∫ ω, S ω ∂P = -(m*g) := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
    simp [mean]
  have hvar : variance S P ≤ m*V := by
    unfold S
    rw [IndepFun.variance_sum (fun i _ => hi i) (fun i _ j _ h => hind h)]
    simpa using sum_le_sum (s := univ) (fun i _ => var i)
  let t := (V+m*g^2)/g
  have ht : 0 < t := by unfold t; positivity
  have hSt : MemLp (fun ω => S ω + t) 2 P := hS.add (memLp_const _)
  have hs := variance_eq_sub hSt
  rw [variance_add_const hS.aestronglyMeasurable, integral_add
    (hS.integrable (by norm_num)) (integrable_const t), hmean, integral_const,
    probReal_univ, one_smul] at hs
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun ω => (S ω + t)^2) (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    hSt.integrable_sq (t^2)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg t))
    (h.trans ?_)
  · intro ω hω
    have h0 : 0 ≤ S ω := by
      simpa only [S, zero_mul, Finset.sum_apply] using
        ((le_div_iff₀ (by positivity : 0 < (m : ℝ))).mp hω)
    exact pow_le_pow_left₀ ht.le (le_add_of_nonneg_left h0) _
  · simp only [Pi.pow_apply] at hs
    have he : t^2 * (V/(V+m*g^2)) = m*V + (-(m*g)+t)^2 := by
      unfold t
      field_simp
      ring
    rw [he]
    linarith

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

def readout (T : Ω → E) (M : E) := fun ω => ⟪T ω, M⟫

/-- The weak eigenvector equation for the covariance operator. -/
def Eigen (P : Measure Ω) (T : Ω → E) (U : OrthonormalBasis ι ℝ E) (l : ι → ℝ) :=
  ∀ i M, covariance (readout T (U i)) (readout T M) P = l i * ⟪U i, M⟫

omit [DecidableEq ι] in
theorem spectral {T : Ω → E} {U : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    (h : Eigen P T U l) (hi : ∀ M, MemLp (readout T M) 2 P) (M : E) :
    variance (readout T M) P = ∑ i, l i * ⟪U i, M⟫ ^ 2 := by
  have expansion : readout T M = ∑ i, ⟪U i, M⟫ • readout T (U i) := by
    ext ω
    simp only [readout, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_comm (⟪_, M⟫ : ℝ)]
    exact (U.sum_inner_mul_inner (T ω) M).symm
  rw [← covariance_self (hi M).aemeasurable]
  nth_rw 1 [expansion]
  rw [covariance_sum_left (fun i => (hi (U i)).const_smul _) (hi M)]
  refine sum_congr rfl fun i _ => ?_
  rw [covariance_smul_left, h i M]
  ring

def fit (U : OrthonormalBasis ι ℝ E) (s : Finset ι) (a : ι → ℝ) :=
  ∑ i ∈ s, a i • U i

private theorem coeff (U : OrthonormalBasis ι ℝ E) (s : Finset ι) (a : ι → ℝ) (j : ι) :
    ⟪U j, fit U s a⟫ = if j ∈ s then a j else 0 := by
  simp [fit, inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp U.orthonormal]

private theorem tail_eq (U : OrthonormalBasis ι ℝ E) (s : Finset ι) (M : E)
    (l : ι → ℝ) :
    ∑ i, l i * ⟪U i, M - fit U s (fun j => ⟪U j, M⟫)⟫^2 =
      ∑ i ∈ sᶜ, l i * ⟪U i, M⟫^2 := by
  rw [← sum_filter_of_ne (p := fun i => i ∉ s)]
  · simp only [show univ.filter (fun i => i ∉ s) = sᶜ by
      ext; simp]
    refine sum_congr rfl fun i hi => ?_
    simp [inner_sub_right, coeff, mem_compl.mp hi]
  · intro i _ hn h
    exact hn (by simp [inner_sub_right, coeff, h])

omit [DecidableEq ι] [IsProbabilityMeasure P] in
theorem eigen_of_operator [CompleteSpace E] (T : Ω → E) (U : OrthonormalBasis ι ℝ E)
    (l : ι → ℝ) (hi : Integrable T P)
    (hi2 : ∀ i, Integrable (fun ω =>
      ⟪T ω - ∫ x, T x ∂P, U i⟫ • (T ω - ∫ x, T x ∂P)) P)
    (he : ∀ i, (∫ ω, ⟪T ω - ∫ x, T x ∂P, U i⟫ • (T ω - ∫ x, T x ∂P) ∂P) =
      l i • U i) : Eigen P T U l := by
  have inner_mean (f : Ω → E) (hf : Integrable f P) (M : E) :
      ∫ ω, ⟪f ω, M⟫ ∂P = ⟪∫ ω, f ω ∂P, M⟫ := by
    simp_rw [real_inner_comm M _]
    exact (innerSL ℝ M).integral_comp_comm hf
  intro i M
  unfold covariance readout
  rw [inner_mean T hi, inner_mean T hi, ← real_inner_smul_left, ← he i,
    ← inner_mean _ (hi2 i)]
  simp only [real_inner_smul_left, inner_sub_left]

/-- Any retained modes may be used. For the first k modes take L to be
the next eigenvalue, or zero if all modes are retained. -/
theorem shared {T : Ω → E} {U : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    (h : Eigen P T U l) (hi : ∀ M, MemLp (readout T M) 2 P)
    (hl : ∀ i, 0 ≤ l i) (s : Finset ι) (L : ℝ) (hL : ∀ i ∉ s, l i ≤ L)
    (A B : E) (c : ℝ) :
    let M := A - c • B
    let R := M - fit U s (fun i => ⟪U i, M⟫)
    variance (readout T M) P =
      (∑ i ∈ s, l i * (⟪A, U i⟫ - c * ⟪B, U i⟫)^2) + variance (readout T R) P ∧
    0 ≤ variance (readout T R) P ∧ variance (readout T R) P ≤ L * ‖R‖^2 ∧
    ∀ a : ι → ℝ, variance (readout T R) P ≤ variance (readout T (M - fit U s a)) P := by
  intro M R
  have tail : variance (readout T R) P = ∑ i ∈ sᶜ, l i * ⟪U i, M⟫^2 :=
    (spectral h hi R).trans (tail_eq U s M l)
  refine ⟨?_, variance_nonneg _ _, ?_, ?_⟩
  · rw [tail, spectral h hi, ← sum_add_sum_compl s]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, show M = A - c • B from rfl, inner_sub_left, real_inner_smul_left]
  · have parseval := tail_eq U s M (fun _ => 1)
    simp only [one_mul, U.sum_sq_inner_right] at parseval
    rw [tail, parseval, mul_sum]
    exact sum_le_sum fun i hi' => mul_le_mul_of_nonneg_right
      (hL i (mem_compl.mp hi')) (sq_nonneg _)
  · intro a
    rw [tail, spectral h hi, ← sum_add_sum_compl s]
    refine le_add_of_nonneg_of_le (sum_nonneg fun i _ => mul_nonneg (hl i) (sq_nonneg _))
      (sum_le_sum fun i hi' => ?_)
    simp [inner_sub_right, coeff, mem_compl.mp hi']

omit [DecidableEq ι] in
/-- The residual variance is precisely the mean squared prediction error
for linear regression on the centred scores. -/
theorem regression (T : Ω → E) (U : OrthonormalBasis ι ℝ E) (M : E)
    (hi : ∀ N, MemLp (readout T N) 2 P) (s : Finset ι) (a : ι → ℝ) :
    variance (readout T (M - fit U s a)) P =
      ∫ ω, (readout T M ω - (∫ x, readout T M x ∂P) -
        ∑ i ∈ s, a i * (readout T (U i) ω - ∫ x, readout T (U i) x ∂P))^2 ∂P := by
  have hr (ω : Ω) : readout T (M - fit U s a) ω =
      readout T M ω - ∑ i ∈ s, a i * readout T (U i) ω := by
    simp [readout, fit, inner_sub_right, inner_sum, real_inner_smul_right]
  have hint (i : ι) (_ : i ∈ s) := ((hi (U i)).integrable (by norm_num)).const_mul (a i)
  rw [variance_eq_integral (hi _).aemeasurable]
  simp_rw [hr]
  rw [integral_sub ((hi M).integrable (by norm_num)) (integrable_finsetSum _ hint),
    integral_finsetSum _ hint]
  simp_rw [integral_const_mul, mul_sub, sum_sub_distrib]
  congr 1
  ext ω
  ring

end
end GaussianComparison.Quant.Contrast
