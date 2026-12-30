import GaussianComparison.Gaussian.OpNormExp
import GaussianComparison.Limit.CubeLM
import GaussianComparison.Quant.SplitRidge

/-! Upper tail for a signed Gaussian quadratic form. -/
namespace GaussianComparison.Quant.Tail
open Finset Real MeasureTheory ProbabilityTheory Matrix
open GaussianComparison.Static
noncomputable section

private theorem series {x : ℝ} (hx : |x| < 1) :
    -log (1-x)-x ≤ x^2 / (2*(1-|x|)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hx)
  simp only [sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one] at h
  have g := (hasSum_geometric_of_lt_one (abs_nonneg x) hx).mul_left (x^2/2)
  rw [show x^2/(2*(1-|x|)) = x^2/2 * (1-|x|)⁻¹ by rw [← div_div, div_eq_mul_inv _ (1-|x|)]]
  refine hasSum_le (fun n => ?_) h g
  have hn : (2:ℝ) ≤ ↑(n+1 : ℕ) + 1 := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  calc
    _ ≤ |x ^ (n+1+1)| / (↑(n+1 : ℕ)+1) :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |x ^ (n+1+1)| / 2 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hn
    _ = _ := by rw [← pow_abs, pow_succ, pow_succ]; rw [mul_assoc, ← sq, sq_abs]; ring

private theorem one {u b c : ℝ} (hu : 0 < u) (hub : 2*u*b < 1) (hc : |c| ≤ b) :
    Real.exp (-(u*c)) * (√(1-2*(u*c)))⁻¹ ≤ Real.exp (u^2*c^2/(1-2*u*b)) := by
  have hx : |2*(u*c)| ≤ 2*u*b := by
    rw [← mul_assoc,abs_mul,abs_of_pos (show 0 < 2*u by positivity)]
    gcongr
  have h := series (hx.trans_lt hub)
  have hs : 0 < 1-2*(u*c) := by linarith [le_abs_self (2*(u*c))]
  have hd := h.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith :
    0 < 2*(1-2*u*b)) (by linarith))
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_sqrt hs.le]
  rw [show (2*(u*c))^2 / (2*(1-2*u*b)) = 2*(u^2*c^2/(1-2*u*b)) by rw [← div_div]; ring] at hd
  linarith

variable {I : Type*} [Fintype I]

def centred (c z : I → ℝ) := ∑ i, c i * (z i ^ 2 - 1)

/-- Upper tail for either sign of the coefficients. -/
theorem weighted (c : I → ℝ) {v b t : ℝ} (ht : 0 < t)
    (hv : 0 ≤ v) (hv2 : ∑ i, c i ^ 2 ≤ v^2) (hb : 0 ≤ b) (hc : ∀ i, |c i| ≤ b) :
    (gaussV 1).real {z | 2*v*√t+2*b*t < centred c z} ≤ Real.exp (-t) := by
  rcases hv.eq_or_lt with he | hv'
  · have hz (i : I) : c i = 0 := by
      have h := (single_le_sum (f := fun j => c j^2) (fun j _ => sq_nonneg _)
        (mem_univ i)).trans hv2
      nlinarith
    have hem : {z | 2*v*√t+2*b*t < centred c z} = ∅ := by
      ext z
      simp [centred,hz,← he,not_lt.mpr (show 0 ≤ 2*b*t by positivity)]
    rw [hem, measureReal_empty]
    exact (Real.exp_pos _).le
  let u := √t/(v+2*b*√t)
  have hu : 0 < u := by unfold u; positivity
  have hub : 2*u*b < 1 := by
    unfold u
    field_simp
    linarith
  have hden : 0 < 1-2*u*b := by linarith
  have small (i : I) : u*c i < 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hc i)) hu.le]
  let f := fun i : I => fun z : ℝ => Real.exp (-(u*c i)) * Real.exp (u*c i*z^2)
  have hi (i : I) : Integrable (f i) (gaussianReal 0 1) :=
    (Gauss.integrable_exp_mul_sq_gaussian (small i)).const_mul _
  have hprod (z : I → ℝ) : Real.exp (u*centred c z) = ∏ i, f i (z i) := by
    rw [centred,mul_sum,Real.exp_sum]
    exact prod_congr rfl fun i _ => by unfold f; rw [← Real.exp_add]; congr 1; ring
  let a := 2*v*√t+2*b*t
  have h := mul_meas_ge_le_integral_of_nonneg (μ := gaussV 1)
    (f := fun z : I → ℝ => ∏ i, f i (z i))
    (Filter.Eventually.of_forall fun z => by change 0 ≤ ∏ i, f i (z i); rw [← hprod]; positivity)
    (Integrable.fintype_prod hi) (Real.exp (u*a))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (u*a))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos (u*a)).le).trans
    (h.trans ?_)
  · intro z hz
    change Real.exp _ ≤ _
    rw [← hprod]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz) hu.le)
  rw [gaussV, integral_fintype_prod_eq_prod, ← Real.exp_add]
  refine le_trans (b := ∏ i, Real.exp (u^2*c i^2/(1-2*u*b))) ?_ ?_
  · refine prod_le_prod₀ (fun i _ => integral_nonneg fun z => by unfold f; positivity)
      (fun i _ => ?_)
    unfold f
    rw [integral_const_mul, Gauss.integral_exp_mul_sq_gaussian (small i)]
    exact one hu hub (hc i)
  rw [← Real.exp_sum, Real.exp_le_exp, ← sum_div, ← mul_sum]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv2 (sq_nonneg u)) hden.le) ?_
  rw [div_le_iff₀ hden]
  apply le_of_eq
  unfold u a
  field_simp
  nlinarith only [congrArg (fun q => v^2*q) (Real.sq_sqrt ht.le),
    congrArg (fun q => v*b*√t*q) (Real.sq_sqrt ht.le)]

open scoped Kronecker
variable [LinearOrder I]

open scoped Matrix.Norms.L2Operator in
theorem op_pos (A : Matrix I I ℝ) : 0 ≤ Refit.op A := norm_nonneg _
open scoped Matrix.Norms.Frobenius

private theorem diagonalize (A : Matrix I I ℝ) (h : Aᵀ = A) :
    ∃ (U : Matrix I I ℝ) (a : I → ℝ), Uᵀ*U = 1 ∧ U*Uᵀ = 1 ∧
      A = U*diagonal a*Uᵀ ∧ ∑ i, a i^2 = ‖A‖^2 ∧ ∀ i, |a i| ≤ Refit.op A := by
  have hh : A.IsHermitian := by simpa [IsHermitian] using h
  let U : Matrix I I ℝ := hh.eigenvectorUnitary
  let a := hh.eigenvalues
  have hl : Uᵀ * U = 1 := by simpa only [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hh.eigenvectorUnitary.property.1
  have hr : U * Uᵀ = 1 := by simpa only [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hh.eigenvectorUnitary.property.2
  have he : A = U*diagonal a*Uᵀ := by
    simpa [U,a, Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply, Function.comp_def] using hh.spectral_theorem
  have h1 : Uᵀ * A * U = diagonal a := by
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.one_mul,
      Matrix.mul_assoc, hl, Matrix.mul_one]
  have h2 : Uᵀ * (Aᵀ*A) * U = diagonal fun i => a i ^ 2 := by
    rw [h, show (diagonal fun i => a i^2) = diagonal a * diagonal a by
      simp [diagonal_mul_diagonal,sq], ← h1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, hr, Matrix.one_mul]
  refine ⟨U,a,hl,hr,he,?_,?_⟩
  · rw [← trace_diagonal, ← h2, trace_mul_comm _ U, ← Matrix.mul_assoc, hr,
      Matrix.one_mul, trace_mul_comm, Refit.frob]
  intro i
  have hi := ((Matrix.le_iff.mp (Refit.op_bound A)).conjTranspose_mul_mul_same U).diag_nonneg
    (i := i)
  simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, hl, h2, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, diagonal_apply_eq] at hi
  have hn : 0 ≤ Refit.op A := op_pos A
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith) hn

omit [LinearOrder I] in
private theorem rotate [DecidableEq I] (A U : Matrix I I ℝ) (a : I → ℝ)
    (hu : Uᵀ*U = 1) (ha : A = U*diagonal a*Uᵀ) {d : ℝ} :
    (gaussV 1).real {z | d < z ⬝ᵥ (A *ᵥ z) - A.trace} =
    (gaussV 1).real {z | d < centred a z} := by
  have he (z : I → ℝ) : z ⬝ᵥ (A *ᵥ z) - A.trace = centred a (Uᵀ *ᵥ z) := by
    rw [ha, trace_mul_comm _ Uᵀ, ← Matrix.mul_assoc, hu, Matrix.one_mul, trace_diagonal,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [centred, dotProduct, mulVec_diagonal, mul_sub, mul_one, sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp_rw [he]
  have mp := Limit.measurePreserving_lin Uᵀ (by rw [transpose_transpose,hu])
  exact congrArg ENNReal.toReal (mp.measure_preimage (s := {z | d < centred a z})
    (measurableSet_lt measurable_const (by unfold centred; fun_prop)).nullMeasurableSet)

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- A signed separable quadratic form. The entries of the random vector
are indexed by the column and row of a Gaussian matrix. -/
theorem product (A : Matrix I I ℝ) (B : Matrix J J ℝ) (ha : Aᵀ = A) (hb : Bᵀ = B)
    {t : ℝ} (ht : 0 < t) :
    let C := A ⊗ₖ B
    (gaussV 1).real {z | 2*(‖A‖*‖B‖)*√t + 2*(Refit.op A*Refit.op B)*t <
      z ⬝ᵥ (C *ᵥ z) - C.trace} ≤ Real.exp (-t) := by
  intro C
  obtain ⟨U,a,hu,_,hea,ha2,hab⟩ := diagonalize A ha
  obtain ⟨V,b,hv,_,heb,hb2,hbb⟩ := diagonalize B hb
  let c := fun i : I × J => a i.1 * b i.2
  have trans : (U ⊗ₖ V)ᵀ = Uᵀ ⊗ₖ Vᵀ := rfl
  have ortho : (U ⊗ₖ V)ᵀ * (U ⊗ₖ V) = 1 := by
    rw [trans, ← mul_kronecker_mul, hu, hv, one_kronecker_one]
  have he : C = (U ⊗ₖ V)*diagonal c*(U ⊗ₖ V)ᵀ := by
    unfold C
    rw [hea,heb,mul_kronecker_mul,mul_kronecker_mul,diagonal_kronecker_diagonal,trans]
  rw [rotate C _ c ortho he]
  refine weighted c ht (by positivity) ?_ (mul_nonneg (op_pos A) (op_pos B)) ?_
  · rw [mul_pow, ← ha2, ← hb2, Fintype.sum_prod_type, sum_mul_sum]
    simp [c, mul_pow]
  · intro i
    rw [show c i = a i.1*b i.2 from rfl, abs_mul]
    exact mul_le_mul (hab _) (hbb _) (abs_nonneg _) (op_pos _)

end
end GaussianComparison.Quant.Tail
