/-
Paper V, `lem:tinquad_k` (inner term for quadratic losses), the matrix case `eq:tinquad_k`.

* A multivariate Gaussian integral (`gauss_mat`), by the spectral theorem and a product of scalar integrals.
* At fixed depth the recursion of a quadratic leaf stays quadratic: level `l` replaces `S_{l+1}` by
  `S_l = S_{l+1} + ζ_l(q_l − q_{l−1})` (Woodbury) and adds `−log(det S_l / det S_{l+1})/(2ζ_l)`.
* For a step path the formula holds exactly at every depth; the limit uses the order `Σ_{B_r} ⪰ Σ_B`, the bound
  `log det(S + E) − log det S ≤ tr(S⁻¹E)`, and a uniform bound on `∫₀^η`.
-/
import GaussianComparison.Cascade.TinQuad

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k : ℕ}

/-! ### A multivariate Gaussian integral -/

section GaussMat

lemma one_add_spec {U : KM k} {d : Fin k → ℝ} (hUUt : U * Uᵀ = 1) :
    1 + U * diagonal d * Uᵀ = U * diagonal (fun i => 1 + d i) * Uᵀ := by
  have : U * diagonal (fun i => 1 + d i) * Uᵀ = U * diagonal (fun _ => (1 : ℝ)) * Uᵀ + U * diagonal d * Uᵀ := by
    rw [← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul]
  rw [this, Matrix.diagonal_one, Matrix.mul_one, hUUt]

lemma inv_spec {U : KM k} {d : Fin k → ℝ} (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hd : ∀ i, d i ≠ 0) :
    (U * diagonal d * Uᵀ)⁻¹ = U * diagonal (fun i => (d i)⁻¹) * Uᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  calc U * diagonal d * Uᵀ * (U * diagonal (fun i => (d i)⁻¹) * Uᵀ)
      = U * (diagonal d * (Uᵀ * U) * diagonal (fun i => (d i)⁻¹)) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      have : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℝ) := funext fun i => mul_inv_cancel₀ (hd i)
      rw [this, Matrix.diagonal_one, Matrix.mul_one, hUUt]

lemma det_spec {U : KM k} {d : Fin k → ℝ} (hUUt : U * Uᵀ = 1) :
    (U * diagonal d * Uᵀ).det = ∏ i, d i := by
  have h := congrArg Matrix.det hUUt
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  calc (U.det * ∏ i, d i) * U.det = (U.det * U.det) * ∏ i, d i := by ring
    _ = _ := by rw [h, one_mul]

lemma dot_conj (U A : KM k) (w : Fin k → ℝ) :
    (U *ᵥ w) ⬝ᵥ (A *ᵥ (U *ᵥ w)) = w ⬝ᵥ ((Uᵀ * A * U) *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec w, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]

lemma dot_conj_lin (U : KM k) (b w : Fin k → ℝ) : b ⬝ᵥ (U *ᵥ w) = (Uᵀ *ᵥ b) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma dot_diag (d w : Fin k → ℝ) : w ⬝ᵥ (diagonal d *ᵥ w) = ∑ i, d i * w i ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `E exp(−½ zᵀNz + b·z) = exp(½ bᵀ(1+N)⁻¹b − ½ log det(1+N))` for `N ⪰ 0`. -/
theorem gauss_mat {N : KM k} (hN : N.PosSemidef) (b : Fin k → ℝ) :
    ∫ z, exp (-(1 / 2) * (z ⬝ᵥ (N *ᵥ z)) + b ⬝ᵥ z) ∂gaussV (E := Fin k) 1 =
      exp (1 / 2 * (b ⬝ᵥ ((1 + N)⁻¹ *ᵥ b)) - 1 / 2 * log (1 + N).det) := by
  obtain ⟨U, d, hUtU, hUUt, hd, rfl⟩ := spec_psd hN
  have hmap := gaussV_map_lin (E := Fin k) (F := Fin k) U hUUt
  have hcont : Continuous fun z : Fin k → ℝ => exp (-(1 / 2) * (z ⬝ᵥ ((U * diagonal d * Uᵀ) *ᵥ z)) + b ⬝ᵥ z) := by
    fun_prop
  rw [← hmap, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  set c := Uᵀ *ᵥ b
  have e : ∀ w : Fin k → ℝ, exp (-(1 / 2) * ((U *ᵥ w) ⬝ᵥ ((U * diagonal d * Uᵀ) *ᵥ (U *ᵥ w))) + b ⬝ᵥ (U *ᵥ w)) =
      ∏ i, exp (-(d i / 2) * w i ^ 2 + c i * w i) := fun w => by
    rw [← Real.exp_sum, dot_conj, dot_conj_lin U b w]
    have : Uᵀ * (U * diagonal d * Uᵀ) * U = diagonal d := by
      simp only [← Matrix.mul_assoc]; rw [hUtU, Matrix.one_mul, Matrix.mul_assoc, hUtU, Matrix.mul_one]
    rw [this, dot_diag, Finset.mul_sum, dotProduct, ← Finset.sum_add_distrib]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by ring)
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (f := fun i x => exp (-(d i / 2) * x ^ 2 + c i * x))]
  have h1 : ∀ i, 0 < 1 + 2 * (d i / 2) := fun i => by linarith [hd i]
  simp_rw [fun i => (HierCode.integral_exp_quad_lin (a := d i / 2) (b := c i) (h1 i)).2]
  rw [← Real.exp_sum]
  congr 1
  rw [one_add_spec hUUt, inv_spec hUtU hUUt (fun i => (by linarith [hd i] : (0 : ℝ) < 1 + d i).ne'),
    det_spec hUUt, Real.log_prod (fun i _ => (by linarith [hd i] : (0 : ℝ) < 1 + d i).ne')]
  rw [show b ⬝ᵥ ((U * diagonal (fun i => (1 + d i)⁻¹) * Uᵀ) *ᵥ b) = c ⬝ᵥ (diagonal (fun i => (1 + d i)⁻¹) *ᵥ c) by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_conj_lin]]
  rw [dot_diag, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : 0 < 1 + d i := by linarith [hd i]
  field_simp

end GaussMat

/-! ### One level of the recursion -/

section Level

lemma quad_expand {P A : KM k} (hP : Pᵀ = P) (hA : Aᵀ = A) (y z : Fin k → ℝ) :
    (y + A *ᵥ z) ⬝ᵥ (P *ᵥ (y + A *ᵥ z)) =
      y ⬝ᵥ (P *ᵥ y) + 2 * ((A *ᵥ (P *ᵥ y)) ⬝ᵥ z) + z ⬝ᵥ ((A * P * A) *ᵥ z) := by
  have h1 : y ⬝ᵥ (P *ᵥ (A *ᵥ z)) = (A *ᵥ (P *ᵥ y)) ⬝ᵥ z := by
    rw [dot_conj_lin P y, hP, dot_conj_lin A, hA]
  have h2 : (A *ᵥ z) ⬝ᵥ (P *ᵥ y) = (A *ᵥ (P *ᵥ y)) ⬝ᵥ z := by
    rw [dotProduct_comm, dot_conj_lin A, hA]
  have h3 : (A *ᵥ z) ⬝ᵥ (P *ᵥ (A *ᵥ z)) = z ⬝ᵥ ((A * P * A) *ᵥ z) := by
    rw [dot_conj, hA]
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2, h3]
  ring

lemma symm_of_psd {S : KM k} (h : S.PosSemidef) : Sᵀ = S := by
  have := h.1; ext i j; exact psd_symm h j i

/-- The Woodbury identity in the form used by the recursion. -/
lemma woodbury {S Δ : KM k} (hS : S.PosDef) (hΔ : Δ.PosSemidef) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    S⁻¹ - ζ • (S⁻¹ * msq Δ * (1 + ζ • (msq Δ * S⁻¹ * msq Δ))⁻¹ * msq Δ * S⁻¹) = (S + ζ • Δ)⁻¹ := by
  set A := msq Δ
  set P := S⁻¹
  set M := 1 + ζ • (A * P * A)
  have hPd : P.PosDef := hS.inv
  have hA : Aᵀ = A := msq_symm Δ
  have hAPA : (A * P * A).PosSemidef := by
    have := hPd.posSemidef.conjTranspose_mul_mul_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hA] at this
  have hMpd : M.PosDef := PosDef.one.add_posSemidef (hAPA.smul hζ)
  have hMu : IsUnit M.det := (hMpd.det_pos).ne'.isUnit
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMu
  have hSP : S * P = 1 := Matrix.mul_nonsing_inv S (hS.det_pos).ne'.isUnit
  have hAA : A * A = Δ := msq_mul_self hΔ
  symm
  refine Matrix.inv_eq_right_inv ?_
  have e1 : A * M * M⁻¹ * A * P = A * A * P := by rw [Matrix.mul_assoc A M, hMM, Matrix.mul_one]
  have e2 : A * M = A + ζ • (A * A * P * A) := by
    simp only [M, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]
  rw [e2] at e1
  rw [← hAA]
  have hY : (S + ζ • (A * A)) * (P * A * M⁻¹ * A * P) = A * A * P := by
    rw [← e1, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S P, hSP, Matrix.one_mul, Matrix.add_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  calc (S + ζ • (A * A)) * (P - ζ • (P * A * M⁻¹ * A * P))
      = (S + ζ • (A * A)) * P - ζ • ((S + ζ • (A * A)) * (P * A * M⁻¹ * A * P)) := by
        rw [Matrix.mul_sub, Matrix.mul_smul]
    _ = (1 + ζ • (A * A * P)) - ζ • (A * A * P) := by rw [hY, Matrix.add_mul, hSP, Matrix.smul_mul]
    _ = 1 := by abel

/-- `det(1 + ζ A S⁻¹ A) = det(S + ζΔ)/det S`, `A = Δ^{1/2}`. -/
lemma det_level {S Δ : KM k} (hS : S.PosDef) (hΔ : Δ.PosSemidef) (ζ : ℝ) :
    (1 + ζ • (msq Δ * S⁻¹ * msq Δ)).det = (S + ζ • Δ).det / S.det := by
  have hSu : IsUnit S.det := (hS.det_pos).ne'.isUnit
  have h1 : (1 + ζ • (msq Δ * S⁻¹ * msq Δ)) = 1 + (ζ • msq Δ) * (S⁻¹ * msq Δ) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc]
  rw [h1, Matrix.det_one_add_mul_comm]
  have h2 : 1 + S⁻¹ * msq Δ * (ζ • msq Δ) = S⁻¹ * (S + ζ • Δ) := by
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul S hSu, Matrix.mul_smul, Matrix.mul_assoc, msq_mul_self hΔ,
      Matrix.mul_smul]
  rw [h2, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp

/-- **One level**: `ζ⁻¹ log E exp(ζ(−½(y+Az)ᵀS⁻¹(y+Az) + C)) = −½yᵀ(S+ζΔ)⁻¹y + C − log(det(S+ζΔ)/det S)/(2ζ)`. -/
theorem level_int {S Δ : KM k} (hS : S.PosDef) (hΔ : Δ.PosSemidef) {ζ : ℝ} (hζ : 0 < ζ) (y : Fin k → ℝ) (C : ℝ) :
    ζ⁻¹ * log (∫ z, exp (ζ * (-(1 / 2) * ((y + msq Δ *ᵥ z) ⬝ᵥ (S⁻¹ *ᵥ (y + msq Δ *ᵥ z))) + C))
        ∂gaussV (E := Fin k) 1) =
      -(1 / 2) * (y ⬝ᵥ ((S + ζ • Δ)⁻¹ *ᵥ y)) + C - log ((S + ζ • Δ).det / S.det) / (2 * ζ) := by
  set A := msq Δ
  set P := S⁻¹
  set M := 1 + ζ • (A * P * A)
  have hPd : P.PosDef := hS.inv
  have hP : Pᵀ = P := symm_of_psd hPd.posSemidef
  have hA : Aᵀ = A := msq_symm Δ
  have hAPA : (A * P * A).PosSemidef := by
    have := hPd.posSemidef.conjTranspose_mul_mul_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hA] at this
  have hN : (ζ • (A * P * A)).PosSemidef := hAPA.smul hζ.le
  set b := -ζ • (A *ᵥ (P *ᵥ y))
  have e : ∀ z : Fin k → ℝ, exp (ζ * (-(1 / 2) * ((y + A *ᵥ z) ⬝ᵥ (P *ᵥ (y + A *ᵥ z))) + C)) =
      exp (ζ * C - ζ / 2 * (y ⬝ᵥ (P *ᵥ y))) *
        exp (-(1 / 2) * (z ⬝ᵥ ((ζ • (A * P * A)) *ᵥ z)) + b ⬝ᵥ z) := fun z => by
    rw [← exp_add, quad_expand hP hA]
    congr 1
    simp only [b, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  simp_rw [e]
  rw [integral_const_mul, gauss_mat hN, ← exp_add, Real.log_exp, det_level hS hΔ, ← woodbury hS hΔ hζ.le]
  have hq : b ⬝ᵥ (M⁻¹ *ᵥ b) = ζ ^ 2 * (y ⬝ᵥ ((P * A * M⁻¹ * A * P) *ᵥ y)) := by
    have h1 : y ⬝ᵥ ((P * A * M⁻¹ * A * P) *ᵥ y) = ((A * P) *ᵥ y) ⬝ᵥ (M⁻¹ *ᵥ ((A * P) *ᵥ y)) := by
      rw [dot_conj, Matrix.transpose_mul, hA, hP]
      simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [b, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, Matrix.mulVec_mulVec]
    ring
  rw [hq, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

lemma integrable_gauss_factor (i j l : Fin k) :
    Integrable (fun x : ℝ => (if l = i then x else 1) * (if l = j then x else 1)) (gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  split_ifs with hi hj hj <;> try simp only [mul_one, one_mul]
  · simpa only [pow_two] using integrable_sq_gauss
  · exact h1
  · exact h1
  · exact integrable_const 1

lemma integral_coord_mul (i j : Fin k) :
    Integrable (fun z : Fin k → ℝ => z i * z j) (gaussV (E := Fin k) 1) ∧
    ∫ z : Fin k → ℝ, z i * z j ∂gaussV (E := Fin k) 1 = if i = j then 1 else 0 := by
  have e : ∀ z : Fin k → ℝ, z i * z j =
      ∏ l, (fun l (x : ℝ) => (if l = i then x else 1) * (if l = j then x else 1)) l (z l) := fun z => by
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i, Finset.prod_ite_eq' univ j]
    simp
  simp_rw [e]
  refine ⟨Integrable.fintype_prod (f := fun l (x : ℝ) => (if l = i then x else 1) * (if l = j then x else 1))
    fun l => integrable_gauss_factor i j l, ?_⟩
  rw [integral_fintype_prod_eq_prod (f := fun l (x : ℝ) => (if l = i then x else 1) * (if l = j then x else 1))]
  split_ifs with hij
  · subst hij
    refine Finset.prod_eq_one fun l _ => ?_
    by_cases hl : l = i
    · subst hl; simp only [ite_true]; rw [← integral_sq_gauss]; congr 1; funext x; ring
    · simp [hl]
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [ite_true, if_neg hij, mul_one]
    exact integral_id_gaussianReal

lemma integral_quad_gaussV (M : KM k) : ∫ z : Fin k → ℝ, z ⬝ᵥ (M *ᵥ z) ∂gaussV (E := Fin k) 1 = trace M := by
  have e : ∀ z : Fin k → ℝ, z ⬝ᵥ (M *ᵥ z) = ∑ i, ∑ j, M i j * (z i * z j) := fun z => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum (f := fun i (z : Fin k → ℝ) => ∑ j, M i j * (z i * z j)) univ
    fun i _ => integrable_finsetSum _ fun j _ => (integral_coord_mul i j).1.const_mul _]
  simp only [trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum (f := fun j (z : Fin k → ℝ) => M i j * (z i * z j)) univ
    fun j _ => (integral_coord_mul i j).1.const_mul _]
  simp_rw [integral_const_mul, (integral_coord_mul i _).2]
  simp

end Level

/-! ### The recursion of a quadratic leaf -/

section RecK

variable {r : ℕ}

/-- The partial field `Σ_{l ≤ r−m} (q_l − q_{l−1})^{1/2} ω_l`. -/
def Spk (q : ℕ → KM k) (r m : ℕ) (ω : Branch (Fin k → ℝ) r) : Fin k → ℝ :=
  ∑ l : Fin (r + 1), if (l : ℕ) ≤ r - m then msq (incr q l) *ᵥ ω l else 0

lemma Spk_zero (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) : Spk q r 0 ω = wq q ω := by
  unfold Spk wq incr
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [if_pos (by omega)]

lemma Spk_update (q : ℕ → KM k) {m : ℕ} (hm : m < r) (ω : Branch (Fin k → ℝ) r) (z : Fin k → ℝ) :
    Spk q r m (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z) =
      Spk q r (m + 1) ω + msq (incr q (r - m)) *ᵥ z := by
  set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
  unfold Spk
  have e : ∀ l : Fin (r + 1), (if (l : ℕ) ≤ r - m then msq (incr q l) *ᵥ Function.update ω i z l else 0) =
      (if (l : ℕ) ≤ r - (m + 1) then msq (incr q l) *ᵥ ω l else 0) +
        if l = i then msq (incr q (r - m)) *ᵥ z else 0 := by
    intro l
    by_cases hl : l = i
    · subst hl
      simp only [Function.update_self, ite_true]
      rw [if_pos le_rfl, if_neg (show ¬ (r - m ≤ r - (m + 1)) by omega)]
      simp [i]
    · have hl' : (l : ℕ) ≠ r - m := fun h => hl (Fin.ext h)
      rw [Function.update_of_ne hl, if_neg hl]
      by_cases h1 : (l : ℕ) ≤ r - m
      · rw [if_pos h1, if_pos (by omega), add_zero]
      · rw [if_neg h1, if_neg (by omega), add_zero]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ i]
  simp

lemma Spk_root (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) : Spk q r r ω = msq (q 0) *ᵥ ω 0 := by
  unfold Spk
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp [incr, prevM]
  · intro l _ hl
    rw [if_neg]; intro h; exact hl (Fin.ext (by simp at h ⊢; omega))
  · simp

/-- `S_j = (λH)⁻¹ + Q − q_r + Σ_{i=j}^r ζ_i(q_i − q_{i−1})`; `S_j = P_{j−1}⁻¹` in the paper. -/
def SS (lam : ℝ) (H Q : KM k) (q : ℕ → KM k) (r j : ℕ) : KM k :=
  (lam • H)⁻¹ + (Q - q r) + ∑ i ∈ Icc j r, zt r i • incr q i

lemma SS_step (lam : ℝ) (H Q : KM k) (q : ℕ → KM k) {j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) :
    SS lam H Q q r j = SS lam H Q q r (j + 1) + zt r j • incr q j := by
  unfold SS
  have hI : Icc j r = insert j (Icc (j + 1) r) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp)]
  abel

lemma SS_last (lam : ℝ) (H Q : KM k) (q : ℕ → KM k) : SS lam H Q q r (r + 1) = (lam • H)⁻¹ + (1 : ℝ) • (Q - q r) := by
  unfold SS
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero, one_smul]

lemma lamH_pd {lam : ℝ} (hlam : 0 < lam) {H : KM k} (hH : H.PosDef) : ((lam • H)⁻¹).PosDef :=
  (hH.smul hlam).inv

lemma SS_pd {lam : ℝ} (hlam : 0 < lam) {H Q : KM k} (hH : H.PosDef) {q : ℕ → KM k} (hq : MonoT r q)
    (hQ : (Q - q r).PosSemidef) (j : ℕ) : (SS lam H Q q r j).PosDef := by
  unfold SS
  refine ((lamH_pd hlam hH).add_posSemidef hQ).add_posSemidef ?_
  refine Finset.sum_induction _ (fun A : KM k => A.PosSemidef) (fun A B hA hB => hA.add hB) PosSemidef.zero fun i hi => ?_
  exact (incr_psd hq (Finset.mem_Icc.1 hi).2).smul (zt_nonneg r i)

/-- The constants of the recursion. -/
def Ck (lam : ℝ) (H Q : KM k) (q : ℕ → KM k) (r m : ℕ) : ℝ :=
  -(1 / 2) * log ((SS lam H Q q r (r + 1)).det / ((lam • H)⁻¹).det) -
    ∑ j ∈ Ioc (r - m) r, log ((SS lam H Q q r j).det / (SS lam H Q q r (j + 1)).det) / (2 * zt r j)

lemma Ck_succ (lam : ℝ) (H Q : KM k) (q : ℕ → KM k) {m : ℕ} (hm : m < r) :
    Ck lam H Q q r (m + 1) = Ck lam H Q q r m -
      log ((SS lam H Q q r (r - m)).det / (SS lam H Q q r (r - m + 1)).det) / (2 * zt r (r - m)) := by
  unfold Ck
  have hI : Ioc (r - (m + 1)) r = insert (r - m) (Ioc (r - m) r) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp)]
  ring

/-- The leaf of `𝖳_in^Q` for `u(y) = ½yᵀHy`. -/
def Lk (lam : ℝ) (H Q : KM k) (q : ℕ → KM k) (r : ℕ) : Branch (Fin k → ℝ) r → ℝ :=
  lfE (gaussV (E := Fin k) 1) fun ω ξ => -lam * quadU H (wq q ω + msq (Q - q r) *ᵥ ξ)

lemma Lk_eq {lam : ℝ} (hlam : 0 < lam) {H Q : KM k} (hH : H.PosDef) {q : ℕ → KM k} (hq : MonoT r q)
    (hQ : (Q - q r).PosSemidef) (ω : Branch (Fin k → ℝ) r) :
    Lk lam H Q q r ω = -(1 / 2) * (wq q ω ⬝ᵥ ((SS lam H Q q r (r + 1))⁻¹ *ᵥ wq q ω)) + Ck lam H Q q r 0 := by
  have hS := lamH_pd hlam hH
  have hinv : ((lam • H)⁻¹)⁻¹ = lam • H :=
    Matrix.nonsing_inv_nonsing_inv _ ((hH.smul hlam).det_pos).ne'.isUnit
  have e : ∀ ξ : Fin k → ℝ, -lam * quadU H (wq q ω + msq (Q - q r) *ᵥ ξ) =
      1 * (-(1 / 2) * ((wq q ω + msq (Q - q r) *ᵥ ξ) ⬝ᵥ (((lam • H)⁻¹)⁻¹ *ᵥ (wq q ω + msq (Q - q r) *ᵥ ξ))) + 0) :=
    fun ξ => by
      rw [hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadU]; ring
  unfold Lk lfE
  simp_rw [e]
  have := level_int hS hQ one_pos (wq q ω) 0
  rw [inv_one, one_mul] at this
  rw [this, SS_last]
  unfold Ck
  rw [Nat.sub_zero, Finset.Ioc_self, Finset.sum_empty, SS_last]
  ring

/-- **The recursion of a quadratic leaf** (matrix case). -/
theorem xrec_quadK {lam : ℝ} (hlam : 0 < lam) {H Q : KM k} (hH : H.PosDef) {q : ℕ → KM k} (hq : MonoT r q)
    (hQ : (Q - q r).PosSemidef) :
    ∀ m ≤ r, ∀ ω, Xrec (gK k) (Lk lam H Q q r) m ω =
      -(1 / 2) * (Spk q r m ω ⬝ᵥ ((SS lam H Q q r (r - m + 1))⁻¹ *ᵥ Spk q r m ω)) + Ck lam H Q q r m
  | 0, _, ω => by
      show Lk lam H Q q r ω = _
      rw [Lk_eq hlam hH hq hQ ω, Spk_zero, Nat.sub_zero]
  | m + 1, hm, ω => by
      have ih := xrec_quadK hlam hH hq hQ m (by omega)
      set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      have hζ : 0 < zt r (r - m) := zt_pos (by omega)
      show (zt r (r - m))⁻¹ * log (∫ z, exp (zt r (r - m) *
        Xrec (gK k) (Lk lam H Q q r) m (Function.update ω i z)) ∂gK k (r - m)) = _
      have e : ∀ z, Xrec (gK k) (Lk lam H Q q r) m (Function.update ω i z) =
          -(1 / 2) * ((Spk q r (m + 1) ω + msq (incr q (r - m)) *ᵥ z) ⬝ᵥ
            ((SS lam H Q q r (r - m + 1))⁻¹ *ᵥ (Spk q r (m + 1) ω + msq (incr q (r - m)) *ᵥ z))) +
            Ck lam H Q q r m :=
        fun z => by rw [ih, Spk_update q (by omega) ω z]
      simp_rw [e]
      rw [level_int (SS_pd hlam hH hq hQ _) (incr_psd hq (by omega)) hζ, Ck_succ lam H Q q (by omega),
        ← SS_step lam H Q q (by omega) (by omega), show r - (m + 1) + 1 = r - m by omega]
      ring

lemma integrable_quad_gaussV (M : KM k) :
    Integrable (fun z : Fin k → ℝ => z ⬝ᵥ (M *ᵥ z)) (gaussV (E := Fin k) 1) := by
  have e : (fun z : Fin k → ℝ => z ⬝ᵥ (M *ᵥ z)) = fun z => ∑ i, ∑ j, M i j * (z i * z j) := funext fun z => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (integral_coord_mul i j).1.const_mul _

lemma integral_rootK {g : (Fin k → ℝ) → ℝ} (hg : Continuous g) :
    ∫ ω, g (ω 0) ∂brLaw (gK k) r = ∫ z, g z ∂gaussV (E := Fin k) 1 := by
  have h := measurePreserving_eval (fun i : Fin (r + 1) => gK k i) 0
  have hm : (brLaw (gK k) r).map (fun ω => ω 0) = gaussV (E := Fin k) 1 := h.map_eq
  rw [← hm]
  exact (integral_map (μ := brLaw (gK k) r) (φ := fun ω : Branch (Fin k → ℝ) r => ω 0)
    (f := g) (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable).symm

/-- **`𝖳_in^Q` at fixed depth** for `u(y) = ½yᵀHy`, the recursion form. -/
theorem tinStepK_rec {lam : ℝ} (hlam : 0 < lam) {H Q : KM k} (hH : H.PosDef) {q : ℕ → KM k} (hq : MonoT r q)
    (hQ : (Q - q r).PosSemidef) :
    TinStep lam (quadU H) Q r q =
      lam⁻¹ * (1 / 2 * trace ((SS lam H Q q r 1)⁻¹ * q 0) - Ck lam H Q q r r) := by
  set A := msq (q 0)
  set P := (SS lam H Q q r 1)⁻¹
  have hA : Aᵀ = A := msq_symm _
  have hc : casc (gK k) (Lk lam H Q q r) = -(1 / 2) * trace (P * q 0) + Ck lam H Q q r r := by
    unfold casc
    have e : ∀ ω, Xrec (gK k) (Lk lam H Q q r) r ω =
        (fun z => -(1 / 2) * (z ⬝ᵥ ((A * P * A) *ᵥ z)) + Ck lam H Q q r r) (ω 0) := fun ω => by
      rw [xrec_quadK hlam hH hq hQ r le_rfl ω, Spk_root, Nat.sub_self, zero_add]
      simp only
      rw [dot_conj, hA]
    have hgc : Continuous fun z : Fin k → ℝ => -(1 / 2) * (z ⬝ᵥ ((A * P * A) *ᵥ z)) + Ck lam H Q q r r := by
      fun_prop
    rw [integral_congr_ae (Eventually.of_forall e), integral_rootK (r := r) hgc]
    rw [integral_add ((integrable_quad_gaussV _).const_mul _) (integrable_const _), integral_const_mul,
      integral_quad_gaussV, integral_const, probReal_univ, one_smul]
    congr 2
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, msq_mul_self hq.zero]
  show -lam⁻¹ * casc (gK k) (Lk lam H Q q r) = _
  rw [hc]; ring

end RecK

/-! ### Step paths -/

section StepK

variable {r : ℕ}

lemma zt_le_one {j : ℕ} (hj : j ≤ r + 1) : zt r j ≤ 1 := by
  rw [← zt_last r]; unfold zt
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (dl_pos r).le

/-- `∫_s^1 g(⌊x(r+1)⌋) dx` for `s` in the cell `j`. -/
lemma integral_floor_from (g : ℕ → ℝ) {j : ℕ} (hj : j ≤ r) {s : ℝ} (hs : s ∈ Set.Icc (zt r j) (zt r (j + 1))) :
    ∫ x in s..1, g ⌊x * (r + 1)⌋₊ = (zt r (j + 1) - s) * g j + dl r * ∑ i ∈ Ioc j r, g i := by
  have hii : IntervalIntegrable (fun x : ℝ => g ⌊x * (r + 1)⌋₊) volume 0 1 := ii_floor g r
  have h0s : 0 ≤ s := le_trans (zt_nonneg r j) hs.1
  have hz1 : zt r (j + 1) ≤ 1 := zt_le_one (by omega)
  have hs1 : s ≤ 1 := hs.2.trans hz1
  have hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      IntervalIntegrable (fun x : ℝ => g ⌊x * (r + 1)⌋₊) volume a b := fun a b ha ha1 hb hb1 =>
    hii.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨ha, ha1⟩)) (Set.mem_uIcc.2 (Or.inl ⟨hb, hb1⟩)))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := zt r (j + 1))
    (hsub _ _ h0s hs1 (zt_nonneg r _) hz1) (hsub _ _ (zt_nonneg r _) hz1 zero_le_one le_rfl)]
  congr 1
  · rw [intervalIntegral.integral_of_le hs.2, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => g j) (fun x hx => by
        rw [floor_piece ⟨lt_of_le_of_lt hs.1 hx.1, hx.2⟩]),
      setIntegral_const, Real.volume_real_Ioo_of_le hs.2, smul_eq_mul]
  · have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun x : ℝ => g ⌊x * (r + 1)⌋₊) (a := fun i => zt r (j + 1 + i)) (n := r - j)
      fun i _ => ii_piece g r (j + 1 + i)
    rw [show j + 1 + (r - j) = r + 1 by omega, zt_last, add_zero] at hsum
    rw [← hsum]
    simp_rw [show ∀ i, j + 1 + (i + 1) = j + 1 + i + 1 by intro i; ring, integral_piece g r, ← Finset.mul_sum]
    congr 1
    rw [show Ioc j r = Finset.map (addLeftEmbedding (j + 1)) (range (r - j)) by
      ext i; simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
      constructor
      · intro h; exact ⟨i - (j + 1), by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega, Finset.sum_map]
    rfl

/-- Summation by parts: `Σ_{i=j+1}^r ζ_i(q_i − q_{i−1}) + ζ_{j+1}q_j + δΣ_{i=j+1}^r q_i = q_r`. -/
lemma abelK (q : ℕ → KM k) : ∀ d j : ℕ, j + d = r →
    ∑ i ∈ Icc (j + 1) r, zt r i • incr q i + zt r (j + 1) • q j + dl r • ∑ i ∈ Ioc j r, q i = q r
  | 0, j, h => by
      obtain rfl : j = r := by omega
      rw [Finset.Icc_eq_empty (by omega), Finset.Ioc_self, Finset.sum_empty, Finset.sum_empty, smul_zero, zt_last,
        one_smul, zero_add, add_zero]
  | d + 1, j, h => by
      have ih := abelK q d (j + 1) (by omega)
      rw [show Icc (j + 1) r = insert (j + 1) (Icc (j + 1 + 1) r) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), show Ioc j r = insert (j + 1) (Ioc (j + 1) r) by
          ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hz : zt r (j + 1 + 1) = zt r (j + 1) + dl r := by linarith [zt_succ_sub r (j + 1)]
      rw [hz] at ih
      have hi : incr q (j + 1) = q (j + 1) - q j := by simp [incr, prevM]
      rw [hi, ← ih, smul_sub, smul_add, add_smul]
      abel

lemma floor_eq_of_cell {j : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (zt r j) (zt r (j + 1))) : ⌊s * (r + 1)⌋₊ = j := by
  have hN : (0 : ℝ) < r + 1 := by positivity
  have e : ∀ i : ℕ, zt r i * (r + 1) = i := fun i => by simp only [zt, dl]; field_simp
  have h1 := mul_le_mul_of_nonneg_right hs.1 hN.le
  have h2 := mul_lt_mul_of_pos_right hs.2 hN
  rw [e] at h1 h2
  rw [Nat.floor_eq_iff (by linarith [zt_nonneg r j])]
  push_cast at h2 ⊢
  exact ⟨h1, h2⟩

/-- On the cell `j`, `Σ_B(s) = S_{j+1}` for the step path. -/
lemma sigB_stp (lam : ℝ) (H Q : KM k) (q : ℕ → KM k) {j : ℕ} (hj : j ≤ r) {s : ℝ}
    (hs : s ∈ Set.Ico (zt r j) (zt r (j + 1))) :
    SigB lam H Q (stp r q) s = SS lam H Q q r (j + 1) := by
  have hst : stp r q s = q j := by simp only [stp]; rw [floor_eq_of_cell hs]
  have hint : (Matrix.of fun a b => ∫ x in s..1, stp r q x a b) =
      (zt r (j + 1) - s) • q j + dl r • ∑ i ∈ Ioc j r, q i := by
    ext a b
    simp only [Matrix.of_apply, stp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    exact integral_floor_from (fun l => q l a b) hj ⟨hs.1, hs.2.le⟩
  unfold SigB SS
  rw [hst, hint, ← abelK (r := r) q (r - j) j (by omega)]
  module

/-- The right side of `eq:tinquad_k`. -/
def RHSk (lam : ℝ) (H Q : KM k) (B : ℝ → KM k) : ℝ :=
  1 / (2 * lam) * (trace ((SigB lam H Q B 0)⁻¹ * B 0) +
    log ((SigB lam H Q B 0).det / ((lam • H)⁻¹).det) +
    ∫ s in (0 : ℝ)..1, 1 / s ^ 2 * log ((SigB lam H Q B 0).det / (SigB lam H Q B s).det))

lemma piece_inv_sq {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : ℝ → ℝ} (hf : ∀ s ∈ Set.Ioo a b, f s = c * (1 / s ^ 2)) :
    IntervalIntegrable f volume a b ∧ ∫ s in a..b, f s = c * (1 / a - 1 / b) := by
  have hc : ContinuousOn (fun s : ℝ => c * (1 / s ^ 2)) (Set.Icc a b) :=
    continuousOn_const.mul (continuousOn_const.div (continuousOn_pow 2) fun s hs => by
      have : 0 < s := ha.trans_le hs.1
      exact (pow_pos this 2).ne')
  have hi : IntervalIntegrable (fun s : ℝ => c * (1 / s ^ 2)) volume a b := hc.intervalIntegrable_of_Icc hab
  have hfi : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hi ⊢
    exact hi.congr_fun (fun s hs => (hf s hs).symm) measurableSet_Ioo
  refine ⟨hfi, ?_⟩
  have e : ∫ s in a..b, f s = ∫ s in a..b, c * (1 / s ^ 2) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hf
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -c / s)]
  · field_simp; ring
  · intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hs0 : s ≠ 0 := (ha.trans_le hs.1).ne'
    have := (hasDerivAt_inv hs0).const_mul (-c)
    convert this using 1
    · funext x; simp [div_eq_mul_inv]
    · field_simp
  · exact hi

lemma piece_zero {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ∀ s ∈ Set.Ioo a b, f s = 0) :
    IntervalIntegrable f volume a b ∧ ∫ s in a..b, f s = 0 := by
  have hfi : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact (integrableOn_zero).congr_fun (fun s hs => (hf s hs).symm) measurableSet_Ioo
  refine ⟨hfi, ?_⟩
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo hf]
  simp

/-- Summation by parts for the integral term. -/
lemma sbp (a φ : ℕ → ℝ) : ∀ n : ℕ,
    ∑ j ∈ range n, (a (j + 1) - a (j + 2)) * (φ 1 - φ (j + 2)) =
      ∑ j ∈ range n, a (j + 1) * (φ (j + 1) - φ (j + 2)) - a (n + 1) * (φ 1 - φ (n + 1))
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, sbp a φ n]
      ring

/-- **`eq:tinquad_k` for step paths**, exact at every depth. -/
theorem tinStepK_formula {lam : ℝ} (hlam : 0 < lam) {H Q : KM k} (hH : H.PosDef) {q : ℕ → KM k}
    (hq : MonoT r q) (hQ : (Q - q r).PosSemidef) :
    TinStep lam (quadU H) Q r q = RHSk lam H Q (stp r q) := by
  rw [tinStepK_rec hlam hH hq hQ]
  have hz0 : zt r 0 = 0 := by simp [zt]
  have h0 : SigB lam H Q (stp r q) 0 = SS lam H Q q r 1 :=
    sigB_stp lam H Q q (j := 0) (Nat.zero_le r) ⟨by rw [hz0], by rw [zero_add]; exact zt_pos one_pos⟩
  have hB0 : stp r q 0 = q 0 := by simp [stp]
  set φ : ℕ → ℝ := fun j => log (SS lam H Q q r j).det
  have hd : ∀ j, 0 < (SS lam H Q q r j).det := fun j => (SS_pd hlam hH hq hQ j).det_pos
  have hdinf : 0 < ((lam • H)⁻¹).det := (lamH_pd hlam hH).det_pos
  set f : ℝ → ℝ := fun s => 1 / s ^ 2 * log ((SigB lam H Q (stp r q) 0).det / (SigB lam H Q (stp r q) s).det)
  set val : ℕ → ℝ := fun i => (φ 1 - φ (i + 1)) * (1 / zt r i - 1 / zt r (i + 1))
  have hpiece : ∀ i < r + 1, IntervalIntegrable f volume (zt r i) (zt r (i + 1)) ∧
      ∫ s in zt r i..zt r (i + 1), f s = val i := fun i hi => by
    have hf : ∀ s ∈ Set.Ioo (zt r i) (zt r (i + 1)), f s = (φ 1 - φ (i + 1)) * (1 / s ^ 2) := fun s hs => by
      simp only [f, φ]
      rw [h0, sigB_stp lam H Q q (by omega : i ≤ r) ⟨hs.1.le, hs.2⟩, Real.log_div (hd 1).ne' (hd _).ne']
      ring
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have := piece_zero (zt_le_succ r 0) (f := f) fun s hs => by rw [hf s hs]; simp
      refine ⟨this.1, ?_⟩; rw [this.2]; simp [val]
    · exact piece_inv_sq (zt_pos hi0) (zt_le_succ r i) hf
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := fun i => zt r i)
    (n := r + 1) fun i hi => (hpiece i hi).1
  rw [hz0, zt_last] at hsum
  have hI : ∫ s in (0 : ℝ)..1, f s = ∑ j ∈ range r, (1 / zt r (j + 1) - 1 / zt r (j + 2)) * (φ 1 - φ (j + 2)) := by
    rw [← hsum, Finset.sum_congr rfl fun i hi => (hpiece i (Finset.mem_range.1 hi)).2, Finset.sum_range_succ']
    simp only [sub_self, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hS := sbp (fun j => 1 / zt r j) φ r
  simp only [zt_last, div_one] at hS
  unfold RHSk
  rw [show (∫ s in (0 : ℝ)..1, 1 / s ^ 2 * log ((SigB lam H Q (stp r q) 0).det / (SigB lam H Q (stp r q) s).det)) =
    _ from hI, hS, hB0, h0]
  unfold Ck
  rw [Nat.sub_self, show Ioc 0 r = Icc 1 r by ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega,
    sum_Icc_one, Real.log_div (hd _).ne' hdinf.ne', Real.log_div (hd _).ne' hdinf.ne']
  have e : ∀ j ∈ range r, log ((SS lam H Q q r (j + 1)).det / (SS lam H Q q r (j + 1 + 1)).det) / (2 * zt r (j + 1)) =
      1 / 2 * (1 / zt r (j + 1) * (φ (j + 1) - φ (j + 2))) := fun j _ => by
    rw [Real.log_div (hd _).ne' (hd _).ne']; simp only [φ]; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  simp only [φ]
  field_simp
  ring

end StepK

/-! ### Estimates for `log det` -/

section LogDet

lemma trace_spec {U : KM k} {d : Fin k → ℝ} (hUtU : Uᵀ * U = 1) : trace (U * diagonal d * Uᵀ) = ∑ i, d i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, Matrix.trace_diagonal]

/-- `0 ≤ log det(1 + M) ≤ tr M` for `M ⪰ 0`. -/
lemma logdet_one_add {M : KM k} (hM : M.PosSemidef) :
    0 ≤ log (1 + M).det ∧ log (1 + M).det ≤ trace M := by
  obtain ⟨U, d, hUtU, hUUt, hd, rfl⟩ := spec_psd hM
  rw [one_add_spec hUUt, det_spec hUUt, trace_spec hUtU,
    Real.log_prod (fun i _ => (by linarith [hd i] : (0 : ℝ) < 1 + d i).ne')]
  refine ⟨Finset.sum_nonneg fun i _ => Real.log_nonneg (by linarith [hd i]), Finset.sum_le_sum fun i _ => ?_⟩
  have := Real.log_le_sub_one_of_pos (by linarith [hd i] : (0 : ℝ) < 1 + d i)
  linarith

/-- `xᵀS⁻¹x ≤ xᵀS₀⁻¹x` for `S ⪰ S₀ ≻ 0`. -/
lemma quad_inv_le {S S0 : KM k} (hS : S.PosDef) (hS0 : S0.PosDef) (hle : (S - S0).PosSemidef) (x : Fin k → ℝ) :
    x ⬝ᵥ (S⁻¹ *ᵥ x) ≤ x ⬝ᵥ (S0⁻¹ *ᵥ x) := by
  have hSu : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (hS.det_pos).ne'.isUnit
  have hS0u : S0 * S0⁻¹ = 1 := Matrix.mul_nonsing_inv S0 (hS0.det_pos).ne'.isUnit
  have hS0s : S0ᵀ = S0 := symm_of_psd hS0.posSemidef
  have hS0is : (S0⁻¹)ᵀ = S0⁻¹ := symm_of_psd hS0.inv.posSemidef
  have hSis : (S⁻¹)ᵀ = S⁻¹ := symm_of_psd hS.inv.posSemidef
  set y := S⁻¹ *ᵥ x
  set y0 := S0⁻¹ *ᵥ x
  -- `0 ≤ (y − y₀)ᵀS₀(y − y₀)` and `0 ≤ yᵀ(S − S₀)y`
  have h1 := hS0.posSemidef.dotProduct_mulVec_nonneg (y - y0)
  have h2 := hle.dotProduct_mulVec_nonneg y
  simp only [star_trivial] at h1 h2
  have hxy : S *ᵥ y = x := by simp only [y, Matrix.mulVec_mulVec, hSu, Matrix.one_mulVec]
  have hxy0 : S0 *ᵥ y0 = x := by simp only [y0, Matrix.mulVec_mulVec, hS0u, Matrix.one_mulVec]
  have e1 : (y - y0) ⬝ᵥ (S0 *ᵥ (y - y0)) = y ⬝ᵥ (S0 *ᵥ y) - 2 * (y ⬝ᵥ x) + y0 ⬝ᵥ x := by
    rw [Matrix.mulVec_sub, hxy0, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have : y0 ⬝ᵥ (S0 *ᵥ y) = y ⬝ᵥ x := by
      rw [dot_conj_lin S0 y0 y, hS0s, hxy0, dotProduct_comm]
    rw [this]; ring
  have e2 : y ⬝ᵥ ((S - S0) *ᵥ y) = y ⬝ᵥ x - y ⬝ᵥ (S0 *ᵥ y) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hxy]
  have e3 : x ⬝ᵥ y = y ⬝ᵥ x := dotProduct_comm _ _
  have e4 : x ⬝ᵥ y0 = y0 ⬝ᵥ x := dotProduct_comm _ _
  show x ⬝ᵥ y ≤ x ⬝ᵥ y0
  linarith

/-- `tr(A S⁻¹ A) ≤ tr(A S₀⁻¹ A)` for `S ⪰ S₀ ≻ 0` and symmetric `A`. -/
lemma trace_conj_inv_le {S S0 A : KM k} (hS : S.PosDef) (hS0 : S0.PosDef) (hle : (S - S0).PosSemidef)
    (hA : Aᵀ = A) : trace (A * S⁻¹ * A) ≤ trace (A * S0⁻¹ * A) := by
  have e : ∀ M : KM k, trace (A * M * A) = ∑ i, (A *ᵥ Pi.single i 1) ⬝ᵥ (M *ᵥ (A *ᵥ Pi.single i 1)) := fun M => by
    simp only [trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dot_conj, hA]
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [e, e]
  exact Finset.sum_le_sum fun i _ => quad_inv_le hS hS0 hle _

lemma trace_mul_le_psd (H : KM k) {E : KM k} (hE : E.PosSemidef) : trace (H * E) ≤ (∑ i, ∑ j, |H i j|) * trK E := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h1 : |E j i| ≤ trK E := (psd_abs_le hE j i).trans (by
    linarith [diag_le_tr hE i, diag_le_tr hE j])
  calc H i j * E j i ≤ |H i j * E j i| := le_abs_self _
    _ = |H i j| * |E j i| := abs_mul _ _
    _ ≤ |H i j| * trK E := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- The constant `c_H = λ Σ|H_ij|`. -/
def cH (lam : ℝ) (H : KM k) : ℝ := lam * ∑ i, ∑ j, |H i j|

/-- **`log det` increments**: for `S ⪰ (λH)⁻¹` and `E ⪰ 0`, `0 ≤ log det(S+E) − log det S ≤ c_H tr E`. -/
lemma logdet_incr {lam : ℝ} (hlam : 0 < lam) {H : KM k} (hH : H.PosDef) {S E : KM k} (hS : S.PosDef)
    (hle : (S - (lam • H)⁻¹).PosSemidef) (hE : E.PosSemidef) :
    0 ≤ log (S + E).det - log S.det ∧ log (S + E).det - log S.det ≤ cH lam H * trK E := by
  set A := msq E
  have hA : Aᵀ = A := msq_symm E
  have hAA : A * A = E := msq_mul_self hE
  have hSu : IsUnit S.det := (hS.det_pos).ne'.isUnit
  have hM : (A * S⁻¹ * A).PosSemidef := by
    have := hS.inv.posSemidef.conjTranspose_mul_mul_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hA] at this
  have hdet : (S + E).det = S.det * (1 + A * S⁻¹ * A).det := by
    have h1 : S + E = S * (1 + S⁻¹ * A * A) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hSu,
        Matrix.one_mul, hAA]
    rw [h1, Matrix.det_mul, Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc]
  have hpos : 0 < (1 + A * S⁻¹ * A).det := (PosDef.one.add_posSemidef hM).det_pos
  rw [hdet, Real.log_mul (hS.det_pos).ne' hpos.ne', add_sub_cancel_left]
  obtain ⟨h0, h1⟩ := logdet_one_add hM
  refine ⟨h0, h1.trans ?_⟩
  have hS0 := lamH_pd hlam hH
  have h2 := trace_conj_inv_le hS hS0 hle hA
  have hinv : ((lam • H)⁻¹)⁻¹ = lam • H :=
    Matrix.nonsing_inv_nonsing_inv _ ((hH.smul hlam).det_pos).ne'.isUnit
  rw [hinv] at h2
  refine h2.trans ?_
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hAA, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, cH, mul_assoc]
  exact mul_le_mul_of_nonneg_left (trace_mul_le_psd H hE) hlam.le

end LogDet

/-! ### Matrix integrals -/

section MatInt

/-- The entrywise integral `∫_a^b M`. -/
def IM (a b : ℝ) (M : ℝ → KM k) : KM k := Matrix.of fun i j => ∫ x in a..b, M x i j

lemma SigB_eq (lam : ℝ) (H Q : KM k) (B : ℝ → KM k) (s : ℝ) :
    SigB lam H Q B s = (lam • H)⁻¹ + Q - s • B s - IM s 1 B := rfl

lemma integral_nonneg_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) :
    0 ≤ ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo h

lemma integral_mono_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (h : ∀ x ∈ Set.Ioo a b, f x ≤ g x) :
    ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  have := integral_nonneg_Ioo hab fun x hx => sub_nonneg.2 (h x hx)
  rw [intervalIntegral.integral_sub hg hf] at this
  linarith

/-- Entrywise integrability on `[a,b]`. -/
def EII (M : ℝ → KM k) (a b : ℝ) : Prop := ∀ i j, IntervalIntegrable (fun x => M x i j) volume a b

lemma IM_sub {M N : ℝ → KM k} {a b : ℝ} (hM : EII M a b) (hN : EII N a b) :
    IM a b (fun x => M x - N x) = IM a b M - IM a b N := by
  ext i j; simp only [IM, Matrix.of_apply, Matrix.sub_apply]
  exact intervalIntegral.integral_sub (hM i j) (hN i j)

lemma IM_const (a b : ℝ) (C : KM k) : IM a b (fun _ => C) = (b - a) • C := by
  ext i j; simp [IM]

lemma trK_IM {M : ℝ → KM k} {a b : ℝ} (hM : EII M a b) : trK (IM a b M) = ∫ x in a..b, trK (M x) := by
  simp only [trK, IM, Matrix.of_apply]
  exact (intervalIntegral.integral_finsetSum fun i _ => hM i i).symm

lemma IM_psd {M : ℝ → KM k} {a b : ℝ} (hab : a ≤ b) (hM : EII M a b)
    (hp : ∀ x ∈ Set.Ioo a b, (M x).PosSemidef) : (IM a b M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp only [IM, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => psd_symm (hp x hx) j i
  · have hrow : ∀ i, IntervalIntegrable (fun x => ∑ j, M x i j * v j) volume a b := fun i => by
      have := IntervalIntegrable.sum univ (fun j _ => (hM i j).mul_const (v j))
      convert this using 1; funext x; simp [Finset.sum_apply]
    have e : star v ⬝ᵥ (IM a b M *ᵥ v) = ∫ x in a..b, star v ⬝ᵥ (M x *ᵥ v) := by
      simp only [dotProduct, mulVec, IM, Matrix.of_apply, star_trivial]
      rw [intervalIntegral.integral_finsetSum (f := fun i x => v i * ∑ j, M x i j * v j)
        fun i _ => (hrow i).const_mul (v i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
        (f := fun j x => M x i j * v j) fun j _ => (hM i j).mul_const _]
      simp_rw [intervalIntegral.integral_mul_const]
    rw [e]
    exact integral_nonneg_Ioo hab fun x hx => (hp x hx).dotProduct_mulVec_nonneg v

end MatInt

/-! ### Paths -/

section PathK

variable {B B' : ℝ → KM k} {T T' : ℝ}

lemma WPath.eii (hB : WPath B T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : EII B a b := fun i j => by
  have h := hB.bil_intg (Pi.single i 1) (Pi.single j 1)
  have e : (fun s => (Pi.single i 1 : Fin k → ℝ) ⬝ᵥ (B s *ᵥ Pi.single j 1)) = fun s => B s i j := by
    funext s; simp [dotProduct, mulVec, Pi.single_apply]
  rw [e] at h
  exact h.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨ha, hab.trans hb⟩))
    (Set.mem_uIcc.2 (Or.inl ⟨ha.trans hab, hb⟩)))

lemma eii_const (C : KM k) (a b : ℝ) : EII (fun _ => C) a b := fun _ _ => intervalIntegrable_const

lemma eii_sub {M N : ℝ → KM k} {a b : ℝ} (hM : EII M a b) (hN : EII N a b) : EII (fun x => M x - N x) a b :=
  fun i j => by simpa only [Matrix.sub_apply] using (hM i j).sub (hN i j)

lemma eii_trK {M : ℝ → KM k} {a b : ℝ} (hM : EII M a b) : IntervalIntegrable (fun x => trK (M x)) volume a b := by
  have := IntervalIntegrable.sum univ (fun i _ => hM i i)
  convert this using 1; funext x; simp [trK, Finset.sum_apply]

lemma trK_smul (c : ℝ) (A : KM k) : trK (c • A) = c * trK A := by
  simp [trK, Finset.mul_sum]

lemma trK_add (A A' : KM k) : trK (A + A') = trK A + trK A' := by
  simp [trK, Finset.sum_add_distrib]

/-- `Σ_B(s) − (λH)⁻¹ = s(Q − B(s)) + ∫_s^1 (Q − B) ⪰ 0`. -/
lemma sig_psd (lam : ℝ) (H : KM k) {Q : KM k} (hB : B ∈ QLe Q) (hT : WPath B T) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : (SigB lam H Q B s - (lam • H)⁻¹).PosSemidef := by
  have hE := hT.eii hs.1 hs.2.le le_rfl
  have e : SigB lam H Q B s - (lam • H)⁻¹ = s • (Q - B s) + IM s 1 (fun x => Q - B x) := by
    rw [IM_sub (eii_const Q s 1) hE, IM_const, SigB_eq]
    module
  rw [e]
  refine ((hB.2 s hs).smul hs.1).add (IM_psd hs.2.le (eii_sub (eii_const Q s 1) hE) fun x hx => hB.2 x
    ⟨hs.1.trans hx.1.le, hx.2⟩)

/-- `Σ_{B'}(s) − Σ_B(s) = s(B(s) − B'(s)) + ∫_s^1 (B − B')` for `B' ⪯ B`. -/
lemma sig_order (lam : ℝ) (H Q : KM k) (hT : WPath B T) (hT' : WPath B' T')
    (hle : ∀ x ∈ Set.Ico (0 : ℝ) 1, (B x - B' x).PosSemidef) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    (SigB lam H Q B' s - SigB lam H Q B s).PosSemidef ∧
      trK (SigB lam H Q B' s - SigB lam H Q B s) ≤
        trK (B s - B' s) + ∫ x in (0 : ℝ)..1, trK (B x - B' x) := by
  have hE := hT.eii hs.1 hs.2.le le_rfl
  have hE' := hT'.eii hs.1 hs.2.le le_rfl
  have e : SigB lam H Q B' s - SigB lam H Q B s = s • (B s - B' s) + IM s 1 (fun x => B x - B' x) := by
    rw [IM_sub hE hE', SigB_eq, SigB_eq]
    module
  have hP : (IM s 1 (fun x => B x - B' x)).PosSemidef :=
    IM_psd hs.2.le (eii_sub hE hE') fun x hx => hle x ⟨hs.1.trans hx.1.le, hx.2⟩
  rw [e]
  refine ⟨((hle s hs).smul hs.1).add hP, ?_⟩
  rw [trK_add, trK_smul, trK_IM (eii_sub hE hE')]
  have h1 : s * trK (B s - B' s) ≤ trK (B s - B' s) := by
    have := trK_nonneg (hle s hs)
    nlinarith [hs.2]
  have hii : IntervalIntegrable (fun x => trK (B x - B' x)) volume 0 1 :=
    eii_trK (eii_sub (hT.eii le_rfl zero_le_one le_rfl) (hT'.eii le_rfl zero_le_one le_rfl))
  have h2 : ∫ x in s..1, trK (B x - B' x) ≤ ∫ x in (0 : ℝ)..1, trK (B x - B' x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
      (hii.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.mem_uIcc.2 (Or.inl ⟨hs.1, hs.2.le⟩))))
      (hii.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hs.1, hs.2.le⟩)) Set.right_mem_uIcc))]
    have := integral_nonneg_Ioo hs.1 fun x hx => trK_nonneg (hle x ⟨hx.1.le, hx.2.trans hs.2⟩)
    linarith
  linarith

/-- `Σ_B(0) − Σ_B(s) = ∫_0^s (B(s) − B(x)) dx ⪰ 0`. -/
lemma sig_zero_sub (lam : ℝ) (H Q : KM k) (hT : WPath B T) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    (SigB lam H Q B 0 - SigB lam H Q B s).PosSemidef ∧
      trK (SigB lam H Q B 0 - SigB lam H Q B s) = s * trK (B s) - ∫ x in (0 : ℝ)..s, trK (B x) := by
  have hE0 := hT.eii le_rfl hs.1 hs.2.le
  have hE1 := hT.eii hs.1 hs.2.le le_rfl
  have hadj : IM 0 1 B = IM 0 s B + IM s 1 B := by
    ext i j; simp only [IM, Matrix.of_apply, Matrix.add_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals (hE0 i j) (hE1 i j)).symm
  have e : SigB lam H Q B 0 - SigB lam H Q B s = IM 0 s (fun x => B s - B x) := by
    rw [IM_sub (eii_const (B s) 0 s) hE0, IM_const, SigB_eq, SigB_eq, hadj]
    module
  rw [e]
  refine ⟨IM_psd hs.1 (eii_sub (eii_const _ 0 s) hE0) fun x hx => hT.mono x ⟨hx.1.le, hx.2.trans hs.2⟩ s hs
    hx.2.le, ?_⟩
  rw [IM_sub (eii_const (B s) 0 s) hE0, IM_const, trK_sub, trK_smul, trK_IM hE0, sub_zero]

end PathK

/-! ### The integral near `0` -/

section Tail

variable {b : ℝ → ℝ}

/-- `h(s) = (s b(s) − ∫_0^s b)/s²`. -/
def hTail (b : ℝ → ℝ) (s : ℝ) : ℝ := (s * b s - ∫ x in (0 : ℝ)..s, b x) / s ^ 2

lemma tail_piece (hmono : MonotoneOn b (Set.Ico 0 1))
    (hrc : ∀ x ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt b (Set.Ici x) x) {ε η : ℝ} (hε : 0 < ε) (hεη : ε ≤ η)
    (hη1 : η < 1) :
    IntervalIntegrable (hTail b) volume ε η ∧ ∫ s in ε..η, hTail b s ≤ b η - b 0 := by
  have hsub : ∀ c : ℝ, 0 ≤ c → c < 1 → Set.Icc 0 c ⊆ Set.Ico 0 1 := fun c hc hc1 x hx =>
    ⟨hx.1, hx.2.trans_lt hc1⟩
  have hη0 : 0 ≤ η := hε.le.trans hεη
  have hbI : IntegrableOn b (Set.Icc 0 η) := (hmono.mono (hsub η hη0 hη1)).integrableOn_isCompact isCompact_Icc
  set G := fun s => ∫ x in (0 : ℝ)..s, b x
  have hGc : ContinuousOn G (Set.Icc 0 η) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := b) (a := 0) (b := η)
      (by rw [Set.uIcc_of_le hη0]; exact hbI)
    rwa [Set.uIcc_of_le hη0] at this
  -- the derivative of `G(s)/s`
  have hder : ∀ x ∈ Set.Ioo ε η, HasDerivWithinAt (fun s => G s / s) (hTail b x) (Set.Ioi x) x := fun x hx => by
    have hx0 : 0 < x := hε.trans hx.1
    have hx1 : x < 1 := hx.2.trans hη1
    have hbi : IntervalIntegrable b volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx0.le).2
        ((hmono.mono (hsub x hx0.le hx1)).integrableOn_isCompact isCompact_Icc)
    have hmeas : StronglyMeasurableAtFilter b (𝓝[>] x) volume := by
      refine AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem (s := Set.Ico 0 1)
        (aemeasurable_restrict_of_monotoneOn measurableSet_Ico hmono).aestronglyMeasurable ?_
      exact mem_of_superset (Ioo_mem_nhdsGT hx1) fun y hy => ⟨hx0.le.trans hy.1.le, hy.2⟩
    have hG : HasDerivWithinAt G (b x) (Set.Ici x) x :=
      intervalIntegral.integral_hasDerivWithinAt_right hbi hmeas
        ((hrc x ⟨hx0.le, hx1⟩).mono Set.Ioi_subset_Ici_self)
    have := (hG.mono Set.Ioi_subset_Ici_self).div (hasDerivWithinAt_id x _) hx0.ne'
    show HasDerivWithinAt (G / id) _ _ _
    convert this using 1
    simp only [hTail, id, G, mul_one, mul_comm (b x) x]
  have hcont : ContinuousOn (fun s => G s / s) (Set.Icc ε η) :=
    (hGc.mono fun y (hy : y ∈ Set.Icc ε η) => ⟨hε.le.trans hy.1, hy.2⟩).div continuousOn_id
      fun y (hy : y ∈ Set.Icc ε η) => (hε.trans_le hy.1).ne'
  have hint : IntervalIntegrable (hTail b) volume ε η := by
    have hb : IntervalIntegrable b volume ε η :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hεη).2 (hbI.mono_set fun y hy => ⟨hε.le.trans hy.1, hy.2⟩)
    have h1 : IntervalIntegrable (fun s => s * b s - G s) volume ε η :=
      (hb.continuousOn_mul continuousOn_id).sub
        ((hGc.mono fun y hy => ⟨hε.le.trans (by rw [Set.uIcc_of_le hεη] at hy; exact hy.1),
          by rw [Set.uIcc_of_le hεη] at hy; exact hy.2⟩).intervalIntegrable)
    have h2 : ContinuousOn (fun s : ℝ => (s ^ 2)⁻¹) (Set.uIcc ε η) :=
      (continuousOn_pow 2).inv₀ fun y hy => by
        rw [Set.uIcc_of_le hεη] at hy; exact (pow_pos (hε.trans_le hy.1) 2).ne'
    convert h1.mul_continuousOn h2 using 1
    funext s; simp [hTail, div_eq_mul_inv, G]
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hεη hcont hder hint]
  have hGη : G η ≤ η * b η := by
    have := integral_mono_Ioo hη0 ((intervalIntegrable_iff_integrableOn_Icc_of_le hη0).2 hbI) intervalIntegrable_const
      fun y hy => hmono ⟨hy.1.le, hy.2.trans hη1⟩ ⟨hη0, hη1⟩ hy.2.le
    simpa [G, mul_comm] using this
  have hGε : ε * b 0 ≤ G ε := by
    have := integral_mono_Ioo hε.le intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hε.le).2 (hbI.mono_set fun y hy => ⟨hy.1, hy.2.trans hεη⟩))
      fun y hy => hmono ⟨le_rfl, zero_lt_one⟩ ⟨hy.1.le, hy.2.trans_le hεη |>.trans hη1⟩ hy.1.le
    simpa [G, mul_comm] using this
  have h1 : G η / η ≤ b η := by rw [div_le_iff₀ (hε.trans_le hεη)]; linarith
  have h2 : b 0 ≤ G ε / ε := by rw [le_div_iff₀ hε]; linarith
  linarith

lemma hT_nonneg (hmono : MonotoneOn b (Set.Ico 0 1)) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ hTail b s := by
  have hbI : IntegrableOn b (Set.Icc 0 s) :=
    (hmono.mono fun x (hx : x ∈ Set.Icc 0 s) => ⟨hx.1, hx.2.trans_lt hs.2⟩).integrableOn_isCompact isCompact_Icc
  have := integral_mono_Ioo hs.1.le ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le).2 hbI)
    intervalIntegrable_const fun y hy => hmono ⟨hy.1.le, hy.2.trans hs.2⟩ ⟨hs.1.le, hs.2⟩ hy.2.le
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  exact div_nonneg (by linarith) (sq_nonneg _)

/-- **The integral near `0`**: `h` is integrable on `(0,η]` and `∫_0^η h ≤ b(η) − b(0)`. -/
lemma tail_bound (hmono : MonotoneOn b (Set.Ico 0 1))
    (hrc : ∀ x ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt b (Set.Ici x) x) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    IntegrableOn (hTail b) (Set.Ioc 0 η) ∧ ∫ s in (0 : ℝ)..η, hTail b s ≤ b η - b 0 := by
  set a : ℕ → ℝ := fun i => η / (i + 1)
  have ha0 : ∀ i, 0 < a i := fun i => by positivity
  have haη : ∀ i, a i ≤ η := fun i => div_le_self hη.le (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  have hat : Tendsto a atTop (𝓝 0) := by
    simpa using tendsto_const_div_atTop_nhds_zero_nat η |>.comp (tendsto_add_atTop_nat 1) |>.congr
      (fun i => by simp [a])
  have hpc := fun i => tail_piece hmono hrc (ha0 i) (haη i) hη1
  have hnn : ∀ s ∈ Set.Ioc (0 : ℝ) η, 0 ≤ hTail b s := fun s hs => hT_nonneg hmono ⟨hs.1, hs.2.trans_lt hη1⟩
  have hI : IntegrableOn (hTail b) (Set.Ioc 0 η) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (l := atTop) (a := a) (b := fun _ => η)
      (I := b η - b 0) (fun i => (intervalIntegrable_iff_integrableOn_Ioc_of_le (haη i)).1 (hpc i).1) hat
      tendsto_const_nhds (Eventually.of_forall fun i => ?_)
    calc ∫ x in Set.Ioc (a i) η, ‖hTail b x‖ = ∫ x in Set.Ioc (a i) η, hTail b x :=
          setIntegral_congr_fun measurableSet_Ioc fun x hx => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hnn x ⟨(ha0 i).trans hx.1, hx.2⟩)]
      _ = ∫ x in a i..η, hTail b x := (intervalIntegral.integral_of_le (haη i)).symm
      _ ≤ b η - b 0 := (hpc i).2
  refine ⟨hI, ?_⟩
  have hIcc : IntegrableOn (hTail b) (Set.uIcc 0 η) := by
    rw [Set.uIcc_of_le hη.le]; exact (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 hI
  have hc := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) hIcc
  have hc0 : ContinuousWithinAt (fun x => ∫ t in x..η, hTail b t) (Set.uIcc 0 η) 0 :=
    hc 0 Set.left_mem_uIcc
  have ht : Tendsto (fun i => ∫ t in a i..η, hTail b t) atTop (𝓝 (∫ t in (0 : ℝ)..η, hTail b t)) := by
    refine hc0.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hat, Eventually.of_forall fun i => ?_⟩)
    rw [Set.uIcc_of_le hη.le]; exact ⟨(ha0 i).le, haη i⟩
  exact le_of_tendsto' ht fun i => (hpc i).2

end Tail


/-! ### The integrand -/

section Integrand

variable {lam : ℝ} {H Q : KM k} {P : ℝ → KM k} {T : ℝ}

/-- `Σ_P(s) ⪰ (λH)⁻¹` on `[0,1)`. -/
def SigOK (lam : ℝ) (H Q : KM k) (P : ℝ → KM k) : Prop :=
  ∀ s ∈ Set.Ico (0 : ℝ) 1, (SigB lam H Q P s - (lam • H)⁻¹).PosSemidef

lemma SigOK.pd (hlam : 0 < lam) (hH : H.PosDef) (h : SigOK lam H Q P) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    (SigB lam H Q P s).PosDef := by
  have := (lamH_pd hlam hH).add_posSemidef (h s hs)
  rwa [add_sub_cancel] at this

/-- `Σ_P` is non-increasing: `Σ_P(s) − Σ_P(t) = s(P(t) − P(s)) + ∫_s^t (P(t) − P(x)) dx`. -/
lemma sig_anti (lam : ℝ) (H Q : KM k) (hT : WPath P T) {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (hst : s ≤ t) :
    (SigB lam H Q P s - SigB lam H Q P t).PosSemidef := by
  have hE0 := hT.eii hs.1 hst ht.2.le
  have hE1 := hT.eii ht.1 ht.2.le le_rfl
  have hadj : IM s 1 P = IM s t P + IM t 1 P := by
    ext i j; simp only [IM, Matrix.of_apply, Matrix.add_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals (hE0 i j) (hE1 i j)).symm
  have e : SigB lam H Q P s - SigB lam H Q P t = s • (P t - P s) + IM s t (fun x => P t - P x) := by
    rw [IM_sub (eii_const (P t) s t) hE0, IM_const, SigB_eq, SigB_eq, hadj]
    module
  rw [e]
  exact ((hT.mono s hs t ht hst).smul hs.1).add (IM_psd hst (eii_sub (eii_const _ s t) hE0) fun x hx =>
    hT.mono x ⟨hs.1.trans hx.1.le, hx.2.trans ht.2⟩ t ht hx.2.le)

/-- `m_P(s) = log det Σ_P(0) − log det Σ_P(s)`. -/
def mP (lam : ℝ) (H Q : KM k) (P : ℝ → KM k) (s : ℝ) : ℝ :=
  log (SigB lam H Q P 0).det - log (SigB lam H Q P s).det

lemma mP_mono (hlam : 0 < lam) (hH : H.PosDef) (hT : WPath P T) (h : SigOK lam H Q P) :
    MonotoneOn (mP lam H Q P) (Set.Ico 0 1) := fun s hs t ht hst => by
  have hd := sig_anti lam H Q hT hs ht hst
  have := (logdet_incr hlam hH (h.pd hlam hH ht) (h t ht) hd).1
  rw [add_sub_cancel] at this
  simp only [mP]; linarith

lemma mP_bound (hlam : 0 < lam) (hH : H.PosDef) (hT : WPath P T) (h : SigOK lam H Q P) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ mP lam H Q P s ∧ mP lam H Q P s ≤ cH lam H * (s * trK (P s) - ∫ x in (0 : ℝ)..s, trK (P x)) := by
  obtain ⟨hd, htr⟩ := sig_zero_sub lam H Q hT hs
  have := logdet_incr hlam hH (h.pd hlam hH hs) (h s hs) hd
  rw [add_sub_cancel, htr] at this
  exact this

lemma integrand_eq (hlam : 0 < lam) (hH : H.PosDef) (h : SigOK lam H Q P) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    1 / s ^ 2 * log ((SigB lam H Q P 0).det / (SigB lam H Q P s).det) = mP lam H Q P s / s ^ 2 := by
  rw [Real.log_div (h.pd hlam hH ⟨le_rfl, zero_lt_one⟩).det_pos.ne' (h.pd hlam hH hs).det_pos.ne', mP]
  ring

lemma WPath.trK_mono (hT : WPath P T) : MonotoneOn (fun s => trK (P s)) (Set.Ico 0 1) := fun s hs t ht hst => by
  have := trK_nonneg (hT.mono s hs t ht hst)
  rw [trK_sub] at this; simp only; linarith

lemma WPath.trK_nonneg' (hT : WPath P T) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ trK (P s) :=
  trK_nonneg (hT.psd s hs)

lemma mP_aesm (hlam : 0 < lam) (hH : H.PosDef) (hT : WPath P T) (h : SigOK lam H Q P) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) : AEStronglyMeasurable (fun s => mP lam H Q P s / s ^ 2) (volume.restrict (Set.Ioo a b)) := by
  have h1 : AEMeasurable (mP lam H Q P) (volume.restrict (Set.Ico 0 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ico (mP_mono hlam hH hT h)
  have h2 : AEMeasurable (mP lam H Q P) (volume.restrict (Set.Ioo a b)) :=
    h1.mono_measure (Measure.restrict_mono (show Set.Ioo a b ⊆ Set.Ico 0 1 from
      fun x hx => ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩) le_rfl)
  exact (h2.div (by fun_prop : Measurable fun s : ℝ => s ^ 2).aemeasurable).aestronglyMeasurable

/-- The integrand near `0`: `∫_0^η m_P/s² ≤ c_H (tr P(η) − tr P(0))`. -/
lemma g_tail (hlam : 0 < lam) (hH : H.PosDef) (hT : WPath P T) (h : SigOK lam H Q P)
    (hrc : ∀ x ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt (fun s => trK (P s)) (Set.Ici x) x) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1) :
    IntervalIntegrable (fun s => mP lam H Q P s / s ^ 2) volume 0 η ∧
      ∫ s in (0 : ℝ)..η, mP lam H Q P s / s ^ 2 ≤ cH lam H * (trK (P η) - trK (P 0)) := by
  obtain ⟨hI, hle⟩ := tail_bound hT.trK_mono hrc hη hη1
  have hcH : 0 ≤ cH lam H := mul_nonneg hlam.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hbd : ∀ s ∈ Set.Ioo (0 : ℝ) η, mP lam H Q P s / s ^ 2 ≤ cH lam H * hTail (fun s => trK (P s)) s := fun s hs => by
    have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hη1⟩
    have := (mP_bound hlam hH hT h hs').2
    unfold hTail
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right this (sq_nonneg _)
  have hnn : ∀ s ∈ Set.Ioo (0 : ℝ) η, 0 ≤ mP lam H Q P s / s ^ 2 := fun s hs =>
    div_nonneg (mP_bound hlam hH hT h ⟨hs.1.le, hs.2.trans hη1⟩).1 (sq_nonneg _)
  have hI' : IntegrableOn (fun s => cH lam H * hTail (fun s => trK (P s)) s) (Set.Ioo 0 η) :=
    (hI.mono_set Set.Ioo_subset_Ioc_self).const_mul _
  have hgI : IntegrableOn (fun s => mP lam H Q P s / s ^ 2) (Set.Ioo 0 η) := by
    refine Integrable.mono' hI' (mP_aesm hlam hH hT h le_rfl hη1.le) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn s hs)]; exact hbd s hs
  have hii : IntervalIntegrable (fun s => mP lam H Q P s / s ^ 2) volume 0 η := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hη.le]; exact hgI
  refine ⟨hii, ?_⟩
  calc ∫ s in (0 : ℝ)..η, mP lam H Q P s / s ^ 2 ≤ ∫ s in (0 : ℝ)..η, cH lam H * hTail (fun s => trK (P s)) s :=
        integral_mono_Ioo hη.le hii (by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hη.le]; exact hI') hbd
    _ = cH lam H * ∫ s in (0 : ℝ)..η, hTail (fun s => trK (P s)) s := intervalIntegral.integral_const_mul _ _
    _ ≤ cH lam H * (trK (P η) - trK (P 0)) := mul_le_mul_of_nonneg_left hle hcH

/-- On `[η, 1]` the integrand is bounded. -/
lemma g_mid (hlam : 0 < lam) (hH : H.PosDef) (hT : WPath P T) (h : SigOK lam H Q P) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) : IntervalIntegrable (fun s => mP lam H Q P s / s ^ 2) volume η 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hη1]
  have : IsFiniteMeasure (volume.restrict (Set.Ioo η 1)) := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  refine Integrable.of_bound (mP_aesm hlam hH hT h hη.le le_rfl) (cH lam H * T / η ^ 2)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_))
  have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hη.le.trans hs.1.le, hs.2⟩
  obtain ⟨h0, h1⟩ := mP_bound hlam hH hT h hs'
  have hcH : 0 ≤ cH lam H := mul_nonneg hlam.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hint : 0 ≤ ∫ x in (0 : ℝ)..s, trK (P x) :=
    integral_nonneg_Ioo hs'.1 fun x hx => hT.trK_nonneg' ⟨hx.1.le, hx.2.trans hs.2⟩
  have hPs : s * trK (P s) ≤ T := by
    have := hT.tr s hs'; have := hT.trK_nonneg' hs'
    nlinarith [hs.2]
  have hm : mP lam H Q P s ≤ cH lam H * T := h1.trans (mul_le_mul_of_nonneg_left (by linarith) hcH)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (sq_nonneg _))]
  have hs2 : η ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hη.le hs.1.le 2
  calc mP lam H Q P s / s ^ 2 ≤ mP lam H Q P s / η ^ 2 := div_le_div_of_nonneg_left h0 (by positivity) hs2
    _ ≤ cH lam H * T / η ^ 2 := div_le_div_of_nonneg_right hm (sq_nonneg _)

end Integrand

/-! ### Samples -/

section Samples

variable {B : ℝ → KM k} {T : ℝ}

lemma stp_smp_zero (r : ℕ) (B : ℝ → KM k) : stp r (smp r B) 0 = B 0 := by
  simp [stp, smp, zt]

lemma stp_smp_le (hT : WPath B T) (r : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (B x - stp r (smp r B) x).PosSemidef := by
  obtain ⟨a1, a2, -⟩ := floor_cell (R := r) hx
  simpa [stp, smp] using hT.mono _ (zt_mem a1) x hx a2

lemma stp_rc {r : ℕ} (q : ℕ → KM k) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ContinuousWithinAt (fun s => trK (stp r q s)) (Set.Ici x) x := by
  obtain ⟨-, a2, a3⟩ := floor_cell (R := r) hx
  set j := ⌊x * (r + 1)⌋₊
  refine continuousWithinAt_const (b := trK (q j)) |>.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ico_mem_nhdsGE a3] with s hs
    simp only [stp]; rw [floor_eq_of_cell ⟨a2.trans hs.1, hs.2⟩]
  · simp [stp, j]

lemma continuous_trK : Continuous (trK : KM k → ℝ) := by
  unfold trK; fun_prop

lemma QP.trK_rc {B : ℝ → KM k} (hB : B ∈ QP k) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ContinuousWithinAt (fun s => trK (B s)) (Set.Ici x) x :=
  continuous_trK.continuousAt.comp_continuousWithinAt (hB.2.2.1 x hx)

/-- `E_r = ∫_0^1 tr(B − B_r) ≤ (T − tr B(0)) δ_r`. -/
lemma WPath.trace_riemann (hT : WPath B T) (r : ℕ) :
    ∫ x in (0 : ℝ)..1, trK (B x - GaussianComparison.Cascade.stp r (smp r B) x) ≤ (T - trK (B 0)) * dl r := by
  have hTr := WPath.stp (hT.monoT r)
  have hi : IntervalIntegrable (fun x => trK (B x - GaussianComparison.Cascade.stp r (smp r B) x)) volume 0 1 :=
    eii_trK (eii_sub (hT.eii le_rfl zero_le_one le_rfl) (hTr.eii le_rfl zero_le_one le_rfl))
  refine (integral_mono_Ioo zero_le_one hi (ii_floor (gR B T r) r) fun s hs => ?_).trans_eq ?_
  · exact hT.cell r ⟨hs.1.le, hs.2⟩
  · rw [integral_floor, hT.sum_gR]; ring

end Samples

/-! ### The limit -/

section Conv

variable {lam : ℝ} {H Q : KM k} {B : ℝ → KM k} {T : ℝ}

/-- `E_r = ∫_0^1 tr(B − B_r)`. -/
def Er (B : ℝ → KM k) (r : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, trK (B x - stp r (smp r B) x)

lemma Er_nonneg (hT : WPath B T) (r : ℕ) : 0 ≤ Er B r :=
  integral_nonneg_Ioo zero_le_one fun x hx => trK_nonneg (stp_smp_le hT r ⟨hx.1.le, hx.2⟩)

lemma cH_nonneg (hlam : 0 < lam) (H : KM k) : 0 ≤ cH lam H :=
  mul_nonneg hlam.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)

lemma sigOK_B (hB : B ∈ QLe Q) (hT : WPath B T) : SigOK lam H Q B := fun s hs => sig_psd lam H hB hT hs

lemma sigOK_Bs (hB : B ∈ QLe Q) (hT : WPath B T) (r : ℕ) : SigOK lam H Q (stp r (smp r B)) := fun s hs => by
  have h1 := (sig_order lam H Q hT (WPath.stp (hT.monoT r)) (fun x hx => stp_smp_le hT r hx) hs).1
  have h2 := sig_psd lam H hB hT hs
  have := h1.add h2
  rwa [sub_add_sub_cancel] at this

lemma sig0_order (hT : WPath B T) (r : ℕ) :
    (SigB lam H Q (stp r (smp r B)) 0 - SigB lam H Q B 0).PosSemidef ∧
      trK (SigB lam H Q (stp r (smp r B)) 0 - SigB lam H Q B 0) ≤ Er B r := by
  obtain ⟨h1, h2⟩ := sig_order lam H Q hT (WPath.stp (hT.monoT r)) (fun x hx => stp_smp_le hT r hx)
    (s := 0) ⟨le_rfl, zero_lt_one⟩
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [stp_smp_zero, sub_self]; simp [trK, Er]

/-- `0 ≤ log det Σ_{B_r}(s) − log det Σ_B(s) ≤ c_H tr(Σ_{B_r}(s) − Σ_B(s))`. -/
lemma logdet_order (hlam : 0 < lam) (hH : H.PosDef) (hB : B ∈ QLe Q) (hT : WPath B T) (r : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ log (SigB lam H Q (stp r (smp r B)) s).det - log (SigB lam H Q B s).det ∧
      log (SigB lam H Q (stp r (smp r B)) s).det - log (SigB lam H Q B s).det ≤
        cH lam H * (trK (B s - stp r (smp r B) s) + Er B r) := by
  obtain ⟨h1, h2⟩ := sig_order lam H Q hT (WPath.stp (hT.monoT r)) (fun x hx => stp_smp_le hT r hx) hs
  have := logdet_incr hlam hH ((sigOK_B hB hT).pd hlam hH hs) (sig_psd lam H hB hT hs) h1
  rw [add_sub_cancel] at this
  exact ⟨this.1, this.2.trans (mul_le_mul_of_nonneg_left h2 (cH_nonneg hlam H))⟩

lemma integral_form (hlam : 0 < lam) (hH : H.PosDef) {P : ℝ → KM k} (h : SigOK lam H Q P) :
    ∫ s in (0 : ℝ)..1, 1 / s ^ 2 * log ((SigB lam H Q P 0).det / (SigB lam H Q P s).det) =
      ∫ s in (0 : ℝ)..1, mP lam H Q P s / s ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs => integrand_eq hlam hH h ⟨hs.1.le, hs.2⟩

/-- **The integral term**: `|∫_0^1 g_r − ∫_0^1 g| ≤ 2c_H(tr B(η) − tr B(0)) + 3c_H E_r/η²`. -/
lemma int_term_bound (hlam : 0 < lam) (hH : H.PosDef) (hB : B ∈ QLe Q) (hT : WPath B T) (r : ℕ) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1) :
    |(∫ s in (0 : ℝ)..1, mP lam H Q (stp r (smp r B)) s / s ^ 2) - ∫ s in (0 : ℝ)..1, mP lam H Q B s / s ^ 2| ≤
      2 * cH lam H * (trK (B η) - trK (B 0)) + 3 * cH lam H * Er B r / η ^ 2 := by
  have hTr := WPath.stp (hT.monoT r)
  have hOK := sigOK_B (lam := lam) (H := H) hB hT
  have hOKr := sigOK_Bs (lam := lam) (H := H) hB hT r
  have hcH := cH_nonneg hlam H
  have hE := Er_nonneg hT r
  obtain ⟨ir0, tr0⟩ := g_tail hlam hH hTr hOKr (fun x hx => stp_rc _ hx) hη hη1
  obtain ⟨i0, t0⟩ := g_tail hlam hH hT hOK (fun x hx => QP.trK_rc hB.1 hx) hη hη1
  have ir1 := g_mid hlam hH hTr hOKr hη hη1.le
  have i1 := g_mid hlam hH hT hOK hη hη1.le
  have hbr : trK (stp r (smp r B) η) - trK (stp r (smp r B) 0) ≤ trK (B η) - trK (B 0) := by
    have := trK_nonneg (stp_smp_le hT r ⟨hη.le, hη1⟩)
    rw [trK_sub] at this
    rw [stp_smp_zero]; linarith
  have hd : 0 ≤ trK (B η) - trK (B 0) := by
    have := hT.trK_mono ⟨le_rfl, zero_lt_one⟩ ⟨hη.le, hη1⟩ hη.le; simp only at this; linarith
  have a1 : ∫ s in (0 : ℝ)..1, mP lam H Q (stp r (smp r B)) s / s ^ 2 =
      (∫ s in (0 : ℝ)..η, mP lam H Q (stp r (smp r B)) s / s ^ 2) +
        ∫ s in η..1, mP lam H Q (stp r (smp r B)) s / s ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals ir0 ir1).symm
  have a2 : ∫ s in (0 : ℝ)..1, mP lam H Q B s / s ^ 2 =
      (∫ s in (0 : ℝ)..η, mP lam H Q B s / s ^ 2) + ∫ s in η..1, mP lam H Q B s / s ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals i0 i1).symm
  rw [a1, a2]
  -- the parts near `0`
  have hnr : 0 ≤ ∫ s in (0 : ℝ)..η, mP lam H Q (stp r (smp r B)) s / s ^ 2 :=
    integral_nonneg_Ioo hη.le fun s hs => div_nonneg (mP_bound hlam hH hTr hOKr ⟨hs.1.le, hs.2.trans hη1⟩).1
      (sq_nonneg _)
  have hn : 0 ≤ ∫ s in (0 : ℝ)..η, mP lam H Q B s / s ^ 2 :=
    integral_nonneg_Ioo hη.le fun s hs => div_nonneg (mP_bound hlam hH hT hOK ⟨hs.1.le, hs.2.trans hη1⟩).1
      (sq_nonneg _)
  -- the part on `[η, 1]`
  set bd : ℝ → ℝ := fun s => cH lam H / η ^ 2 * (2 * Er B r + trK (B s - stp r (smp r B) s))
  have hbdi : IntervalIntegrable bd volume η 1 :=
    (intervalIntegrable_const.add (eii_trK (eii_sub (hT.eii hη.le hη1.le le_rfl)
      (hTr.eii hη.le hη1.le le_rfl)))).const_mul _
  have hpt : ∀ s ∈ Set.Ioo η 1, |mP lam H Q (stp r (smp r B)) s / s ^ 2 - mP lam H Q B s / s ^ 2| ≤ bd s := fun s hs => by
    have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hη.le.trans hs.1.le, hs.2⟩
    obtain ⟨x0, x1⟩ := logdet_order (lam := lam) (H := H) (Q := Q) hlam hH hB hT r (s := 0) ⟨le_rfl, zero_lt_one⟩
    obtain ⟨y0, y1⟩ := logdet_order (lam := lam) (H := H) (Q := Q) hlam hH hB hT r hs'
    rw [stp_smp_zero, sub_self] at x1
    have htr0 : trK (0 : KM k) = 0 := by simp [trK]
    rw [htr0, zero_add] at x1
    have e : mP lam H Q (stp r (smp r B)) s / s ^ 2 - mP lam H Q B s / s ^ 2 =
        ((log (SigB lam H Q (stp r (smp r B)) 0).det - log (SigB lam H Q B 0).det) -
          (log (SigB lam H Q (stp r (smp r B)) s).det - log (SigB lam H Q B s).det)) / s ^ 2 := by
      simp only [mP]; ring
    have hs2 : η ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hη.le hs.1.le 2
    have hs0 : 0 < s ^ 2 := by have := hη.trans hs.1; positivity
    rw [e, abs_div, abs_of_pos hs0]
    have hnum : |(log (SigB lam H Q (stp r (smp r B)) 0).det - log (SigB lam H Q B 0).det) -
        (log (SigB lam H Q (stp r (smp r B)) s).det - log (SigB lam H Q B s).det)| ≤
          cH lam H * (2 * Er B r + trK (B s - stp r (smp r B) s)) := by
      rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ cH lam H * (2 * Er B r + trK (B s - stp r (smp r B) s)) / s ^ 2 := div_le_div_of_nonneg_right hnum hs0.le
      _ ≤ cH lam H * (2 * Er B r + trK (B s - stp r (smp r B) s)) / η ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hcH (by
            linarith [trK_nonneg (stp_smp_le hT r hs')])) (by positivity) hs2
      _ = bd s := by simp only [bd]; ring
  have hmid : |(∫ s in η..1, mP lam H Q (stp r (smp r B)) s / s ^ 2) - ∫ s in η..1, mP lam H Q B s / s ^ 2| ≤
      3 * cH lam H * Er B r / η ^ 2 := by
    rw [← intervalIntegral.integral_sub ir1 i1]
    refine (intervalIntegral.abs_integral_le_integral_abs hη1.le).trans ?_
    refine (integral_mono_Ioo hη1.le (ir1.sub i1).abs hbdi hpt).trans ?_
    have hEη : ∫ x in η..1, trK (B x - stp r (smp r B) x) ≤ Er B r := by
      have hii : IntervalIntegrable (fun x => trK (B x - stp r (smp r B) x)) volume 0 1 :=
        eii_trK (eii_sub (hT.eii le_rfl zero_le_one le_rfl) (hTr.eii le_rfl zero_le_one le_rfl))
      unfold Er
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := η)
        (hii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hη.le, hη1.le⟩))))
        (hii.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hη.le, hη1.le⟩)) Set.right_mem_uIcc))]
      have := integral_nonneg_Ioo hη.le fun x hx => trK_nonneg (stp_smp_le hT r ⟨hx.1.le, hx.2.trans hη1⟩)
      linarith
    simp only [bd]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (eii_trK (eii_sub (hT.eii hη.le hη1.le le_rfl) (hTr.eii hη.le hη1.le le_rfl))), intervalIntegral.integral_const,
      smul_eq_mul]
    have h1η : 1 - η ≤ 1 := by linarith
    have : cH lam H / η ^ 2 * ((1 - η) * (2 * Er B r) + ∫ x in η..1, trK (B x - stp r (smp r B) x)) ≤
        cH lam H / η ^ 2 * (3 * Er B r) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    calc _ ≤ cH lam H / η ^ 2 * (3 * Er B r) := this
      _ = 3 * cH lam H * Er B r / η ^ 2 := by ring
  have key : (∫ s in (0 : ℝ)..η, mP lam H Q (stp r (smp r B)) s / s ^ 2) ≤ cH lam H * (trK (B η) - trK (B 0)) :=
    tr0.trans (mul_le_mul_of_nonneg_left hbr hcH)
  have key0 : (∫ s in (0 : ℝ)..η, mP lam H Q B s / s ^ 2) ≤ cH lam H * (trK (B η) - trK (B 0)) := t0
  rw [abs_le] at hmid ⊢
  constructor <;> nlinarith [hmid.1, hmid.2]

lemma Er_le (hT : WPath B T) (r : ℕ) : Er B r ≤ (T - trK (B 0)) * dl r := hT.trace_riemann r

lemma Er_tendsto (hT : WPath B T) : Tendsto (Er B) atTop (𝓝 0) := by
  refine squeeze_zero (fun r => Er_nonneg hT r) (fun r => Er_le hT r) ?_
  simpa using dl_tendsto.const_mul (T - trK (B 0))

lemma int_term_tendsto (hlam : 0 < lam) (hH : H.PosDef) (hB : B ∈ QLe Q) (hT : WPath B T) :
    Tendsto (fun r => ∫ s in (0 : ℝ)..1, mP lam H Q (stp r (smp r B)) s / s ^ 2) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, mP lam H Q B s / s ^ 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcH := cH_nonneg hlam H
  -- choose `η`
  have hrc := QP.trK_rc hB.1 (x := 0) ⟨le_rfl, zero_lt_one⟩
  rw [Metric.continuousWithinAt_iff] at hrc
  obtain ⟨δ, hδ, hδb⟩ := hrc (ε / (4 * (cH lam H + 1))) (by positivity)
  set η := min (δ / 2) (1 / 2)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hbη : 2 * cH lam H * (trK (B η) - trK (B 0)) < ε / 2 := by
    have h1 := hδb (x := η) (Set.mem_Ici.2 hη.le) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη]; exact (min_le_left _ _).trans_lt (by linarith))
    rw [Real.dist_eq] at h1
    have h2 : trK (B η) - trK (B 0) < ε / (4 * (cH lam H + 1)) := (le_abs_self _).trans_lt h1
    have h3 : 0 ≤ trK (B η) - trK (B 0) := by
      have := hT.trK_mono ⟨le_rfl, zero_lt_one⟩ ⟨hη.le, hη1⟩ hη.le; simp only at this; linarith
    calc 2 * cH lam H * (trK (B η) - trK (B 0)) ≤ 2 * (cH lam H + 1) * (trK (B η) - trK (B 0)) := by nlinarith
      _ < 2 * (cH lam H + 1) * (ε / (4 * (cH lam H + 1))) := by
          apply mul_lt_mul_of_pos_left h2; positivity
      _ = ε / 2 := by field_simp; ring
  have hev : ∀ᶠ r in atTop, 3 * cH lam H * Er B r / η ^ 2 < ε / 2 := by
    have := ((Er_tendsto hT).const_mul (3 * cH lam H)).div_const (η ^ 2)
    rw [mul_zero, zero_div] at this
    exact (tendsto_order.1 this).2 _ (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun r hr => ?_⟩
  rw [Real.dist_eq]
  have := int_term_bound hlam hH hB hT r hη hη1
  linarith [hN r hr]

lemma sig0_tendsto (hT : WPath B T) :
    Tendsto (fun r => SigB lam H Q (stp r (smp r B)) 0) atTop (𝓝 (SigB lam H Q B 0)) := by
  have hE := Er_tendsto hT
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun r => norm_nonneg _) (fun r => ?_) hE
  obtain ⟨h1, h2⟩ := sig0_order (lam := lam) (H := H) (Q := Q) hT r
  rw [Real.norm_eq_abs]
  have := psd_abs_le h1 i j
  have d1 := diag_le_tr h1 i
  have d2 := diag_le_tr h1 j
  simp only [Matrix.sub_apply] at this d1 d2
  linarith

/-- **`lem:tinquad_k`** (inner term for quadratic losses), `eq:tinquad_k`. -/
theorem lem_tinquad_k {lam : ℝ} (hlam : 0 < lam) {H Q : KM k} (hH : H.PosDef) (hQ : Q.PosSemidef) {B : ℝ → KM k}
    (hB : B ∈ QLe Q) :
    TinQ lam (quadU H) Q B = 1 / (2 * lam) * (trace ((SigB lam H Q B 0)⁻¹ * B 0) +
      log ((SigB lam H Q B 0).det / ((lam • H)⁻¹).det) +
      ∫ s in (0 : ℝ)..1, 1 / s ^ 2 * log ((SigB lam H Q B 0).det / (SigB lam H Q B s).det)) := by
  obtain ⟨T, hT⟩ := QP.wpath hB.1
  have hOK := sigOK_B (lam := lam) (H := H) hB hT
  have hOKr := fun r => sigOK_Bs (lam := lam) (H := H) hB hT r
  have hS0 := hOK.pd hlam hH (s := 0) ⟨le_rfl, zero_lt_one⟩
  have hdinf : 0 < ((lam • H)⁻¹).det := (lamH_pd hlam hH).det_pos
  have hstep : ∀ r, TinStep lam (quadU H) Q r (smp r B) = RHSk lam H Q (stp r (smp r B)) := fun r =>
    tinStepK_formula hlam hH (hT.monoT r) (hB.2 _ (zt_mem le_rfl))
  -- the three terms
  have t1 : Tendsto (fun r => trace ((SigB lam H Q (stp r (smp r B)) 0)⁻¹ * stp r (smp r B) 0)) atTop
      (𝓝 (trace ((SigB lam H Q B 0)⁻¹ * B 0))) := by
    simp_rw [stp_smp_zero]
    have hinv : ContinuousAt Inv.inv (SigB lam H Q B 0) := by
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hS0.det_pos.ne'
    have hc : Continuous fun M : KM k => trace (M * B 0) := (continuous_id.matrix_mul continuous_const).matrix_trace
    exact (hc.tendsto _).comp ((hinv.tendsto).comp (sig0_tendsto hT))
  have t2 : Tendsto (fun r => log ((SigB lam H Q (stp r (smp r B)) 0).det / ((lam • H)⁻¹).det)) atTop
      (𝓝 (log ((SigB lam H Q B 0).det / ((lam • H)⁻¹).det))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun r => norm_nonneg _) (fun r => ?_) (by simpa using (Er_tendsto hT).const_mul (cH lam H))
    obtain ⟨x0, x1⟩ := logdet_order (lam := lam) (H := H) (Q := Q) hlam hH hB hT r (s := 0) ⟨le_rfl, zero_lt_one⟩
    rw [stp_smp_zero, sub_self] at x1
    have htr0 : trK (0 : KM k) = 0 := by simp [trK]
    rw [htr0, zero_add] at x1
    rw [Real.norm_eq_abs, Real.log_div ((hOKr r).pd hlam hH ⟨le_rfl, zero_lt_one⟩).det_pos.ne' hdinf.ne',
      Real.log_div hS0.det_pos.ne' hdinf.ne', abs_le]
    constructor <;> linarith
  have t3 := int_term_tendsto (lam := lam) (H := H) hlam hH hB hT
  have hall := ((t1.add t2).add t3).const_mul (1 / (2 * lam))
  unfold TinQ
  refine Tendsto.limUnder_eq ?_
  simp_rw [hstep]
  unfold RHSk
  rw [integral_form hlam hH hOK]
  convert hall using 2 with r
  rw [integral_form hlam hH (hOKr r)]

end Conv

end GaussianComparison.Cascade
