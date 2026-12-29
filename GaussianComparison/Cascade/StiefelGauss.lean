/-
Paper V, `prop:stiefel_cvx` (a): the Gaussian relaxation of the Stiefel functional, exactly at every size.

* `gauss_mat_pd`: `E exp(−½ zᵀNz + b·z)` for symmetric `N` with `1 + N ≻ 0`.
* `level_rows`: one level of the recursion of a quadratic leaf with the positive sign, for `p` independent rows.
* `xrec_gs`, `recFin_gs`, `casc_gs`: with `I + M = C_{r+1}(L)`, the recursion of
  `log E_Z exp(tr(w_γᵀZ) − ½ tr(M ZᵀZ))` is finite and its value is `p (I(q,L) − ½ tr M)`.
* `gs_dev`: `E|log 𝒵 − E log 𝒵| ≤ c_r + C √p`.
-/
import GaussianComparison.Cascade.HighTB
import GaussianComparison.Cascade.RootConc
import GaussianComparison.Cascade.TinQuadK

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k p r : ℕ}

section OneRow

/-- `E exp(−½ zᵀNz + b·z) = exp(½ bᵀ(1+N)⁻¹b − ½ log det(1+N))` whenever `1 + N ≻ 0`. -/
theorem gauss_mat_pd {N : KM k} (hN : (1 + N).PosDef) (b : Fin k → ℝ) :
    ∫ z, exp (-(1 / 2) * (z ⬝ᵥ (N *ᵥ z)) + b ⬝ᵥ z) ∂gaussV (E := Fin k) 1 =
      exp (1 / 2 * (b ⬝ᵥ ((1 + N)⁻¹ *ᵥ b)) - 1 / 2 * log (1 + N).det) := by
  obtain ⟨U, d, hUtU, hUUt, hd0, hC⟩ := spec_psd hN.posSemidef
  have hd : ∀ i, 0 < d i := fun i => by
    have h1 := hN.det_pos
    rw [hC, det_spec hUUt] at h1
    refine lt_of_le_of_ne (hd0 i) fun h => h1.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h.symm)
  have hN' : N = U * diagonal (fun i => d i - 1) * Uᵀ := by
    have h := one_add_spec (d := fun i => d i - 1) hUUt
    simp only [add_sub_cancel] at h
    rw [← hC] at h
    exact (add_left_cancel h).symm
  have hmap := gaussV_map_lin (E := Fin k) (F := Fin k) U hUUt
  have hcont : Continuous fun z : Fin k → ℝ => exp (-(1 / 2) * (z ⬝ᵥ (N *ᵥ z)) + b ⬝ᵥ z) := by
    fun_prop
  rw [← hmap, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  set c := Uᵀ *ᵥ b
  have e : ∀ w : Fin k → ℝ, exp (-(1 / 2) * ((U *ᵥ w) ⬝ᵥ (N *ᵥ (U *ᵥ w))) + b ⬝ᵥ (U *ᵥ w)) =
      ∏ i, exp (-((d i - 1) / 2) * w i ^ 2 + c i * w i) := fun w => by
    rw [← Real.exp_sum, dot_conj, dot_conj_lin U b w]
    have : Uᵀ * N * U = diagonal fun i => d i - 1 := by
      rw [hN']
      simp only [← Matrix.mul_assoc]; rw [hUtU, Matrix.one_mul, Matrix.mul_assoc, hUtU, Matrix.mul_one]
    rw [this, dot_diag, Finset.mul_sum, dotProduct, ← Finset.sum_add_distrib]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by ring)
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (f := fun i x => exp (-((d i - 1) / 2) * x ^ 2 + c i * x))]
  have h1 : ∀ i, 0 < 1 + 2 * ((d i - 1) / 2) := fun i => by linarith [hd i]
  simp_rw [fun i => (HierCode.integral_exp_quad_lin (a := (d i - 1) / 2) (b := c i) (h1 i)).2]
  rw [← Real.exp_sum]
  congr 1
  rw [hC, inv_spec hUtU hUUt (fun i => (hd i).ne'), det_spec hUUt, Real.log_prod (fun i _ => (hd i).ne')]
  rw [show b ⬝ᵥ ((U * diagonal (fun i => (d i)⁻¹) * Uᵀ) *ᵥ b) = c ⬝ᵥ (diagonal (fun i => (d i)⁻¹) *ᵥ c) by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_conj_lin]]
  rw [dot_diag, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hd i
  rw [show 1 + 2 * ((d i - 1) / 2) = d i by ring]
  field_simp

/-- With `D = C − ζΔ ≻ 0`, `A = Δ^{1/2}`: `1 − ζAC⁻¹A ≻ 0`, with inverse `1 + ζAD⁻¹A`. -/
lemma inv_neg_level {C Δ : KM k} (hC : C.PosDef) (hΔ : Δ.PosSemidef) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hD : (C - ζ • Δ).PosDef) :
    (1 + -(ζ • (msq Δ * C⁻¹ * msq Δ))).PosDef ∧
      (1 + -(ζ • (msq Δ * C⁻¹ * msq Δ)))⁻¹ = 1 + ζ • (msq Δ * (C - ζ • Δ)⁻¹ * msq Δ) ∧
      C⁻¹ + ζ • (C⁻¹ * msq Δ * (1 + ζ • (msq Δ * (C - ζ • Δ)⁻¹ * msq Δ)) * msq Δ * C⁻¹) = (C - ζ • Δ)⁻¹ := by
  set A := msq Δ
  set D := C - ζ • Δ with hDdef
  have hAA : A * A = Δ := msq_mul_self hΔ
  have hA : Aᵀ = A := msq_symm Δ
  have hCu : IsUnit C.det := (hC.det_pos).ne'.isUnit
  have hDu : IsUnit D.det := (hD.det_pos).ne'.isUnit
  -- resolvent identities
  have r1 : C⁻¹ + ζ • (C⁻¹ * Δ * D⁻¹) = D⁻¹ := by
    have h : C⁻¹ * (D + ζ • Δ) * D⁻¹ = D⁻¹ := by
      rw [hDdef, sub_add_cancel, Matrix.nonsing_inv_mul C hCu, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv D hDu, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul] at h
    exact h
  have r2 : C⁻¹ + ζ • (D⁻¹ * Δ * C⁻¹) = D⁻¹ := by
    have h : D⁻¹ * (D + ζ • Δ) * C⁻¹ = D⁻¹ := by
      rw [hDdef, sub_add_cancel, Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCu, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.nonsing_inv_mul D hDu, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul] at h
    exact h
  set N := 1 + ζ • (A * D⁻¹ * A)
  have hADA : (A * D⁻¹ * A).PosSemidef := by
    have := hD.inv.posSemidef.conjTranspose_mul_mul_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hA] at this
  have hNpd : N.PosDef := PosDef.one.add_posSemidef (hADA.smul hζ)
  have hprod : (1 + -(ζ • (A * C⁻¹ * A))) * N = 1 := by
    have e : A * D⁻¹ * A = A * C⁻¹ * A + ζ • (A * C⁻¹ * A * (A * D⁻¹ * A)) := by
      conv_lhs => rw [← r1]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hAA]
      simp only [Matrix.mul_assoc]
    have e2 : (1 + -(ζ • (A * C⁻¹ * A))) * N =
        1 + ζ • (A * D⁻¹ * A - (A * C⁻¹ * A + ζ • (A * C⁻¹ * A * (A * D⁻¹ * A)))) := by
      simp only [N, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_sub, smul_add, Matrix.mul_neg, neg_smul, smul_neg]
      abel
    rw [e2, ← e, sub_self, smul_zero, add_zero]
  have hinv : (1 + -(ζ • (A * C⁻¹ * A)))⁻¹ = N := Matrix.inv_eq_right_inv hprod
  refine ⟨?_, hinv, ?_⟩
  · have h : (1 + -(ζ • (A * C⁻¹ * A))) = N⁻¹ := (Matrix.inv_eq_left_inv hprod).symm
    rw [h]; exact hNpd.inv
  · have e : C⁻¹ * A * N * A * C⁻¹ = C⁻¹ * Δ * (C⁻¹ + ζ • (D⁻¹ * Δ * C⁻¹)) := by
      rw [← hAA]
      simp only [N, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [e, r2, r1]

/-- **One level, one row**, positive sign: `E exp(ζ/2 (y+Az)ᵀC⁻¹(y+Az)) = exp(ζ/2 yᵀD⁻¹y − ½ log(det D/det C))`,
`D = C − ζΔ ≻ 0`. -/
theorem level_pos {C Δ : KM k} (hC : C.PosDef) (hΔ : Δ.PosSemidef) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hD : (C - ζ • Δ).PosDef) (y : Fin k → ℝ) :
    ∫ z, exp (ζ * (1 / 2 * ((y + msq Δ *ᵥ z) ⬝ᵥ (C⁻¹ *ᵥ (y + msq Δ *ᵥ z))))) ∂gaussV (E := Fin k) 1 =
      exp (ζ * (1 / 2 * (y ⬝ᵥ ((C - ζ • Δ)⁻¹ *ᵥ y))) - 1 / 2 * log ((C - ζ • Δ).det / C.det)) := by
  obtain ⟨hpd, hinv, hwood⟩ := inv_neg_level hC hΔ hζ hD
  set A := msq Δ
  set P := C⁻¹
  have hP : Pᵀ = P := symm_of_psd hC.inv.posSemidef
  have hA : Aᵀ = A := msq_symm Δ
  set N := -(ζ • (A * P * A))
  set b := ζ • (A *ᵥ (P *ᵥ y))
  have e : ∀ z : Fin k → ℝ, exp (ζ * (1 / 2 * ((y + A *ᵥ z) ⬝ᵥ (P *ᵥ (y + A *ᵥ z))))) =
      exp (ζ / 2 * (y ⬝ᵥ (P *ᵥ y))) * exp (-(1 / 2) * (z ⬝ᵥ (N *ᵥ z)) + b ⬝ᵥ z) := fun z => by
    rw [← exp_add, quad_expand hP hA]
    congr 1
    simp only [b, N, Matrix.neg_mulVec, dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  simp_rw [e]
  have hdet : (1 + N).det = (C - ζ • Δ).det / C.det := by
    have := det_level hC hΔ (-ζ)
    simp only [neg_smul, ← sub_eq_add_neg] at this
    simp only [N, ← sub_eq_add_neg]
    exact this
  set N' := 1 + ζ • (A * (C - ζ • Δ)⁻¹ * A)
  rw [integral_const_mul, gauss_mat_pd hpd, ← exp_add, hdet, hinv, ← hwood]
  congr 1
  have hq : b ⬝ᵥ (N' *ᵥ b) = ζ ^ 2 * (y ⬝ᵥ ((P * A * N' * A * P) *ᵥ y)) := by
    have h1 : y ⬝ᵥ ((P * A * N' * A * P) *ᵥ y) = ((A * P) *ᵥ y) ⬝ᵥ (N' *ᵥ ((A * P) *ᵥ y)) := by
      rw [dot_conj, Matrix.transpose_mul, hA, hP]
      simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [b, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, Matrix.mulVec_mulVec]
    ring
  rw [hq, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

end OneRow

/-! ### `p` independent rows -/

section Rows

/-- `Σ_i W_iᵀ P W_i`. -/
def QF (P : KM k) (W : Mat p k) : ℝ := ∑ i, (W i) ⬝ᵥ (P *ᵥ W i)

lemma continuous_QF (P : KM k) : Continuous (QF (p := p) P) := by
  unfold QF
  refine continuous_finsetSum _ fun i _ => ?_
  have : Continuous fun W : Mat p k => W i := continuous_apply i
  exact this.dotProduct (continuous_const.matrix_mulVec this)

lemma continuous_Xof' : Continuous (Xof : (Fin p × Fin k → ℝ) → Mat p k) :=
  continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)

lemma integral_rows (f : Fin p → (Fin k → ℝ) → ℝ) :
    ∫ z, ∏ i, f i (Xof z i) ∂gaussV (E := Fin p × Fin k) 1 = ∏ i, ∫ y, f i y ∂gaussV (E := Fin k) 1 := by
  have h := (mp_curry' (A := Fin p) (B := Fin k))
  have he : MeasurableEmbedding (fun (f : Fin p × Fin k → ℝ) (a : Fin p) (b : Fin k) => f (a, b)) :=
    (MeasurableEquiv.curry (Fin p) (Fin k) ℝ).measurableEmbedding
  rw [← integral_fintype_prod_eq_prod (f := f), ← h.integral_comp he]
  rfl

lemma row_mul_symm {A : KM k} (hA : Aᵀ = A) (Z : Mat p k) (i : Fin p) : (Z * A) i = A *ᵥ Z i := by
  funext a
  simp only [Matrix.mul_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]; congr 1; exact congrFun (congrFun hA b) a |>.symm ▸ rfl

theorem level_rows {C Δ : KM k} (hC : C.PosDef) (hΔ : Δ.PosSemidef) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hD : (C - ζ • Δ).PosDef) (Y : Mat p k) (c : ℝ) :
    ∫ z, exp (ζ * (1 / 2 * QF C⁻¹ (Y + Xof z * msq Δ) + c)) ∂gaussV (E := Fin p × Fin k) 1 =
      exp (ζ * (1 / 2 * QF (C - ζ • Δ)⁻¹ Y + c) - p * (1 / 2 * log ((C - ζ • Δ).det / C.det))) := by
  have e : ∀ z : Fin p × Fin k → ℝ, exp (ζ * (1 / 2 * QF C⁻¹ (Y + Xof z * msq Δ) + c)) = exp (ζ * c) *
      ∏ i, (fun y : Fin k → ℝ => exp (ζ * (1 / 2 * ((Y i + msq Δ *ᵥ y) ⬝ᵥ (C⁻¹ *ᵥ (Y i + msq Δ *ᵥ y)))))) (Xof z i) := by
    intro z
    simp only
    rw [← Real.exp_sum, ← exp_add]
    congr 1
    have : ∀ i, (Y + Xof z * msq Δ) i = Y i + msq Δ *ᵥ Xof z i := fun i => by
      rw [← row_mul_symm (msq_symm Δ)]; rfl
    simp only [QF, this, Finset.mul_sum, mul_add]
    ring
  simp_rw [e]
  rw [integral_const_mul,
    integral_rows (f := fun i y => exp (ζ * (1 / 2 * ((Y i + msq Δ *ᵥ y) ⬝ᵥ (C⁻¹ *ᵥ (Y i + msq Δ *ᵥ y))))))]
  simp_rw [level_pos hC hΔ hζ hD]
  rw [← Real.exp_sum, ← exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, QF]
  simp only [Finset.mul_sum, mul_add]
  ring

/-- The exponent of the relaxation: `tr(w_γᵀZ) − ½ tr(M ZᵀZ)`. -/
def Hgs (M : KM k) (u : ℕ → KM k) (ω : Branch (Fin p × Fin k → ℝ) r) (z : Fin p × Fin k → ℝ) : ℝ :=
  trace ((wF u ω)ᵀ * Xof z) - 1 / 2 * trace (M * ((Xof z)ᵀ * Xof z))

lemma trace_rows (W Z : Mat p k) : trace (Wᵀ * Z) = ∑ i, W i ⬝ᵥ Z i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, dotProduct]
  exact Finset.sum_comm

lemma trace_gram_rows (M : KM k) (Z : Mat p k) : trace (M * (Zᵀ * Z)) = ∑ i, Z i ⬝ᵥ (M *ᵥ Z i) := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The leaf of the relaxation. -/
lemma lfE_gs {M : KM k} (hM : (1 + M).PosDef) (u : ℕ → KM k) (ω : Branch (Fin p × Fin k → ℝ) r) :
    ∫ z, exp (Hgs M u ω z) ∂gaussV (E := Fin p × Fin k) 1 =
      exp (1 / 2 * QF (1 + M)⁻¹ (wF u ω) + p * (-(1 / 2) * log (1 + M).det)) := by
  have e : ∀ z : Fin p × Fin k → ℝ, exp (Hgs M u ω z) =
      ∏ i, (fun y : Fin k → ℝ => exp (-(1 / 2) * (y ⬝ᵥ (M *ᵥ y)) + wF u ω i ⬝ᵥ y)) (Xof z i) := fun z => by
    simp only
    rw [← Real.exp_sum, Hgs, trace_rows, trace_gram_rows, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by ring)
  simp_rw [e]
  rw [integral_rows (f := fun i y => exp (-(1 / 2) * (y ⬝ᵥ (M *ᵥ y)) + wF u ω i ⬝ᵥ y))]
  simp_rw [gauss_mat_pd hM]
  rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, QF,
    Finset.mul_sum]
  congr 1; ring

lemma integrable_of_exp {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {c : ℝ}
    (h : ∫ x, f x ∂μ = exp c) : Integrable f μ := by
  by_contra hn
  rw [integral_undef hn] at h
  exact (exp_pos c).ne h

end Rows

/-! ### The recursion -/

section Rec

/-- The partial field `Σ_{l ≤ r−m} Z_l (u_l − u_{l−1})^{1/2}`. -/
def SpW (u : ℕ → KM k) (r m : ℕ) (ω : Branch (Fin p × Fin k → ℝ) r) : Mat p k :=
  ∑ l : Fin (r + 1), if (l : ℕ) ≤ r - m then Xof (ω l) * msq (incr u l) else 0

lemma SpW_zero (u : ℕ → KM k) (ω : Branch (Fin p × Fin k → ℝ) r) : SpW u r 0 ω = wF u ω := by
  unfold SpW wF incr
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [if_pos (by omega)]

lemma SpW_update (u : ℕ → KM k) {m : ℕ} (hm : m < r) (ω : Branch (Fin p × Fin k → ℝ) r) (z : Fin p × Fin k → ℝ) :
    SpW u r m (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z) =
      SpW u r (m + 1) ω + Xof z * msq (incr u (r - m)) := by
  set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
  unfold SpW
  have e : ∀ l : Fin (r + 1), (if (l : ℕ) ≤ r - m then Xof (Function.update ω i z l) * msq (incr u l) else 0) =
      (if (l : ℕ) ≤ r - (m + 1) then Xof (ω l) * msq (incr u l) else 0) +
        if l = i then Xof z * msq (incr u (r - m)) else 0 := by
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

lemma SpW_root (u : ℕ → KM k) (ω : Branch (Fin p × Fin k → ℝ) r) : SpW u r r ω = Xof (ω 0) * msq (u 0) := by
  unfold SpW
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp [incr, prevM]
  · intro l _ hl
    rw [if_neg]; intro h; exact hl (Fin.ext (by simp at h ⊢; omega))
  · simp

lemma Cst_step (q : ℕ → KM k) (L : KM k) {j : ℕ} (hj : 1 ≤ j) :
    Cst r q L (j + 1) - zt r j • incr (fun l => (2 : ℝ) • q l) j = Cst r q L j := by
  unfold Cst
  rw [Finset.sum_Ico_succ_top hj]
  have : zt r j • incr (fun l => (2 : ℝ) • q l) j = (2 * zt r j) • (q j - q (j - 1)) := by
    simp only [incr, prevM, if_neg (by omega : ¬ j = 0), ← smul_sub, smul_smul]
    rw [mul_comm]
  rw [this]; abel

/-- The constant of the recursion, per row. -/
def Kc (r : ℕ) (q : ℕ → KM k) (L : KM k) (m : ℕ) : ℝ :=
  -(1 / 2) * log (Cst r q L (r + 1)).det -
    ∑ i ∈ Ioc (r - m) r, (zt r i)⁻¹ * (1 / 2 * log ((Cst r q L i).det / (Cst r q L (i + 1)).det))

lemma Kc_succ (q : ℕ → KM k) (L : KM k) {m : ℕ} (hm : m < r) :
    Kc r q L (m + 1) = Kc r q L m - (zt r (r - m))⁻¹ *
      (1 / 2 * log ((Cst r q L (r - m)).det / (Cst r q L (r - m + 1)).det)) := by
  unfold Kc
  have h : Ioc (r - (m + 1)) r = insert (r - m) (Ioc (r - m) r) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp)]
  ring

/-- `M = C_{r+1} − I`. -/
def Mst (r : ℕ) (q : ℕ → KM k) (L : KM k) : KM k := Cst r q L (r + 1) - 1

lemma one_add_Mst (q : ℕ → KM k) (L : KM k) : 1 + Mst r q L = Cst r q L (r + 1) := by unfold Mst; abel

lemma two_mono {q : ℕ → KM k} (hq : MonoT r q) : MonoT r (fun l => (2 : ℝ) • q l) :=
  monoT_smul hq (by norm_num : (0 : ℝ) ≤ 2)

/-- **The recursion of the relaxation**, exactly. -/
theorem xrec_gs {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) :
    ∀ m ≤ r, ∀ ω, Xrec (gPK p k) (lfE (gaussV (E := Fin p × Fin k) 1) (Hgs (Mst r q L) fun l => (2 : ℝ) • q l)) m ω =
      1 / 2 * QF (Cst r q L (r - m + 1))⁻¹ (SpW (fun l => (2 : ℝ) • q l) r m ω) + p * Kc r q L m
  | 0, _, ω => by
      show lfE _ _ ω = _
      have hM : (1 + Mst r q L).PosDef := by rw [one_add_Mst]; exact Cst_pd hq hL le_rfl
      rw [lfE, lfE_gs hM, Real.log_exp, SpW_zero, Nat.sub_zero, one_add_Mst, Kc, Nat.sub_zero, Finset.Ioc_self,
        Finset.sum_empty, sub_zero]
  | m + 1, hm, ω => by
      have ih := xrec_gs hq hL m (by omega)
      have hζ : 0 < zt r (r - m) := zt_pos (by omega)
      have hD := Cst_step (r := r) q L (show 1 ≤ r - m by omega)
      show (zt r (r - m))⁻¹ * log (∫ z, exp (zt r (r - m) *
        Xrec (gPK p k) _ m (Function.update ω _ z)) ∂gPK p k (r - m)) = _
      simp_rw [ih, SpW_update _ (show m < r by omega) ω]
      have hinc : (incr (fun l => (2 : ℝ) • q l) (r - m)).PosSemidef := (two_mono hq).incr_psd (by omega)
      have hl := level_rows (p := p) (C := Cst r q L (r - m + 1)) (Cst_pd hq hL (by omega)) hinc hζ.le
        (by rw [hD]; exact Cst_pd hq hL (by omega)) (SpW (fun l => (2 : ℝ) • q l) r (m + 1) ω) (p * Kc r q L m)
      rw [hl, Real.log_exp, hD, Kc_succ q L (by omega),
        show r - (m + 1) + 1 = r - m by omega]
      field_simp
      ring

end Rec

/-! ### Sums over rows -/

section RowSums

lemma memLp_coord (a : Fin k) (e : ENNReal) (he : e ≠ ⊤) : MemLp (fun y : Fin k → ℝ => y a) e (gaussV (E := Fin k) 1) := by
  have h := measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) a
  exact (memLp_id_gaussianReal' e he).comp_measurePreserving h

lemma memLp_quad (N : KM k) : MemLp (fun y : Fin k → ℝ => y ⬝ᵥ (N *ᵥ y)) 2 (gaussV (E := Fin k) 1) := by
  have e : (fun y : Fin k → ℝ => y ⬝ᵥ (N *ᵥ y)) = fun y => ∑ i, ∑ j, N i j * (y i * y j) := funext fun z => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]; norm_num⟩
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => MemLp.const_mul ?_ _
  exact (memLp_coord i 4 (by simp)).fun_mul (memLp_coord j 4 (by simp))

/-- **Sums of a function of the rows**: mean `p m` and `L¹` deviation at most `√(p Var)`. -/
theorem row_sum_dev {g : (Fin k → ℝ) → ℝ} (hg : MemLp g 2 (gaussV (E := Fin k) 1)) (p : ℕ) :
    Integrable (fun z : Fin p × Fin k → ℝ => ∑ i, g (Xof z i)) (gaussV (E := Fin p × Fin k) 1) ∧
    ∫ z : Fin p × Fin k → ℝ, ∑ i, g (Xof z i) ∂gaussV (E := Fin p × Fin k) 1 = p * ∫ y, g y ∂gaussV (E := Fin k) 1 ∧
    ∫ z : Fin p × Fin k → ℝ, |∑ i, g (Xof z i) - p * ∫ y, g y ∂gaussV (E := Fin k) 1| ∂gaussV (E := Fin p × Fin k) 1 ≤
      √(p * Var[g; gaussV (E := Fin k) 1]) := by
  set γ := gaussV (E := Fin k) 1
  set ν₀ : Measure (Fin p → Fin k → ℝ) := Measure.pi fun _ => γ
  set m := ∫ y, g y ∂γ
  have h := mp_curry' (A := Fin p) (B := Fin k)
  have he : MeasurableEmbedding (fun (f : Fin p × Fin k → ℝ) (a : Fin p) (b : Fin k) => f (a, b)) :=
    (MeasurableEquiv.curry (Fin p) (Fin k) ℝ).measurableEmbedding
  set F : (Fin p → Fin k → ℝ) → ℝ := fun y => ∑ i, g (y i)
  have hmem : ∀ i, MemLp (fun y : Fin p → Fin k → ℝ => g (y i)) 2 ν₀ := fun i =>
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin p => γ) i)
  have hF2 : MemLp F 2 ν₀ := memLp_finsetSum _ fun i _ => hmem i
  have hFi : Integrable F ν₀ := hF2.integrable (by norm_num)
  have hmean : ∫ y, F y ∂ν₀ = p * m := by
    simp only [F]
    rw [integral_finsetSum _ fun i _ => (hmem i).integrable (by norm_num)]
    have : ∀ i : Fin p, ∫ y, g (y i) ∂ν₀ = m := fun i =>
      integral_comp_eval (μ := fun _ : Fin p => γ) (i := i) hg.aestronglyMeasurable
    simp [this]
  have hvar : Var[F; ν₀] = p * Var[g; γ] := by
    have := variance_sum_pi (μ := fun _ : Fin p => γ) (X := fun _ => g) fun _ => hg
    rw [show (∑ i : Fin p, fun ω : Fin p → Fin k → ℝ => g (ω i)) = F by ext y; simp [F]] at this
    rw [this]; simp
  have hc : Integrable (fun y => |F y - p * m|) ν₀ := (hFi.sub (integrable_const _)).abs
  have hdev : ∫ y, |F y - p * m| ∂ν₀ ≤ √(p * Var[g; γ]) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h2 : MemLp (fun y => |F y - p * m|) 2 ν₀ := (hF2.sub (memLp_const _)).abs
    have h3 := variance_nonneg (fun y => |F y - p * m|) ν₀
    rw [variance_eq_sub h2] at h3
    have h4 : ∫ y, ((fun y => |F y - p * m|) ^ 2) y ∂ν₀ = Var[F; ν₀] := by
      rw [variance_eq_integral hF2.aestronglyMeasurable.aemeasurable, hmean]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp [sq_abs])
    rw [h4, hvar] at h3
    linarith
  exact ⟨(h.integrable_comp_emb he).2 hFi, (h.integral_comp he F).trans hmean,
    (h.integral_comp he fun y => |F y - p * m|).le.trans hdev⟩

end RowSums

/-! ### Finiteness, value and deviation -/

section Value

lemma abel_det (a c : ℕ → ℝ) : ∀ N, 1 ≤ N → ∑ i ∈ Ioc 0 N, a i * (c i - c (i + 1)) =
    a 1 * c 1 - ∑ l ∈ Icc 2 N, (a (l - 1) - a l) * c l - a N * c (N + 1) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp; ring
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
    ring

lemma trace_Mst (q : ℕ → KM k) (L : KM k) :
    trace (Mst r q L) = trace L + (∑ l ∈ Icc 1 r, zt r l * trace ((2 : ℝ) • (q l - q (l - 1)))) - k := by
  have h : Ico 1 (r + 1) = Icc 1 r := by ext; simp
  simp only [Mst, Cst, trace_sub, trace_add, trace_sum, trace_smul, trace_one, Fintype.card_fin, h, smul_eq_mul]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The quadratic form of the root. -/
def Nrt (q : ℕ → KM k) (L : KM k) : KM k := msq ((2 : ℝ) • q 0) * L⁻¹ * msq ((2 : ℝ) • q 0)

lemma Cst_one (q : ℕ → KM k) (L : KM k) : Cst r q L 1 = L := by simp [Cst]

lemma xrec_gs_root {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef)
    (ω : Branch (Fin p × Fin k → ℝ) r) :
    Xrec (gPK p k) (lfE (gaussV (E := Fin p × Fin k) 1) (Hgs (Mst r q L) fun l => (2 : ℝ) • q l)) r ω =
      1 / 2 * (∑ i, (Xof (ω 0) i) ⬝ᵥ (Nrt q L *ᵥ Xof (ω 0) i)) + p * Kc r q L r := by
  rw [xrec_gs hq hL r le_rfl, SpW_root, Nat.sub_self, zero_add, Cst_one, QF]
  congr 3
  funext i
  rw [row_mul_symm (msq_symm _), dot_conj, msq_symm, Nrt]

theorem Kc_value (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) :
    trace (L⁻¹ * q 0) + Kc r q L r = Ist r q L - 1 / 2 * trace (Mst r q L) := by
  have h : ∑ i ∈ Ioc (r - r) r, (zt r i)⁻¹ * (1 / 2 * log ((Cst r q L i).det / (Cst r q L (i + 1)).det)) =
      1 / 2 * ∑ i ∈ Ioc 0 r, (1 / zt r i) * (log (Cst r q L i).det - log (Cst r q L (i + 1)).det) := by
    rw [Nat.sub_self, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_Ioc.1 hi
    rw [Real.log_div (Cst_pd hq hL (by omega)).det_pos.ne' (Cst_pd hq hL (by omega)).det_pos.ne']
    ring
  rw [Kc, h, abel_det (fun i => 1 / zt r i) (fun i => log (Cst r q L i).det) r hr, trace_Mst, Ist]
  ring

theorem recFin_gs {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) :
    RecFin (r := r) (gPK p k) (gaussV (E := Fin p × Fin k) 1) (Hgs (Mst r q L) fun l => (2 : ℝ) • q l) where
  leaf := Eventually.of_forall fun ω =>
    integrable_of_exp (lfE_gs (by rw [one_add_Mst]; exact Cst_pd hq hL le_rfl) _ ω)
  step m hm := Eventually.of_forall fun ω => by
    have hζ : 0 < zt r (r - m) := zt_pos (by omega)
    have hD := Cst_step (r := r) q L (show 1 ≤ r - m by omega)
    simp_rw [xrec_gs hq hL m hm.le, SpW_update _ hm ω]
    have hinc : (incr (fun l => (2 : ℝ) • q l) (r - m)).PosSemidef := (two_mono hq).incr_psd (by omega)
    exact integrable_of_exp (level_rows (p := p) (C := Cst r q L (r - m + 1)) (Cst_pd hq hL (by omega)) hinc hζ.le
      (by rw [hD]; exact Cst_pd hq hL (by omega)) (SpW (fun l => (2 : ℝ) • q l) r (m + 1) ω) (p * Kc r q L m))
  root := by
    have h := ((row_sum_dev (memLp_quad (Nrt q L)) p).1.const_mul (1 / 2)).add (integrable_const (p * Kc r q L r))
    have h2 := integrable_brLaw_eval (r := r) (expMom_gPK p k) 0 h
    refine h2.congr (Eventually.of_forall fun ω => ?_)
    rw [xrec_gs_root hq hL]; rfl

/-- **The value of the relaxation**, exactly at every size: `p (I(q,L) − ½ tr M)`. -/
theorem casc_gs (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) :
    casc (r := r) (gPK p k) (lfE (gaussV (E := Fin p × Fin k) 1) (Hgs (Mst r q L) fun l => (2 : ℝ) • q l)) =
      p * (Ist r q L - 1 / 2 * trace (Mst r q L)) := by
  obtain ⟨hI, hm, -⟩ := row_sum_dev (memLp_quad (Nrt q L)) p
  unfold casc
  simp_rw [xrec_gs_root hq hL]
  have mp := measurePreserving_eval (fun i : Fin (r + 1) => gPK p k i) 0
  have h1 : ∫ ω : Branch (Fin p × Fin k → ℝ) r, (1 / 2 * (∑ i, (Xof (ω 0) i) ⬝ᵥ (Nrt q L *ᵥ Xof (ω 0) i)) + p * Kc r q L r)
      ∂brLaw (gPK p k) r = ∫ z, (1 / 2 * (∑ i, (Xof z i) ⬝ᵥ (Nrt q L *ᵥ Xof z i)) + p * Kc r q L r) ∂gaussV (E := Fin p × Fin k) 1 :=
    integral_comp_eval (μ := fun i : Fin (r + 1) => gPK p k i) (i := 0)
      (f := fun z => 1 / 2 * (∑ i, (Xof z i) ⬝ᵥ (Nrt q L *ᵥ Xof z i)) + p * Kc r q L r)
      ((hI.const_mul _).add (integrable_const _)).aestronglyMeasurable
  rw [h1, integral_add (hI.const_mul _) (integrable_const _), integral_const_mul, hm, integral_quad_gaussV, integral_const,
    probReal_univ, one_smul, ← Kc_value hr hq hL]
  have : trace (Nrt q L) = 2 * trace (L⁻¹ * q 0) := by
    rw [Nrt, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, msq_mul_self (hq.zero.smul (by norm_num)),
      Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [this]; ring

lemma measurable_Hgs (M : KM k) (u : ℕ → KM k) :
    Measurable (Function.uncurry (Hgs (p := p) (r := r) M u)) := by
  have hw : Continuous fun x : Branch (Fin p × Fin k → ℝ) r × (Fin p × Fin k → ℝ) => wF u x.1 := by
    unfold wF
    refine continuous_finsetSum _ fun l _ => ?_
    exact (continuous_Xof'.comp ((continuous_apply l).comp continuous_fst)).matrix_mul continuous_const
  have hz : Continuous fun x : Branch (Fin p × Fin k → ℝ) r × (Fin p × Fin k → ℝ) => Xof x.2 :=
    continuous_Xof'.comp continuous_snd
  exact ((hw.matrix_transpose.matrix_mul hz).matrix_trace.sub
    ((continuous_const.matrix_mul (hz.matrix_transpose.matrix_mul hz)).matrix_trace.const_mul _)).measurable

/-- **Deviation of the relaxation**: `E|log 𝒵 − p(I(q,L) − ½ tr M)| ≤ c_r + V√p`. -/
theorem gs_dev : ∃ c : ℕ → ℝ, (∀ r, 0 ≤ c r) ∧ ∀ {k r : ℕ} (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) {L : KM k}
    (hL : L.PosDef), ∃ V, 0 ≤ V ∧ ∀ p : ℕ,
      Integrable (fun x => |logZT (gaussV (E := Fin p × Fin k) 1) (Hgs (r := r) (Mst r q L) fun l => (2 : ℝ) • q l) x -
        p * (Ist r q L - 1 / 2 * trace (Mst r q L))|) (treeLaw (gPK p k)) ∧
      ∫ x, |logZT (gaussV (E := Fin p × Fin k) 1) (Hgs (r := r) (Mst r q L) fun l => (2 : ℝ) • q l) x -
        p * (Ist r q L - 1 / 2 * trace (Mst r q L))| ∂treeLaw (gPK p k) ≤ c r + V * √p := by
  obtain ⟨c, hc⟩ := lem_logZ
  refine ⟨fun r => |c r|, fun r => abs_nonneg _, fun {k r} hr q hq L hL => ?_⟩
  refine ⟨1 / 2 * √(Var[fun y : Fin k → ℝ => y ⬝ᵥ (Nrt q L *ᵥ y); gaussV (E := Fin k) 1]), by positivity, fun p => ?_⟩
  set P := gPK p k
  set H := Hgs (p := p) (r := r) (Mst r q L) fun l => (2 : ℝ) • q l
  have hPp : ∀ l, IsProbabilityMeasure (P l) := fun l => inferInstance
  have hu : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => hPp _
  have hmk : IsProbabilityMeasure (markLaw P) := by unfold markLaw; infer_instance
  have hex : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  have hp1 : IsProbabilityMeasure (treeLaw P) := by unfold treeLaw; infer_instance
  have hfin := recFin_gs (p := p) hq hL
  obtain ⟨-, hI1, hI2⟩ := hc hr P hPp (gaussV (E := Fin p × Fin k) 1) (IsProbabilityMeasure.ne_zero _) H (measurable_Hgs _ _) hfin
  obtain ⟨hJ1, hJ2, hJ3⟩ := row_sum_dev (memLp_quad (Nrt q L)) p
  set S : (Fin p × Fin k → ℝ) → ℝ := fun z => ∑ i, (Xof z i) ⬝ᵥ (Nrt q L *ᵥ Xof z i)
  set m := ∫ y : Fin k → ℝ, y ⬝ᵥ (Nrt q L *ᵥ y) ∂gaussV (E := Fin k) 1
  set J := p * (Ist r q L - 1 / 2 * trace (Mst r q L)) with hJ
  have hroot : MeasurePreserving (fun x : (List ℕ → ℝ) × (List ℕ → (Fin p × Fin k → ℝ)) => x.2 []) (treeLaw P) (P 0) :=
    (measurePreserving_eval_infinitePi (fun u : List ℕ => P u.length) []).comp measurePreserving_snd
  have hJm : J = 1 / 2 * (p * m) + p * Kc r q L r := by
    rw [hJ, ← Kc_value hr hq hL]
    have : m = 2 * trace (L⁻¹ * q 0) := by
      simp only [m]
      rw [integral_quad_gaussV, Nrt, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
        msq_mul_self (hq.zero.smul (by norm_num)), Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [this]; ring
  have hg : ∀ z : Fin p × Fin k → ℝ, |(Xrec P (lfE (gaussV (E := Fin p × Fin k) 1) H) r fun _ => z) - J| =
      1 / 2 * |S z - p * m| := fun z => by
    rw [xrec_gs_root hq hL, hJm, ← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1; simp only [S]; ring
  have hI5 : Integrable (fun z => |(Xrec P (lfE (gaussV (E := Fin p × Fin k) 1) H) r fun _ => z) - J|) (P 0) := by
    simp_rw [hg]; exact ((hJ1.sub (integrable_const _)).abs).const_mul _
  have hI6 : ∫ z, |(Xrec P (lfE (gaussV (E := Fin p × Fin k) 1) H) r fun _ => z) - J| ∂P 0 ≤
      1 / 2 * √(p * Var[fun y : Fin k → ℝ => y ⬝ᵥ (Nrt q L *ᵥ y); gaussV (E := Fin k) 1]) := by
    simp_rw [hg]; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hJ3 (by norm_num)
  have hI7 := hroot.integrable_comp_of_integrable hI5
  have hI8 : ∫ x, |(Xrec P (lfE (gaussV (E := Fin p × Fin k) 1) H) r fun _ => x.2 []) - J| ∂treeLaw P ≤
      1 / 2 * √(p * Var[fun y : Fin k → ℝ => y ⬝ᵥ (Nrt q L *ᵥ y); gaussV (E := Fin k) 1]) := by
    have h := integral_map (μ := treeLaw P) (f := fun z => |(Xrec P (lfE (gaussV (E := Fin p × Fin k) 1) H) r fun _ => z) - J|)
      hroot.measurable.aemeasurable (by rw [hroot.map_eq]; exact hI5.aestronglyMeasurable)
    rw [hroot.map_eq] at h
    exact h.symm.le.trans hI6
  have hint := (treeMeas_good_ae hr P (gaussV (E := Fin p × Fin k) 1) (IsProbabilityMeasure.ne_zero _) (measurable_Hgs _ _) hfin).1
  have hI9 : Integrable (fun x => |logZT (gaussV (E := Fin p × Fin k) 1) H x - J|) (treeLaw P) :=
    (hint.sub (integrable_const J)).abs
  refine ⟨hI9, (integral_mono hI9 (hI1.abs.add hI7) fun x => ?_).trans ?_⟩
  · have := abs_add_le (logZT (gaussV (E := Fin p × Fin k) 1) H x - Xrec P (lfE (gaussV (E := Fin p × Fin k) 1) H) r fun _ => x.2 [])
      ((Xrec P (lfE (gaussV (E := Fin p × Fin k) 1) H) r fun _ => x.2 []) - J)
    simpa using this
  · refine (integral_add hI1.abs hI7).le.trans ?_
    refine add_le_add (hI2.trans (le_abs_self _)) (hI8.trans (le_of_eq ?_))
    rw [Real.sqrt_mul (Nat.cast_nonneg p)]; ring

end Value

end GaussianComparison.Cascade
