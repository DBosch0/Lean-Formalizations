/-
Paper III, `sec:spectral`: `lem:pairangle` (pairs at a fixed angle, given the spectrum).

The proof follows the paper, with one simplification. Let `g_y(w₁, w₂) = P(Vᵀw₁ ∈ A_y, Vᵀw₂ ∈ A_y)` for `V` Haar
on the coset. Left invariance makes `g_y` invariant under `SO(p)`, which acts transitively on pairs at a given angle
when `p ≥ 3`. So `g_y` depends only on the angle. Instead of the paper's map `T`, we compare the pairs
`(e₁, cos θ e₁ + sin θ e₂)` and `(e₁, cos φ e₁ + sin φ e₂)` directly: their second vectors are at distance
`≤ |φ − θ|`, so `g_{y'}(φ) ≥ g_y(θ)` with `y' = y + 4‖Λ‖δ`. Averaging over two independent uniform vectors, whose
angle has density `∝ sin^{p−2}φ` (`Limit/Overlap.lean`), and restricting to an interval `J` of length `δ` gives the
bound. Two independent uniform vectors stay independent and uniform after applying a fixed rotation `Vᵀ`, so
`q(y')² = E g_{y'}(u, u')`.

**Status: proved** (no `sorry`).
-/
import GaussianComparison.Limit.Spectral

open Finset Real MeasureTheory Matrix Filter Topology Set ProbabilityTheory
open scoped ENNReal
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### Vectors as columns -/

lemma frob_sq_le {p : ℕ} (a b : Mat p 1) : frob a b ^ 2 ≤ sqn a * sqn b := by
  simp only [sqn, frob, Fin.sum_univ_one]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _ |>.trans (le_of_eq (by simp [pow_two]))

lemma sqn_nonneg' {p : ℕ} (a : Mat p 1) : 0 ≤ sqn a := by
  simp only [sqn, frob]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma abs_frob_le {p : ℕ} (a b : Mat p 1) : |frob a b| ≤ √(sqn a) * √(sqn b) := by
  rw [← Real.sqrt_mul (sqn_nonneg' a), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (frob_sq_le a b)

lemma quadF_eq_frob {p : ℕ} (Λ : Matrix (Fin p) (Fin p) ℝ) (a : Mat p 1) : quadF Λ a = frob a (Λ * a) := by
  rw [frob_eq_trace, Matrix.trace_fin_one, quadF, Matrix.mul_assoc]

/-- The column `a` as a vector. -/
def cv {p : ℕ} (a : Mat p 1) : Fin p → ℝ := fun i => a i 0

lemma sqn_mul_eq {p : ℕ} (Λ : Matrix (Fin p) (Fin p) ℝ) (a : Mat p 1) :
    sqn (Λ * a) = (Λ *ᵥ cv a) ⬝ᵥ (Λ *ᵥ cv a) := by
  simp [sqn, frob, cv, Matrix.mul_apply, mulVec, dotProduct]

lemma sqn_eq_cv {p : ℕ} (a : Mat p 1) : sqn a = cv a ⬝ᵥ cv a := by
  simp [sqn, frob, cv, dotProduct]

lemma opn_nonneg {m l : ℕ} (A : Matrix (Fin m) (Fin l) ℝ) : 0 ≤ opn A := by
  refine Real.sSup_nonneg fun r ⟨v, _, hr⟩ => hr ▸ Real.sqrt_nonneg _

lemma opn_bddAbove {m l : ℕ} (A : Matrix (Fin m) (Fin l) ℝ) :
    BddAbove {r | ∃ v : Fin l → ℝ, v ⬝ᵥ v = 1 ∧ r = √((A *ᵥ v) ⬝ᵥ (A *ᵥ v))} := by
  refine ⟨√(∑ i, ∑ k, A i k ^ 2), fun r ⟨v, hv, hr⟩ => hr ▸ Real.sqrt_le_sqrt ?_⟩
  simp only [dotProduct, mulVec]
  calc ∑ i, (∑ k, A i k * v k) * (∑ k, A i k * v k) ≤ ∑ i, (∑ k, A i k ^ 2) * (∑ k, v k ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← pow_two]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ∑ i, ∑ k, A i k ^ 2 := by
        have : ∑ k, v k ^ 2 = 1 := by simpa [dotProduct, pow_two] using hv
        simp [this]

lemma norm_mulVec_le_opn {m l : ℕ} (A : Matrix (Fin m) (Fin l) ℝ) (v : Fin l → ℝ) :
    √((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ opn A * √(v ⬝ᵥ v) := by
  set s := v ⬝ᵥ v
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases hs.eq_or_lt with h0 | hpos
  · have hv : v = 0 := by
      funext i
      have : ∑ k, v k * v k = 0 := h0.symm
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (v k)).1 this i (mem_univ _)
      simpa using this
    simp only [hv, mulVec_zero, dotProduct_zero, Real.sqrt_zero]
    exact mul_nonneg (opn_nonneg A) (Real.sqrt_nonneg _)
  · set c := √s
    have hc : 0 < c := Real.sqrt_pos.2 hpos
    set w := c⁻¹ • v
    have hw : w ⬝ᵥ w = 1 := by
      simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs, inv_mul_cancel₀ hpos.ne']
    have hle := le_csSup (opn_bddAbove A) ⟨w, hw, rfl⟩
    have hAw : A *ᵥ w = c⁻¹ • (A *ᵥ v) := by simp [w, mulVec_smul]
    rw [hAw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hle
    have := mul_le_mul_of_nonneg_right hle hc.le
    rwa [mul_comm (c⁻¹), mul_assoc, inv_mul_cancel₀ hc.ne', mul_one] at this

lemma sqrt_sqn_mul_le {p : ℕ} (Λ : Matrix (Fin p) (Fin p) ℝ) (a : Mat p 1) :
    √(sqn (Λ * a)) ≤ opn Λ * √(sqn a) := by
  rw [sqn_mul_eq, sqn_eq_cv]; exact norm_mulVec_le_opn Λ (cv a)

/-- `|aᵀΛa − bᵀΛb| ≤ 2‖Λ‖|a − b|` for unit `a`, `b` and symmetric `Λ`. -/
lemma abs_quadF_sub_le {p : ℕ} {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.IsSymm) {a b : Mat p 1}
    (ha : sqn a = 1) (hb : sqn b = 1) :
    |quadF Λ a - quadF Λ b| ≤ 2 * opn Λ * √(sqn (a - b)) := by
  have e : quadF Λ a - quadF Λ b = frob (a - b) (Λ * a) + frob (Λ * b) (a - b) := by
    have hT : Λᵀ = Λ := hΛ
    have h2 : frob (Λ * b) a = frob b (Λ * a) := by
      have := frob_mul_left b a Λ; rw [hT] at this; exact this.symm
    rw [quadF_eq_frob, quadF_eq_frob, frob_sub_left, frob_sub_right, h2, frob_comm (Λ * b) b]
    ring
  rw [e]
  have h1 := abs_frob_le (a - b) (Λ * a)
  have h2 := abs_frob_le (Λ * b) (a - b)
  have h3 := sqrt_sqn_mul_le Λ a
  have h4 := sqrt_sqn_mul_le Λ b
  rw [ha, Real.sqrt_one, mul_one] at h3
  rw [hb, Real.sqrt_one, mul_one] at h4
  have hn := Real.sqrt_nonneg (sqn (a - b))
  calc _ ≤ |frob (a - b) (Λ * a)| + |frob (Λ * b) (a - b)| := abs_add_le _ _
    _ ≤ √(sqn (a - b)) * opn Λ + opn Λ * √(sqn (a - b)) := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_left h3 hn)
        · exact h2.trans (mul_le_mul_of_nonneg_right h4 hn)
    _ = _ := by ring

/-! ### Pairs of unit vectors in a coordinate plane -/

/-- The `k`-th basis column. -/
def bvec {p : ℕ} (k : Fin p) : Mat p 1 := Matrix.of fun i _ => if i = k then 1 else 0

/-- `cos θ e_{i₀} + sin θ e_{i₁}`. -/
def pairVec {p : ℕ} (i0 i1 : Fin p) (θ : ℝ) : Mat p 1 := cos θ • bvec i0 + sin θ • bvec i1

lemma frob_bvec {p : ℕ} (a b : Fin p) : frob (bvec a) (bvec b) = if a = b then 1 else 0 := by
  simp only [frob, bvec, Matrix.of_apply, Fin.sum_univ_one]
  by_cases h : a = b
  · subst h; simp [Finset.sum_ite_eq']
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ha : i = a
    · subst ha; simp [h]
    · simp [ha]

lemma sqn_comb {p : ℕ} {i0 i1 : Fin p} (h01 : i0 ≠ i1) (x y : ℝ) :
    sqn (x • bvec i0 + y • bvec i1) = x ^ 2 + y ^ 2 := by
  simp only [sqn, frob_add_left, frob_add_right, frob_smul_left, frob_smul_right, frob_bvec, h01,
    h01.symm, ite_true, ite_false]
  ring

lemma sqn_pairVec {p : ℕ} {i0 i1 : Fin p} (h01 : i0 ≠ i1) (θ : ℝ) : sqn (pairVec i0 i1 θ) = 1 := by
  rw [pairVec, sqn_comb h01, cos_sq_add_sin_sq]

lemma sqn_bvec {p : ℕ} (i0 : Fin p) : sqn (bvec i0) = 1 := by simp [sqn, frob_bvec]

lemma frob_bvec_pairVec {p : ℕ} {i0 i1 : Fin p} (h01 : i0 ≠ i1) (θ : ℝ) :
    frob (bvec i0) (pairVec i0 i1 θ) = cos θ := by
  simp [pairVec, frob_add_right, frob_smul_right, frob_bvec, h01]

lemma sqn_pairVec_sub {p : ℕ} {i0 i1 : Fin p} (h01 : i0 ≠ i1) (θ φ : ℝ) :
    sqn (pairVec i0 i1 θ - pairVec i0 i1 φ) ≤ (θ - φ) ^ 2 := by
  have e : pairVec i0 i1 θ - pairVec i0 i1 φ = (cos θ - cos φ) • bvec i0 + (sin θ - sin φ) • bvec i1 := by
    simp only [pairVec, sub_smul]; abel
  rw [e, sqn_comb h01]
  have h1 : (cos θ - cos φ) ^ 2 + (sin θ - sin φ) ^ 2 = 2 - 2 * cos (θ - φ) := by
    rw [cos_sub]; nlinarith [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq φ]
  rw [h1]
  have := Real.one_sub_sq_div_two_le_cos (x := θ - φ)
  linarith

/-! ### `SO(p)` acts transitively on pairs at a given angle (`p ≥ 3`) -/

/-- The `p × 2` matrix with columns `a`, `b`. -/
def cols2 {p : ℕ} (a b : Mat p 1) : Mat p 2 := Matrix.of fun i k => if k = 0 then a i 0 else b i 0

lemma cols2_gram {p : ℕ} (a b : Mat p 1) :
    (cols2 a b)ᵀ * cols2 a b = !![frob a a, frob a b; frob b a, frob b b] := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [cols2, Matrix.mul_apply, frob]

lemma mul_col_of_cols2 {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} {a b a' b' : Mat p 1}
    (h : O * cols2 a b = cols2 a' b') : O * a = a' ∧ O * b = b' := by
  constructor
  · ext i j
    have := congrFun (congrFun h i) 0
    simpa [cols2, Matrix.mul_apply, Fin.fin_one_eq_zero j] using this
  · ext i j
    have := congrFun (congrFun h i) 1
    simpa [cols2, Matrix.mul_apply, Fin.fin_one_eq_zero j] using this

lemma det_orth_sq {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) : O.det = 1 ∨ O.det = -1 := by
  have h := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have : (O.det - 1) * (O.det + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; linarith

/-- The reflection in the coordinate `i₂`. -/
def refl {p : ℕ} (i2 : Fin p) : Matrix (Fin p) (Fin p) ℝ := diagonal fun i => if i = i2 then -1 else 1

lemma refl_orth {p : ℕ} (i2 : Fin p) : (refl i2)ᵀ * refl i2 = 1 := by
  rw [refl, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; split_ifs <;> norm_num

lemma det_refl {p : ℕ} (i2 : Fin p) : (refl i2).det = -1 := by
  rw [refl, det_diagonal]; simp [Finset.prod_ite_eq']

lemma refl_bvec {p : ℕ} {i2 k : Fin p} (h : k ≠ i2) : refl i2 * bvec k = bvec k := by
  ext i j
  simp only [refl, bvec, Matrix.diagonal_mul, Matrix.of_apply]
  by_cases hi : i = k
  · subst hi; simp [h]
  · simp [hi]

/-- **Transitivity.** For `p ≥ 3`, unit `w₁`, `w₂` with `w₁·w₂ = c ∈ (−1,1)` there is `O ∈ SO(p)` with `Oe₀ = w₁`,
`O(cos φ e₀ + sin φ e₁) = w₂`, `φ = arccos c`. -/
lemma exists_SO_pair {p : ℕ} {i0 i1 i2 : Fin p} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    {w₁ w₂ : Mat p 1} (h1 : sqn w₁ = 1) (h2 : sqn w₂ = 1) {c : ℝ} (hc : frob w₁ w₂ = c)
    (hc1 : c ∈ Ioo (-1 : ℝ) 1) :
    ∃ O ∈ specialOrthogonalGroup (Fin p) ℝ, O * bvec i0 = w₁ ∧ O * pairVec i0 i1 (arccos c) = w₂ := by
  have hp : 0 < p := Fin.pos i0
  have hs2 : 0 < 1 - c ^ 2 := by nlinarith [hc1.1, hc1.2]
  set s := √(1 - c ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 hs2
  set wp : Mat p 1 := s⁻¹ • (w₂ - c • w₁)
  have hw1 : frob w₁ w₁ = 1 := h1
  have hw2 : frob w₂ w₂ = 1 := h2
  have h21 : frob w₂ w₁ = c := by rw [frob_comm]; exact hc
  have hwp1 : frob w₁ wp = 0 := by
    simp only [wp, frob_smul_right, frob_sub_right, frob_smul_right, hw1, hc]; ring
  have hwpp : frob wp wp = 1 := by
    simp only [wp, frob_smul_left, frob_smul_right, frob_sub_left, frob_sub_right, frob_smul_left,
      frob_smul_right, hw1, hw2, hc, h21]
    have hs2' : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hs2.le
    field_simp
    nlinarith [hs2']
  have hU : (cols2 (bvec i0) (bvec i1))ᵀ * cols2 (bvec i0) (bvec i1) = 1 := by
    rw [cols2_gram]; simp [frob_bvec, h01, h01.symm]; exact (Matrix.one_fin_two).symm
  have hU' : (cols2 w₁ wp)ᵀ * cols2 w₁ wp = 1 := by
    rw [cols2_gram, frob_comm wp w₁, hwp1, hwpp, hw1]; exact (Matrix.one_fin_two).symm
  obtain ⟨O, hOg, hOU⟩ := exists_orth_map_orthonormal_cols hp _ _ hU hU'
  obtain ⟨hO0, hO1⟩ := mul_col_of_cols2 hOU
  have hO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hOg
  have hpv : ∀ O' : Matrix (Fin p) (Fin p) ℝ, O' * bvec i0 = w₁ → O' * bvec i1 = wp →
      O' * pairVec i0 i1 (arccos c) = w₂ := by
    intro O' h0 h1'
    rw [pairVec, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, h0, h1',
      cos_arccos hc1.1.le hc1.2.le, sin_arccos]
    change c • w₁ + s • (s⁻¹ • (w₂ - c • w₁)) = w₂
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  rcases det_orth_sq hO with hd | hd
  · exact ⟨O, (Matrix.mem_specialOrthogonalGroup_iff).2 ⟨hOg, hd⟩, hO0, hpv O hO0 hO1⟩
  · refine ⟨O * refl i2, (Matrix.mem_specialOrthogonalGroup_iff).2 ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Submonoid.mul_mem _ hOg ((Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).2 (refl_orth i2))
    · rw [Matrix.det_mul, hd, det_refl]; norm_num
    · rw [Matrix.mul_assoc, refl_bvec h02, hO0]
    · refine hpv _ ?_ ?_
      · rw [Matrix.mul_assoc, refl_bvec h02, hO0]
      · rw [Matrix.mul_assoc, refl_bvec h12, hO1]

/-! ### Uniform vectors on the unit sphere -/

lemma measurable_smul_mat {p : ℕ} (c : ℝ) : Measurable fun R : Mat p 1 => c • R := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  exact (measurable_mat_entry i j).const_mul c

lemma measurable_mul_mat {p : ℕ} (O : Matrix (Fin p) (Fin p) ℝ) : Measurable fun R : Mat p 1 => O * R :=
  (continuous_const.matrix_mul continuous_id).measurable

lemma isProbabilityMeasure_unitUnif (p : ℕ) : IsProbabilityMeasure (unitUnif p) := by
  have := isProbabilityMeasure_shellUnif p
  exact (Measure.isProbabilityMeasure_map_iff (measurable_smul_mat _).aemeasurable).2 inferInstance

lemma ae_sqn_unitUnif {p : ℕ} (hp : 0 < p) : ∀ᵐ u ∂unitUnif p, sqn u = 1 := by
  have hms : MeasurableSet {u : Mat p 1 | sqn u = 1} :=
    (isClosed_eq (by unfold sqn frob; fun_prop) continuous_const).measurableSet
  rw [unitUnif, ae_map_iff (measurable_smul_mat _).aemeasurable hms]
  filter_upwards [ae_sqn_shellUnif hp] with R hR
  show sqn ((√(p : ℝ))⁻¹ • R) = 1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  simp only [sqn, frob_smul_left, frob_smul_right]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp0.le]
  change (p : ℝ)⁻¹ * sqn R = 1
  rw [hR, inv_mul_cancel₀ hp0.ne']

lemma unitUnif_map_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    (unitUnif p).map (fun u => O * u) = unitUnif p := by
  rw [unitUnif, Measure.map_map (measurable_mul_mat O) (measurable_smul_mat _)]
  have : (fun u => O * u) ∘ (fun R : Mat p 1 => (√(p : ℝ))⁻¹ • R) =
      (fun R : Mat p 1 => (√(p : ℝ))⁻¹ • R) ∘ (fun u => O * u) := by
    funext R; simp [Matrix.mul_smul]
  rw [this, ← Measure.map_map (measurable_smul_mat _) (measurable_mul_mat O), shellUnif_map_orth hO]

/-- **The overlap law on the unit sphere.** -/
lemma lintegral_unit_pair {p : ℕ} (hp : 2 ≤ p) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F (frob z.1 z.2) ∂((unitUnif p).prod (unitUnif p)) =
      (∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (p - 2)) * F (cos θ)) / Bsin (p - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have := isProbabilityMeasure_shellUnif (m + 1)
  rw [unitUnif]
  set c : ℝ := (√((m + 1 : ℕ) : ℝ))⁻¹
  have hfr : Measurable fun z : Mat (m + 1) 1 × Mat (m + 1) 1 => frob z.1 z.2 := by
    unfold frob; fun_prop
  have hsc : Measurable (Prod.map (fun R : Mat (m + 1) 1 => c • R) fun R : Mat (m + 1) 1 => c • R) :=
    (measurable_smul_mat c).prodMap (measurable_smul_mat c)
  rw [Measure.map_prod_map _ _ (measurable_smul_mat _) (measurable_smul_mat _),
    lintegral_map (f := fun z : Mat (m + 1) 1 × Mat (m + 1) 1 => F (frob z.1 z.2)) (hF.comp hfr) hsc]
  have e0 : ∀ z : Mat (m + 1) 1 × Mat (m + 1) 1,
      frob (Prod.map (fun R : Mat (m + 1) 1 => c • R) (fun R => c • R) z).1
        (Prod.map (fun R : Mat (m + 1) 1 => c • R) (fun R => c • R) z).2 = frob z.1 z.2 / (m + 1 : ℕ) := by
    intro z
    simp only [Prod.map_fst, Prod.map_snd, frob_smul_left, frob_smul_right, c]
    have hp0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp0.le]; ring
  simp only [e0]
  have hG : Measurable fun z : Mat (m + 1) 1 × Mat (m + 1) 1 => F (frob z.1 z.2 / (m + 1 : ℕ)) :=
    hF.comp (hfr.div_const _)
  rw [lintegral_prod _ hG.aemeasurable]
  have e2 : ∀ᵐ R ∂shellUnif (m + 1), ∫⁻ R', F (frob R R' / (m + 1 : ℕ)) ∂shellUnif (m + 1) =
      (∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ)) / Bsin m := by
    filter_upwards [ae_sqn_shellUnif (Nat.succ_pos m)] with R hR
    exact lintegral_overlap_law hm hR F hF
  rw [lintegral_congr_ae e2, lintegral_const, measure_univ, mul_one]
  simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]

/-- `∫₀^π sin^{p−2}` in `ℝ≥0∞` is `κ_p`. -/
lemma Bsin_eq_kappa {p : ℕ} (hp : 2 ≤ p) : Bsin (p - 1) = ENNReal.ofReal (kappaP p) := by
  rw [Bsin, kappaP, intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · simp only [show p - 1 - 1 = p - 2 by omega]
  · exact ((continuous_sin.pow _).integrableOn_Icc (a := 0) (b := π)).mono_set Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ =>
      pow_nonneg (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le _

/-- The interval `J` of the proof: length `δ`, inside `(0, π)`, within `2δ` of `θ`, and `sin ≥ sin θ cos 2δ` on it. -/
lemma exists_J {θ δ : ℝ} (hθ : θ ∈ Ioo 0 π) (hδ : δ ∈ Ioo 0 (π / 8)) :
    ∃ a, Icc a (a + δ) ⊆ Ioo 0 π ∧ ∀ φ ∈ Icc a (a + δ), |φ - θ| ≤ 2 * δ ∧ sin θ * cos (2 * δ) ≤ sin φ := by
  have hpi := pi_pos
  have hs : 0 ≤ sin θ := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have hc1 : cos (2 * δ) ≤ 1 := cos_le_one _
  have hc0 : 0 ≤ cos (2 * δ) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hδ.1]) (by linarith [hδ.2])
  by_cases h1 : θ ≤ π / 2 - δ
  · refine ⟨θ, fun φ hφ => ⟨by linarith [hφ.1, hθ.1], by linarith [hφ.2]⟩, fun φ hφ => ⟨?_, ?_⟩⟩
    · rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2, hδ.1]
    · have : sin θ ≤ sin φ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1]) (by linarith [hφ.2]) hφ.1
      nlinarith
  by_cases h2 : π / 2 + δ ≤ θ
  · refine ⟨θ - δ, fun φ hφ => ⟨by linarith [hφ.1], by linarith [hφ.2, hθ.2]⟩, fun φ hφ => ⟨?_, ?_⟩⟩
    · rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2, hδ.1]
    · have : sin (π - θ) ≤ sin (π - φ) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.2]) (by linarith [hφ.1]) (by linarith [hφ.2])
      rw [sin_pi_sub, sin_pi_sub] at this
      nlinarith
  push Not at h1 h2
  refine ⟨π / 2 - δ / 2, fun φ hφ => ⟨by linarith [hφ.1, hδ.2], by linarith [hφ.2, hδ.2]⟩,
    fun φ hφ => ⟨?_, ?_⟩⟩
  · rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2, hδ.1]
  · have hcos : cos (2 * δ) ≤ sin φ := by
      rw [← cos_sub_pi_div_two, ← cos_abs (φ - π / 2)]
      refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [hδ.2]) ?_
      rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2, hδ.1]
    have : sin θ ≤ 1 := sin_le_one θ
    nlinarith

/-! ### Proof of `lem:pairangle` -/

/-- **`lem:pairangle`** (pairs at a fixed angle, given the spectrum). Let `p ≥ 3`, `u₁, u₂` unit vectors at angle
`θ ∈ (0, π)`, `V` Haar on a coset of `SO(p)`, `Λ` symmetric (deterministic: `V` is independent of `Λ`),
`A_y = {v : vᵀΛv ≤ y}` and `q(y) = P(u ∈ A_y)` for `u` uniform. For `δ ∈ (0, π/8)`:
`P(Vᵀu₁ ∈ A_y, Vᵀu₂ ∈ A_y) ≤ (κ_p/δ)(sin θ cos 2δ)^{−(p−2)} q(y + 4‖Λ‖δ)²`. -/
theorem lem_pairangle {p : ℕ} (hp : 3 ≤ p) (u₁ u₂ : Mat p 1) (hu₁ : sqn u₁ = 1) (hu₂ : sqn u₂ = 1) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) (hang : frob u₁ u₂ = cos θ) (η : Measure (Matrix (Fin p) (Fin p) ℝ)) (hη : IsHaarSO p η)
    (V₀ : Matrix (Fin p) (Fin p) ℝ) (hV₀ : V₀ ∈ orthogonalGroup (Fin p) ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ)
    (hΛ : Λ.IsSymm) (y δ : ℝ) (hδ : δ ∈ Ioo 0 (π / 8)) :
    (haarCoset η V₀).real {V | quadF Λ (Vᵀ * u₁) ≤ y ∧ quadF Λ (Vᵀ * u₂) ≤ y} ≤
      kappaP p / δ * (sin θ * cos (2 * δ)) ^ (-((p : ℝ) - 2)) *
        (unitUnif p).real {u | quadF Λ u ≤ y + 4 * opn Λ * δ} ^ 2 := by
  -- indices and basic facts
  set i0 : Fin p := ⟨0, by omega⟩
  set i1 : Fin p := ⟨1, by omega⟩
  set i2 : Fin p := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hp0 : 0 < p := by omega
  have := hη.prob
  have hV₀m : Measurable fun V : Matrix (Fin p) (Fin p) ℝ => V₀ * V :=
    (continuous_const.matrix_mul continuous_id).measurable
  set η' := haarCoset η V₀
  have hη' : IsProbabilityMeasure η' :=
    (Measure.isProbabilityMeasure_map_iff hV₀m.aemeasurable).2 inferInstance
  have hV₀o : V₀ᵀ * V₀ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hV₀
  have hV₀o' : V₀ * V₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hV₀
  set y' := y + 4 * opn Λ * δ
  have hyy' : y ≤ y' := by have := opn_nonneg Λ; have := hδ.1; simp only [y']; nlinarith
  -- the pair probabilities `g`
  set g : ℝ → Mat p 1 → Mat p 1 → ℝ≥0∞ := fun y w₁ w₂ =>
    η' {V | quadF Λ (Vᵀ * w₁) ≤ y ∧ quadF Λ (Vᵀ * w₂) ≤ y}
  have hqc : ∀ w : Mat p 1, Continuous fun V : Matrix (Fin p) (Fin p) ℝ => quadF Λ (Vᵀ * w) := fun w => by
    unfold quadF; fun_prop
  have hset : ∀ (y : ℝ) (w₁ w₂ : Mat p 1), MeasurableSet
      {V : Matrix (Fin p) (Fin p) ℝ | quadF Λ (Vᵀ * w₁) ≤ y ∧ quadF Λ (Vᵀ * w₂) ≤ y} := fun y w₁ w₂ =>
    ((isClosed_le (hqc w₁) continuous_const).inter (isClosed_le (hqc w₂) continuous_const)).measurableSet
  -- `g` is invariant under `SO(p)`
  have hinv : ∀ y w₁ w₂, ∀ O ∈ specialOrthogonalGroup (Fin p) ℝ, g y (O * w₁) (O * w₂) = g y w₁ w₂ := by
    intro y w₁ w₂ O hO
    obtain ⟨hOo, hOd⟩ := (Matrix.mem_specialOrthogonalGroup_iff).1 hO
    have hOo' : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hOo
    set S := V₀ᵀ * Oᵀ * V₀
    have hS : S ∈ specialOrthogonalGroup (Fin p) ℝ := by
      refine (Matrix.mem_specialOrthogonalGroup_iff).2 ⟨(Matrix.mem_orthogonalGroup_iff' _ _).2 ?_, ?_⟩
      · simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V₀ V₀ᵀ, hV₀o', Matrix.one_mul, ← Matrix.mul_assoc O Oᵀ, hOo', Matrix.one_mul, hV₀o]
      · have h := congrArg Matrix.det hV₀o
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
        simp only [S, Matrix.det_mul, Matrix.det_transpose, hOd]
        linarith
    have hSm : Measurable fun W : Matrix (Fin p) (Fin p) ℝ => S * W :=
      (continuous_const.matrix_mul continuous_id).measurable
    simp only [g, η', haarCoset]
    rw [Measure.map_apply hV₀m (hset _ _ _), Measure.map_apply hV₀m (hset _ _ _)]
    conv_rhs => rw [← hη.inv S hS]
    rw [Measure.map_apply hSm (hV₀m (hset _ _ _))]
    congr 1
    ext W
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hVS : V₀ * (S * W) = Oᵀ * (V₀ * W) := by
      simp only [S, ← Matrix.mul_assoc, hV₀o', Matrix.one_mul]
    have e : ∀ w : Mat p 1, (V₀ * (S * W))ᵀ * w = (V₀ * W)ᵀ * (O * w) := fun w => by
      rw [hVS, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [e, e]
  -- so `g` depends only on the angle
  have hangle : ∀ y (w₁ w₂ : Mat p 1) c, sqn w₁ = 1 → sqn w₂ = 1 → frob w₁ w₂ = c → c ∈ Ioo (-1 : ℝ) 1 →
      g y w₁ w₂ = g y (bvec i0) (pairVec i0 i1 (arccos c)) := by
    intro y w₁ w₂ c h1 h2 hc hc1
    obtain ⟨O, hO, hO0, hO1⟩ := exists_SO_pair h01 h02 h12 h1 h2 hc hc1
    rw [← hO0, ← hO1, hinv y _ _ O hO]
  -- `V` is orthogonal almost surely
  have hae : ∀ᵐ V ∂η', V * Vᵀ = 1 := by
    have hms : MeasurableSet {V : Matrix (Fin p) (Fin p) ℝ | V * Vᵀ = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [show η' = η.map fun V => V₀ * V from rfl, ae_map_iff hV₀m.aemeasurable hms]
    filter_upwards [hη.supp] with W hW
    have hW' : W * Wᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).1 ((Matrix.mem_specialOrthogonalGroup_iff).1 hW).1
    show V₀ * W * (V₀ * W)ᵀ = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW', Matrix.one_mul, hV₀o']
  -- moving the second vector by `≤ 2δ` raises the threshold by `4‖Λ‖δ`
  have hcmp : ∀ φ, |φ - θ| ≤ 2 * δ →
      g y (bvec i0) (pairVec i0 i1 θ) ≤ g y' (bvec i0) (pairVec i0 i1 φ) := by
    intro φ hφ
    refine measure_mono_ae ?_
    filter_upwards [hae] with V hV hVs
    obtain ⟨hq1, hq2⟩ := hVs
    have hVt : (Vᵀ)ᵀ * Vᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hV
    refine ⟨hq1.trans hyy', ?_⟩
    have hu1 : sqn (Vᵀ * pairVec i0 i1 φ) = 1 := by rw [sqn_mul_orth hVt, sqn_pairVec h01]
    have hu2 : sqn (Vᵀ * pairVec i0 i1 θ) = 1 := by rw [sqn_mul_orth hVt, sqn_pairVec h01]
    have hd := abs_quadF_sub_le hΛ hu1 hu2
    rw [← Matrix.mul_sub, sqn_mul_orth hVt] at hd
    have hdist : √(sqn (pairVec i0 i1 φ - pairVec i0 i1 θ)) ≤ 2 * δ := by
      calc √(sqn (pairVec i0 i1 φ - pairVec i0 i1 θ)) ≤ √((φ - θ) ^ 2) :=
            Real.sqrt_le_sqrt (sqn_pairVec_sub h01 φ θ)
        _ = |φ - θ| := Real.sqrt_sq_eq_abs _
        _ ≤ 2 * δ := hφ
    have hop := opn_nonneg Λ
    have := (abs_le.1 hd).2
    simp only [y']
    nlinarith
  -- `q(y')² = E g_{y'}(u, u')` for independent uniform `u`, `u'`
  set μ := unitUnif p
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_unitUnif p
  set A : Set (Mat p 1) := {u | quadF Λ u ≤ y'}
  have hcA : Continuous fun u : Mat p 1 => quadF Λ u := by unfold quadF; fun_prop
  have hA : MeasurableSet A := (isClosed_le hcA continuous_const).measurableSet
  set Sb : Set (Matrix (Fin p) (Fin p) ℝ × (Mat p 1 × Mat p 1)) :=
    {x | quadF Λ (x.1ᵀ * x.2.1) ≤ y' ∧ quadF Λ (x.1ᵀ * x.2.2) ≤ y'}
  have hc1 : Continuous fun x : Matrix (Fin p) (Fin p) ℝ × (Mat p 1 × Mat p 1) => quadF Λ (x.1ᵀ * x.2.1) := by
    unfold quadF; fun_prop
  have hc2 : Continuous fun x : Matrix (Fin p) (Fin p) ℝ × (Mat p 1 × Mat p 1) => quadF Λ (x.1ᵀ * x.2.2) := by
    unfold quadF; fun_prop
  have hSb : MeasurableSet Sb :=
    ((isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const)).measurableSet
  have hq1 : (η'.prod (μ.prod μ)) Sb = μ A ^ 2 := by
    rw [Measure.prod_apply hSb]
    have h : ∀ᵐ V ∂η', (μ.prod μ) (Prod.mk V ⁻¹' Sb) = μ A ^ 2 := by
      filter_upwards [hae] with V hV
      have hO : (Vᵀ)ᵀ * Vᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hV
      have hT : Measurable (Prod.map (fun u : Mat p 1 => Vᵀ * u) fun u : Mat p 1 => Vᵀ * u) :=
        (measurable_mul_mat _).prodMap (measurable_mul_mat _)
      have hpre : Prod.mk V ⁻¹' Sb = Prod.map (fun u : Mat p 1 => Vᵀ * u) (fun u => Vᵀ * u) ⁻¹' (A ×ˢ A) := by
        ext z; simp [Sb, A]
      rw [hpre, ← Measure.map_apply hT (hA.prod hA), ← Measure.map_prod_map _ _ (measurable_mul_mat _)
        (measurable_mul_mat _), unitUnif_map_orth hO, Measure.prod_prod, pow_two]
    rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]
  have hq2 : (η'.prod (μ.prod μ)) Sb = ∫⁻ z, g y' z.1 z.2 ∂(μ.prod μ) := by
    rw [Measure.prod_apply_symm hSb]; rfl
  -- the angle function
  set F : ℝ → ℝ≥0∞ := fun c => if c ∈ Ioo (-1 : ℝ) 1 then g y' (bvec i0) (pairVec i0 i1 (arccos c)) else 0
  have hFm : Measurable F := by
    have hT : MeasurableSet {x : ℝ × Matrix (Fin p) (Fin p) ℝ |
        quadF Λ (x.2ᵀ * bvec i0) ≤ y' ∧ quadF Λ (x.2ᵀ * pairVec i0 i1 (arccos x.1)) ≤ y'} := by
      have k1 : Continuous fun x : ℝ × Matrix (Fin p) (Fin p) ℝ => quadF Λ (x.2ᵀ * bvec i0) := by
        unfold quadF; fun_prop
      have k2 : Continuous fun x : ℝ × Matrix (Fin p) (Fin p) ℝ =>
          quadF Λ (x.2ᵀ * pairVec i0 i1 (arccos x.1)) := by
        unfold quadF pairVec; have := continuous_arccos; fun_prop
      exact ((isClosed_le k1 continuous_const).inter (isClosed_le k2 continuous_const)).measurableSet
    exact Measurable.ite measurableSet_Ioo (measurable_measure_prodMk_left hT) measurable_const
  have hge : ∀ᵐ z ∂(μ.prod μ), F (frob z.1 z.2) ≤ g y' z.1 z.2 := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (ae_sqn_unitUnif hp0)
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (ae_sqn_unitUnif hp0)
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [F]
    split_ifs with hc
    · exact (hangle y' z.1 z.2 _ hz1 hz2 rfl hc).symm.le
    · exact bot_le
  have hlow : (∫⁻ φ in Ioo 0 π, ENNReal.ofReal (sin φ ^ (p - 2)) * F (cos φ)) / Bsin (p - 1) ≤ μ A ^ 2 := by
    rw [← lintegral_unit_pair (by omega) F hFm, ← hq1, hq2]
    exact lintegral_mono_ae hge
  -- restrict to `J`
  obtain ⟨a, hJ, hJp⟩ := exists_J hθ hδ
  set s0 := sin θ * cos (2 * δ)
  have hs0 : 0 < s0 :=
    mul_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (cos_pos_of_mem_Ioo ⟨by linarith [hδ.1, pi_pos], by linarith [hδ.2, pi_pos]⟩)
  set G := g y u₁ u₂
  have hGθ : G = g y (bvec i0) (pairVec i0 i1 θ) := by
    have hc : cos θ ∈ Ioo (-1 : ℝ) 1 := by
      have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have h := sin_sq_add_cos_sq θ
      constructor <;> nlinarith
    show g y u₁ u₂ = _
    rw [hangle y u₁ u₂ _ hu₁ hu₂ hang hc, arccos_cos hθ.1.le hθ.2.le]
  have hint : ENNReal.ofReal δ * (ENNReal.ofReal (s0 ^ (p - 2)) * G) ≤
      ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (sin φ ^ (p - 2)) * F (cos φ) := by
    have hmeasI : Measurable fun φ : ℝ => ENNReal.ofReal (sin φ ^ (p - 2)) * F (cos φ) :=
      (by fun_prop : Measurable fun φ : ℝ => ENNReal.ofReal (sin φ ^ (p - 2))).mul
        (hFm.comp continuous_cos.measurable)
    calc ENNReal.ofReal δ * (ENNReal.ofReal (s0 ^ (p - 2)) * G) =
          ∫⁻ _ in Icc a (a + δ), ENNReal.ofReal (s0 ^ (p - 2)) * G := by
          rw [setLIntegral_const, Real.volume_Icc, mul_comm]; congr 2; ring
      _ ≤ ∫⁻ φ in Icc a (a + δ), ENNReal.ofReal (sin φ ^ (p - 2)) * F (cos φ) := by
          refine setLIntegral_mono hmeasI fun φ hφ => ?_
          obtain ⟨hφθ, hsφ⟩ := hJp φ hφ
          have hφ0 := hJ hφ
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs0.le hsφ _)) ?_
          · have hc : cos φ ∈ Ioo (-1 : ℝ) 1 := by
              have hs := sin_pos_of_pos_of_lt_pi hφ0.1 hφ0.2
              have h := sin_sq_add_cos_sq φ
              constructor <;> nlinarith
            simp only [F, hc, ite_true, arccos_cos hφ0.1.le hφ0.2.le]
            rw [hGθ]; exact hcmp φ hφθ
      _ ≤ _ := lintegral_mono_set hJ
  -- `κ_p > 0`
  have hκ : Bsin (p - 1) = ENNReal.ofReal (kappaP p) := Bsin_eq_kappa (by omega)
  have hκpos : 0 < kappaP p := by
    have h := Bsin_ge (m := p - 1) (by omega)
    rw [hκ, show p - 1 + 1 = p by omega] at h
    have h0 : 0 < ENNReal.ofReal (1 / √(p : ℝ)) := ENNReal.ofReal_pos.2 (by positivity)
    exact ENNReal.ofReal_pos.1 (h0.trans_le h)
  -- combine
  have hmain : ENNReal.ofReal δ * (ENNReal.ofReal (s0 ^ (p - 2)) * G) ≤ ENNReal.ofReal (kappaP p) * μ A ^ 2 := by
    have h := (ENNReal.div_le_div_right hint (Bsin (p - 1))).trans hlow
    rw [hκ, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hκpos).ne' ENNReal.ofReal_ne_top] at h
    convert h using 1; ring
  have hGt : G ≠ ⊤ := measure_ne_top _ _
  have hAt : μ A ≠ ⊤ := measure_ne_top _ _
  have hreal : δ * (s0 ^ (p - 2) * G.toReal) ≤ kappaP p * (μ.real A) ^ 2 := by
    have := ENNReal.toReal_mono (by finiteness) hmain
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.1.le,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal hκpos.le,
      ENNReal.toReal_pow] at this
  have hpow : s0 ^ (-((p : ℝ) - 2)) = (s0 ^ (p - 2))⁻¹ := by
    rw [Real.rpow_neg hs0.le, show (p : ℝ) - 2 = ((p - 2 : ℕ) : ℝ) by push_cast [Nat.cast_sub (by omega : 2 ≤ p)]; ring,
      Real.rpow_natCast]
  show G.toReal ≤ _
  rw [hpow]
  have hd0 : 0 < δ * s0 ^ (p - 2) := mul_pos hδ.1 (pow_pos hs0 _)
  have : G.toReal ≤ kappaP p * μ.real A ^ 2 / (δ * s0 ^ (p - 2)) := by
    rw [le_div_iff₀ hd0]; linarith
  calc G.toReal ≤ kappaP p * μ.real A ^ 2 / (δ * s0 ^ (p - 2)) := this
    _ = _ := by field_simp

end GaussianComparison.Limit
