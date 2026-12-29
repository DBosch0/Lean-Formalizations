/-
Paper III, `thm:spectral` (i): **Gaussian concentration for Haar measure on `SO(n)` and its cosets.**

**Status: proved, no `sorry`.**

The paper cites the logarithmic Sobolev inequality on `SO(n)` (Meckes, Thm 5.17), proved there via Bakry–Émery.
Lean proves the consequence that is used, sub-Gaussian concentration with the dimensional rate,
`E exp(l(f − E f)) ≤ exp(24 l² L² / n)` for `f` that are `L`-Lipschitz on the coset (Frobenius norm)
(`cosetHaar_mgf`; `8 l² L²/(n − 2)` for `n ≥ 3`, `cosetHaar_mgf_ge3`). The proof is a discrete
*coarse Ricci curvature* argument (Ollivier; Joulin–Ollivier) that needs no semigroup:

* the kernel `K f(O) = E f(e^{εA} O)`, `A = (G − Gᵀ)/√2`, `G` a standard Gaussian `n × n` matrix, leaves every
  left-`SO(n)`-invariant law `μ` invariant (`kern_stationary`);
* one step is sub-Gaussian: `K e^{lf} ≤ exp(l Kf + l² ε² s²)` if `f` has local slope `≤ s`, because
  `G ↦ f(e^{εA(G)}O)` is `√2 ε s`-Lipschitz (`exp` is 1-Lipschitz on skew matrices, `norm_exp_skew_sub_le`) and
  the project's sharp Gaussian bound applies (`kern_mgf_step`);
* `K` contracts slopes: `slope(Kf) ≤ s √(1 − (n−2)ε²/8)` for small `ε` (`kern_slope_contract`). For
  `O' = QO` with `B = (Q − Qᵀ)/2`, the coupling is `A' = e^{B/2} A e^{−B/2}` (`gSq_map_conj`); then
  `e^{εA'}O' = e^{W}e^{εA}O + O(‖Q − 1‖²)` with `W = (B + e^{εA}Be^{−εA})/2` (`coupling_err`),
  `E‖W‖² = ‖B‖² − E‖[e^{εA},B]‖²/4` (`norm_avg_sq`) and `E‖[e^{εA},B]‖² ≥ (n−2)ε²‖B‖²/2`
  (`comm_exp_lower`, from `E‖[A,B]‖² = 2(n−2)‖B‖²`, `integral_norm_comm_sq`: the Ricci curvature of `SO(n)`);
* iterating, `log E e^{l(f−Ef)} ≤ Σ_t l² ε² L² q^t = 8l²L²/(n−2)` (`mgf_bounded`), once `K^T f → E f`
  (`kern_iter_tendsto`), which uses that every `Q ∈ SO(n)` is joined to `1` by a path of length `≤ 6πn` made of
  plane rotations (`exists_pathCost`).

For `n ≤ 2` Hoeffding's lemma on the bounded coset (diameter `≤ 2√n`) gives `exp(2l²L²n)`
(`cosetHaar_mgf_hoeffding`). Tensorisation over the two factors `U`, `V` and the coset structure of the law given
`𝔖` give `thm_spectral_i` (`Limit/SpectralI.lean`).

Norm: the Frobenius norm, as a local instance (`Matrix.frobeniusNormedAddCommGroup` etc.).
-/
import GaussianComparison.Limit.SpectralIII
import GaussianComparison.Limit.HierRec

open MeasureTheory Matrix Set Real ProbabilityTheory Filter Topology
open GaussianComparison.Static
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra

variable {n : ℕ}

local notation "Sq" n => Matrix (Fin n) (Fin n) ℝ

/-! ### 1. Orthogonal matrices and the Frobenius norm -/

/-- Skew-symmetric matrices. -/
def IsSkew (A : Sq n) : Prop := Aᵀ = -A

lemma norm_sq_eq_trace (M : Sq n) : ‖M‖ ^ 2 = trace (M * Mᵀ) := by
  have := Matrix.frobenius_norm_sq_eq_trace M
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this

lemma norm_orth_mul {O : Sq n} (hO : Oᵀ * O = 1) (M : Sq n) : ‖O * M‖ = ‖M‖ := by
  have h : ‖O * M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [norm_sq_eq_trace, norm_sq_eq_trace, transpose_mul, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc, hO, Matrix.mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma norm_mul_orth {O : Sq n} (hO : O * Oᵀ = 1) (M : Sq n) : ‖M * O‖ = ‖M‖ := by
  have h : ‖M * O‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [norm_sq_eq_trace, norm_sq_eq_trace, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O, hO,
      Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-! ### 2. The exponential of skew matrices -/

lemma exp_neg_mul_exp (A : Sq n) : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl A)), neg_add_cancel,
    NormedSpace.exp_zero]

lemma exp_mul_exp_neg (A : Sq n) : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  simpa using exp_neg_mul_exp (-A)

lemma exp_skew_transpose {A : Sq n} (hA : IsSkew A) : (NormedSpace.exp A)ᵀ = NormedSpace.exp (-A) := by
  rw [← Matrix.exp_transpose, hA]

lemma exp_skew_orth {A : Sq n} (hA : IsSkew A) : (NormedSpace.exp A)ᵀ * NormedSpace.exp A = 1 := by
  rw [exp_skew_transpose hA, exp_neg_mul_exp]

lemma exp_skew_orth' {A : Sq n} (hA : IsSkew A) : NormedSpace.exp A * (NormedSpace.exp A)ᵀ = 1 := by
  rw [exp_skew_transpose hA, exp_mul_exp_neg]

lemma isSkew_smul {A : Sq n} (hA : IsSkew A) (c : ℝ) : IsSkew (c • A) := by
  unfold IsSkew at *; rw [transpose_smul, hA, smul_neg]

lemma exp_skew_mem_SO {A : Sq n} (hA : IsSkew A) :
    NormedSpace.exp A ∈ specialOrthogonalGroup (Fin n) ℝ := by
  have hO : NormedSpace.exp A ∈ orthogonalGroup (Fin n) ℝ :=
    (mem_orthogonalGroup_iff _ _).2 (exp_skew_orth' hA)
  refine mem_specialOrthogonalGroup_iff.2 ⟨hO, ?_⟩
  have hsq : (NormedSpace.exp A).det ^ 2 = 1 := by
    have := congrArg det (exp_skew_orth hA)
    rw [det_mul, det_transpose, det_one] at this; nlinarith [this]
  have hnn : 0 ≤ (NormedSpace.exp A).det := by
    have e : A = (2 : ℕ) • ((1 / 2 : ℝ) • A) := by
      rw [two_nsmul, ← add_smul]; norm_num
    rw [e, Matrix.exp_nsmul, det_pow]; positivity
  have h1 : ((NormedSpace.exp A).det - 1) * ((NormedSpace.exp A).det + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h1 with h | h
  · linarith
  · linarith

lemma norm_pow_sub_pow_le (C D : Sq n) (k : ℕ) :
    ‖C ^ k - D ^ k‖ ≤ k * (max ‖C‖ ‖D‖) ^ (k - 1) * ‖C - D‖ := by
  set m := max ‖C‖ ‖D‖
  have hm : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
  have hpow : ∀ j : ℕ, ∀ X : Sq n, ‖C ^ j * X‖ ≤ m ^ j * ‖X‖ := by
    intro j; induction j with
    | zero => intro X; simp
    | succ j ih =>
      intro X
      rw [pow_succ', Matrix.mul_assoc]
      calc ‖C * (C ^ j * X)‖ ≤ ‖C‖ * ‖C ^ j * X‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ m * (m ^ j * ‖X‖) := mul_le_mul (le_max_left _ _) (ih X) (norm_nonneg _) hm
        _ = m ^ (j + 1) * ‖X‖ := by ring
  induction k with
  | zero => simp
  | succ k ih =>
    have e : C ^ (k + 1) - D ^ (k + 1) = C ^ k * (C - D) + (C ^ k - D ^ k) * D := by
      rw [pow_succ, pow_succ, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]
    calc ‖C ^ k * (C - D) + (C ^ k - D ^ k) * D‖
        ≤ ‖C ^ k * (C - D)‖ + ‖(C ^ k - D ^ k) * D‖ := norm_add_le _ _
      _ ≤ m ^ k * ‖C - D‖ + ‖C ^ k - D ^ k‖ * m :=
          add_le_add (hpow k _) ((Matrix.frobenius_norm_mul _ _).trans
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))
      _ ≤ m ^ k * ‖C - D‖ + (k * m ^ (k - 1) * ‖C - D‖) * m :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right ih hm)
      _ = ((k + 1 : ℕ) : ℝ) * m ^ (k + 1 - 1) * ‖C - D‖ := by
          rcases k with _ | k
          · simp
          · simp only [Nat.add_sub_cancel]; push_cast; ring

/-- The real series `Σ_k k x^{k−1}/k! = e^x`. -/
lemma hasSum_deriv_exp (x : ℝ) : HasSum (fun k : ℕ => ((Nat.factorial k : ℕ) : ℝ)⁻¹ * (k * x ^ (k - 1))) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at h
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  convert h using 1
  funext j
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

/-- `‖e^C − e^D‖ ≤ ‖C − D‖ e^{max(‖C‖,‖D‖)}` (Frobenius norm). -/
lemma norm_exp_sub_exp_le (C D : Sq n) :
    ‖NormedSpace.exp C - NormedSpace.exp D‖ ≤ ‖C - D‖ * Real.exp (max ‖C‖ ‖D‖) := by
  have hC := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) C
  have hD := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D
  have hs := (hC.sub hD).mul_left 1
  have hg := (hasSum_deriv_exp (max ‖C‖ ‖D‖)).mul_right ‖C - D‖
  rw [mul_comm]
  refine (hC.sub hD).norm_le_of_bounded hg fun k => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := norm_pow_sub_pow_le C D k
  linarith

/-- **`exp` is 1-Lipschitz on skew matrices** (Frobenius norm): `‖e^C − e^D‖ ≤ ‖C − D‖`. -/
lemma norm_exp_skew_sub_le {C D : Sq n} (hC : IsSkew C) (hD : IsSkew D) :
    ‖NormedSpace.exp C - NormedSpace.exp D‖ ≤ ‖C - D‖ := by
  -- telescoping for orthogonal matrices
  have htel : ∀ (X Y : Sq n), Xᵀ * X = 1 → Y * Yᵀ = 1 → ∀ k : ℕ, ‖X ^ k - Y ^ k‖ ≤ k * ‖X - Y‖ := by
    intro X Y hX hY k
    induction k with
    | zero => simp
    | succ k ih =>
      have hXk : (X ^ k)ᵀ * X ^ k = 1 := by
        clear ih; induction k with
        | zero => simp
        | succ j hj =>
          rw [pow_succ, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (X ^ j)ᵀ, hj, Matrix.one_mul, hX]
      have e : X ^ (k + 1) - Y ^ (k + 1) = X ^ k * (X - Y) + (X ^ k - Y ^ k) * Y := by
        rw [pow_succ, pow_succ, Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [e]
      calc ‖X ^ k * (X - Y) + (X ^ k - Y ^ k) * Y‖ ≤ ‖X ^ k * (X - Y)‖ + ‖(X ^ k - Y ^ k) * Y‖ :=
            norm_add_le _ _
        _ = ‖X - Y‖ + ‖X ^ k - Y ^ k‖ := by rw [norm_orth_mul hXk, norm_mul_orth hY]
        _ ≤ ‖X - Y‖ + k * ‖X - Y‖ := add_le_add le_rfl ih
        _ = ((k + 1 : ℕ) : ℝ) * ‖X - Y‖ := by push_cast; ring
  set M := max ‖C‖ ‖D‖
  have hbound : ∀ m : ℕ, 0 < m → ‖NormedSpace.exp C - NormedSpace.exp D‖ ≤ ‖C - D‖ * Real.exp (M / m) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
    set C' := (m : ℝ)⁻¹ • C
    set D' := (m : ℝ)⁻¹ • D
    have hsm : ∀ Z : Sq n, NormedSpace.exp Z = NormedSpace.exp ((m : ℝ)⁻¹ • Z) ^ m := fun Z => by
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm0.ne', one_smul]
    have hC' : IsSkew C' := isSkew_smul hC _
    have hD' : IsSkew D' := isSkew_smul hD _
    rw [hsm C, hsm D]
    have h1 := htel _ _ (exp_skew_orth hC') (exp_skew_orth' hD') m
    have h2 := norm_exp_sub_exp_le C' D'
    have hn' : ∀ Z : Sq n, ‖(m : ℝ)⁻¹ • Z‖ = (m : ℝ)⁻¹ * ‖Z‖ := fun Z => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm0)]
    have hCD : C' - D' = (m : ℝ)⁻¹ • (C - D) := by simp only [C', D', smul_sub]
    have hmax : max ‖C'‖ ‖D'‖ = M / m := by
      simp only [C', D', hn', M, div_eq_inv_mul]
      exact (mul_max_of_nonneg _ _ (inv_nonneg.2 hm0.le)).symm
    rw [hCD, hn', hmax] at h2
    calc ‖NormedSpace.exp C' ^ m - NormedSpace.exp D' ^ m‖ ≤ m * ‖NormedSpace.exp C' - NormedSpace.exp D'‖ := h1
      _ ≤ m * ((m : ℝ)⁻¹ * ‖C - D‖ * Real.exp (M / m)) := mul_le_mul_of_nonneg_left h2 hm0.le
      _ = ‖C - D‖ * Real.exp (M / m) := by field_simp
  have hlim : Tendsto (fun m : ℕ => ‖C - D‖ * Real.exp (M / ((m + 1 : ℕ) : ℝ))) atTop (𝓝 (‖C - D‖ * 1)) := by
    refine tendsto_const_nhds.mul ?_
    rw [← Real.exp_zero]
    refine (Real.continuous_exp.tendsto 0).comp ?_
    have := (tendsto_const_div_atTop_nhds_zero_nat M).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  rw [← mul_one ‖C - D‖]
  exact ge_of_tendsto' hlim fun m => hbound (m + 1) (Nat.succ_pos m)

/-- Second-order remainder: `‖e^Z − 1 − Z‖ ≤ ‖Z‖² e^{‖Z‖}`. -/
lemma norm_exp_sub_one_sub_le (Z : Sq n) :
    ‖NormedSpace.exp Z - 1 - Z‖ ≤ ‖Z‖ ^ 2 * Real.exp ‖Z‖ := by
  have hZ := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Z
  have h2 := (hasSum_nat_add_iff' 2).2 hZ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
    inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one] at h2
  have hr := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖Z‖
  rw [← Real.exp_eq_exp_ℝ] at hr
  have hg := hr.mul_left (‖Z‖ ^ 2)
  have e : NormedSpace.exp Z - 1 - Z = NormedSpace.exp Z - (1 + Z) := by abel
  rw [e]
  refine h2.norm_le_of_bounded hg fun k => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp : ‖Z ^ (k + 2)‖ ≤ ‖Z‖ ^ (k + 2) := norm_pow_le' _ (by omega)
  have hf : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ := by
    have : (k.factorial : ℝ) ≤ (k + 2).factorial := by exact_mod_cast Nat.factorial_le (by omega)
    exact inv_anti₀ (by exact_mod_cast Nat.factorial_pos k) this
  calc ((k + 2).factorial : ℝ)⁻¹ * ‖Z ^ (k + 2)‖ ≤ (k.factorial : ℝ)⁻¹ * ‖Z‖ ^ (k + 2) :=
        mul_le_mul hf hp (norm_nonneg _) (by positivity)
    _ = ‖Z‖ ^ 2 * (‖Z‖ ^ k / k.factorial) := by ring

/-- Second-order Baker–Campbell–Hausdorff bound. -/
lemma norm_exp_sub_one_le (Y : Sq n) : ‖NormedSpace.exp Y - 1‖ ≤ ‖Y‖ * Real.exp ‖Y‖ := by
  have := norm_exp_sub_exp_le Y 0
  simpa [NormedSpace.exp_zero, max_eq_left (norm_nonneg Y)] using this

lemma norm_exp_mul_exp_sub_le (X Y : Sq n) :
    ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y)‖ ≤
      5 * (‖X‖ + ‖Y‖) ^ 2 * Real.exp (3 * (‖X‖ + ‖Y‖)) := by
  set a := ‖X‖ + ‖Y‖
  have hx : ‖X‖ ≤ a := le_add_of_nonneg_right (norm_nonneg _)
  have hy : ‖Y‖ ≤ a := le_add_of_nonneg_left (norm_nonneg _)
  have ha : 0 ≤ a := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hxy : ‖X + Y‖ ≤ a := norm_add_le _ _
  set RX := NormedSpace.exp X - 1 - X
  set RY := NormedSpace.exp Y - 1 - Y
  set RXY := NormedSpace.exp (X + Y) - 1 - (X + Y)
  set EY := NormedSpace.exp Y - 1
  have e : NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y) =
      RY + X * EY + (RX + RX * EY) - RXY := by
    simp only [RX, RY, RXY, EY, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hea : Real.exp a ≤ Real.exp (3 * a) := Real.exp_le_exp.2 (by linarith)
  have bRX : ‖RX‖ ≤ a ^ 2 * Real.exp a :=
    (norm_exp_sub_one_sub_le X).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx 2)
      (Real.exp_le_exp.2 hx) (by positivity) (by positivity))
  have bRY : ‖RY‖ ≤ a ^ 2 * Real.exp a :=
    (norm_exp_sub_one_sub_le Y).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy 2)
      (Real.exp_le_exp.2 hy) (by positivity) (by positivity))
  have bRXY : ‖RXY‖ ≤ a ^ 2 * Real.exp a :=
    (norm_exp_sub_one_sub_le (X + Y)).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxy 2)
      (Real.exp_le_exp.2 hxy) (by positivity) (by positivity))
  have bEY : ‖EY‖ ≤ a * Real.exp a :=
    (norm_exp_sub_one_le Y).trans (mul_le_mul hy (Real.exp_le_exp.2 hy) (by positivity) ha)
  have bXE : ‖X * EY‖ ≤ a ^ 2 * Real.exp a :=
    (Matrix.frobenius_norm_mul _ _).trans (by
      calc ‖X‖ * ‖EY‖ ≤ a * (a * Real.exp a) := mul_le_mul hx bEY (norm_nonneg _) ha
        _ = a ^ 2 * Real.exp a := by ring)
  have bRE : ‖RX * EY‖ ≤ a ^ 2 * Real.exp (3 * a) := by
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    have hae : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    calc ‖RX‖ * ‖EY‖ ≤ (a ^ 2 * Real.exp a) * (a * Real.exp a) :=
          mul_le_mul bRX bEY (norm_nonneg _) (by positivity)
      _ ≤ (a ^ 2 * Real.exp a) * (Real.exp a * Real.exp a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hae (Real.exp_pos a).le) (by positivity)
      _ = a ^ 2 * Real.exp (3 * a) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e]
  calc ‖RY + X * EY + (RX + RX * EY) - RXY‖ ≤ ‖RY‖ + ‖X * EY‖ + (‖RX‖ + ‖RX * EY‖) + ‖RXY‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ a ^ 2 * Real.exp (3 * a) + a ^ 2 * Real.exp (3 * a) +
          (a ^ 2 * Real.exp (3 * a) + a ^ 2 * Real.exp (3 * a)) + a ^ 2 * Real.exp (3 * a) := by
        have h1 : a ^ 2 * Real.exp a ≤ a ^ 2 * Real.exp (3 * a) := mul_le_mul_of_nonneg_left hea (by positivity)
        gcongr <;> linarith
    _ = 5 * a ^ 2 * Real.exp (3 * a) := by ring

/-! ### 3. Gaussian skew matrices -/

/-- The Gaussian skew matrix `A(G) = (G − Gᵀ)/√2` of a standard Gaussian vector `G`. -/
def skewOf (G : Fin n × Fin n → ℝ) : Sq n := (√2)⁻¹ • (Xof G - (Xof G)ᵀ)

/-- The standard Gaussian law on `Fin n × Fin n → ℝ`. -/
abbrev gSq (n : ℕ) : Measure (Fin n × Fin n → ℝ) := gaussV (E := Fin n × Fin n) 1

lemma skewOf_isSkew (G : Fin n × Fin n → ℝ) : IsSkew (skewOf G) := by
  unfold IsSkew skewOf; rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]

lemma norm_sq_eq_sum (M : Sq n) : ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [norm_sq_eq_trace, trace]
  simp only [diag_apply, Matrix.mul_apply, transpose_apply]
  simp only [pow_two]

/-- The entries of `[A(G), B]` as linear forms in `G`. -/
def commCoef (B : Sq n) (i j a b : Fin n) : ℝ :=
  (if a = i then B b j else 0) - (if b = i then B a j else 0) - (if b = j then B i a else 0) +
    (if a = j then B i b else 0)

lemma comm_apply (G : Fin n × Fin n → ℝ) (B : Sq n) (i j : Fin n) :
    (skewOf G * B - B * skewOf G) i j = (√2)⁻¹ * ∑ e : Fin n × Fin n, G e * commCoef B i j e.1 e.2 := by
  rw [Fintype.sum_prod_type]
  simp only [commCoef, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [skewOf, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, transpose_apply, Xof,
    Matrix.of_apply, smul_eq_mul]
  rw [← sub_eq_zero]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun x _ => by ring

lemma commCoef_sum_sq {B : Sq n} (hB : IsSkew B) (i j : Fin n) :
    ∑ a, ∑ b, commCoef B i j a b ^ 2 =
      2 * ∑ b, B b j ^ 2 + 2 * ∑ a, B i a ^ 2 - 4 * B i j ^ 2 - 4 * (if i = j then ∑ a, B i a ^ 2 else 0) := by
  have hB' : ∀ i j, B j i = - B i j := fun i j => by
    have := congrFun (congrFun hB i) j; simpa [transpose_apply] using this
  have hd : ∀ i, B i i = 0 := fun i => by have := hB' i i; linarith
  have e : ∀ a b, commCoef B i j a b ^ 2 =
      (if a = i then B b j else 0) ^ 2 + (if b = i then B a j else 0) ^ 2 + (if b = j then B i a else 0) ^ 2
      + (if a = j then B i b else 0) ^ 2
      + 2 * (- (if a = i then B b j else 0) * (if b = i then B a j else 0)
        - (if a = i then B b j else 0) * (if b = j then B i a else 0)
        + (if a = i then B b j else 0) * (if a = j then B i b else 0)
        + (if b = i then B a j else 0) * (if b = j then B i a else 0)
        - (if b = i then B a j else 0) * (if a = j then B i b else 0)
        - (if b = j then B i a else 0) * (if a = j then B i b else 0)) := fun a b => by
    unfold commCoef; ring
  simp_rw [e]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_mul]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', sq, hd]
  by_cases hij : i = j
  · subst hij; simp only [hd, if_true]
    have h1 : ∀ x, B x i = -B i x := fun x => hB' i x
    simp only [h1, neg_mul, Finset.sum_neg_distrib]; ring
  · simp [hij, Ne.symm hij]; ring

/-- `E (Σ_e G_e w_e)² = Σ_e w_e²`. -/
lemma integral_lin_sq {E : Type*} [Fintype E] [DecidableEq E] (w : E → ℝ) :
    ∫ x, (∑ e, x e * w e) ^ 2 ∂(gaussV (E := E) 1) = ∑ e, w e ^ 2 := by
  have hZ : ∀ x : E → ℝ, (∑ e, x e * w e) ^ 2 = ∑ e, ∑ e', w e * w e' * (x e * x e') := fun x => by
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring
  simp_rw [hZ]
  rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun e' _ =>
    (integrable_coord_mul 1 e e').const_mul _]
  simp_rw [integral_finsetSum _ fun e' _ => (integrable_coord_mul 1 _ e').const_mul _, integral_const_mul,
    cov_coord, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [pow_two]

lemma integrable_lin_sq {E : Type*} [Fintype E] [DecidableEq E] (w : E → ℝ) :
    Integrable (fun x : E → ℝ => (∑ e, x e * w e) ^ 2) (gaussV (E := E) 1) := by
  have hZ : (fun x : E → ℝ => (∑ e, x e * w e) ^ 2) = fun x => ∑ e, ∑ e', w e * w e' * (x e * x e') := by
    funext x; rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring
  rw [hZ]
  exact integrable_finsetSum _ fun e _ => integrable_finsetSum _ fun e' _ =>
    (integrable_coord_mul 1 e e').const_mul _

lemma skewOf_sub (G G' : Fin n × Fin n → ℝ) : skewOf G - skewOf G' = skewOf (G - G') := by
  unfold skewOf
  rw [← smul_sub]; congr 1
  ext i j; simp [Xof, transpose_apply]; ring

lemma norm_Xof (x : Fin n × Fin n → ℝ) : ‖(Xof x : Sq n)‖ = √(∑ e, x e ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_sum, Fintype.sum_prod_type]; rfl

lemma norm_skewOf_le (G : Fin n × Fin n → ℝ) : ‖skewOf G‖ ≤ √2 * √(∑ e, G e ^ 2) := by
  unfold skewOf
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h := norm_sub_le (Xof G : Sq n) (Xof G)ᵀ
  rw [Matrix.frobenius_norm_transpose, norm_Xof] at h
  have h2 : (√2)⁻¹ * (2 * √(∑ e, G e ^ 2)) = √2 * √(∑ e, G e ^ 2) := by
    have : (√2)⁻¹ * 2 = √2 := by
      rw [inv_mul_eq_div, div_eq_iff (by positivity)]; exact (Real.mul_self_sqrt (by norm_num)).symm
    rw [← mul_assoc, this]
  calc (√2)⁻¹ * ‖Xof G - (Xof G)ᵀ‖ ≤ (√2)⁻¹ * (2 * √(∑ e, G e ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := h2

lemma norm_skewOf_sub_le (G G' : Fin n × Fin n → ℝ) :
    ‖skewOf G - skewOf G'‖ ≤ √2 * √(∑ i, (G i - G' i) ^ 2) := by
  rw [skewOf_sub]; exact norm_skewOf_le _

lemma continuous_skewOf : Continuous (skewOf (n := n)) := by
  unfold skewOf Xof; fun_prop

lemma norm_skewOf_le_l1 (G : Fin n × Fin n → ℝ) : ‖skewOf G‖ ≤ √2 * ∑ e, |G e| := by
  refine (norm_skewOf_le G).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun e _ => abs_nonneg _)]
  calc ∑ e, G e ^ 2 = ∑ e, |G e| ^ 2 := by simp
    _ ≤ (∑ e, |G e|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun e _ => abs_nonneg _

/-- Conjugation by an orthogonal matrix preserves the law of `A(G)`. -/
lemma gSq_map_conj {M : Sq n} (hM : Mᵀ * M = 1) :
    ∃ T : (Fin n × Fin n → ℝ) → (Fin n × Fin n → ℝ), Measurable T ∧ (gSq n).map T = gSq n ∧
      ∀ G, skewOf (T G) = M * skewOf G * Mᵀ := by
  have hM' : M * Mᵀ = 1 := mul_eq_one_comm.1 hM
  set Tm : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := Matrix.of fun e f => M e.1 f.1 * M e.2 f.2
  have hT : Tm * Tmᵀ = 1 := by
    ext e e'
    simp only [Tm, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Fintype.sum_prod_type]
    have h1 : ∀ i i', ∑ k, M i k * M i' k = (1 : Sq n) i i' := fun i i' => by
      rw [← hM']; simp [Matrix.mul_apply, transpose_apply]
    calc ∑ x, ∑ y, M e.1 x * M e.2 y * (M e'.1 x * M e'.2 y)
        = (∑ x, M e.1 x * M e'.1 x) * (∑ y, M e.2 y * M e'.2 y) := by
          rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) e e' := by
          rw [h1, h1]; simp only [Matrix.one_apply, Prod.ext_iff]
          split_ifs <;> simp_all
  have hX : ∀ G, (Xof (Tm *ᵥ G) : Sq n) = M * Xof G * Mᵀ := fun G => by
    ext i j
    simp only [Xof, Tm, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply,
      transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hc : Continuous fun G : Fin n × Fin n → ℝ => Tm *ᵥ G := by
    refine continuous_pi fun f => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)
  refine ⟨fun G => Tm *ᵥ G, hc.measurable, gaussV_map_lin Tm hT, fun G => ?_⟩
  · unfold skewOf
    rw [hX, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, transpose_mul, transpose_mul,
      transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **The Ricci curvature of `SO(n)`**: `E‖AB − BA‖² = 2(n−2)‖B‖²` for skew `B`. -/
lemma integral_norm_comm_sq {B : Sq n} (hB : IsSkew B) :
    ∫ G, ‖skewOf G * B - B * skewOf G‖ ^ 2 ∂gSq n = 2 * (n - 2) * ‖B‖ ^ 2 := by
  have h1 : ∀ G, ‖skewOf G * B - B * skewOf G‖ ^ 2 =
      ∑ i, ∑ j, (1 / 2) * (∑ e : Fin n × Fin n, G e * commCoef B i j e.1 e.2) ^ 2 := fun G => by
    rw [norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [comm_apply, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (integrable_lin_sq _).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (integrable_lin_sq _).const_mul _, integral_const_mul,
    integral_lin_sq, Fintype.sum_prod_type, commCoef_sum_sq hB]
  rw [norm_sq_eq_sum]
  set S := ∑ i, ∑ j, B i j ^ 2
  have hs1 : ∑ i : Fin n, ∑ j, ∑ b, B b j ^ 2 = n * S := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
  have hs2 : ∑ i, ∑ j : Fin n, ∑ a, B i a ^ 2 = n * S := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; rfl
  have hs3 : ∑ i, ∑ j : Fin n, (if i = j then ∑ a, B i a ^ 2 else 0) = S := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]; rfl
  have e : ∀ i j, (1 / 2 : ℝ) * (2 * ∑ b, B b j ^ 2 + 2 * ∑ a, B i a ^ 2 - 4 * B i j ^ 2 -
      4 * (if i = j then ∑ a, B i a ^ 2 else 0)) = ∑ b, B b j ^ 2 + ∑ a, B i a ^ 2 - 2 * B i j ^ 2 -
      2 * (if i = j then ∑ a, B i a ^ 2 else 0) := fun i j => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, hs2, hs3]
  ring

lemma integrable_norm_skewOf_pow_exp (k : ℕ) (c : ℝ) :
    Integrable (fun G => ‖skewOf G‖ ^ k * Real.exp (c * ‖skewOf G‖)) (gSq n) := by
  set c' := √2 * (|c| + 1)
  have hint : Integrable (fun G : Fin n × Fin n → ℝ => (k.factorial : ℝ) * Real.exp (c' * ∑ e, |G e|)) (gSq n) := by
    have heq : (fun G : Fin n × Fin n → ℝ => Real.exp (c' * ∑ e, |G e|)) = fun G => ∏ e, Real.exp (c' * |G e|) := by
      funext G; simp only [Finset.mul_sum, Real.exp_sum]
    refine Integrable.const_mul ?_ _
    rw [heq]
    exact Integrable.fintype_prod (f := fun (_ : Fin n × Fin n) (x : ℝ) => Real.exp (c' * |x|)) fun _ =>
      integrable_exp_abs_N01 c'
  refine hint.mono' ?_ (Eventually.of_forall fun G => ?_)
  · exact (((continuous_norm.comp continuous_skewOf).pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.comp continuous_skewOf)))).aestronglyMeasurable
  · set a := ‖skewOf G‖
    have ha : 0 ≤ a := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : a ^ k ≤ k.factorial * Real.exp a := by
      have := Real.pow_div_factorial_le_exp a ha k
      rwa [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k), mul_comm] at this
    have h2 : Real.exp a * Real.exp (c * a) ≤ Real.exp (c' * ∑ e, |G e|) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hl := norm_skewOf_le_l1 G
      have : (1 + c) * a ≤ (1 + |c|) * a := mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) ha
      calc a + c * a = (1 + c) * a := by ring
        _ ≤ (1 + |c|) * a := this
        _ ≤ (|c| + 1) * (√2 * ∑ e, |G e|) := by
            rw [add_comm]; exact mul_le_mul_of_nonneg_left hl (by positivity)
        _ = c' * ∑ e, |G e| := by ring
    calc a ^ k * Real.exp (c * a) ≤ (k.factorial * Real.exp a) * Real.exp (c * a) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = k.factorial * (Real.exp a * Real.exp (c * a)) := by ring
      _ ≤ k.factorial * Real.exp (c' * ∑ e, |G e|) := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma continuous_exp_skewOf (ε : ℝ) :
    Continuous fun G : Fin n × Fin n → ℝ => NormedSpace.exp (ε • skewOf G) :=
  NormedSpace.exp_continuous.comp (continuous_skewOf.const_smul ε)

lemma norm_comm_le (D B : Sq n) : ‖D * B - B * D‖ ≤ 2 * ‖D‖ * ‖B‖ := by
  calc ‖D * B - B * D‖ ≤ ‖D * B‖ + ‖B * D‖ := norm_sub_le _ _
    _ ≤ ‖D‖ * ‖B‖ + ‖B‖ * ‖D‖ := add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
    _ = 2 * ‖D‖ * ‖B‖ := by ring

/-- For small `ε`, `E‖[e^{εA}, B]‖² ≥ (n−2) ε² ‖B‖² / 2`. -/
lemma comm_exp_lower (n : ℕ) : ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ B : Sq n, IsSkew B →
    (n - 2) * ε ^ 2 * ‖B‖ ^ 2 / 2 ≤
      ∫ G, ‖NormedSpace.exp (ε • skewOf G) * B - B * NormedSpace.exp (ε • skewOf G)‖ ^ 2 ∂gSq n := by
  set K := ∫ G, ‖skewOf G‖ ^ 4 * Real.exp (2 * ‖skewOf G‖) ∂gSq n
  have hK : 0 ≤ K := integral_nonneg fun G => by positivity
  refine ⟨min 1 (√(((n : ℝ) - 2) / (8 * K + 1))) ⊔ (if (n : ℝ) ≤ 2 then 1 else 0), ?_, ?_⟩
  · rcases le_or_gt (n : ℝ) 2 with h | h
    · simp [h]
    · simp only [not_le.2 h, ite_false]
      refine lt_max_of_lt_left (lt_min one_pos (Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))))
  intro ε hε B hB
  have hε0 : 0 < ε := hε.1
  set R : (Fin n × Fin n → ℝ) → Sq n := fun G => NormedSpace.exp (ε • skewOf G)
  have hRc : Continuous R := continuous_exp_skewOf ε
  -- integrability
  have hI1 : Integrable (fun G => ‖R G * B - B * R G‖ ^ 2) (gSq n) := by
    refine Integrable.of_bound (C := (2 * √n * ‖B‖) ^ 2)
      (((hRc.mul continuous_const).sub (continuous_const.mul hRc)).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun G => ?_)
    have hRn : ‖R G‖ = √n := by
      have := norm_orth_mul (exp_skew_orth (isSkew_smul (skewOf_isSkew G) ε)) (1 : Sq n)
      rw [Matrix.mul_one] at this
      rw [this, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_sum]
      congr 1; simp [Matrix.one_apply, Finset.sum_ite_eq]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    calc ‖R G * B - B * R G‖ ≤ 2 * ‖R G‖ * ‖B‖ := norm_comm_le _ _
      _ = 2 * √n * ‖B‖ := by rw [hRn]
  rcases le_or_gt (n : ℝ) 2 with hn | hn
  · refine le_trans ?_ (integral_nonneg fun G => by positivity)
    have : ((n : ℝ) - 2) * ε ^ 2 * ‖B‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)
    linarith
  have hε1 : ε ≤ 1 := by
    have := hε.2; simp only [not_le.2 hn, ite_false] at this
    exact this.trans (max_le (min_le_left _ _) zero_le_one)
  have hε2 : ε ^ 2 ≤ ((n : ℝ) - 2) / (8 * K + 1) := by
    have := hε.2; simp only [not_le.2 hn, ite_false] at this
    have h' : ε ≤ √(((n : ℝ) - 2) / (8 * K + 1)) := this.trans (max_le (min_le_right _ _) (Real.sqrt_nonneg _))
    calc ε ^ 2 ≤ (√(((n : ℝ) - 2) / (8 * K + 1))) ^ 2 := pow_le_pow_left₀ hε0.le h' 2
      _ = _ := Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  -- pointwise lower bound
  have hpt : ∀ G, ε ^ 2 * ‖skewOf G * B - B * skewOf G‖ ^ 2 / 2 -
      4 * ε ^ 4 * ‖B‖ ^ 2 * (‖skewOf G‖ ^ 4 * Real.exp (2 * ‖skewOf G‖)) ≤ ‖R G * B - B * R G‖ ^ 2 := by
    intro G
    set A := skewOf G
    set D := R G - 1 - ε • A
    have hD : ‖D‖ ≤ ε ^ 2 * ‖A‖ ^ 2 * Real.exp ‖A‖ := by
      have := norm_exp_sub_one_sub_le (ε • A)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0] at this
      refine this.trans ?_
      rw [mul_pow]
      gcongr
      calc ε * ‖A‖ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hε1 (norm_nonneg _)
        _ = ‖A‖ := one_mul _
    have he : R G * B - B * R G = ε • (A * B - B * A) + (D * B - B * D) := by
      have : R G = 1 + ε • A + D := by simp only [D]; abel
      rw [this]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
        mul_smul_comm, smul_sub]; abel
    have h1 : ‖ε • (A * B - B * A)‖ = ε * ‖A * B - B * A‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    have h2 : ‖D * B - B * D‖ ≤ 2 * (ε ^ 2 * ‖A‖ ^ 2 * Real.exp ‖A‖) * ‖B‖ :=
      (norm_comm_le D B).trans (by gcongr)
    have htri : ε * ‖A * B - B * A‖ - ‖D * B - B * D‖ ≤ ‖R G * B - B * R G‖ := by
      rw [he, ← h1]
      have := norm_sub_le (ε • (A * B - B * A) + (D * B - B * D)) (D * B - B * D)
      simp only [add_sub_cancel_right] at this
      linarith
    have hsq : ∀ x y : ℝ, x ^ 2 / 2 - y ^ 2 ≤ (x - y) ^ 2 := fun x y => by nlinarith [sq_nonneg (x - 2 * y)]
    have hy : ‖D * B - B * D‖ ^ 2 ≤ 4 * ε ^ 4 * ‖B‖ ^ 2 * (‖A‖ ^ 4 * Real.exp (2 * ‖A‖)) := by
      calc ‖D * B - B * D‖ ^ 2 ≤ (2 * (ε ^ 2 * ‖A‖ ^ 2 * Real.exp ‖A‖) * ‖B‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = 4 * ε ^ 4 * ‖B‖ ^ 2 * (‖A‖ ^ 4 * (Real.exp ‖A‖ * Real.exp ‖A‖)) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    rcases le_or_gt (ε * ‖A * B - B * A‖) ‖D * B - B * D‖ with hc | hc
    · have : (ε * ‖A * B - B * A‖) ^ 2 ≤ ‖D * B - B * D‖ ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
      have : ε ^ 2 * ‖A * B - B * A‖ ^ 2 / 2 ≤ ‖D * B - B * D‖ ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖R G * B - B * R G‖]
    · have h3 : (ε * ‖A * B - B * A‖ - ‖D * B - B * D‖) ^ 2 ≤ ‖R G * B - B * R G‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) htri 2
      have := hsq (ε * ‖A * B - B * A‖) ‖D * B - B * D‖
      nlinarith
  -- integrate
  have hIA : Integrable (fun G => ‖skewOf G * B - B * skewOf G‖ ^ 2) (gSq n) := by
    refine ((integrable_norm_skewOf_pow_exp 2 0).const_mul (4 * ‖B‖ ^ 2)).mono'
      (((continuous_skewOf.mul continuous_const).sub (continuous_const.mul continuous_skewOf)).norm.pow
        2).aestronglyMeasurable (Eventually.of_forall fun G => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖skewOf G * B - B * skewOf G‖ ^ 2 ≤ (2 * ‖skewOf G‖ * ‖B‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_comm_le _ _) 2
      _ = 4 * ‖B‖ ^ 2 * (‖skewOf G‖ ^ 2 * Real.exp (0 * ‖skewOf G‖)) := by simp; ring
  have hf1 : Integrable (fun G => ε ^ 2 * ‖skewOf G * B - B * skewOf G‖ ^ 2 / 2) (gSq n) :=
    (hIA.const_mul (ε ^ 2)).div_const 2
  have hf2 : Integrable (fun G => 4 * ε ^ 4 * ‖B‖ ^ 2 * (‖skewOf G‖ ^ 4 * Real.exp (2 * ‖skewOf G‖))) (gSq n) :=
    (integrable_norm_skewOf_pow_exp 4 2).const_mul _
  have hmono : ∫ G, (ε ^ 2 * ‖skewOf G * B - B * skewOf G‖ ^ 2 / 2 -
      4 * ε ^ 4 * ‖B‖ ^ 2 * (‖skewOf G‖ ^ 4 * Real.exp (2 * ‖skewOf G‖))) ∂gSq n ≤
      ∫ G, ‖R G * B - B * R G‖ ^ 2 ∂gSq n := integral_mono (hf1.sub hf2) hI1 hpt
  rw [integral_sub hf1 hf2, integral_const_mul] at hmono
  have hint1 : ∫ G, ε ^ 2 * ‖skewOf G * B - B * skewOf G‖ ^ 2 / 2 ∂gSq n = ε ^ 2 * ((n : ℝ) - 2) * ‖B‖ ^ 2 := by
    have : (fun G => ε ^ 2 * ‖skewOf G * B - B * skewOf G‖ ^ 2 / 2) =
        fun G => (ε ^ 2 / 2) * ‖skewOf G * B - B * skewOf G‖ ^ 2 := by funext G; ring
    rw [this, integral_const_mul, integral_norm_comm_sq hB]; ring
  rw [hint1] at hmono
  have hK' : 4 * ε ^ 4 * ‖B‖ ^ 2 * K ≤ ε ^ 2 * ((n : ℝ) - 2) * ‖B‖ ^ 2 / 2 := by
    have h8 : 8 * K * ε ^ 2 ≤ (n : ℝ) - 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * K + 1)).1 hε2
      nlinarith [sq_nonneg ε]
    have : 4 * ε ^ 4 * ‖B‖ ^ 2 * K = (ε ^ 2 * ‖B‖ ^ 2 / 2) * (8 * K * ε ^ 2) := by ring
    rw [this]
    calc (ε ^ 2 * ‖B‖ ^ 2 / 2) * (8 * K * ε ^ 2) ≤ (ε ^ 2 * ‖B‖ ^ 2 / 2) * ((n : ℝ) - 2) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = _ := by ring
  linarith

/-! ### 4. Cosets, slopes and paths -/

/-- The coset `SO(n) O₀`. -/
def coset (O₀ : Sq n) : Set (Sq n) := {O | ∃ Q ∈ specialOrthogonalGroup (Fin n) ℝ, O = Q * O₀}

/-- `f` has local slope at most `s` on `S`: near each point it is `(s + δ)`-Lipschitz relative to that point. -/
def SlopeLE (S : Set (Sq n)) (f : (Sq n) → ℝ) (s : ℝ) : Prop :=
  ∀ x ∈ S, ∀ δ > 0, ∃ r > 0, ∀ y ∈ S, ‖y - x‖ < r → |f y - f x| ≤ (s + δ) * ‖y - x‖

/-- A function with local slope `≤ s` changes by at most `s V` along a `V`-Lipschitz path. -/
lemma slope_path {S : Set (Sq n)} {f : (Sq n) → ℝ} {s V : ℝ} (hs : SlopeLE S f s) (hs0 : 0 ≤ s)
    (hf : ContinuousOn f S)
    {γ : ℝ → Sq n} (hγS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ‖γ t - γ t'‖ ≤ V * |t - t'|) :
    |f (γ 1) - f (γ 0)| ≤ s * V := by
  have hV : 0 ≤ V := by
    have := hγ 1 (by simp) 0 (by simp); simp at this; exact (norm_nonneg _).trans this
  have hγc : ContinuousOn γ (Icc 0 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := V.toNNReal) fun x hx y hy => ?_).continuousOn
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hV]; exact hγ x hx y hy
  have hgc : ContinuousOn (fun t => f (γ t)) (Icc 0 1) := hf.comp hγc fun t ht => hγS t ht
  -- for each δ > 0, `|g t − g 0| ≤ (s+δ) V t` on `[0,1]`
  have key : ∀ δ > 0, |f (γ 1) - f (γ 0)| ≤ (s + δ) * V := by
    intro δ hδ
    set A := {t : ℝ | |f (γ t) - f (γ 0)| ≤ (s + δ) * V * t}
    have hA : Icc (0 : ℝ) 1 ⊆ A := by
      refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simp [A]) ?_
      · have hc : ContinuousOn (fun t => |f (γ t) - f (γ 0)| - (s + δ) * V * t) (Icc 0 1) :=
          ((hgc.sub continuousOn_const).abs).sub (continuousOn_const.mul continuousOn_id)
        have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
        convert this using 1
        ext t; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, sub_nonpos]
        exact and_comm
      · intro x ⟨hxA, hx0, hx1⟩ y hy
        obtain ⟨r, hr, hrf⟩ := hs (γ x) (hγS x ⟨hx0, hx1.le⟩) δ hδ
        have hpos : 0 < r / (2 * (V + 1)) := by positivity
        set t := min y (min 1 (x + r / (2 * (V + 1))))
        have hxt : x < t := lt_min hy (lt_min hx1 (by linarith))
        have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht1⟩
        refine ⟨t, ?_, hxt, min_le_left _ _⟩
        have hdist : ‖γ t - γ x‖ ≤ V * (t - x) := by
          have := hγ t htI x ⟨hx0, hx1.le⟩; rwa [abs_of_pos (by linarith)] at this
        have hlt : ‖γ t - γ x‖ < r := by
          refine lt_of_le_of_lt hdist ?_
          have h1 : t - x ≤ r / (2 * (V + 1)) := by
            have := (min_le_right y _).trans (min_le_right 1 (x + r / (2 * (V + 1)))); linarith
          calc V * (t - x) ≤ V * (r / (2 * (V + 1))) := mul_le_mul_of_nonneg_left h1 hV
            _ < r := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
        have hstep := hrf (γ t) (hγS t htI) hlt
        simp only [A, Set.mem_ofPred_eq] at hxA ⊢
        calc |f (γ t) - f (γ 0)| ≤ |f (γ t) - f (γ x)| + |f (γ x) - f (γ 0)| := abs_sub_le _ _ _
          _ ≤ (s + δ) * (V * (t - x)) + (s + δ) * V * x :=
              add_le_add (hstep.trans (mul_le_mul_of_nonneg_left hdist (by linarith))) hxA
          _ = (s + δ) * V * t := by ring
    have := hA ⟨zero_le_one, le_rfl⟩
    simpa [A] using this
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have := key (ε / (V + 1)) (by positivity)
  calc |f (γ 1) - f (γ 0)| ≤ (s + ε / (V + 1)) * V := this
    _ = s * V + ε * (V / (V + 1)) := by ring
    _ < s * V + ε := by
        have : V / (V + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        nlinarith

lemma slopeLE_of_lip {S : Set (Sq n)} {f : (Sq n) → ℝ} {L : ℝ}
    (hf : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * ‖x - y‖) : SlopeLE S f L := by
  intro x hx δ hδ
  refine ⟨1, one_pos, fun y hy _ => (hf y hy x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-! #### Plane rotations -/

section Rot

variable {J : Sq n}

/-- `J` behaves like a rotation generator: `Jᵀ = −J`, `J³ = −J`. -/
structure IsGen (J : Sq n) : Prop where
  skew : Jᵀ = -J
  cube : J * J * J = -J

/-- `rot J θ = 1 + sin θ J + (1 − cos θ) J²`. -/
def rot (J : Sq n) (θ : ℝ) : Sq n := 1 + Real.sin θ • J + (1 - Real.cos θ) • (J * J)

lemma IsGen.cube' (hJ : IsGen J) : J * (J * J) = -J := by rw [← Matrix.mul_assoc]; exact hJ.cube

lemma IsGen.four (hJ : IsGen J) : J * J * (J * J) = -(J * J) := by
  rw [← Matrix.mul_assoc, hJ.cube, Matrix.neg_mul]

/-- Multiplication in the algebra spanned by `1, J, J²`. -/
lemma gen_mul (hJ : IsGen J) (a b c a' b' c' : ℝ) :
    (a • 1 + b • J + c • (J * J)) * (a' • 1 + b' • J + c' • (J * J)) =
      (a * a') • 1 + (a * b' + b * a' - b * c' - c * b') • J + (a * c' + c * a' + b * b' - c * c') • (J * J) := by
  have h3 : J * (J * J) = -J := hJ.cube'
  have h3' : J * J * J = -J := hJ.cube
  have h4 : J * J * (J * J) = -(J * J) := hJ.four
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, h3, h3', h4, smul_neg]
  module

lemma rot_eq (J : Sq n) (θ : ℝ) : rot J θ = (1 : ℝ) • 1 + Real.sin θ • J + (1 - Real.cos θ) • (J * J) := by
  rw [one_smul]; rfl

lemma rot_transpose (hJ : IsGen J) (θ : ℝ) :
    (rot J θ)ᵀ = (1 : ℝ) • 1 + (-Real.sin θ) • J + (1 - Real.cos θ) • (J * J) := by
  unfold rot
  rw [transpose_add, transpose_add, transpose_smul, transpose_smul, transpose_one, transpose_mul, hJ.skew,
    neg_mul_neg, one_smul, neg_smul, smul_neg]

lemma rot_orth (hJ : IsGen J) (θ : ℝ) : (rot J θ)ᵀ * rot J θ = 1 := by
  rw [rot_transpose hJ, rot_eq, gen_mul hJ]
  have hs := Real.sin_sq_add_cos_sq θ
  have e1 : 1 * Real.sin θ + -Real.sin θ * 1 - -Real.sin θ * (1 - Real.cos θ) - (1 - Real.cos θ) * Real.sin θ = 0 := by
    ring
  have e2 : 1 * (1 - Real.cos θ) + (1 - Real.cos θ) * 1 + -Real.sin θ * Real.sin θ -
      (1 - Real.cos θ) * (1 - Real.cos θ) = 0 := by nlinarith
  rw [e1, e2, zero_smul, zero_smul, add_zero, add_zero, mul_one, one_smul]

lemma rot_orth' (hJ : IsGen J) (θ : ℝ) : rot J θ * (rot J θ)ᵀ = 1 :=
  mul_eq_one_comm.1 (rot_orth hJ θ)

lemma rot_half (hJ : IsGen J) (θ : ℝ) : rot J θ = rot J (θ / 2) * rot J (θ / 2) := by
  rw [rot_eq, rot_eq, gen_mul hJ]
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have hp := Real.sin_sq_add_cos_sq (θ / 2)
  have hb : 1 * Real.sin (θ / 2) + Real.sin (θ / 2) * 1 - Real.sin (θ / 2) * (1 - Real.cos (θ / 2)) -
      (1 - Real.cos (θ / 2)) * Real.sin (θ / 2) = Real.sin θ := by rw [hs]; ring
  have hc' : 1 * (1 - Real.cos (θ / 2)) + (1 - Real.cos (θ / 2)) * 1 + Real.sin (θ / 2) * Real.sin (θ / 2) -
      (1 - Real.cos (θ / 2)) * (1 - Real.cos (θ / 2)) = 1 - Real.cos θ := by rw [hc]; nlinarith
  rw [hb, hc', mul_one]

lemma rot_mem_SO (hJ : IsGen J) (θ : ℝ) : rot J θ ∈ specialOrthogonalGroup (Fin n) ℝ := by
  refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff _ _).2 (rot_orth' hJ θ), ?_⟩
  have hsq : (rot J θ).det ^ 2 = 1 := by
    have := congrArg det (rot_orth hJ θ)
    rw [det_mul, det_transpose, det_one] at this; nlinarith [this]
  have hnn : 0 ≤ (rot J θ).det := by
    rw [rot_half hJ, det_mul]; exact mul_self_nonneg _
  have h1 : ((rot J θ).det - 1) * ((rot J θ).det + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h1 with h | h <;> linarith

lemma rot_zero (J : Sq n) : rot J 0 = 1 := by simp [rot]

lemma norm_rot_sub_le (J : Sq n) (θ θ' : ℝ) : ‖rot J θ - rot J θ'‖ ≤ (‖J‖ + ‖J * J‖) * |θ - θ'| := by
  have e : rot J θ - rot J θ' = (Real.sin θ - Real.sin θ') • J + (Real.cos θ' - Real.cos θ) • (J * J) := by
    unfold rot; rw [sub_smul, sub_smul]; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := Real.abs_sin_sub_sin_le θ θ'
  have h2 : |Real.cos θ' - Real.cos θ| ≤ |θ - θ'| := by rw [abs_sub_comm]; exact Real.abs_cos_sub_cos_le θ θ'
  nlinarith [norm_nonneg J, norm_nonneg (J * J), abs_nonneg (Real.sin θ - Real.sin θ'),
    abs_nonneg (Real.cos θ' - Real.cos θ)]

lemma vecMulVec_mulVec' (a b w : Fin n → ℝ) : vecMulVec a b *ᵥ w = (b ⬝ᵥ w) • a := by
  ext i; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The generator of the rotation in the plane of orthonormal `u`, `v` (taking `u` towards `v`). -/
def genOf (u v : Fin n → ℝ) : Sq n := vecMulVec v u - vecMulVec u v

lemma genOf_mulVec (u v w : Fin n → ℝ) : genOf u v *ᵥ w = (u ⬝ᵥ w) • v - (v ⬝ᵥ w) • u := by
  rw [genOf, sub_mulVec, vecMulVec_mulVec', vecMulVec_mulVec']

lemma isGen_genOf {u v : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    IsGen (genOf u v) where
  skew := by rw [genOf, transpose_sub, transpose_vecMulVec, transpose_vecMulVec, neg_sub]
  cube := by
    have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huv
    have key : ∀ M N : Sq n, (∀ w, M *ᵥ w = N *ᵥ w) → M = N := fun M N h => by
      ext a b
      have := congrFun (h (Pi.single b 1)) a
      simpa [mulVec_single] using this
    refine key _ _ fun w => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    simp only [genOf_mulVec, neg_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu, hv, huv, hvu,
      mul_zero, mul_one, sub_zero, zero_sub, smul_sub, smul_neg, smul_smul]
    module

lemma rot_mulVec_u {u v : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) (θ : ℝ) :
    rot (genOf u v) θ *ᵥ u = Real.cos θ • u + Real.sin θ • v := by
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huv
  rw [rot, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec,
    genOf_mulVec, mulVec_sub, mulVec_smul, mulVec_smul, genOf_mulVec, genOf_mulVec]
  simp only [hu, hv, huv, hvu, one_smul, zero_smul, sub_zero, zero_sub, smul_neg, smul_sub]
  module

lemma rot_mulVec_perp {u v w : Fin n → ℝ} (huw : u ⬝ᵥ w = 0) (hvw : v ⬝ᵥ w = 0) (θ : ℝ) :
    rot (genOf u v) θ *ᵥ w = w := by
  rw [rot, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec,
    genOf_mulVec, huw, hvw]
  simp

lemma norm_vecMulVec_le (a b : Fin n → ℝ) : ‖vecMulVec a b‖ ≤ √(a ⬝ᵥ a) * √(b ⬝ᵥ b) := by
  have h : ‖vecMulVec a b‖ ^ 2 = (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
    rw [norm_sq_eq_sum]
    simp only [vecMulVec_apply, dotProduct, Finset.sum_mul_sum, mul_pow]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have ha : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← Real.sqrt_mul ha, ← h, Real.sqrt_sq (norm_nonneg _)]

lemma norm_genOf_le {u v : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) : ‖genOf u v‖ ≤ 2 := by
  have h1 := norm_vecMulVec_le v u
  have h2 := norm_vecMulVec_le u v
  rw [hu, hv, Real.sqrt_one, one_mul] at h1 h2
  calc ‖genOf u v‖ ≤ ‖vecMulVec v u‖ + ‖vecMulVec u v‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith

end Rot

/-! #### Path costs -/

lemma coset_orth {O₀ O : Sq n} (hO₀ : O₀ᵀ * O₀ = 1) (hO : O ∈ coset O₀) : Oᵀ * O = 1 ∧ O * Oᵀ = 1 := by
  obtain ⟨Q, hQ, rfl⟩ := hO
  have hQo : Qᵀ * Q = 1 :=
    mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 (mem_specialOrthogonalGroup_iff.1 hQ).1)
  have h : (Q * O₀)ᵀ * (Q * O₀) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQo, Matrix.one_mul, hO₀]
  exact ⟨h, mul_eq_one_comm.1 h⟩

lemma mul_mem_coset {O₀ O Q : Sq n} (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ) (hO : O ∈ coset O₀) :
    Q * O ∈ coset O₀ := by
  obtain ⟨Q', hQ', rfl⟩ := hO
  exact ⟨Q * Q', Submonoid.mul_mem _ hQ hQ', (Matrix.mul_assoc _ _ _).symm⟩

/-- `Q` costs at most `c`: every function of local slope `≤ s` changes by at most `s c` under `O ↦ QO`. -/
def PathCost (Q : Sq n) (c : ℝ) : Prop :=
  ∀ (O₀ : Sq n) (f : (Sq n) → ℝ) (s : ℝ), O₀ᵀ * O₀ = 1 → 0 ≤ s → SlopeLE (coset O₀) f s →
    ContinuousOn f (coset O₀) → ∀ O ∈ coset O₀, |f (Q * O) - f O| ≤ s * c

lemma pathCost_one : PathCost (1 : Sq n) 0 := fun O₀ f s _ _ _ _ O _ => by simp

lemma PathCost.mono {Q : Sq n} {c c' : ℝ} (h : PathCost Q c) (hc : c ≤ c') : PathCost Q c' :=
  fun O₀ f s h0 hs hsl hf O hO => (h O₀ f s h0 hs hsl hf O hO).trans (mul_le_mul_of_nonneg_left hc hs)

lemma PathCost.mul {Q₁ Q₂ : Sq n} {c₁ c₂ : ℝ} (h₁ : PathCost Q₁ c₁) (h₂ : PathCost Q₂ c₂)
    (hQ₂ : Q₂ ∈ specialOrthogonalGroup (Fin n) ℝ) : PathCost (Q₁ * Q₂) (c₁ + c₂) := by
  intro O₀ f s h0 hs hsl hf O hO
  have a := h₁ O₀ f s h0 hs hsl hf (Q₂ * O) (mul_mem_coset hQ₂ hO)
  have b := h₂ O₀ f s h0 hs hsl hf O hO
  rw [Matrix.mul_assoc]
  calc |f (Q₁ * (Q₂ * O)) - f O| ≤ |f (Q₁ * (Q₂ * O)) - f (Q₂ * O)| + |f (Q₂ * O) - f O| := abs_sub_le _ _ _
    _ ≤ s * c₁ + s * c₂ := add_le_add a b
    _ = s * (c₁ + c₂) := by ring

lemma pathCost_rot {J : Sq n} (hJ : IsGen J) (θ : ℝ) : PathCost (rot J θ) ((‖J‖ + ‖J * J‖) * |θ|) := by
  intro O₀ f s h0 hs hsl hf O hO
  have hOo := coset_orth h0 hO
  have h := slope_path (V := (‖J‖ + ‖J * J‖) * |θ|) (γ := fun t => rot J (t * θ) * O) hsl hs hf
    (fun t _ => mul_mem_coset (rot_mem_SO hJ _) hO) (fun t _ t' _ => by
      rw [← Matrix.sub_mul, norm_mul_orth hOo.2]
      refine (norm_rot_sub_le J _ _).trans (le_of_eq ?_)
      rw [← sub_mul, abs_mul]; ring)
  simpa [rot_zero] using h

/-! #### Every element of `SO(n)` has finite path cost -/

/-- The standard basis vector `e_i`. -/
abbrev ev (i : Fin n) : Fin n → ℝ := Pi.single i 1

lemma ev_dot (i j : Fin n) : ev i ⬝ᵥ ev j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [ev, dotProduct, Pi.single_apply]
  · simp [ev, dotProduct, Pi.single_apply, h, Ne.symm h]

lemma dot_ev (x : Fin n → ℝ) (i : Fin n) : x ⬝ᵥ ev i = x i := by simp [ev, dotProduct_single]

lemma orth_dot {Q : Sq n} (hQ : Qᵀ * Q = 1) (x y : Fin n → ℝ) : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]

lemma eq_of_mulVec_ev {M N : Sq n} (h : ∀ i, M *ᵥ ev i = N *ᵥ ev i) : M = N := by
  ext a b
  have := congrFun (h b) a
  simpa [ev, mulVec_single] using this

lemma SO_orth {Q : Sq n} (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 :=
  mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 (mem_specialOrthogonalGroup_iff.1 hQ).1)

lemma norm_gen_sq_le {J : Sq n} (hJ : ‖J‖ ≤ 2) : ‖J‖ + ‖J * J‖ ≤ 6 := by
  have := Matrix.frobenius_norm_mul J J
  nlinarith [norm_nonneg J]

/-- A rotation taking `e_k` to `Q e_k` and fixing `e_i`, `i < k`, of path cost `≤ 6π`. -/
lemma exists_rot_to {Q : Sq n} (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ) {k : ℕ} (hk : k < n)
    (hfix : ∀ i : Fin n, i.val < k → Q *ᵥ ev i = ev i) :
    ∃ R ∈ specialOrthogonalGroup (Fin n) ℝ, PathCost R (6 * π) ∧ R *ᵥ ev ⟨k, hk⟩ = Q *ᵥ ev ⟨k, hk⟩ ∧
      ∀ i : Fin n, i.val < k → R *ᵥ ev i = ev i := by
  set kk : Fin n := ⟨k, hk⟩
  have hQo := SO_orth hQ
  set q := Q *ᵥ ev kk
  have hq1 : q ⬝ᵥ q = 1 := by rw [orth_dot hQo, ev_dot, if_pos rfl]
  have hqi : ∀ i : Fin n, i.val < k → q ⬝ᵥ ev i = 0 := fun i hi => by
    rw [← hfix i hi, orth_dot hQo, ev_dot, if_neg]
    intro h; rw [← h] at hi; simp [kk] at hi
  have hki : ∀ i : Fin n, i.val < k → ev kk ⬝ᵥ ev i = 0 := fun i hi => by
    rw [ev_dot, if_neg]; intro h; rw [← h] at hi; simp [kk] at hi
  set c := q ⬝ᵥ ev kk
  set w := q - c • ev kk
  have hwk : w ⬝ᵥ ev kk = 0 := by simp only [w, sub_dotProduct, smul_dotProduct, ev_dot, if_pos rfl]; simp [c]
  have hwi : ∀ i : Fin n, i.val < k → w ⬝ᵥ ev i = 0 := fun i hi => by
    simp only [w, sub_dotProduct, smul_dotProduct, hqi i hi, hki i hi, smul_zero, sub_zero]
  have hww : w ⬝ᵥ w = 1 - c ^ 2 := by
    have : w ⬝ᵥ w = q ⬝ᵥ q - 2 * c * (q ⬝ᵥ ev kk) + c ^ 2 * (ev kk ⬝ᵥ ev kk) := by
      simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (ev kk) q]
      ring
    rw [this, hq1, ev_dot, if_pos rfl]; simp only [c]; ring
  have hc2 : c ^ 2 ≤ 1 := by
    have : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  have hcost : ∀ v : Fin n → ℝ, v ⬝ᵥ v = 1 → ev kk ⬝ᵥ v = 0 → ∀ θ, 0 ≤ θ → θ ≤ π →
      PathCost (rot (genOf (ev kk) v) θ) (6 * π) := fun v hv hkv θ h0 hπ => by
    have hJ := isGen_genOf (u := ev kk) (v := v) (by rw [ev_dot, if_pos rfl]) hv hkv
    refine (pathCost_rot hJ θ).mono ?_
    have h6 := norm_gen_sq_le (norm_genOf_le (u := ev kk) (v := v) (by rw [ev_dot, if_pos rfl]) hv)
    rw [abs_of_nonneg h0]
    exact mul_le_mul h6 hπ h0 (by norm_num)
  by_cases hw0 : w ⬝ᵥ w = 0
  · -- `q = ±e_k`
    have hw : w = 0 := dotProduct_self_eq_zero.1 hw0
    have hqc : q = c • ev kk := by rw [← sub_eq_zero]; exact hw
    have hc : c = 1 ∨ c = -1 := by
      have : (c - 1) * (c + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases hc with hc | hc
    · refine ⟨1, Submonoid.one_mem _, pathCost_one.mono (by positivity), ?_, fun i _ => one_mulVec _⟩
      rw [one_mulVec]; change ev kk = q; rw [hqc, hc, one_smul]
    · by_cases hk1 : k + 1 < n
      · set v := ev (⟨k + 1, hk1⟩ : Fin n)
        have hv : v ⬝ᵥ v = 1 := by rw [ev_dot, if_pos rfl]
        have hkv : ev kk ⬝ᵥ v = 0 := by rw [ev_dot, if_neg]; simp [kk, Fin.ext_iff]
        refine ⟨rot (genOf (ev kk) v) π, rot_mem_SO (isGen_genOf (by rw [ev_dot, if_pos rfl]) hv hkv) π,
          hcost v hv hkv π Real.pi_pos.le le_rfl, ?_, fun i hi => ?_⟩
        · rw [rot_mulVec_u (by rw [ev_dot, if_pos rfl]) hv hkv, Real.cos_pi, Real.sin_pi, zero_smul, add_zero]
          change _ = q; rw [hqc, hc]
        · refine rot_mulVec_perp (hki i hi) ?_ π
          rw [ev_dot, if_neg]; intro h; rw [← h] at hi; simp at hi
      · exfalso
        have hQr : Q = refl kk := eq_of_mulVec_ev fun i => by
          have hr : refl kk *ᵥ ev i = (if i = kk then -1 else 1) • ev i := by
            funext j
            simp only [refl, mulVec_diagonal, ev, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj]
          rw [hr]
          by_cases hi : i = kk
          · rw [if_pos hi, hi]; change q = _; rw [hqc, hc]; simp
          · rw [if_neg hi, one_smul]
            refine hfix i ?_
            have : i.val ≠ k := fun h => hi (Fin.ext h)
            omega
        have := (mem_specialOrthogonalGroup_iff.1 hQ).2
        rw [hQr, det_refl] at this
        norm_num at this
  · -- generic case: rotate in the plane of `e_k` and `w`
    have hwpos : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm hw0)
    set r := √(w ⬝ᵥ w)
    have hr : 0 < r := Real.sqrt_pos.2 hwpos
    set v := r⁻¹ • w
    have hv : v ⬝ᵥ v = 1 := by
      simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hwpos.le, inv_mul_cancel₀ hw0]
    have hkv : ev kk ⬝ᵥ v = 0 := by
      simp only [v, dotProduct_smul, smul_eq_mul, dotProduct_comm (ev kk) w, hwk, mul_zero]
    have hvi : ∀ i : Fin n, i.val < k → v ⬝ᵥ ev i = 0 := fun i hi => by
      simp only [v, smul_dotProduct, hwi i hi, smul_zero]
    have hc1 : -1 ≤ c ∧ c ≤ 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
    set θ := Real.arccos c
    refine ⟨rot (genOf (ev kk) v) θ, rot_mem_SO (isGen_genOf (by rw [ev_dot, if_pos rfl]) hv hkv) θ,
      hcost v hv hkv θ (Real.arccos_nonneg c) (Real.arccos_le_pi c), ?_, fun i hi => ?_⟩
    · rw [rot_mulVec_u (by rw [ev_dot, if_pos rfl]) hv hkv, Real.cos_arccos hc1.1 hc1.2, Real.sin_arccos]
      have hs : √(1 - c ^ 2) = r := by rw [← hww]
      rw [hs]
      simp only [v, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, w]
      abel
    · exact rot_mulVec_perp (hki i hi) (hvi i hi) θ

/-- **`SO(n)` is connected by Lipschitz paths**, in the form used: every `Q ∈ SO(n)` has path cost
`≤ 6πn`. -/
theorem exists_pathCost (n : ℕ) : ∀ Q ∈ specialOrthogonalGroup (Fin n) ℝ, PathCost Q (n * (6 * π)) := by
  have main : ∀ m k : ℕ, k + m = n → ∀ Q ∈ specialOrthogonalGroup (Fin n) ℝ,
      (∀ i : Fin n, i.val < k → Q *ᵥ ev i = ev i) → PathCost Q (m * (6 * π)) := by
    intro m
    induction m with
    | zero =>
      intro k hk Q hQ hfix
      have : Q = 1 := eq_of_mulVec_ev fun i => by rw [hfix i (by omega), one_mulVec]
      subst this; simpa using (pathCost_one (n := n))
    | succ m ih =>
      intro k hk Q hQ hfix
      have hkn : k < n := by omega
      obtain ⟨R, hR, hRc, hRk, hRi⟩ := exists_rot_to hQ hkn hfix
      have hRo := SO_orth hR
      have hRo' : R * Rᵀ = 1 := mul_eq_one_comm.1 hRo
      set Q' := Rᵀ * Q
      have hQ' : Q' ∈ specialOrthogonalGroup (Fin n) ℝ :=
        Submonoid.mul_mem _ (transpose_mem_specialOrthogonalGroup hR) hQ
      have hfix' : ∀ i : Fin n, i.val < k + 1 → Q' *ᵥ ev i = ev i := fun i hi => by
        simp only [Q']
        rw [← mulVec_mulVec]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [hfix i h, ← hRi i h, mulVec_mulVec, hRo, one_mulVec, hRi i h]
        · have hi' : i = ⟨k, hkn⟩ := Fin.ext h
          rw [hi', ← hRk, mulVec_mulVec, hRo, one_mulVec]
      have hQ'c := ih (k + 1) (by omega) Q' hQ' hfix'
      have hQeq : Q = R * Q' := by simp only [Q']; rw [← Matrix.mul_assoc, hRo', Matrix.one_mul]
      rw [hQeq]
      refine (hRc.mul hQ'c hQ').mono (le_of_eq ?_)
      push_cast; ring
  intro Q hQ
  exact main n 0 (by omega) Q hQ (fun i hi => absurd hi (Nat.not_lt_zero _))

/-! ### 5. The Gaussian-step kernel -/

/-- `K_ε f(O) = E f(e^{εA}O)`. -/
def kern (ε : ℝ) (f : (Sq n) → ℝ) (O : Sq n) : ℝ :=
  ∫ G, f (NormedSpace.exp (ε • skewOf G) * O) ∂gSq n

/-- A left-`SO(n)`-invariant probability law on a coset. -/
structure CosetHaar (n : ℕ) (μ : Measure (Sq n)) (O₀ : Sq n) : Prop where
  prob : IsProbabilityMeasure μ
  orth : O₀ᵀ * O₀ = 1
  supp : ∀ᵐ O ∂μ, O ∈ coset O₀
  inv : ∀ Q ∈ specialOrthogonalGroup (Fin n) ℝ, μ.map (fun O => Q * O) = μ

lemma expSk_mem (ε : ℝ) (G : Fin n × Fin n → ℝ) :
    NormedSpace.exp (ε • skewOf G) ∈ specialOrthogonalGroup (Fin n) ℝ :=
  exp_skew_mem_SO (isSkew_smul (skewOf_isSkew G) ε)

lemma integrable_kern_arg {ε C : ℝ} {f : (Sq n) → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ C) (O : Sq n) :
    Integrable (fun G => f (NormedSpace.exp (ε • skewOf G) * O)) (gSq n) := by
  refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall fun G => ?_)
  · exact ((hf.comp ((continuous_exp_skewOf ε).mul continuous_const))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact hb _

lemma kern_bound {ε C : ℝ} {f : (Sq n) → ℝ} (hb : ∀ x, |f x| ≤ C) (O : Sq n) : |kern ε f O| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := gSq n)
    (f := fun G => f (NormedSpace.exp (ε • skewOf G) * O)) (C := C)
    (Filter.Eventually.of_forall fun G => by rw [Real.norm_eq_abs]; exact hb _)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

lemma kern_continuous {ε : ℝ} {f : (Sq n) → ℝ} (hf : Continuous f) (hb : ∃ C, ∀ x, |f x| ≤ C) :
    Continuous (kern ε f) := by
  obtain ⟨C, hC⟩ := hb
  refine continuous_of_dominated (bound := fun _ => C) (fun O => ?_) (fun O => ?_) (integrable_const C) ?_
  · exact ((hf.comp ((continuous_exp_skewOf ε).mul continuous_const))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun G => by rw [Real.norm_eq_abs]; exact hC _
  · exact Filter.Eventually.of_forall fun G => hf.comp (continuous_const.mul continuous_id)

lemma kern_stationary {μ : Measure (Sq n)} {O₀ : Sq n} (hμ : CosetHaar n μ O₀) {ε : ℝ}
    {f : (Sq n) → ℝ} (hf : Continuous f) (hb : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ O, kern ε f O ∂μ = ∫ O, f O ∂μ := by
  have := hμ.prob
  obtain ⟨C, hC⟩ := hb
  have hcont : Continuous (fun p : (Sq n) × (Fin n × Fin n → ℝ) => f (NormedSpace.exp (ε • skewOf p.2) * p.1)) :=
    hf.comp (((continuous_exp_skewOf ε).comp continuous_snd).mul continuous_fst)
  have hint : Integrable (Function.uncurry fun (O : Sq n) (G : Fin n × Fin n → ℝ) =>
      f (NormedSpace.exp (ε • skewOf G) * O)) (μ.prod (gSq n)) :=
    Integrable.of_bound (C := C) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC _)
  unfold kern
  rw [integral_integral_swap hint]
  have hin : ∀ G : Fin n × Fin n → ℝ, ∫ O, f (NormedSpace.exp (ε • skewOf G) * O) ∂μ = ∫ O, f O ∂μ := by
    intro G
    have hm := hμ.inv _ (expSk_mem ε G)
    conv_rhs => rw [← hm]
    have hc : Continuous fun O : Sq n => NormedSpace.exp (ε • skewOf G) * O := by fun_prop
    rw [integral_map hc.aemeasurable hf.aestronglyMeasurable]
  simp_rw [hin]
  rw [integral_const, probReal_univ, one_smul]

/-- `K` does not increase the Lipschitz constant on a coset. -/
lemma kern_lip {O₀ : Sq n} {ε L : ℝ} {f : (Sq n) → ℝ} (hf : Continuous f) (hb : ∃ C, ∀ x, |f x| ≤ C)
    (hL : ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |f x - f y| ≤ L * ‖x - y‖) :
    ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |kern ε f x - kern ε f y| ≤ L * ‖x - y‖ := by
  intro x hx y hy
  obtain ⟨C, hC⟩ := hb
  unfold kern
  rw [← integral_sub (integrable_kern_arg hf hC x) (integrable_kern_arg hf hC y)]
  have h := norm_integral_le_of_norm_le_const (μ := gSq n)
    (f := fun G => f (NormedSpace.exp (ε • skewOf G) * x) - f (NormedSpace.exp (ε • skewOf G) * y))
    (C := L * ‖x - y‖) (Filter.Eventually.of_forall fun G => by
      rw [Real.norm_eq_abs]
      have hm := expSk_mem ε G
      refine (hL _ (mul_mem_coset hm hx) _ (mul_mem_coset hm hy)).trans (le_of_eq ?_)
      rw [← Matrix.mul_sub, norm_orth_mul (SO_orth hm)])
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- Sharp Gaussian MGF bound on `gaussV 1`, from `lintegral_exp_lip_sharp`. -/
lemma integral_exp_lip_gaussV {ι : Type*} [Fintype ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * √(∑ i : ι, (x i - y i) ^ 2)) (l : ℝ) :
    ∫ x, Real.exp (l * F x) ∂(gaussV (E := ι) 1) ≤
      Real.exp (l * ∫ x, F x ∂(gaussV (E := ι) 1) + l ^ 2 * K ^ 2 / 2) := by
  set γ : Measure (ι → ℝ) := gaussV (E := ι) 1
  set φ : EuclideanSpace ℝ ι → ℝ := fun x => F (WithLp.ofLp x)
  have hφ : GaussianComparison.Bridge.IsLip φ K := fun a b => by
    refine (hF _ _).trans (le_of_eq ?_)
    rw [EuclideanSpace.norm_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have htoLp_cont : Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous
  have hmap : γ.map (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) = stdGaussian (EuclideanSpace ℝ ι) :=
    map_pi_eq_stdGaussian
  have hφc : Continuous φ := hφ.cont hK
  have hFc : Continuous F := by
    have : F = φ ∘ (WithLp.toLp 2) := rfl
    rw [this]; exact hφc.comp htoLp_cont
  have hmean : ∫ y, F y ∂γ = ∫ y, φ y ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [← hmap, integral_map htoLp_cont.measurable.aemeasurable hφc.aestronglyMeasurable]
  set m := ∫ y, F y ∂γ
  have hsharp := GaussianComparison.Gauss.lintegral_exp_lip_sharp hK hφ l
  rw [← hmean] at hsharp
  have hlin : ∫⁻ y, ENNReal.ofReal (Real.exp (l * (F y - m))) ∂γ ≤ ENNReal.ofReal (Real.exp (l ^ 2 * K ^ 2 / 2)) := by
    refine le_trans (le_of_eq ?_) hsharp
    rw [← hmap, lintegral_map (by fun_prop) htoLp_cont.measurable]
  have hint : ∫ y, Real.exp (l * (F y - m)) ∂γ ≤ Real.exp (l ^ 2 * K ^ 2 / 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)
      (by fun_prop : Continuous fun y => Real.exp (l * (F y - m))).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hlin
  have he : ∀ y, Real.exp (l * F y) = Real.exp (l * m) * Real.exp (l * (F y - m)) := fun y => by
    rw [← Real.exp_add]; ring_nf
  simp_rw [he]
  rw [integral_const_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le

/-- **One step is sub-Gaussian.** -/
lemma skewOf_smul (c : ℝ) (G : Fin n × Fin n → ℝ) : skewOf (c • G) = c • skewOf G := by
  unfold skewOf; ext i j; simp [Xof, transpose_apply]; ring

/-- Along Gaussian directions, `G ↦ f(e^{εA(G)}O)` is `√2|ε|s`-Lipschitz. -/
lemma lip_kern_arg {O₀ : Sq n} {ε s : ℝ} {f : (Sq n) → ℝ} (hf : Continuous f) (hO₀ : O₀ᵀ * O₀ = 1)
    (hs : SlopeLE (coset O₀) f s) (hs0 : 0 ≤ s) {O : Sq n} (hO : O ∈ coset O₀) (G G' : Fin n × Fin n → ℝ) :
    |f (NormedSpace.exp (ε • skewOf G) * O) - f (NormedSpace.exp (ε • skewOf G') * O)| ≤
      (s * |ε| * √2) * √(∑ i, (G i - G' i) ^ 2) := by
  have hOo := coset_orth hO₀ hO
  have h := slope_path (V := |ε| * (√2 * √(∑ i, (G i - G' i) ^ 2)))
    (γ := fun t => NormedSpace.exp (ε • skewOf (G' + t • (G - G'))) * O) hs hs0 hf.continuousOn
    (fun t _ => mul_mem_coset (expSk_mem ε _) hO) (fun t _ t' _ => by
      rw [← Matrix.sub_mul, norm_mul_orth hOo.2]
      refine (norm_exp_skew_sub_le (isSkew_smul (skewOf_isSkew _) ε) (isSkew_smul (skewOf_isSkew _) ε)).trans ?_
      have e : ε • skewOf (G' + t • (G - G')) - ε • skewOf (G' + t' • (G - G')) =
          (ε * (t - t')) • skewOf (G - G') := by
        rw [← smul_sub, skewOf_sub, ← skewOf_smul, ← skewOf_smul]
        congr 1; module
      rw [e, norm_smul, Real.norm_eq_abs, abs_mul]
      have := norm_skewOf_le (G - G')
      simp only [Pi.sub_apply] at this
      calc |ε| * |t - t'| * ‖skewOf (G - G')‖ ≤ |ε| * |t - t'| * (√2 * √(∑ i, (G i - G' i) ^ 2)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h
  refine h.trans (le_of_eq ?_); ring

/-- **One step is sub-Gaussian.** -/
lemma kern_mgf_step {O₀ : Sq n} {ε s l : ℝ} {f : (Sq n) → ℝ} (hf : Continuous f) (hO₀ : O₀ᵀ * O₀ = 1)
    (hs : SlopeLE (coset O₀) f s) (hs0 : 0 ≤ s) {O : Sq n} (hO : O ∈ coset O₀) :
    ∫ G, Real.exp (l * f (NormedSpace.exp (ε • skewOf G) * O)) ∂gSq n ≤
      Real.exp (l * kern ε f O + l ^ 2 * ε ^ 2 * s ^ 2) := by
  have h := integral_exp_lip_gaussV (ι := Fin n × Fin n) (K := s * |ε| * √2) (by positivity)
    (lip_kern_arg hf hO₀ hs hs0 hO) l
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [kern, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
  ring

/-! #### Geometry of the coupling -/

lemma exp_orth_conj {R : Sq n} (hR : Rᵀ * R = 1) (Z : Sq n) :
    NormedSpace.exp (R * Z * Rᵀ) = R * NormedSpace.exp Z * Rᵀ := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  let u : (Sq n)ˣ := ⟨R, Rᵀ, hR', hR⟩
  exact NormedSpace.exp_units_conj u Z

lemma norm_conj_orth {R : Sq n} (hR : Rᵀ * R = 1) (Z : Sq n) : ‖R * Z * Rᵀ‖ = ‖Z‖ := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  have hRt : (Rᵀ) * (Rᵀ)ᵀ = 1 := by rw [transpose_transpose]; exact hR
  rw [norm_mul_orth hRt, norm_orth_mul hR]

lemma isSkew_conj {R B : Sq n} (hB : IsSkew B) : IsSkew (R * B * Rᵀ) := by
  unfold IsSkew at *
  rw [transpose_mul, transpose_mul, transpose_transpose, hB]; noncomm_ring

/-- The parallelogram identity `‖(B + RBRᵀ)/2‖² = ‖B‖² − ‖RB − BR‖²/4`. -/
lemma norm_avg_sq {R : Sq n} (hR : Rᵀ * R = 1) (B : Sq n) :
    ‖(1 / 2 : ℝ) • (B + R * B * Rᵀ)‖ ^ 2 = ‖B‖ ^ 2 - ‖R * B - B * R‖ ^ 2 / 4 := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  have h1 : ‖R * B - B * R‖ = ‖R * B * Rᵀ - B‖ := by
    rw [← norm_mul_orth (O := Rᵀ) (by rw [transpose_transpose]; exact hR), Matrix.sub_mul, Matrix.mul_assoc B,
      hR', Matrix.mul_one]
  have hpar : ‖B + R * B * Rᵀ‖ ^ 2 + ‖R * B * Rᵀ - B‖ ^ 2 = 2 * ‖B‖ ^ 2 + 2 * ‖R * B * Rᵀ‖ ^ 2 := by
    simp only [norm_sq_eq_sum, Matrix.add_apply, Matrix.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [norm_conj_orth hR] at hpar
  rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- For an orthogonal `Q` with `‖Q − 1‖ = d ≤ 1` and `B = (Q − Qᵀ)/2`: `‖Q − e^B‖ ≤ (1/2 + e) d²`. -/
lemma norm_orth_sub_exp_le {Q : Sq n} (hQ : Qᵀ * Q = 1) (hd : ‖Q - 1‖ ≤ 1) :
    ‖Q - NormedSpace.exp ((1 / 2 : ℝ) • (Q - Qᵀ))‖ ≤ (1 / 2 + Real.exp 1) * ‖Q - 1‖ ^ 2 := by
  set D := Q - 1
  set B : Sq n := (1 / 2 : ℝ) • (Q - Qᵀ)
  have hBD : B = D + (1 / 2 : ℝ) • (Dᵀ * D) := by
    have : Dᵀ * D = -(D + Dᵀ) := by
      simp only [D, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hQ]
      abel
    rw [this]; simp only [B, D, transpose_sub, transpose_one]; module
  have hB : ‖B‖ ≤ ‖D‖ := by
    simp only [B]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : Q - Qᵀ = D - Dᵀ := by simp [D, transpose_sub]
    rw [this]
    have := norm_sub_le D Dᵀ
    rw [Matrix.frobenius_norm_transpose] at this
    linarith
  have e : Q - NormedSpace.exp B = -((1 / 2 : ℝ) • (Dᵀ * D)) - (NormedSpace.exp B - 1 - B) := by
    rw [hBD]; simp only [D]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(1 / 2 : ℝ) • (Dᵀ * D)‖ ≤ 1 / 2 * ‖D‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := Matrix.frobenius_norm_mul Dᵀ D
    rw [Matrix.frobenius_norm_transpose] at this
    nlinarith [norm_nonneg (Dᵀ * D)]
  have h2 := norm_exp_sub_one_sub_le B
  have h3 : ‖B‖ ^ 2 * Real.exp ‖B‖ ≤ ‖D‖ ^ 2 * Real.exp 1 := by
    have hb2 : ‖B‖ ^ 2 ≤ ‖D‖ ^ 2 := by gcongr
    have he : Real.exp ‖B‖ ≤ Real.exp 1 := Real.exp_le_exp.2 (hB.trans hd)
    exact mul_le_mul hb2 he (by positivity) (by positivity)
  rw [norm_neg]
  nlinarith

/-- **The coupling estimate.** `Q, R ∈ SO(n)`, `x` orthogonal, `‖Q − 1‖ ≤ 1`, `B = (Q − Qᵀ)/2`, `M = e^{B/2}`,
`W = (B + RBRᵀ)/2`: `‖MRMᵀQx − e^W R x‖ ≤ c d²`. -/
lemma coupling_err {Q R x : Sq n} (hQ : Qᵀ * Q = 1) (hR : Rᵀ * R = 1) (hx : xᵀ * x = 1)
    (hd : ‖Q - 1‖ ≤ 1) :
    let B : Sq n := (1 / 2 : ℝ) • (Q - Qᵀ)
    let M := NormedSpace.exp ((1 / 2 : ℝ) • B)
    ‖M * R * Mᵀ * Q * x - NormedSpace.exp ((1 / 2 : ℝ) • (B + R * B * Rᵀ)) * R * x‖ ≤
      (1 / 2 + Real.exp 1 + 5 * Real.exp 3) * ‖Q - 1‖ ^ 2 := by
  intro B M
  have hx' : x * xᵀ = 1 := mul_eq_one_comm.1 hx
  have hBs : IsSkew B := by
    unfold IsSkew; simp only [B, transpose_smul, transpose_sub, transpose_transpose]; rw [← smul_neg, neg_sub]
  have hMo : Mᵀ * M = 1 := exp_skew_orth (isSkew_smul hBs _)
  have hMo' : M * Mᵀ = 1 := exp_skew_orth' (isSkew_smul hBs _)
  have hMM : M * M = NormedSpace.exp B := by
    simp only [M]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
  have hMtM : Mᵀ * NormedSpace.exp B = M := by rw [← hMM, ← Matrix.mul_assoc, hMo, Matrix.one_mul]
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  have hRMR : R * M * Rᵀ = NormedSpace.exp ((1 / 2 : ℝ) • (R * B * Rᵀ)) := by
    simp only [M]
    rw [← exp_orth_conj hR]; congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hB : ‖B‖ ≤ ‖Q - 1‖ := by
    simp only [B]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : Q - Qᵀ = (Q - 1) - (Q - 1)ᵀ := by simp [transpose_sub]
    rw [this]
    have := norm_sub_le (Q - 1) (Q - 1)ᵀ
    rw [Matrix.frobenius_norm_transpose] at this
    linarith
  have hBdef : B = (1 / 2 : ℝ) • (Q - Qᵀ) := rfl
  have hMdef : M = NormedSpace.exp ((1 / 2 : ℝ) • B) := rfl
  clear_value B M
  -- split
  have e1 : M * R * Mᵀ * Q * x = M * R * Mᵀ * (Q - NormedSpace.exp B) * x + M * R * M * x := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (M * R) Mᵀ (NormedSpace.exp B), hMtM]; abel
  have e2 : M * R * M = (M * (R * M * Rᵀ)) * R := by
    simp only [Matrix.mul_assoc, hR, Matrix.mul_one]
  rw [e1, e2, hRMR]
  have hsplit : M * R * Mᵀ * (Q - NormedSpace.exp B) * x +
      M * NormedSpace.exp ((1 / 2 : ℝ) • (R * B * Rᵀ)) * R * x -
      NormedSpace.exp ((1 / 2 : ℝ) • (B + R * B * Rᵀ)) * R * x =
      M * R * Mᵀ * (Q - NormedSpace.exp B) * x +
      (M * NormedSpace.exp ((1 / 2 : ℝ) • (R * B * Rᵀ)) - NormedSpace.exp ((1 / 2 : ℝ) • (B + R * B * Rᵀ))) * R * x := by
    rw [Matrix.sub_mul, Matrix.sub_mul]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hxR : (R * x) * (R * x)ᵀ = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc x, hx', Matrix.one_mul, hR']
  have ha : ‖M * R * Mᵀ * (Q - NormedSpace.exp B) * x‖ = ‖Q - NormedSpace.exp B‖ := by
    have hMR : (M * R * Mᵀ)ᵀ * (M * R * Mᵀ) = 1 := by
      simp only [transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Mᵀ M, hMo, Matrix.one_mul, ← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul, hMo']
    rw [norm_mul_orth hx', norm_orth_mul hMR]
  have hb : ‖(M * NormedSpace.exp ((1 / 2 : ℝ) • (R * B * Rᵀ)) -
      NormedSpace.exp ((1 / 2 : ℝ) • (B + R * B * Rᵀ))) * R * x‖ ≤ 5 * ‖Q - 1‖ ^ 2 * Real.exp 3 := by
    rw [Matrix.mul_assoc, norm_mul_orth hxR]
    have := norm_exp_mul_exp_sub_le ((1 / 2 : ℝ) • B) ((1 / 2 : ℝ) • (R * B * Rᵀ))
    rw [← smul_add, ← hMdef] at this
    refine this.trans ?_
    have hn : ‖(1 / 2 : ℝ) • B‖ + ‖(1 / 2 : ℝ) • (R * B * Rᵀ)‖ = ‖B‖ := by
      rw [norm_smul, norm_smul, norm_conj_orth hR, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rw [hn]
    have hB1 : ‖B‖ ≤ 1 := hB.trans hd
    have : Real.exp (3 * ‖B‖) ≤ Real.exp 3 := Real.exp_le_exp.2 (by linarith)
    have : ‖B‖ ^ 2 ≤ ‖Q - 1‖ ^ 2 := by gcongr
    calc 5 * ‖B‖ ^ 2 * Real.exp (3 * ‖B‖) ≤ 5 * ‖Q - 1‖ ^ 2 * Real.exp 3 := by gcongr
      _ = _ := rfl
  rw [ha]
  have hc := norm_orth_sub_exp_le hQ hd
  rw [← hBdef] at hc
  nlinarith [Real.exp_pos 3]

/-- **Slope contraction** (coarse Ricci curvature). -/
lemma integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Ω → ℝ} (hm : AEStronglyMeasurable h μ) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    ∫ x, h x ∂μ ≤ √(∫ x, h x ^ 2 ∂μ) := by
  have hL : MemLp h 2 μ := MemLp.of_bound hm C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)
  have hv := variance_nonneg h μ
  rw [variance_eq_sub hL] at hv
  refine (le_abs_self _).trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have : μ[h ^ 2] = ∫ x, h x ^ 2 ∂μ := rfl
  linarith

lemma SO_of_coset {O₀ x y : Sq n} (hO₀ : O₀ᵀ * O₀ = 1) (hx : x ∈ coset O₀) (hy : y ∈ coset O₀) :
    y * xᵀ ∈ specialOrthogonalGroup (Fin n) ℝ := by
  obtain ⟨Q₁, h₁, rfl⟩ := hx
  obtain ⟨Q₂, h₂, rfl⟩ := hy
  have hO₀' : O₀ * O₀ᵀ = 1 := mul_eq_one_comm.1 hO₀
  have : Q₂ * O₀ * (Q₁ * O₀)ᵀ = Q₂ * Q₁ᵀ := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O₀, hO₀', Matrix.one_mul]
  rw [this]
  exact Submonoid.mul_mem _ h₂ (transpose_mem_specialOrthogonalGroup h₁)

lemma skew_half_sub {Q : Sq n} : IsSkew ((1 / 2 : ℝ) • (Q - Qᵀ)) := by
  unfold IsSkew; simp only [transpose_smul, transpose_sub, transpose_transpose]; rw [← smul_neg, neg_sub]

lemma norm_half_sub_le (Q : Sq n) : ‖(1 / 2 : ℝ) • (Q - Qᵀ)‖ ≤ ‖Q - 1‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have : Q - Qᵀ = (Q - 1) - (Q - 1)ᵀ := by simp [transpose_sub]
  rw [this]
  have := norm_sub_le (Q - 1) (Q - 1)ᵀ
  rw [Matrix.frobenius_norm_transpose] at this
  linarith

lemma isSkew_avg {R B : Sq n} (hB : IsSkew B) : IsSkew ((1 / 2 : ℝ) • (B + R * B * Rᵀ)) :=
  isSkew_smul (by
    have h2 : IsSkew (R * B * Rᵀ) := isSkew_conj hB
    unfold IsSkew at *; rw [transpose_add, hB, h2]; abel) _

/-- The pointwise coupling bound. -/
lemma contract_pt {O₀ x Q R : Sq n} {f : (Sq n) → ℝ} {s L : ℝ} (hO₀ : O₀ᵀ * O₀ = 1) (hf : Continuous f)
    (hL : ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |f x - f y| ≤ L * ‖x - y‖) (hs : SlopeLE (coset O₀) f s)
    (hs0 : 0 ≤ s) (hx : x ∈ coset O₀) (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ)
    (hR : R ∈ specialOrthogonalGroup (Fin n) ℝ) (hd : ‖Q - 1‖ ≤ 1) :
    |f (NormedSpace.exp ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • (Q - Qᵀ))) * R *
        (NormedSpace.exp ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • (Q - Qᵀ))))ᵀ * Q * x) - f (R * x)| ≤
      |L| * (1 / 2 + Real.exp 1 + 5 * Real.exp 3) * ‖Q - 1‖ ^ 2 +
        s * ‖(1 / 2 : ℝ) • ((1 / 2 : ℝ) • (Q - Qᵀ) + R * ((1 / 2 : ℝ) • (Q - Qᵀ)) * Rᵀ)‖ := by
  have hxo := coset_orth hO₀ hx
  have hce := coupling_err (SO_orth hQ) (SO_orth hR) hxo.1 hd
  simp only at hce
  have hBs : IsSkew ((1 / 2 : ℝ) • (Q - Qᵀ)) := skew_half_sub
  generalize (1 / 2 : ℝ) • (Q - Qᵀ) = B at hce hBs ⊢
  have hMSO : NormedSpace.exp ((1 / 2 : ℝ) • B) ∈ specialOrthogonalGroup (Fin n) ℝ :=
    exp_skew_mem_SO (isSkew_smul hBs _)
  generalize NormedSpace.exp ((1 / 2 : ℝ) • B) = M at hce hMSO ⊢
  have hWs : IsSkew ((1 / 2 : ℝ) • (B + R * B * Rᵀ)) := isSkew_avg hBs
  generalize (1 / 2 : ℝ) • (B + R * B * Rᵀ) = W at hce hWs ⊢
  have hWSO : NormedSpace.exp W ∈ specialOrthogonalGroup (Fin n) ℝ := exp_skew_mem_SO hWs
  have hRx : R * x ∈ coset O₀ := mul_mem_coset hR hx
  have hWRx : NormedSpace.exp W * (R * x) ∈ coset O₀ := mul_mem_coset hWSO hRx
  have hMQx : M * R * Mᵀ * Q * x ∈ coset O₀ := by
    refine mul_mem_coset ?_ hx
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hMSO hR)
      (transpose_mem_specialOrthogonalGroup hMSO)) hQ
  have h1 : |f (M * R * Mᵀ * Q * x) - f (NormedSpace.exp W * (R * x))| ≤
      |L| * (1 / 2 + Real.exp 1 + 5 * Real.exp 3) * ‖Q - 1‖ ^ 2 := by
    refine (hL _ hMQx _ hWRx).trans ?_
    rw [← Matrix.mul_assoc]
    calc L * ‖M * R * Mᵀ * Q * x - NormedSpace.exp W * R * x‖
        ≤ |L| * ‖M * R * Mᵀ * Q * x - NormedSpace.exp W * R * x‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)
      _ ≤ |L| * ((1 / 2 + Real.exp 1 + 5 * Real.exp 3) * ‖Q - 1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hce (abs_nonneg L)
      _ = _ := by ring
  have h2 : |f (NormedSpace.exp W * (R * x)) - f (R * x)| ≤ s * ‖W‖ := by
    have hRxo := coset_orth hO₀ hRx
    have hp := slope_path (V := ‖W‖) (γ := fun t => NormedSpace.exp (t • W) * (R * x)) hs hs0
      hf.continuousOn (fun t _ => mul_mem_coset (exp_skew_mem_SO (isSkew_smul hWs t)) hRx)
      (fun t _ t' _ => by
        rw [← Matrix.sub_mul, norm_mul_orth hRxo.2]
        refine (norm_exp_skew_sub_le (isSkew_smul hWs t) (isSkew_smul hWs t')).trans (le_of_eq ?_)
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]; ring)
    simpa [NormedSpace.exp_zero] using hp
  calc |f (M * R * Mᵀ * Q * x) - f (R * x)|
      ≤ |f (M * R * Mᵀ * Q * x) - f (NormedSpace.exp W * (R * x))| +
        |f (NormedSpace.exp W * (R * x)) - f (R * x)| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

/-- The averaged generator is shorter on average. -/
lemma contract_EW {ε : ℝ} {B : Sq n}
    (hlow : (n - 2) * ε ^ 2 * ‖B‖ ^ 2 / 2 ≤
      ∫ G, ‖NormedSpace.exp (ε • skewOf G) * B - B * NormedSpace.exp (ε • skewOf G)‖ ^ 2 ∂gSq n) :
    ∫ G, ‖(1 / 2 : ℝ) • (B + NormedSpace.exp (ε • skewOf G) * B * (NormedSpace.exp (ε • skewOf G))ᵀ)‖ ∂gSq n ≤
      ‖B‖ * √(1 - (n - 2) * ε ^ 2 / 8) := by
  have hRo : ∀ G : Fin n × Fin n → ℝ, (NormedSpace.exp (ε • skewOf G))ᵀ * NormedSpace.exp (ε • skewOf G) = 1 :=
    fun G => SO_orth (expSk_mem ε G)
  have hRc := continuous_exp_skewOf (n := n) ε
  have hWb : ∀ G, ‖(1 / 2 : ℝ) • (B + NormedSpace.exp (ε • skewOf G) * B * (NormedSpace.exp (ε • skewOf G))ᵀ)‖
      ≤ ‖B‖ := fun G => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := norm_add_le B (NormedSpace.exp (ε • skewOf G) * B * (NormedSpace.exp (ε • skewOf G))ᵀ)
    rw [norm_conj_orth (hRo G)] at this
    linarith
  have hj := integral_le_sqrt_integral_sq (μ := gSq n)
    (h := fun G => ‖(1 / 2 : ℝ) • (B + NormedSpace.exp (ε • skewOf G) * B * (NormedSpace.exp (ε • skewOf G))ᵀ)‖)
    (by fun_prop) (C := ‖B‖) (fun G => by rw [abs_norm]; exact hWb G)
  refine hj.trans ?_
  have hsq := fun G => norm_avg_sq (hRo G) B
  simp_rw [hsq]
  have hci : Integrable (fun G => ‖NormedSpace.exp (ε • skewOf G) * B - B * NormedSpace.exp (ε • skewOf G)‖ ^ 2)
      (gSq n) :=
    Integrable.of_bound (C := (2 * ‖B‖) ^ 2) (by fun_prop) (Filter.Eventually.of_forall fun G => by
      rw [Real.norm_eq_abs, abs_pow, abs_norm]
      have : ‖NormedSpace.exp (ε • skewOf G) * B - B * NormedSpace.exp (ε • skewOf G)‖ ≤ 2 * ‖B‖ := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_orth_mul (hRo G), norm_mul_orth (mul_eq_one_comm.1 (hRo G))]; ring
      gcongr)
  rw [integral_sub (integrable_const _) (hci.div_const 4), integral_const, probReal_univ, one_smul,
    integral_div]
  have : ‖B‖ ^ 2 - (∫ G, ‖NormedSpace.exp (ε • skewOf G) * B - B * NormedSpace.exp (ε • skewOf G)‖ ^ 2 ∂gSq n) / 4
      ≤ ‖B‖ ^ 2 * (1 - (n - 2) * ε ^ 2 / 8) := by nlinarith
  refine (Real.sqrt_le_sqrt this).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma kern_slope_contract (n : ℕ) : ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ (O₀ : Sq n) (f : (Sq n) → ℝ) (s L : ℝ),
    O₀ᵀ * O₀ = 1 → Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
    (∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |f x - f y| ≤ L * ‖x - y‖) → SlopeLE (coset O₀) f s → 0 ≤ s →
    SlopeLE (coset O₀) (kern ε f) (s * √(1 - (n - 2) * ε ^ 2 / 8)) := by
  obtain ⟨ε₀, hε₀, hcomm⟩ := comm_exp_lower n
  refine ⟨ε₀, hε₀, fun ε hε O₀ f s L hO₀ hf hb hL hs hs0 => ?_⟩
  obtain ⟨Cf, hCf⟩ := hb
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / 2 + Real.exp 1 + 5 * Real.exp 3 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = √(1 - (n - 2) * ε ^ 2 / 8) := ⟨_, rfl⟩
  rw [← hκ]
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact Real.sqrt_nonneg _
  intro x hx δ hδ
  have hLc : 0 < |L| * c + 1 := by positivity
  refine ⟨min 1 (δ / (|L| * c + 1)), lt_min one_pos (div_pos hδ hLc), fun y hy hyx => ?_⟩
  have hxo := coset_orth hO₀ hx
  have hQ := SO_of_coset hO₀ hx hy
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = y * xᵀ := ⟨_, rfl⟩
  rw [← hQdef] at hQ
  have hQx : Q * x = y := by rw [hQdef, Matrix.mul_assoc, hxo.1, Matrix.mul_one]
  have hd : ‖Q - 1‖ = ‖y - x‖ := by
    have : Q - 1 = (y - x) * xᵀ := by rw [hQdef, Matrix.sub_mul, hxo.2]
    rw [this, norm_mul_orth (by rw [transpose_transpose]; exact hxo.1)]
  have hd1 : ‖Q - 1‖ ≤ 1 := by rw [hd]; exact hyx.le.trans (min_le_left _ _)
  have hdr : ‖Q - 1‖ ≤ δ / (|L| * c + 1) := by rw [hd]; exact hyx.le.trans (min_le_right _ _)
  have hBd := norm_half_sub_le Q
  have hBs : IsSkew ((1 / 2 : ℝ) • (Q - Qᵀ)) := skew_half_sub
  have hpt := fun G => contract_pt (f := f) (s := s) (L := L) (R := NormedSpace.exp (ε • skewOf G))
    hO₀ hf hL hs hs0 hx hQ (expSk_mem ε G) hd1
  have hEW := contract_EW (hcomm ε hε _ hBs)
  rw [← hκ, ← hc] at *
  obtain ⟨B, hB⟩ : ∃ B, B = (1 / 2 : ℝ) • (Q - Qᵀ) := ⟨_, rfl⟩
  rw [← hB] at hpt hEW hBd hBs
  have hMo : (NormedSpace.exp ((1 / 2 : ℝ) • B))ᵀ * NormedSpace.exp ((1 / 2 : ℝ) • B) = 1 :=
    exp_skew_orth (isSkew_smul hBs _)
  obtain ⟨M, hM⟩ : ∃ M, M = NormedSpace.exp ((1 / 2 : ℝ) • B) := ⟨_, rfl⟩
  rw [← hM] at hpt hMo
  obtain ⟨T, hTm, hTmap, hTsk⟩ := gSq_map_conj hMo
  -- change of variables
  have hgc : Continuous fun G => f (NormedSpace.exp (ε • skewOf G) * y) :=
    hf.comp ((continuous_exp_skewOf ε).mul continuous_const)
  have hKy : kern ε f y = ∫ G, f (M * NormedSpace.exp (ε • skewOf G) * Mᵀ * Q * x) ∂gSq n := by
    have h1 : kern ε f y = ∫ G, f (NormedSpace.exp (ε • skewOf G) * y) ∂((gSq n).map T) := by rw [hTmap]; rfl
    rw [h1, integral_map hTm.aemeasurable hgc.aestronglyMeasurable]
    congr 1; funext G
    rw [hTsk, ← hQx, show ε • (M * skewOf G * Mᵀ) = M * (ε • skewOf G) * Mᵀ by
      rw [Matrix.mul_smul, Matrix.smul_mul], exp_orth_conj hMo]
    simp only [Matrix.mul_assoc]
  have hc1 : Continuous fun G => f (M * NormedSpace.exp (ε • skewOf G) * Mᵀ * Q * x) :=
    hf.comp (by have := continuous_exp_skewOf (n := n) ε; fun_prop)
  have hc2 : Continuous fun G => f (NormedSpace.exp (ε • skewOf G) * x) :=
    hf.comp ((continuous_exp_skewOf ε).mul continuous_const)
  have hint1 : Integrable (fun G => f (M * NormedSpace.exp (ε • skewOf G) * Mᵀ * Q * x)) (gSq n) :=
    Integrable.of_bound (C := Cf) hc1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun G => by rw [Real.norm_eq_abs]; exact hCf _)
  have hint2 : Integrable (fun G => f (NormedSpace.exp (ε • skewOf G) * x)) (gSq n) :=
    Integrable.of_bound (C := Cf) hc2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun G => by rw [Real.norm_eq_abs]; exact hCf _)
  have hKx : kern ε f x = ∫ G, f (NormedSpace.exp (ε • skewOf G) * x) ∂gSq n := rfl
  rw [hKy, hKx, ← integral_sub hint1 hint2]
  have hWi : Integrable (fun G => ‖(1 / 2 : ℝ) • (B + NormedSpace.exp (ε • skewOf G) * B *
      (NormedSpace.exp (ε • skewOf G))ᵀ)‖) (gSq n) := by
    refine Integrable.of_bound (C := ‖B‖) (by have := continuous_exp_skewOf (n := n) ε; fun_prop)
      (Filter.Eventually.of_forall fun G => ?_)
    rw [Real.norm_eq_abs, abs_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := norm_add_le B (NormedSpace.exp (ε • skewOf G) * B * (NormedSpace.exp (ε • skewOf G))ᵀ)
    rw [norm_conj_orth (SO_orth (expSk_mem ε G))] at this
    linarith
  have hbound := (norm_integral_le_integral_norm (μ := gSq n)
      (fun G => f (M * NormedSpace.exp (ε • skewOf G) * Mᵀ * Q * x) - f (NormedSpace.exp (ε • skewOf G) * x))).trans
    (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun G => norm_nonneg _) ((integrable_const (|L| * c * ‖Q - 1‖ ^ 2)).add
        (hWi.const_mul s))
      (Filter.Eventually.of_forall fun G => by
        simp only [Pi.add_apply]; rw [Real.norm_eq_abs]; exact hpt G))
  simp only [Pi.add_def] at hbound
  rw [integral_add (integrable_const _) (hWi.const_mul s), integral_const, probReal_univ, one_smul,
    integral_const_mul, Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  rw [← hd]
  have hq0 : 0 ≤ ‖Q - 1‖ := norm_nonneg _
  have h1 : s * ∫ G, ‖(1 / 2 : ℝ) • (B + NormedSpace.exp (ε • skewOf G) * B *
      (NormedSpace.exp (ε • skewOf G))ᵀ)‖ ∂gSq n ≤ s * κ * ‖Q - 1‖ := by
    calc _ ≤ s * (‖B‖ * κ) := mul_le_mul_of_nonneg_left hEW hs0
      _ ≤ s * (‖Q - 1‖ * κ) := by gcongr
      _ = s * κ * ‖Q - 1‖ := by ring
  have h2 : |L| * c * ‖Q - 1‖ ^ 2 ≤ δ * ‖Q - 1‖ := by
    have : |L| * c * ‖Q - 1‖ ≤ δ := by
      calc |L| * c * ‖Q - 1‖ ≤ (|L| * c + 1) * ‖Q - 1‖ := by nlinarith
        _ ≤ (|L| * c + 1) * (δ / (|L| * c + 1)) := mul_le_mul_of_nonneg_left hdr hLc.le
        _ = δ := by field_simp
    nlinarith
  nlinarith

/-- Iterates converge to the mean (connectedness). -/
lemma kern_iter_cb {ε C : ℝ} {f : (Sq n) → ℝ} (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) :
    ∀ t : ℕ, Continuous ((kern ε)^[t] f) ∧ ∀ x, |(kern ε)^[t] f x| ≤ C := by
  intro t
  induction t with
  | zero => exact ⟨hf, hC⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨kern_continuous ih.1 ⟨C, ih.2⟩, kern_bound ih.2⟩

lemma kern_iter_mean {μ : Measure (Sq n)} {O₀ : Sq n} (hμ : CosetHaar n μ O₀) {ε C : ℝ}
    {f : (Sq n) → ℝ} (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) :
    ∀ t : ℕ, ∫ x, (kern ε)^[t] f x ∂μ = ∫ x, f x ∂μ := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', kern_stationary hμ (kern_iter_cb hf hC t).1 ⟨C, (kern_iter_cb hf hC t).2⟩, ih]

/-- Oscillation bound from the slope and the path cost of `SO(n)`. -/
lemma osc_le {μ : Measure (Sq n)} {O₀ : Sq n} (hμ : CosetHaar n μ O₀) {h : (Sq n) → ℝ} {s C : ℝ}
    (hc : Continuous h) (hC : ∀ x, |h x| ≤ C) (hs : SlopeLE (coset O₀) h s) (hs0 : 0 ≤ s) :
    ∀ O ∈ coset O₀, |h O - ∫ x, h x ∂μ| ≤ s * (n * (6 * π)) := by
  intro O hO
  have := hμ.prob
  have hOo := coset_orth hμ.orth hO
  have hint : Integrable h μ := Integrable.of_bound (C := C) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have e : h O - ∫ x, h x ∂μ = ∫ x, (h O - h x) ∂μ := by
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  rw [e, ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => h O - h x) (C := s * (n * (6 * π)))
    (hμ.supp.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_sub_comm]
      have hQ := SO_of_coset hμ.orth hO hx
      have hQO : x * Oᵀ * O = x := by rw [Matrix.mul_assoc, hOo.1, Matrix.mul_one]
      have := exists_pathCost n _ hQ O₀ h s hμ.orth hs0 hs hc.continuousOn O hO
      rwa [hQO] at this)
  rwa [probReal_univ, mul_one] at hb

/-- Iterates converge to the mean (connectedness). -/
lemma kern_iter_tendsto {μ : Measure (Sq n)} {O₀ : Sq n} (hμ : CosetHaar n μ O₀) {ε C : ℝ}
    {f : (Sq n) → ℝ} (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) {s : ℕ → ℝ}
    (hs : ∀ t, SlopeLE (coset O₀) ((kern ε)^[t] f) (s t)) (hsp : ∀ t, 0 ≤ s t) (hs0 : Tendsto s atTop (𝓝 0)) :
    ∀ O ∈ coset O₀, Tendsto (fun t => (kern ε)^[t] f O) atTop (𝓝 (∫ x, f x ∂μ)) := by
  intro O hO
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t => s t * (n * (6 * π))) atTop (𝓝 0) := by
    simpa using hs0.mul_const ((n : ℝ) * (6 * π))
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hlim
  rw [Real.norm_eq_abs, ← kern_iter_mean hμ hf hC t]
  exact osc_le hμ (kern_iter_cb hf hC t).1 (kern_iter_cb hf hC t).2 (hs t) (hsp t) O hO

/-! ### 6. Concentration on a coset -/

/-- **Gaussian concentration on `SO(n)`-cosets, `n ≥ 3`.** -/
lemma geom_le_inv {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (T : ℕ) : ∑ t ∈ Finset.range T, r ^ t ≤ 1 / (1 - r) := by
  rw [geom_sum_eq h1.ne T, show (r ^ T - 1) / (r - 1) = (1 - r ^ T) / (1 - r) by
    rw [← neg_div_neg_eq]; ring_nf]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 T]) (by linarith)

/-- The core iteration, for a bounded continuous `f`. -/
lemma mgf_bounded {μ : Measure (Sq n)} {O₀ : Sq n} (hμ : CosetHaar n μ O₀) (hn : 3 ≤ n)
    {f : (Sq n) → ℝ} {L C : ℝ} (hL0 : 0 ≤ L) (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hL : ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |f x - f y| ≤ L * ‖x - y‖) (l : ℝ) :
    ∫ O, Real.exp (l * f O) ∂μ ≤ Real.exp (8 * l ^ 2 * L ^ 2 / (n - 2)) * Real.exp (l * ∫ x, f x ∂μ) := by
  have := hμ.prob
  obtain ⟨ε₀, hε₀, hcon⟩ := kern_slope_contract n
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set ε := min ε₀ (1 / n) with hεdef
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hεI : ε ∈ Ioc 0 ε₀ := ⟨hε, min_le_left _ _⟩
  have hε1 : ε ≤ 1 / n := min_le_right _ _
  set r := 1 - (n - 2) * ε ^ 2 / 8 with hr
  have hrpos : 0 < (n - 2) * ε ^ 2 / 8 := by
    have : (0 : ℝ) < n - 2 := by linarith
    positivity
  have hr1 : r < 1 := by linarith
  have hr0 : 0 ≤ r := by
    have h2 : ε ^ 2 ≤ (1 / n) ^ 2 := pow_le_pow_left₀ hε.le hε1 2
    have h3 : ((n : ℝ) - 2) * (1 / n) ^ 2 ≤ 1 := by
      rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]; nlinarith
    have : ((n : ℝ) - 2) * ε ^ 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h2 (by linarith)) h3
    linarith
  set κ := √r with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ2 : κ ^ 2 = r := Real.sq_sqrt hr0
  set F : ℕ → (Sq n) → ℝ := fun t => (kern ε)^[t] f with hF
  have hcb := kern_iter_cb (ε := ε) hf hC
  -- Lipschitz
  have hlip : ∀ t, ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |F t x - F t y| ≤ L * ‖x - y‖ := by
    intro t
    induction t with
    | zero => exact hL
    | succ t ih =>
      simp only [hF, Function.iterate_succ_apply']
      exact kern_lip (hcb t).1 ⟨C, (hcb t).2⟩ ih
  -- slopes
  have hslope : ∀ t, SlopeLE (coset O₀) (F t) (L * κ ^ t) := by
    intro t
    induction t with
    | zero =>
      show SlopeLE (coset O₀) ((kern ε)^[0] f) (L * κ ^ 0)
      simpa using slopeLE_of_lip hL
    | succ t ih =>
      have := hcon ε hεI O₀ (F t) (L * κ ^ t) L hμ.orth (hcb t).1 ⟨C, (hcb t).2⟩ (hlip t) ih (by positivity)
      simp only [hF, Function.iterate_succ_apply'] at this ⊢
      rw [pow_succ, ← mul_assoc]; exact this
  -- one MGF step
  set Λ : ℕ → ℝ := fun t => ∫ O, Real.exp (l * F t O) ∂μ with hΛ
  have hexpb : ∀ t x, |Real.exp (l * F t x)| ≤ Real.exp (|l| * C) := fun t x => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hcb t).2 x) (abs_nonneg _)
  have hexpc : ∀ t, Continuous fun x => Real.exp (l * F t x) := fun t => by
    have := (hcb t).1; fun_prop
  have hintF : ∀ t, Integrable (fun x => Real.exp (l * F t x)) μ := fun t =>
    Integrable.of_bound (C := Real.exp (|l| * C)) (hexpc t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hexpb t x)
  have hstep : ∀ t, Λ t ≤ Real.exp (l ^ 2 * ε ^ 2 * L ^ 2 * r ^ t) * Λ (t + 1) := by
    intro t
    have h1 : Λ t = ∫ O, kern ε (fun x => Real.exp (l * F t x)) O ∂μ :=
      (kern_stationary hμ (hexpc t) ⟨_, hexpb t⟩).symm
    rw [h1]
    have hk : Integrable (kern ε (fun x => Real.exp (l * F t x))) μ :=
      Integrable.of_bound (C := Real.exp (|l| * C)) (kern_continuous (hexpc t) ⟨_, hexpb t⟩).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact kern_bound (hexpb t) x)
    have h2 : ∀ᵐ O ∂μ, kern ε (fun x => Real.exp (l * F t x)) O ≤
        Real.exp (l ^ 2 * ε ^ 2 * L ^ 2 * r ^ t) * Real.exp (l * F (t + 1) O) := by
      refine hμ.supp.mono fun O hO => ?_
      have := kern_mgf_step (ε := ε) (l := l) (hcb t).1 hμ.orth (hslope t) (by positivity) hO
      refine this.trans (le_of_eq ?_)
      rw [← Real.exp_add]; congr 1
      simp only [hF, Function.iterate_succ_apply']
      rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul, hκ2]; ring
    refine (integral_mono_ae hk ((hintF (t + 1)).const_mul _) h2).trans (le_of_eq ?_)
    rw [integral_const_mul]
  -- iterate
  have hiter : ∀ T, Λ 0 ≤ Real.exp (l ^ 2 * ε ^ 2 * L ^ 2 * ∑ t ∈ Finset.range T, r ^ t) * Λ T := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      calc Λ 0 ≤ Real.exp (l ^ 2 * ε ^ 2 * L ^ 2 * ∑ t ∈ Finset.range T, r ^ t) * Λ T := ih
        _ ≤ Real.exp (l ^ 2 * ε ^ 2 * L ^ 2 * ∑ t ∈ Finset.range T, r ^ t) *
            (Real.exp (l ^ 2 * ε ^ 2 * L ^ 2 * r ^ T) * Λ (T + 1)) :=
          mul_le_mul_of_nonneg_left (hstep T) (Real.exp_pos _).le
        _ = _ := by rw [Finset.sum_range_succ, mul_add, Real.exp_add]; ring
  have hgeo : l ^ 2 * ε ^ 2 * L ^ 2 * (1 / (1 - r)) = 8 * l ^ 2 * L ^ 2 / (n - 2) := by
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hε0 : ε ≠ 0 := hε.ne'
    rw [hr]; field_simp; ring
  have hiter' : ∀ T, Λ 0 ≤ Real.exp (8 * l ^ 2 * L ^ 2 / (n - 2)) * Λ T := by
    intro T
    refine (hiter T).trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => (Real.exp_pos _).le))
    rw [← hgeo]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (geom_le_inv hr0 hr1 T) (by positivity))
  -- limit
  have hpt : ∀ O ∈ coset O₀, Tendsto (fun t => F t O) atTop (𝓝 (∫ x, f x ∂μ)) :=
    kern_iter_tendsto hμ hf hC (s := fun t => L * κ ^ t) hslope (fun t => by positivity)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0
        (by rw [hκ]; exact (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact hr1))).const_mul L)
  have hlim : Tendsto Λ atTop (𝓝 (Real.exp (l * ∫ x, f x ∂μ))) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun t O => Real.exp (l * F t O))
      (fun _ => Real.exp (|l| * C)) (fun t => (hexpc t).aestronglyMeasurable) (integrable_const _)
      (fun t => Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hexpb t x)
      (hμ.supp.mono fun O hO => ((Real.continuous_exp.tendsto _).comp ((hpt O hO).const_mul l)))
    simpa [integral_const, probReal_univ] using this
  have := ge_of_tendsto' ((hlim.const_mul (Real.exp (8 * l ^ 2 * L ^ 2 / (n - 2))))) hiter'
  simpa [hΛ, hF] using this

lemma norm_coset {O₀ O : Sq n} (hO₀ : O₀ᵀ * O₀ = 1) (hO : O ∈ coset O₀) : ‖O‖ ^ 2 = n := by
  have h := coset_orth hO₀ hO
  rw [norm_sq_eq_trace, h.2, trace_one, Fintype.card_fin]

/-- A bounded continuous function equal to `f` on the coset. -/
lemma exists_clamp {O₀ : Sq n} (hO₀ : O₀ᵀ * O₀ = 1) {f : (Sq n) → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hf : Continuous f) (hL : ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |f x - f y| ≤ L * ‖x - y‖) :
    ∃ g : (Sq n) → ℝ, Continuous g ∧ (∃ C, ∀ x, |g x| ≤ C) ∧ (∀ x ∈ coset O₀, g x = f x) ∧
      ∀ x ∈ coset O₀, |g x - f O₀| ≤ 2 * L * √n := by
  have hO₀c : O₀ ∈ coset O₀ := ⟨1, Submonoid.one_mem _, (Matrix.one_mul _).symm⟩
  have hn : ∀ O ∈ coset O₀, ‖O‖ = √n := fun O hO => by
    rw [← norm_coset hO₀ hO, Real.sqrt_sq (norm_nonneg _)]
  have hbd : ∀ O ∈ coset O₀, |f O - f O₀| ≤ 2 * L * √n := fun O hO => by
    refine (hL O hO O₀ hO₀c).trans ?_
    have := norm_sub_le O O₀
    rw [hn O hO, hn O₀ hO₀c] at this
    nlinarith
  set C := |f O₀| + 2 * L * √n
  have hC0 : 0 ≤ C := by positivity
  refine ⟨fun x => max (-C) (min C (f x)), by fun_prop, ⟨C, fun x => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  · have h := hbd x hx
    have h1 : f x ≤ C := by have := le_abs_self (f O₀); rw [abs_le] at h; linarith
    have h2 : -C ≤ f x := by have := neg_abs_le (f O₀); rw [abs_le] at h; linarith
    simp [min_eq_right h1, max_eq_right h2]
  · have h := hbd x hx
    have h1 : f x ≤ C := by have := le_abs_self (f O₀); rw [abs_le] at h; linarith
    have h2 : -C ≤ f x := by have := neg_abs_le (f O₀); rw [abs_le] at h; linarith
    simpa [min_eq_right h1, max_eq_right h2] using h

lemma integral_eq_of_coset {μ : Measure (Sq n)} {O₀ : Sq n} (hμ : CosetHaar n μ O₀) {g f : (Sq n) → ℝ}
    (h : ∀ x ∈ coset O₀, g x = f x) : ∫ x, g x ∂μ = ∫ x, f x ∂μ :=
  integral_congr_ae (hμ.supp.mono fun x hx => h x hx)

/-- **Gaussian concentration on `SO(n)`-cosets, `n ≥ 3`**: `E e^{l(f−Ef)} ≤ e^{8l²L²/(n−2)}`. -/
theorem cosetHaar_mgf_ge3 {μ : Measure (Sq n)} {O₀ : Sq n} (hμ : CosetHaar n μ O₀) (hn : 3 ≤ n)
    {f : (Sq n) → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hf : Continuous f)
    (hL : ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |f x - f y| ≤ L * ‖x - y‖) (l : ℝ) :
    ∫ O, Real.exp (l * (f O - ∫ x, f x ∂μ)) ∂μ ≤ Real.exp (8 * l ^ 2 * L ^ 2 / (n - 2)) := by
  obtain ⟨g, hgc, ⟨C, hC⟩, hgf, -⟩ := exists_clamp hμ.orth hL0 hf hL
  have hgL : ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |g x - g y| ≤ L * ‖x - y‖ := fun x hx y hy => by
    rw [hgf x hx, hgf y hy]; exact hL x hx y hy
  have hm := mgf_bounded hμ hn hL0 hgc hC hgL l
  have hmean : ∫ x, g x ∂μ = ∫ x, f x ∂μ := integral_eq_of_coset hμ hgf
  rw [← hmean, ← integral_eq_of_coset hμ (g := fun O => Real.exp (l * (g O - ∫ x, g x ∂μ)))
    (fun x hx => by simp only [hgf x hx, hmean])]
  have e : ∀ O, Real.exp (l * (g O - ∫ x, g x ∂μ)) = Real.exp (-(l * ∫ x, g x ∂μ)) * Real.exp (l * g O) :=
    fun O => by rw [← Real.exp_add]; ring_nf
  simp_rw [e]
  rw [integral_const_mul]
  calc Real.exp (-(l * ∫ x, g x ∂μ)) * ∫ O, Real.exp (l * g O) ∂μ
      ≤ Real.exp (-(l * ∫ x, g x ∂μ)) * (Real.exp (8 * l ^ 2 * L ^ 2 / (n - 2)) * Real.exp (l * ∫ x, g x ∂μ)) :=
        mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = _ := by rw [mul_comm, mul_assoc, ← Real.exp_add]; simp

/-- Hoeffding on a coset: `E e^{l(f−Ef)} ≤ e^{2 l² L² n}`. -/
lemma cosetHaar_mgf_hoeffding {μ : Measure (Sq n)} {O₀ : Sq n} (hμ : CosetHaar n μ O₀)
    {f : (Sq n) → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hf : Continuous f)
    (hL : ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |f x - f y| ≤ L * ‖x - y‖) (l : ℝ) :
    ∫ O, Real.exp (l * (f O - ∫ x, f x ∂μ)) ∂μ ≤ Real.exp (2 * l ^ 2 * L ^ 2 * n) := by
  have := hμ.prob
  obtain ⟨g, hgc, ⟨C, hC⟩, hgf, hgb⟩ := exists_clamp hμ.orth hL0 hf hL
  have hmean : ∫ x, g x ∂μ = ∫ x, f x ∂μ := integral_eq_of_coset hμ hgf
  rw [← hmean, ← integral_eq_of_coset hμ (g := fun O => Real.exp (l * (g O - ∫ x, g x ∂μ)))
    (fun x hx => by simp only [hgf x hx, hmean])]
  set m := ∫ x, g x ∂μ
  set w := 2 * L * √n
  have hgi : Integrable g μ := Integrable.of_bound (C := C) hgc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  -- the centred variable, with sign `σ`
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ t : ℝ, 0 < t →
      ∫ O, Real.exp (t * (σ * (g O - m))) ∂μ ≤ Real.exp (2 * t ^ 2 * L ^ 2 * n) := by
    intro σ hσ t ht
    have hσ2 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    set X := fun O => σ * (g O - m)
    have hXm : AEMeasurable X μ := by fun_prop
    have hXb : ∀ᵐ O ∂μ, X O ∈ Set.Icc (σ * (f O₀ - m) - w) (σ * (f O₀ - m) + w) := by
      refine hμ.supp.mono fun O hO => ?_
      have h := hgb O hO
      have : |X O - σ * (f O₀ - m)| ≤ w := by
        simp only [X]
        rw [← mul_sub, abs_mul, hσ2, one_mul]
        convert h using 2; ring
      rw [abs_le] at this
      exact ⟨by linarith, by linarith⟩
    have hXc : μ[X] = 0 := by
      simp only [X]
      rw [integral_const_mul, integral_sub hgi (integrable_const _), integral_const, probReal_univ,
        one_smul, sub_self, mul_zero]
    have hh := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero hXm hXb hXc ht
    rw [ProbabilityTheory.mgf] at hh
    refine hh.trans (le_of_eq ?_)
    congr 1
    have hw : ‖σ * (f O₀ - m) + w - (σ * (f O₀ - m) - w)‖ = 2 * w := by
      rw [Real.norm_eq_abs]
      have : σ * (f O₀ - m) + w - (σ * (f O₀ - m) - w) = 2 * w := by ring
      rw [this, abs_of_nonneg (by positivity)]
    push_cast
    rw [hw]
    simp only [w]
    have : (2 * (2 * L * √(n : ℝ)) / 2) ^ 2 = 4 * L ^ 2 * (√(n : ℝ)) ^ 2 := by ring
    rw [this, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rcases lt_trichotomy l 0 with hl | hl | hl
  · have := key (-1) (Or.inr rfl) (-l) (by linarith)
    simp only [neg_mul, one_mul, neg_neg] at this
    convert this using 3 <;> ring
  · subst hl; simp
  · have := key 1 (Or.inl rfl) l hl
    simpa using this

/-- **Gaussian concentration on `SO(n)`-cosets**, every `n`: `E e^{l(f−Ef)} ≤ e^{24 l²L²/n}`
(`n ≥ 3` by the curvature argument, `n ≤ 2` by Hoeffding). -/
theorem cosetHaar_mgf {μ : Measure (Sq n)} {O₀ : Sq n} (hμ : CosetHaar n μ O₀) (hn : 1 ≤ n)
    {f : (Sq n) → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hf : Continuous f)
    (hL : ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |f x - f y| ≤ L * ‖x - y‖) (l : ℝ) :
    ∫ O, Real.exp (l * (f O - ∫ x, f x ∂μ)) ∂μ ≤ Real.exp (24 * l ^ 2 * L ^ 2 / n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h3 : 3 ≤ n
  · refine (cosetHaar_mgf_ge3 hμ h3 hL0 hf hL l).trans (Real.exp_le_exp.2 ?_)
    have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have hp : 0 ≤ l ^ 2 * L ^ 2 := by positivity
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · refine (cosetHaar_mgf_hoeffding hμ hL0 hf hL l).trans (Real.exp_le_exp.2 ?_)
    have h2 : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    have hp : 0 ≤ l ^ 2 * L ^ 2 := by positivity
    rw [le_div_iff₀ (by linarith)]
    have hnn : (n : ℝ) * n ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hnn hp]

end GaussianComparison.Limit
