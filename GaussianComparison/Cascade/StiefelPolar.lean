/-
Paper V, `prop:stiefel_cvx` (a): the polar decomposition of a Gaussian matrix.

* `polar`: `X = U (XᵀX)^{1/2}` with `U` uniform on the Stiefel manifold and independent of `XᵀX`, as an identity of
  integrals (average over `O(p)`).
* `phiS_mono`: `φ_W(A) = E exp tr(Wᵀ U A)` is convex in `A` and invariant under `A ↦ OA`, so it is monotone for the
  order `A² ⪯ B²` when one of the two is a multiple of `I`.
* `good_le`, `good_ge`: comparison of the relaxation restricted to `XᵀX/p ≈ I` with the Stiefel integral.
-/
import GaussianComparison.Cascade.StiefelGauss
import GaussianComparison.Cascade.NoSyncCor
import GaussianComparison.Cascade.HJSliceA
import GaussianComparison.Limit.Haar

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.Elementwise ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k p r : ℕ}

section Polar

lemma msq_conj_orth {O S : KM k} (hO : O * Oᵀ = 1) (hS : S.PosSemidef) : msq (Oᵀ * S * O) = Oᵀ * msq S * O := by
  refine CFC.sqrt_unique ?_ ?_
  · calc Oᵀ * msq S * O * (Oᵀ * msq S * O) = Oᵀ * (msq S * (O * Oᵀ) * msq S) * O := by simp only [Matrix.mul_assoc]
      _ = Oᵀ * S * O := by rw [hO, Matrix.mul_one, msq_mul_self hS]
  · refine Matrix.nonneg_iff_posSemidef.2 ?_
    have := (msq_psd S).conjTranspose_mul_mul_same O
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- `U ↦ UO` acts on the right. -/
lemma stU_rmulT {O : KM k} (hO : Oᵀ * O = 1) {x : Fin p × Fin k → ℝ} (hx : ((Xof x)ᵀ * Xof x).PosDef) :
    stU (rmulT O *ᵥ x) = stU x * O := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
  have e : (Xof x * O)ᵀ * (Xof x * O) = Oᵀ * ((Xof x)ᵀ * Xof x) * O := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  have hu : IsUnit ((Xof x)ᵀ * Xof x).det := hx.det_pos.ne'.isUnit
  have hi : (Oᵀ * ((Xof x)ᵀ * Xof x) * O)⁻¹ = Oᵀ * ((Xof x)ᵀ * Xof x)⁻¹ * O := by
    refine Matrix.inv_eq_right_inv ?_
    calc Oᵀ * ((Xof x)ᵀ * Xof x) * O * (Oᵀ * ((Xof x)ᵀ * Xof x)⁻¹ * O)
        = Oᵀ * (((Xof x)ᵀ * Xof x) * (O * Oᵀ) * ((Xof x)ᵀ * Xof x)⁻¹) * O := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hO', Matrix.mul_one, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, hO]
  rw [stU, Xof_rmulT, e, hi, msq_conj_orth hO' hx.inv.posSemidef, stU]
  calc Xof x * O * (Oᵀ * msq ((Xof x)ᵀ * Xof x)⁻¹ * O) = Xof x * (O * Oᵀ) * msq ((Xof x)ᵀ * Xof x)⁻¹ * O := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hO', Matrix.mul_one]

lemma stU_polar {x : Fin p × Fin k → ℝ} (hx : ((Xof x)ᵀ * Xof x).PosDef) :
    stU x * msq ((Xof x)ᵀ * Xof x) = Xof x := by
  rw [stU, msq_inv hx, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (msq_isUnit hx), Matrix.mul_one]

/-- The average over `O(p)` does not depend on the point of the Stiefel manifold. -/
lemma haar_stief {η : Measure (Matrix (Fin p) (Fin p) ℝ)} (hη : IsHaarO p η) {g : Mat p k → ℝ≥0∞} (hg : Measurable g)
    {U U' : Mat p k} (hU : Uᵀ * U = 1) (hU' : U'ᵀ * U' = 1) :
    ∫⁻ O, g (Oᵀ * U) ∂η = ∫⁻ O, g (Oᵀ * U') ∂η := by
  obtain ⟨Q, hQ, hQU⟩ := exists_orth_of_gram (hU.trans hU'.symm)
  have hQ2 : Qᵀ * Q = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff' _ _).1 hQ
  have hm : Measurable fun O : Matrix (Fin p) (Fin p) ℝ => g (Oᵀ * U') :=
    hg.comp (continuous_id.matrix_transpose.matrix_mul continuous_const).measurable
  have hQm : Measurable fun V : Matrix (Fin p) (Fin p) ℝ => Q * V := (continuous_const.matrix_mul continuous_id).measurable
  conv_rhs => rw [← hη.inv Q hQ, lintegral_map hm hQm]
  refine lintegral_congr fun O => ?_
  rw [transpose_mul, Matrix.mul_assoc, ← hQU, ← Matrix.mul_assoc Qᵀ, hQ2, Matrix.one_mul]

/-- **Polar decomposition**: `X = U(XᵀX)^{1/2}` with `U` uniform on the Stiefel manifold, independent of `XᵀX`. -/
theorem polar (hkp : k ≤ p) {f : Mat p k → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (Xof x) ∂gaussV (E := Fin p × Fin k) 1 =
      ∫⁻ x, ∫⁻ x', f (stU x' * msq ((Xof x)ᵀ * Xof x)) ∂gaussV (E := Fin p × Fin k) 1 ∂gaussV (E := Fin p × Fin k) 1 := by
  set γ := gaussV (E := Fin p × Fin k) 1
  obtain ⟨η, hη⟩ := exists_isHaarO p
  have := hη.prob
  have hX : Measurable (Xof : (Fin p × Fin k → ℝ) → Mat p k) := continuous_Xof'.measurable
  have hact : Measurable fun y : Matrix (Fin p) (Fin p) ℝ × Mat p k => y.1ᵀ * y.2 :=
    (continuous_fst.matrix_transpose.matrix_mul continuous_snd).measurable
  have hinv : ∀ O ∈ Matrix.orthogonalGroup (Fin p) ℝ, γ.map (fun x => lmulT Oᵀ *ᵥ x) = γ := fun O hO => by
    have hO2 : Oᵀ * O = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff' _ _).1 hO
    exact gaussV_map_lin _ (lmulT_orth (by rw [transpose_transpose]; exact hO2))
  have hlm : ∀ O : Matrix (Fin p) (Fin p) ℝ, Measurable fun x : Fin p × Fin k → ℝ => lmulT Oᵀ *ᵥ x := fun O =>
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  -- step 1: average over `O(p)`
  have h1 : ∫⁻ x, f (Xof x) ∂γ = ∫⁻ O, ∫⁻ x, f (Oᵀ * Xof x) ∂γ ∂η := by
    have : ∀ᵐ O ∂η, ∫⁻ x, f (Oᵀ * Xof x) ∂γ = ∫⁻ x, f (Xof x) ∂γ := hη.supp.mono fun O hO => by
      have hh := lintegral_map (μ := γ) (f := fun x => f (Xof x)) (hf.comp hX) (hlm O)
      rw [hinv O hO] at hh
      rw [hh]
      refine lintegral_congr fun x => ?_
      rw [Xof_lmulT]
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
  have hj : Measurable fun y : Matrix (Fin p) (Fin p) ℝ × (Fin p × Fin k → ℝ) => f (y.1ᵀ * Xof y.2) :=
    hf.comp (hact.comp (measurable_fst.prodMk (hX.comp measurable_snd)))
  rw [h1, lintegral_lintegral_swap hj.aemeasurable]
  refine lintegral_congr_ae ((ae_gram_posDef hkp).mono fun x hx => ?_)
  simp only
  set A := msq ((Xof x)ᵀ * Xof x)
  set g : Mat p k → ℝ≥0∞ := fun U => f (U * A)
  have hg : Measurable g := hf.comp (continuous_id.matrix_mul continuous_const).measurable
  have h2 : ∫⁻ O, f (Oᵀ * Xof x) ∂η = ∫⁻ O, g (Oᵀ * stU x) ∂η := lintegral_congr fun O => by
    simp only [g]; rw [Matrix.mul_assoc, stU_polar hx]
  have h3 : ∫⁻ x', ∫⁻ O, g (Oᵀ * stU x') ∂η ∂γ = ∫⁻ O, g (Oᵀ * stU x) ∂η := by
    have : ∀ᵐ x' ∂γ, ∫⁻ O, g (Oᵀ * stU x') ∂η = ∫⁻ O, g (Oᵀ * stU x) ∂η :=
      (ae_gram_posDef hkp).mono fun x' hx' => haar_stief hη hg (stU_orth hx') (stU_orth hx)
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
  have hj' : Measurable fun y : (Fin p × Fin k → ℝ) × Matrix (Fin p) (Fin p) ℝ => g (y.2ᵀ * stU y.1) :=
    hg.comp (hact.comp (measurable_snd.prodMk (measurable_stU.comp measurable_fst)))
  rw [h2, ← h3, lintegral_lintegral_swap hj'.aemeasurable]
  have : ∀ᵐ O ∂η, ∫⁻ x', g (Oᵀ * stU x') ∂γ = ∫⁻ x', g (stU x') ∂γ := hη.supp.mono fun O hO => by
    have hO1 : O * Oᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff _ _).1 hO
    have hh := lintegral_map (μ := γ) (f := fun x => g (stU x)) (hg.comp measurable_stU) (hlm O)
    rw [hinv O hO] at hh
    rw [hh]
    refine lintegral_congr fun x' => ?_
    rw [stU_lmulT (by rw [transpose_transpose]; exact hO1)]
  rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]

end Polar

/-! ### Monotonicity of the Stiefel integral -/

section Mono

/-- `φ_W(A) = E exp tr(Wᵀ U A)`, `U` uniform on the Stiefel manifold. -/
def phiS (W : Mat p k) (A : KM k) : ℝ := ∫ x, exp (trace (Wᵀ * (stU x * A))) ∂gaussV (E := Fin p × Fin k) 1

lemma phiS_int (W : Mat p k) (A : KM k) :
    Integrable (fun x : Fin p × Fin k → ℝ => exp (trace (Wᵀ * (stU x * A)))) (gaussV (E := Fin p × Fin k) 1) := by
  have hc : Continuous fun U : Mat p k => exp (trace (Wᵀ * (U * A))) := by fun_prop
  refine (integrable_const (exp (∑ i : Fin p, ∑ a : Fin k, ∑ b : Fin k, |W i a| * |A b a|))).mono'
    (hc.measurable.comp measurable_stU).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine exp_le_exp.2 ?_
  rw [trace_rows]
  simp only [dotProduct, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact mul_le_of_le_one_left (abs_nonneg _) (stU_entry_le x i b)

lemma phiS_pos (W : Mat p k) (A : KM k) : 0 < phiS W A := integral_exp_pos (phiS_int W A)

lemma phiS_orth (hkp : k ≤ p) (W : Mat p k) {O : KM k} (hO : Oᵀ * O = 1) (A : KM k) : phiS W (O * A) = phiS W A := by
  have hm : Measurable fun x : Fin p × Fin k → ℝ => rmulT O *ᵥ x :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hc : Continuous fun U : Mat p k => exp (trace (Wᵀ * (U * A))) := by fun_prop
  unfold phiS
  have hh := integral_map (μ := gaussV (E := Fin p × Fin k) 1) (f := fun x => exp (trace (Wᵀ * (stU x * A))))
    hm.aemeasurable (hc.measurable.comp measurable_stU).aestronglyMeasurable
  rw [gaussV_map_lin (rmulT (p := p) O) (rmulT_orth hO)] at hh
  rw [hh]
  refine integral_congr_ae ((ae_gram_posDef hkp).mono fun x hx => ?_)
  simp only
  rw [stU_rmulT hO hx, Matrix.mul_assoc]

/-- `φ_W(V diag(c) Vᵀ) ≤ φ_W(V diag(d) Vᵀ)` if `|c_i| ≤ d_i`. -/
lemma phiS_diag_mono (hkp : k ≤ p) (W : Mat p k) {V : KM k} (hV : Vᵀ * V = 1) {c d : Fin k → ℝ} (hcd : ∀ i, |c i| ≤ d i) :
    phiS W (V * diagonal c * Vᵀ) ≤ phiS W (V * diagonal d * Vᵀ) := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  set ψ : (Fin k → ℝ) → ℝ := fun c => phiS W (V * diagonal c * Vᵀ)
  have hconv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun c _ c' _ a b ha hb hab => ?_⟩
    simp only [ψ, phiS, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((phiS_int _ _).const_mul _) ((phiS_int _ _).const_mul _)]
    refine integral_mono (phiS_int _ _) (((phiS_int _ _).const_mul _).add ((phiS_int _ _).const_mul _)) fun x => ?_
    have hl : trace (Wᵀ * (stU x * (V * diagonal (a • c + b • c') * Vᵀ))) =
        a * trace (Wᵀ * (stU x * (V * diagonal c * Vᵀ))) + b * trace (Wᵀ * (stU x * (V * diagonal c' * Vᵀ))) := by
      have hd : diagonal (a • c + b • c') = a • diagonal c + b • diagonal c' := by
        rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]; rfl
      rw [hd]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
    simp only
    rw [hl]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hmem : c ∈ convexHull ℝ (Set.univ.pi fun i => ({-d i, d i} : Set ℝ)) := by
    rw [convexHull_pi]
    intro i _
    show c i ∈ convexHull ℝ ({-d i, d i} : Set ℝ)
    rw [convexHull_pair, segment_eq_Icc (by linarith [abs_nonneg (c i), hcd i])]
    exact abs_le.1 (hcd i)
  obtain ⟨y, hy, hle⟩ := (hconv.subset (Set.subset_univ _) (convex_convexHull ℝ _)).exists_ge_of_mem_convexHull
    (subset_convexHull ℝ _) hmem
  refine hle.trans (le_of_eq ?_)
  have hs : ∀ i, ∃ e : ℝ, e * e = 1 ∧ y i = e * d i := fun i => by
    rcases hy i (Set.mem_univ i) with h | h
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
    · exact ⟨1, by norm_num, by rw [h]; ring⟩
  choose e he hye using hs
  set O := V * diagonal e * Vᵀ
  have hOO : Oᵀ * O = 1 := by
    have : Oᵀ = O := by simp only [O, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [this]
    calc O * O = V * (diagonal e * (Vᵀ * V) * diagonal e) * Vᵀ := by simp only [O, Matrix.mul_assoc]
      _ = 1 := by
        rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal, show (fun i => e i * e i) = fun _ => (1 : ℝ) from funext he,
          Matrix.diagonal_one, Matrix.mul_one, hV']
  have : V * diagonal y * Vᵀ = O * (V * diagonal d * Vᵀ) := by
    calc V * diagonal y * Vᵀ = V * (diagonal e * diagonal d) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]; congr 3; exact funext hye
      _ = V * (diagonal e * (Vᵀ * V) * diagonal d) * Vᵀ := by rw [hV, Matrix.mul_one]
      _ = _ := by simp only [O, Matrix.mul_assoc]
  show phiS W (V * diagonal y * Vᵀ) = _
  rw [this, phiS_orth hkp W hOO]

lemma smul_one_spec {V : KM k} (hV : Vᵀ * V = 1) (t : ℝ) : t • (1 : KM k) = V * diagonal (fun _ => t) * Vᵀ := by
  have : diagonal (fun _ : Fin k => t) = t • (1 : KM k) := by ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_eq_one_comm.1 hV]

/-- `S ⪯ t² I ⇒ φ_W(S^{1/2}) ≤ φ_W(t I)`. -/
theorem phiS_le (hkp : k ≤ p) (W : Mat p k) {S : KM k} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (h : (t ^ 2 • (1 : KM k) - S).PosSemidef) : phiS W (msq S) ≤ phiS W (t • 1) := by
  obtain ⟨V, d, hV, hV', hd, he⟩ := spec_psd (msq_psd S)
  rw [he, smul_one_spec hV t]
  refine phiS_diag_mono hkp W hV fun i => ?_
  rw [abs_of_nonneg (hd i)]
  refine abs_le_of_sq_le_sq' ?_ ht |>.2
  have e : t ^ 2 • (1 : KM k) - S = V * diagonal (fun i => t ^ 2 - d i ^ 2) * Vᵀ := by
    have hS2 : S = V * diagonal (fun i => d i ^ 2) * Vᵀ := by
      rw [← msq_mul_self hS, he]
      calc V * diagonal d * Vᵀ * (V * diagonal d * Vᵀ) = V * (diagonal d * (Vᵀ * V) * diagonal d) * Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; congr 3; funext i; ring
    rw [smul_one_spec hV, hS2, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have := (h.conjTranspose_mul_mul_same V).diag_nonneg (i := i)
  rw [conjTranspose_eq_transpose_of_trivial, e, show Vᵀ * (V * diagonal (fun i => t ^ 2 - d i ^ 2) * Vᵀ) * V =
    diagonal (fun i => t ^ 2 - d i ^ 2) by
      simp only [← Matrix.mul_assoc]; rw [hV, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one], diagonal_apply_eq] at this
  linarith

/-- `S ⪰ t² I ⇒ φ_W(t I) ≤ φ_W(S^{1/2})`. -/
theorem phiS_ge (hkp : k ≤ p) (W : Mat p k) {S : KM k} (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (h : (S - t ^ 2 • (1 : KM k)).PosSemidef) : phiS W (t • 1) ≤ phiS W (msq S) := by
  obtain ⟨V, d, hV, hV', hd, he⟩ := spec_psd (msq_psd S)
  rw [he, smul_one_spec hV t]
  refine phiS_diag_mono hkp W hV fun i => ?_
  rw [abs_of_nonneg ht]
  refine abs_le_of_sq_le_sq' ?_ (hd i) |>.2
  have e : S - t ^ 2 • (1 : KM k) = V * diagonal (fun i => d i ^ 2 - t ^ 2) * Vᵀ := by
    have hS2 : S = V * diagonal (fun i => d i ^ 2) * Vᵀ := by
      rw [← msq_mul_self hS, he]
      calc V * diagonal d * Vᵀ * (V * diagonal d * Vᵀ) = V * (diagonal d * (Vᵀ * V) * diagonal d) * Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; congr 3; funext i; ring
    rw [smul_one_spec hV, hS2, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have := (h.conjTranspose_mul_mul_same V).diag_nonneg (i := i)
  rw [conjTranspose_eq_transpose_of_trivial, e, show Vᵀ * (V * diagonal (fun i => d i ^ 2 - t ^ 2) * Vᵀ) * V =
    diagonal (fun i => d i ^ 2 - t ^ 2) by
      simp only [← Matrix.mul_assoc]; rw [hV, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one], diagonal_apply_eq] at this
  linarith

end Mono

/-! ### The relaxation restricted to `XᵀX/p ≈ I` -/

section Good

/-- `XᵀX/p` is within `κ` of `I`, entry by entry. -/
def Gset (p k : ℕ) (κ : ℝ) : Set (Fin p × Fin k → ℝ) :=
  {z | ∀ a b, |((Xof z)ᵀ * Xof z) a b - p * (1 : KM k) a b| ≤ p * κ}

lemma measurableSet_GsetX (κ : ℝ) :
    MeasurableSet {X : Mat p k | ∀ a b, |(Xᵀ * X) a b - p * (1 : KM k) a b| ≤ p * κ} := by
  have : {X : Mat p k | ∀ a b, |(Xᵀ * X) a b - p * (1 : KM k) a b| ≤ p * κ} =
      ⋂ a, ⋂ b, {X | |(Xᵀ * X) a b - p * (1 : KM k) a b| ≤ p * κ} := by ext; simp
  rw [this]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => measurableSet_le ?_ measurable_const
  have hc : Continuous fun X : Mat p k => (Xᵀ * X) a b :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_elem a b
  exact ((hc.sub continuous_const).abs).measurable

lemma measurableSet_Gset (κ : ℝ) : MeasurableSet (Gset p k κ) :=
  continuous_Xof'.measurable (measurableSet_GsetX κ)

lemma gram_herm (z : Fin p × Fin k → ℝ) : ((Xof z)ᵀ * Xof z).PosSemidef := by
  simpa using posSemidef_conjTranspose_mul_self (Xof z)

lemma Gset_trace {κ : ℝ} {z : Fin p × Fin k → ℝ} (hz : z ∈ Gset p k κ) (M : KM k) :
    |trace (M * ((Xof z)ᵀ * Xof z)) - p * trace M| ≤ p * κ * ∑ a, ∑ b, |M a b| := by
  have e : trace (M * ((Xof z)ᵀ * Xof z)) - p * trace M =
      ∑ a, ∑ b, M a b * (((Xof z)ᵀ * Xof z) b a - p * (1 : KM k) b a) := by
    have h1 : trace M = trace (M * 1) := by rw [Matrix.mul_one]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := M), mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hz b a) (abs_nonneg _)

lemma Gset_order {κ : ℝ} (hκ : 0 ≤ κ) {z : Fin p × Fin k → ℝ} (hz : z ∈ Gset p k κ) :
    ((p * (1 + k * κ)) • (1 : KM k) - (Xof z)ᵀ * Xof z).PosSemidef ∧
      ((Xof z)ᵀ * Xof z - (p * (1 - k * κ)) • (1 : KM k)).PosSemidef := by
  have hS := (gram_herm z).isHermitian
  have h1 : ((p : ℝ) • (1 : KM k)).IsHermitian := ((Matrix.PosSemidef.one).smul (Nat.cast_nonneg p)).isHermitian
  constructor
  · have := psd_add_entry (h1.sub hS) (δ := p * κ) (by positivity) fun i j => by
      have := hz i j
      rw [abs_sub_comm] at this
      simpa [Matrix.sub_apply, Matrix.smul_apply] using this
    convert this using 1
    rw [show p * (1 + k * κ) = (p : ℝ) + k * (p * κ) by ring, add_smul]; abel
  · have := psd_add_entry (hS.sub h1) (δ := p * κ) (by positivity) fun i j => by
      simpa [Matrix.sub_apply, Matrix.smul_apply] using hz i j
    convert this using 1
    rw [show p * (1 - k * κ) = (p : ℝ) - k * (p * κ) by ring, sub_smul]; abel

/-- The restricted relaxation, through the polar decomposition. -/
lemma good_polar (hkp : k ≤ p) (κ : ℝ) (W : Mat p k) (M : KM k) :
    ∫⁻ z in Gset p k κ, ENNReal.ofReal (exp (trace (Wᵀ * Xof z) - 1 / 2 * trace (M * ((Xof z)ᵀ * Xof z))))
        ∂gaussV (E := Fin p × Fin k) 1 =
      ∫⁻ z in Gset p k κ, ENNReal.ofReal (exp (-(1 / 2) * trace (M * ((Xof z)ᵀ * Xof z))) *
        phiS W (msq ((Xof z)ᵀ * Xof z))) ∂gaussV (E := Fin p × Fin k) 1 := by
  set GX := {X : Mat p k | ∀ a b, |(Xᵀ * X) a b - p * (1 : KM k) a b| ≤ p * κ}
  set F : Mat p k → ℝ≥0∞ := fun X => ENNReal.ofReal (exp (trace (Wᵀ * X) - 1 / 2 * trace (M * (Xᵀ * X))))
  have hF : Measurable F := by
    have hc : Continuous fun X : Mat p k => exp (trace (Wᵀ * X) - 1 / 2 * trace (M * (Xᵀ * X))) := by fun_prop
    exact hc.measurable.ennreal_ofReal
  have hGX : MeasurableSet GX := measurableSet_GsetX κ
  have h := polar hkp (hF.indicator hGX)
  rw [← lintegral_indicator (measurableSet_Gset κ), ← lintegral_indicator (measurableSet_Gset κ)]
  refine (lintegral_congr fun z => ?_).trans (h.trans (lintegral_congr fun z => ?_))
  · rfl
  · set S := (Xof z)ᵀ * Xof z
    have hS : S.PosSemidef := gram_herm z
    have hg : ∀ᵐ x' ∂gaussV (E := Fin p × Fin k) 1, GX.indicator F (stU x' * msq S) =
        (Gset p k κ).indicator (fun _ => ENNReal.ofReal (exp (-(1 / 2) * trace (M * S)) *
          exp (trace (Wᵀ * (stU x' * msq S))))) z := (ae_gram_posDef hkp).mono fun x' hx' => by
      have hgr : (stU x' * msq S)ᵀ * (stU x' * msq S) = S := by
        rw [transpose_mul, msq_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (stU x')ᵀ, stU_orth hx', Matrix.one_mul,
          msq_mul_self hS]
      have hiff : stU x' * msq S ∈ GX ↔ z ∈ Gset p k κ := by
        simp only [GX, Gset, Set.mem_setOf_eq, hgr]; rfl
      by_cases hz : z ∈ Gset p k κ
      · rw [Set.indicator_of_mem (hiff.2 hz), Set.indicator_of_mem hz]
        simp only [F, hgr]
        rw [← exp_add]; congr 2; ring
      · rw [Set.indicator_of_notMem (fun h => hz (hiff.1 h)), Set.indicator_of_notMem hz]
    rw [lintegral_congr_ae hg]
    by_cases hz : z ∈ Gset p k κ
    · simp only [Set.indicator_of_mem hz]
      rw [← ofReal_integral_eq_lintegral_ofReal ((phiS_int W (msq S)).const_mul _)
        (Eventually.of_forall fun _ => by positivity), integral_const_mul]
      rfl
    · simp only [Set.indicator_of_notMem hz, lintegral_zero]

lemma Hgs_eq (M : KM k) (u : ℕ → KM k) (ω : Branch (Fin p × Fin k → ℝ) r) (z : Fin p × Fin k → ℝ) :
    Hgs M u ω z = trace ((wF u ω)ᵀ * Xof z) - 1 / 2 * trace (M * ((Xof z)ᵀ * Xof z)) := rfl

/-- **Upper comparison.** -/
theorem good_le (hkp : k ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) (W : Mat p k) (M : KM k) :
    ∫⁻ z in Gset p k κ, ENNReal.ofReal (exp (trace (Wᵀ * Xof z) - 1 / 2 * trace (M * ((Xof z)ᵀ * Xof z))))
        ∂gaussV (E := Fin p × Fin k) 1 ≤
      ENNReal.ofReal (exp (-(1 / 2) * (p * (trace M - κ * ∑ a, ∑ b, |M a b|))) *
        phiS W (√(p * (1 + k * κ)) • (1 : KM k))) := by
  rw [good_polar hkp]
  have hb : ∀ z ∈ Gset p k κ, ENNReal.ofReal (exp (-(1 / 2) * trace (M * ((Xof z)ᵀ * Xof z))) *
      phiS W (msq ((Xof z)ᵀ * Xof z))) ≤ ENNReal.ofReal (exp (-(1 / 2) * (p * (trace M - κ * ∑ a, ∑ b, |M a b|))) *
        phiS W (√(p * (1 + k * κ)) • (1 : KM k))) := fun z hz => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (exp_le_exp.2 ?_) ?_ (phiS_pos _ _).le (exp_pos _).le)
    · have := (abs_le.1 (Gset_trace hz M)).1
      nlinarith
    · refine phiS_le hkp W (gram_herm z) (Real.sqrt_nonneg _) ?_
      rw [Real.sq_sqrt (by positivity)]
      exact (Gset_order hκ hz).1
  refine (setLIntegral_mono' (measurableSet_Gset κ) hb).trans ?_
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right zero_le (prob_le_one)

/-- **Lower comparison.** -/
theorem good_ge (hkp : k ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : k * κ ≤ 1) (W : Mat p k) (M : KM k) :
    ENNReal.ofReal (exp (-(1 / 2) * (p * (trace M + κ * ∑ a, ∑ b, |M a b|))) *
        phiS W (√(p * (1 - k * κ)) • (1 : KM k))) * gaussV (E := Fin p × Fin k) 1 (Gset p k κ) ≤
    ∫⁻ z in Gset p k κ, ENNReal.ofReal (exp (trace (Wᵀ * Xof z) - 1 / 2 * trace (M * ((Xof z)ᵀ * Xof z))))
        ∂gaussV (E := Fin p × Fin k) 1 := by
  rw [good_polar hkp, ← setLIntegral_const]
  refine setLIntegral_mono' (measurableSet_Gset κ) fun z hz => ?_
  refine ENNReal.ofReal_le_ofReal (mul_le_mul (exp_le_exp.2 ?_) ?_ (phiS_pos _ _).le (exp_pos _).le)
  · have := (abs_le.1 (Gset_trace hz M)).2
    nlinarith
  · refine phiS_ge hkp W (gram_herm z) (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
    exact (Gset_order hκ hz).2

lemma stiefM_one_int (W : Mat p k) : ∫ R, exp (trace (Wᵀ * R)) ∂stiefM p (1 : KM k) = phiS W (√(p : ℝ) • 1) := by
  have hc : Continuous fun R : Mat p k => exp (trace (Wᵀ * R)) := by fun_prop
  rw [stiefM_eq, integral_map (measurable_stiefMap 1).aemeasurable hc.aestronglyMeasurable]
  unfold phiS
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [msq_one', Matrix.mul_one, Matrix.mul_smul (stU x), Matrix.mul_one]

lemma wF_smul {t : ℝ} (ht : 0 ≤ t) {u : ℕ → KM k} (hu : MonoT r u) (ω : Branch (Fin p × Fin k → ℝ) r) :
    wF (t • u) ω = √t • wF u ω := by
  unfold wF
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : (t • u) l - prevM (t • u) l = t • (u l - prevM u l) := by
    simp only [prevM_smul, Pi.smul_apply, smul_sub]
  rw [e, msq_smul ht (hu.incr_psd (by omega)), Matrix.mul_smul]

lemma phiS_scale {t : ℝ} (ht : 0 ≤ t) (W : Mat p k) :
    phiS (√t • W) (√(p : ℝ) • 1) = phiS W (√(p * t) • 1) := by
  unfold phiS
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [Real.sqrt_mul (Nat.cast_nonneg p)]
  congr 1
  simp only [transpose_smul, Matrix.mul_smul (stU x), Matrix.mul_smul Wᵀ, Matrix.smul_mul, trace_smul, smul_eq_mul]
  ring

/-- The leaf of `G_p(t q)` through `φ`. -/
lemma leaf_scale {t : ℝ} (ht : 0 ≤ t) {q : ℕ → KM k} (hq : MonoT r q) (ω : Branch (Fin p × Fin k → ℝ) r) :
    lfE (stiefM p (1 : KM k)) (fun (ω : Branch (Fin p × Fin k → ℝ) r) R => trace ((wF (fun l => (2 : ℝ) • (t • q) l) ω)ᵀ * R)) ω =
      log (phiS (wF (fun l => (2 : ℝ) • q l) ω) (√(p * t) • 1)) := by
  have e : (fun l => (2 : ℝ) • (t • q) l) = t • fun l => (2 : ℝ) • q l := by
    funext l; simp only [Pi.smul_apply]; exact smul_comm _ _ _
  unfold lfE
  rw [stiefM_one_int, e, wF_smul ht (two_mono hq), phiS_scale ht]

end Good

end GaussianComparison.Cascade
