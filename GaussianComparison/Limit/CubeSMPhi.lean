/-
Paper III, `prop:cubesm`, Step 5: the two-dimensional field rate `K(Σ,τ)` of `Kcube`. Exponential-moment form,
finiteness for `τ > 0`, divergence when a threshold is `≤ 0`, semicontinuity, and a scaling bound in `τ`.
-/
import GaussianComparison.Limit.CubeSMLow
import GaussianComparison.Limit.SymPath

open Finset Real MeasureTheory Matrix Filter Topology Set ProbabilityTheory
open GaussianComparison.Static

noncomputable section

namespace GaussianComparison.Limit

namespace CubeSM

/-! ### Shifts and scalings of the standard Gaussian law -/

lemma gaussianReal_shift (l : ℝ) :
    (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (exp (l * x - l ^ 2 / 2))) = gaussianReal l 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, mul_assoc, ← exp_add]
  congr 2
  simp only [NNReal.coe_one]; ring

lemma gauss_shift {k : ℕ} (w : Fin k → ℝ) (F : (Fin k → ℝ) → ℝ) :
    ∫ z, exp (w ⬝ᵥ z) * F z ∂gaussV (E := Fin k) 1 =
      exp ((∑ i, w i ^ 2) / 2) * ∫ z, F (z + w) ∂gaussV (E := Fin k) 1 := by
  have h0 : ∀ i, (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (exp (w i * x - w i ^ 2 / 2))) = gaussianReal (w i) 1 :=
    fun i => gaussianReal_shift (w i)
  have hsf : ∀ i, SigmaFinite ((gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (exp (w i * x - w i ^ 2 / 2)))) :=
    fun i => by rw [h0]; infer_instance
  have h1 := pi_withDensity_gen (p := k) (f := fun i x => ENNReal.ofReal (exp (w i * x - w i ^ 2 / 2))) fun i => by fun_prop
  have h2 : (Measure.pi fun _ : Fin k => gaussianReal 0 1).map (fun z => z + w) = Measure.pi fun i => gaussianReal (w i) 1 := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin k => gaussianReal 0 1) (f := fun i x => x + w i)
      fun i => (measurable_id.add_const _).aemeasurable
    have e : (fun (x : Fin k → ℝ) i => x i + w i) = fun z => z + w := rfl
    rw [e] at h
    rw [h]
    congr 1; funext i
    rw [gaussianReal_map_add_const, zero_add]
  simp_rw [h0] at h1
  have h3 : ∫ z, F (z + w) ∂gaussV (E := Fin k) 1 =
      ∫ z, F z ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1).map (fun z => z + w) :=
    ((MeasurableEquiv.addRight w).measurableEmbedding.integral_map F).symm
  rw [h3, h2, h1, integral_withDensity_eq_integral_toReal_smul
    (Finset.measurable_prod _ fun i _ => by fun_prop) (ae_of_all _ fun x => ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le]
  rw [← exp_sum, ← mul_assoc, ← exp_add]
  congr 2
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, dotProduct]; ring

/-- Contracting the Gaussian vector: `∫ H(cz) ≤ c^{-k} ∫ H(z)` for `H ≥ 0`, `0 < c ≤ 1`. -/
lemma gauss_contract {k : ℕ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {H : (Fin k → ℝ) → ℝ} (hH : ∀ z, 0 ≤ H z)
    (hHi : Integrable H (gaussV (E := Fin k) 1)) :
    ∫ z, H (c • z) ∂gaussV (E := Fin k) 1 ≤ (c⁻¹) ^ k * ∫ z, H z ∂gaussV (E := Fin k) 1 := by
  set f : ℝ → ENNReal := fun x => ENNReal.ofReal (c⁻¹ * exp (-((c⁻¹ ^ 2 - 1) * x ^ 2 / 2))) with hf
  have hfm : Measurable f := by fun_prop
  have hci : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 hc1
  have h0 : (gaussianReal 0 1).withDensity f = (gaussianReal 0 1).map (fun x => c * x) := by
    have hv : (NNReal.mk (c ^ 2) (sq_nonneg c)) * 1 ≠ 0 := by
      rw [mul_one]; exact fun h => (pow_pos hc 2).ne' (congrArg NNReal.toReal h)
    rw [gaussianReal_map_const_mul, gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ hv,
      ← withDensity_mul _ (measurable_gaussianPDF _ _) hfm]
    congr 1
    funext x
    rw [Pi.mul_apply, gaussianPDF, gaussianPDF, hf, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    rw [gaussianPDFReal, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, mul_zero, sub_zero, NNReal.coe_mk]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π) (c ^ 2), Real.sqrt_sq hc.le, mul_inv (√(2 * π)) c,
      show (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) * (c⁻¹ * exp (-((c⁻¹ ^ 2 - 1) * x ^ 2 / 2))) =
        (√(2 * π))⁻¹ * c⁻¹ * (exp (-x ^ 2 / 2) * exp (-((c⁻¹ ^ 2 - 1) * x ^ 2 / 2))) by ring, ← exp_add]
    congr 2
    field_simp; ring
  have hsf : SigmaFinite ((gaussianReal 0 1).withDensity f) := by rw [h0]; infer_instance
  have h1 := pi_withDensity' (p := k) hfm
  have h2 : (Measure.pi fun _ : Fin k => gaussianReal 0 1).map (fun z => c • z) =
      Measure.pi fun _ : Fin k => (gaussianReal 0 1).map (fun x => c * x) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin k => gaussianReal 0 1) (f := fun _ x => c * x)
      fun i => (measurable_id.const_mul _).aemeasurable
    exact h
  have h3 : ∫ z, H (c • z) ∂gaussV (E := Fin k) 1 = ∫ z, H z ∂(Measure.pi fun _ : Fin k => gaussianReal 0 1).map (fun z => c • z) :=
    ((MeasurableEquiv.smul₀ c hc.ne').measurableEmbedding.integral_map H).symm
  rw [h3, h2, ← h0, h1, integral_withDensity_eq_integral_toReal_smul
    (show Measurable fun x : Fin k → ℝ => ∏ i, f (x i) from Finset.measurable_prod _ fun i _ => hfm.comp (measurable_pi_apply i))
    (ae_of_all _ fun x => ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  have hle : ∀ z : Fin k → ℝ, (∏ i, f (z i)).toReal ≤ c⁻¹ ^ k := fun z => by
    rw [ENNReal.toReal_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i _ => ?_).trans (by simp : ∏ _i : Fin k, c⁻¹ ≤ c⁻¹ ^ k)
    rw [hf, ENNReal.toReal_ofReal (by positivity)]
    refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)
    have : 0 ≤ c⁻¹ ^ 2 - 1 := by nlinarith
    have := mul_nonneg this (sq_nonneg (z i)); linarith
  refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg ENNReal.toReal_nonneg (hH z)) (hHi.const_mul _)
    (ae_of_all _ fun z => mul_le_mul_of_nonneg_right (hle z) (hH z))

instance : (gaussianReal 0 1).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

lemma integrable_exp_lin2 {k : ℕ} (w : Fin k → ℝ) : Integrable (fun z => exp (w ⬝ᵥ z)) (gaussV (E := Fin k) 1) := by
  have h : (fun z : Fin k → ℝ => exp (w ⬝ᵥ z)) = fun z => ∏ i, exp (w i * z i) := by
    funext z; rw [← exp_sum]; rfl
  rw [h]
  exact Integrable.fintype_prod (μ := fun _ : Fin k => gaussianReal 0 1) (f := fun i x => exp (w i * x)) fun i => integrable_exp_mul_gaussianReal (w i)

/-- A hyperplane has Gaussian measure `0`. -/
lemma gaussV_hyper {k : ℕ} (w : Fin k → ℝ) (hw : ∃ i, w i ≠ 0) :
    gaussV (E := Fin k) 1 {z | w ⬝ᵥ z = 0} = 0 := by
  obtain ⟨i, hi⟩ := hw
  have hS : 0 < ∑ j, w j ^ 2 := (pow_pos (abs_pos.2 hi) 2 |>.trans_eq (sq_abs _)).trans_le
    (Finset.single_le_sum (f := fun j => w j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  let T : Matrix (Fin 1) (Fin k) ℝ := fun _ j => w j / √(∑ j, w j ^ 2)
  have hT : T * Tᵀ = 1 := by
    ext a b
    have hab : a = b := Subsingleton.elim _ _
    rw [Matrix.mul_apply, hab, Matrix.one_apply_eq]
    change ∑ j, w j / √(∑ j, w j ^ 2) * (w j / √(∑ j, w j ^ 2)) = 1
    simp_rw [div_mul_div_comm, Real.mul_self_sqrt hS.le, ← pow_two]
    rw [← Finset.sum_div, div_self hS.ne']
  have hmp := (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).comp (measurePreserving_lin T hT)
  have h0 : gaussianReal 0 1 {(0 : ℝ)} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    exact measure_singleton _
  rw [← hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet] at h0
  refine measure_mono_null (fun z hz => ?_) h0
  have hz' : w ⬝ᵥ z = 0 := hz
  simp only [Set.mem_preimage, Function.comp, Function.eval, Set.mem_singleton_iff, Matrix.mulVec, dotProduct, T] at hz' ⊢
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, hz', zero_div]

/-! ### The field function -/

/-- `{g ≤ c}`. -/
def orth (c : Fin 2 → ℝ) : Set (Fin 2 → ℝ) := {g | ∀ i, g i ≤ c i}

lemma measurableSet_orth (c : Fin 2 → ℝ) : MeasurableSet (orth c) := by
  rw [orth, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const

lemma orth_mono {c c' : Fin 2 → ℝ} (h : ∀ i, c i ≤ c' i) : orth c ⊆ orth c' := fun _ hg i => (hg i).trans (h i)

/-- `E[e^{l·g}; g ≤ c]`, `g ∼ N(0,S)`. -/
def phi (S : Matrix (Fin 2) (Fin 2) ℝ) (l c : Fin 2 → ℝ) : ℝ :=
  ∫ g, (orth c).indicator (fun g => exp (l ⬝ᵥ g)) g ∂gaussCov S

lemma measurable_phi_int (l c : Fin 2 → ℝ) : Measurable ((orth c).indicator fun g : Fin 2 → ℝ => exp (l ⬝ᵥ g)) :=
  Measurable.indicator (by simp only [dotProduct]; fun_prop) (measurableSet_orth c)

lemma measurable_mulVec2 {k : ℕ} (B : Matrix (Fin 2) (Fin k) ℝ) : Measurable fun z : Fin k → ℝ => B *ᵥ z := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]; fun_prop

lemma phi_eq {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (l c : Fin 2 → ℝ) :
    phi S l c = exp ((l ⬝ᵥ (S *ᵥ l)) / 2) * (gaussCov S).real {g | ∀ i, g i ≤ c i - (S *ᵥ l) i} := by
  set B := psdFactor hS with hBdef
  have hB : B * Bᵀ = S := psdFactor_mul_transpose hS
  have hBm := measurable_mulVec2 B
  set w := Bᵀ *ᵥ l with hw
  have hlw : ∀ z, l ⬝ᵥ (B *ᵥ z) = w ⬝ᵥ z := fun z => by
    rw [dotProduct_mulVec, hw, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  have hBw : B *ᵥ w = S *ᵥ l := by rw [hw, Matrix.mulVec_mulVec, hB]
  have hw2 : ∑ i, w i ^ 2 = l ⬝ᵥ (S *ᵥ l) := by
    rw [← hBw, hlw]; exact Finset.sum_congr rfl fun i _ => pow_two _
  have hset : MeasurableSet {g : Fin 2 → ℝ | ∀ i, g i ≤ c i - (S *ᵥ l) i} := measurableSet_orth fun i => c i - (S *ᵥ l) i
  rw [phi, gaussCov_eq_map_psdFactor hS, integral_map hBm.aemeasurable (measurable_phi_int l c).aestronglyMeasurable,
    map_measureReal_apply hBm hset, ← integral_indicator_one (hBm hset)]
  have h := gauss_shift w fun z => (orth c).indicator (fun _ => (1 : ℝ)) (B *ᵥ z)
  rw [hw2] at h
  have e1 : ∀ z, (orth c).indicator (fun g => exp (l ⬝ᵥ g)) (B *ᵥ z) =
      exp (w ⬝ᵥ z) * (orth c).indicator (fun _ => (1 : ℝ)) (B *ᵥ z) := fun z => by
    by_cases hz : B *ᵥ z ∈ orth c
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hlw, mul_one]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
  simp_rw [e1]
  rw [h]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e2 : (B *ᵥ (z + w) ∈ orth c) ↔ z ∈ (fun g => B *ᵥ g) ⁻¹' {g | ∀ i, g i ≤ c i - (S *ᵥ l) i} := by
    rw [Matrix.mulVec_add, hBw]
    simp only [orth, Set.mem_ofPred_eq, Set.mem_preimage, Pi.add_apply]
    exact forall_congr' fun i => le_sub_iff_add_le.symm
  by_cases hz : B *ᵥ (z + w) ∈ orth c
  · rw [Set.indicator_of_mem (e2.1 hz)]; exact Set.indicator_of_mem hz _
  · rw [Set.indicator_of_notMem fun h => hz (e2.2 h)]; exact Set.indicator_of_notMem hz _

lemma prob_orth_pos {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (c : Fin 2 → ℝ) : 0 < (gaussCov S).real (orth c) := by
  have hS' := hS.posSemidef
  set B := psdFactor hS' with hBdef
  have hB : B * Bᵀ = S := psdFactor_mul_transpose hS'
  have hBm := measurable_mulVec2 B
  rw [gaussCov_eq_map_psdFactor hS', map_measureReal_apply hBm (measurableSet_orth c), measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top _ _⟩
  have hdet : IsUnit B.det := by
    have h1 := hS.det_pos
    rw [← hB, Matrix.det_mul, Matrix.det_transpose] at h1
    exact isUnit_iff_ne_zero.2 fun h => by rw [h] at h1; simp at h1
  have hopen : IsOpen {z : Fin 2 → ℝ | ∀ i, (B *ᵥ z) i < c i} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hne : {z : Fin 2 → ℝ | ∀ i, (B *ᵥ z) i < c i}.Nonempty := by
    refine ⟨B⁻¹ *ᵥ fun i => c i - 1, fun i => ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]; linarith
  exact (hopen.measure_pos (gaussV (E := Fin 2) 1) hne).trans_le (measure_mono fun z hz i => (hz i).le)

lemma phi_pos {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (l c : Fin 2 → ℝ) : 0 < phi S l c := by
  rw [phi_eq hS.posSemidef]
  exact mul_pos (exp_pos _) (prob_orth_pos hS fun i => c i - (S *ᵥ l) i)

lemma phi_nonneg (S : Matrix (Fin 2) (Fin 2) ℝ) (l c : Fin 2 → ℝ) : 0 ≤ phi S l c :=
  integral_nonneg fun g => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) g

lemma phi_zero_le {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (c : Fin 2 → ℝ) : phi S 0 c ≤ 1 := by
  have := isProb_gaussCov hS
  rw [phi_eq hS]; simp only [zero_dotProduct, zero_div, exp_zero, one_mul]; exact measureReal_le_one

/-- `K(Σ,τ) = sup_l −log E[e^{l·g}; g ≤ τ]`. -/
lemma Kcube_eq {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (τ : Fin 2 → ℝ) :
    Kcube S τ = sSup (Set.range fun l => -log (phi S l τ)) := by
  rw [Kcube]; congr 2; funext l
  have h0 : (gaussCov S).real {g | ∀ i, g i ≤ τ i - (S *ᵥ l) i} ≠ 0 := (prob_orth_pos hS fun i => τ i - (S *ᵥ l) i).ne'
  rw [phi_eq hS.posSemidef, Real.log_mul (exp_pos _).ne' h0, Real.log_exp]
  ring

lemma integrable_phi {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (l c : Fin 2 → ℝ) :
    Integrable ((orth c).indicator fun g : Fin 2 → ℝ => exp (l ⬝ᵥ g)) (gaussCov S) := by
  refine Integrable.indicator ?_ (measurableSet_orth c)
  have hBm := measurable_mulVec2 (psdFactor hS)
  rw [gaussCov_eq_map_psdFactor hS, integrable_map_measure (Measurable.aestronglyMeasurable (by simp only [dotProduct]; fun_prop)) hBm.aemeasurable]
  have h := integrable_exp_lin2 ((psdFactor hS)ᵀ *ᵥ l)
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [Function.comp]
  rw [dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

/-- `K` is finite for positive thresholds. -/
lemma phi_bdd {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {τ : Fin 2 → ℝ} (hτ : ∀ i, 0 < τ i) :
    BddAbove (Set.range fun l => -log (phi S l τ)) := by
  have hS' := hS.posSemidef
  have := isProb_gaussCov hS'
  set Bx : Set (Fin 2 → ℝ) := orth τ ∩ {g | -g ∈ orth τ} with hBx
  have hneg : MeasurePreserving (fun g : Fin 2 → ℝ => -g) (gaussCov S) (gaussCov S) := by
    refine ⟨measurable_neg, ?_⟩
    have h := gaussCov_eq_map_of_mul_transpose hS' (-(psdFactor hS')) (by
      rw [Matrix.transpose_neg, neg_mul_neg, psdFactor_mul_transpose hS'])
    conv_lhs => rw [gaussCov_eq_map_psdFactor hS', Measure.map_map measurable_neg (measurable_mulVec2 _)]
    rw [← h]; congr 1; funext z; simp [Matrix.neg_mulVec]
  have hBxm : MeasurableSet Bx := (measurableSet_orth τ).inter (measurable_neg (measurableSet_orth τ))
  have hsymm : ∀ g, -g ∈ Bx ↔ g ∈ Bx := fun g => by
    simp only [hBx, Set.mem_inter_iff, Set.mem_ofPred_eq, neg_neg]; exact and_comm
  have hP : 0 < (gaussCov S).real Bx := by
    -- an open box around 0
    set B := psdFactor hS' with hBdef
    have hBm := measurable_mulVec2 B
    rw [gaussCov_eq_map_psdFactor hS', map_measureReal_apply hBm hBxm, measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    have hopen : IsOpen {z : Fin 2 → ℝ | ∀ i, |(B *ᵥ z) i| < τ i} := by
      rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    refine (hopen.measure_pos (gaussV (E := Fin 2) 1) ⟨0, fun i => by simpa using hτ i⟩).trans_le (measure_mono fun z hz => ?_)
    refine ⟨fun i => (abs_lt.1 (hz i)).2.le, fun i => ?_⟩
    have := (abs_lt.1 (hz i)).1
    simp only [Pi.neg_apply]; linarith
  refine ⟨-log ((gaussCov S).real Bx), ?_⟩
  rintro _ ⟨l, rfl⟩
  refine neg_le_neg (Real.log_le_log hP ?_)
  have hi : Integrable (Bx.indicator fun g : Fin 2 → ℝ => exp (l ⬝ᵥ g)) (gaussCov S) := by
    have h := (integrable_phi hS' l τ).indicator hBxm
    refine h.congr (ae_of_all _ fun g => ?_)
    by_cases hg : g ∈ Bx
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, Set.indicator_of_mem hg.1]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg]
  have h1 : ∫ g, Bx.indicator (fun g : Fin 2 → ℝ => exp (l ⬝ᵥ g)) g ∂gaussCov S ≤ phi S l τ :=
    integral_mono hi (integrable_phi hS' l τ) fun g => Set.indicator_le_indicator_of_subset Set.inter_subset_left
      (fun _ => (exp_pos _).le) g
  have h2 : ∫ g, Bx.indicator (fun g : Fin 2 → ℝ => exp (l ⬝ᵥ g)) g ∂gaussCov S =
      ∫ g, Bx.indicator (fun g : Fin 2 → ℝ => exp (-(l ⬝ᵥ g))) g ∂gaussCov S := by
    have h := hneg.integral_comp (MeasurableEquiv.neg (Fin 2 → ℝ)).measurableEmbedding (Bx.indicator fun g : Fin 2 → ℝ => exp (l ⬝ᵥ g))
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    by_cases hg : g ∈ Bx
    · simp only [Set.indicator_of_mem hg, Set.indicator_of_mem ((hsymm g).2 hg), dotProduct_neg]
    · simp only [Set.indicator_of_notMem hg, Set.indicator_of_notMem fun h => hg ((hsymm g).1 h)]
  have hi2 : Integrable (Bx.indicator fun g : Fin 2 → ℝ => exp (-(l ⬝ᵥ g))) (gaussCov S) := by
    have h := (integrable_phi hS' (-l) τ).indicator hBxm
    refine h.congr (ae_of_all _ fun g => ?_)
    by_cases hg : g ∈ Bx
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, Set.indicator_of_mem hg.1, neg_dotProduct]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg]
  have h3 : 2 * (gaussCov S).real Bx ≤ ∫ g, (Bx.indicator (fun g : Fin 2 → ℝ => exp (l ⬝ᵥ g)) g +
      Bx.indicator (fun g : Fin 2 → ℝ => exp (-(l ⬝ᵥ g))) g) ∂gaussCov S := by
    have e : 2 * (gaussCov S).real Bx = ∫ g, Bx.indicator (fun _ => (2 : ℝ)) g ∂gaussCov S := by
      rw [integral_indicator_const _ hBxm, smul_eq_mul, mul_comm]
    rw [e]
    refine integral_mono ((integrable_const _).indicator hBxm) (hi.add hi2) fun g => ?_
    by_cases hg : g ∈ Bx
    · simp only [Set.indicator_of_mem hg]
      have h4 := Real.add_one_le_exp (l ⬝ᵥ g); have h5 := Real.add_one_le_exp (-(l ⬝ᵥ g)); linarith
    · simp only [Set.indicator_of_notMem hg]; simp
  rw [integral_add hi hi2, ← h2] at h3
  linarith

lemma Kcube_nonneg {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {τ : Fin 2 → ℝ} (hτ : ∀ i, 0 < τ i) : 0 ≤ Kcube S τ := by
  rw [Kcube_eq hS]
  refine le_csSup_of_le (phi_bdd hS hτ) ⟨0, rfl⟩ ?_
  have := Real.log_nonpos (phi_nonneg S 0 τ) (phi_zero_le hS.posSemidef τ)
  linarith

/-- **Scaling bound**: `K(Σ,τ') ≤ K(Σ,τ) − 2 log c` when `τ' ≥ cτ`, `0 < c ≤ 1`. -/
lemma Kcube_scale {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {τ τ' : Fin 2 → ℝ} (hτ : ∀ i, 0 < τ i) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (h : ∀ i, c * τ i ≤ τ' i) : Kcube S τ' ≤ Kcube S τ - 2 * log c := by
  have hS' := hS.posSemidef
  rw [Kcube_eq hS, Kcube_eq hS]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨l, rfl⟩
  have h1 := le_csSup (phi_bdd hS hτ) ⟨c • l, rfl⟩
  set B := psdFactor hS' with hBdef
  have hBm := measurable_mulVec2 B
  have hrep : ∀ l c, phi S l c = ∫ z, (orth c).indicator (fun g => exp (l ⬝ᵥ g)) (B *ᵥ z) ∂gaussV (E := Fin 2) 1 := fun l c => by
    rw [phi, gaussCov_eq_map_psdFactor hS', integral_map hBm.aemeasurable (measurable_phi_int l c).aestronglyMeasurable]
  have hint : Integrable (fun z => (orth τ').indicator (fun g => exp (l ⬝ᵥ g)) (B *ᵥ z)) (gaussV (E := Fin 2) 1) := by
    have := integrable_phi hS' l τ'
    rw [gaussCov_eq_map_psdFactor hS'] at this
    exact this.comp_measurable hBm
  have h2 := gauss_contract hc hc1 (H := fun z => (orth τ').indicator (fun g => exp (l ⬝ᵥ g)) (B *ᵥ z))
    (fun z => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _) hint
  have h3 : phi S (c • l) τ ≤ ∫ z, (orth τ').indicator (fun g => exp (l ⬝ᵥ g)) (B *ᵥ (c • z)) ∂gaussV (E := Fin 2) 1 := by
    rw [hrep]
    have hi1 : Integrable (fun z => (orth τ).indicator (fun g => exp (c • l ⬝ᵥ g)) (B *ᵥ z)) (gaussV (E := Fin 2) 1) := by
      have := integrable_phi hS' (c • l) τ
      rw [gaussCov_eq_map_psdFactor hS'] at this
      exact this.comp_measurable hBm
    have hi2 : Integrable (fun z => exp ((c • (Bᵀ *ᵥ l)) ⬝ᵥ z)) (gaussV (E := Fin 2) 1) := integrable_exp_lin2 _
    have hdot : ∀ z, l ⬝ᵥ (B *ᵥ (c • z)) = (c • (Bᵀ *ᵥ l)) ⬝ᵥ z := fun z => by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    refine integral_mono hi1 (hi2.mono' ?_ (ae_of_all _ fun z => ?_)) fun z => ?_
    · exact ((measurable_phi_int l τ').comp (hBm.comp (measurable_const_smul c))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _), ← hdot]
      exact Set.indicator_le_self' (fun _ _ => (exp_pos _).le) _
    · by_cases hz : B *ᵥ z ∈ orth τ
      · have hz' : B *ᵥ (c • z) ∈ orth τ' := fun i => by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          exact (mul_le_mul_of_nonneg_left (hz i) hc.le).trans (h i)
        simp only [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
      · simp only [Set.indicator_of_notMem hz]; exact Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have h4 := h3.trans h2
  rw [← hrep] at h4
  have h5 := Real.log_le_log (phi_pos hS _ _) h4
  rw [Real.log_mul (by positivity) (phi_pos hS _ _).ne', Real.log_pow, Real.log_inv] at h5
  push_cast at h5
  simp only at h1 ⊢
  linarith

/-- `K = +∞` when a threshold is `≤ 0`. -/
lemma phi_small {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {τ : Fin 2 → ℝ} {i : Fin 2} (hi : τ i ≤ 0) {e : ℝ} (he : 0 < e) :
    ∃ l, phi S l τ < e := by
  have hS' := hS.posSemidef
  have := isProb_gaussCov hS'
  have hz : (gaussCov S) {g | g i = 0} = 0 := by
    set B := psdFactor hS' with hBdef
    have hB : B * Bᵀ = S := psdFactor_mul_transpose hS'
    have hBm := measurable_mulVec2 B
    rw [gaussCov_eq_map_psdFactor hS', Measure.map_apply hBm (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)]
    have hSi : 0 < S i i := hS.diag_pos
    have hne : ∃ k, B i k ≠ 0 := by
      by_contra hcon; push Not at hcon
      have : S i i = 0 := by rw [← hB, Matrix.mul_apply]; simp [hcon]
      linarith
    exact gaussV_hyper (B i) hne
  have hlim : Tendsto (fun t : ℕ => phi S (Pi.single i (t : ℝ)) τ) atTop (𝓝 (∫ g, (0 : ℝ) ∂gaussCov S)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun t => (measurable_phi_int _ _).aestronglyMeasurable)
      (integrable_const _) (fun t => ae_of_all _ fun g => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _)]
      by_cases hg : g ∈ orth τ
      · rw [Set.indicator_of_mem hg, single_dotProduct]
        exact exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ((hg i).trans hi))
      · rw [Set.indicator_of_notMem hg]; exact zero_le_one
    · have hae : ∀ᵐ g ∂gaussCov S, g i ≠ 0 := by rw [ae_iff]; simpa using hz
      filter_upwards [hae] with g hg
      by_cases hgo : g ∈ orth τ
      · have hneg : g i < 0 := lt_of_le_of_ne ((hgo i).trans hi) hg
        simp only [Set.indicator_of_mem hgo, single_dotProduct]
        refine Real.tendsto_exp_atBot.comp ?_
        exact tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg
      · simp only [Set.indicator_of_notMem hgo]; exact tendsto_const_nhds
  rw [integral_zero] at hlim
  obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds he)).exists
  exact ⟨_, ht⟩

lemma orth_right {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ] (x : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, μ.real (orth fun i => x i + 2 * η) ≤ μ.real (orth x) + ε := by
  have h : Tendsto (fun k : ℕ => ∫ g, (orth fun i => x i + 2 * (1 / ((k : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) g ∂μ) atTop
      (𝓝 (∫ g, (orth x).indicator (fun _ => (1 : ℝ)) g ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (measurable_const.indicator (measurableSet_orth _)).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun g => ?_) (ae_of_all _ fun g => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
    · by_cases hg : g ∈ orth x
      · have : ∀ k : ℕ, g ∈ orth fun i => x i + 2 * (1 / ((k : ℝ) + 1)) := fun k i => (hg i).trans (by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith)
        simp only [Set.indicator_of_mem hg, Set.indicator_of_mem (this _)]; exact tendsto_const_nhds
      · simp only [Set.indicator_of_notMem hg]
        simp only [orth, Set.mem_ofPred_eq, not_forall, not_le] at hg
        obtain ⟨i, hi⟩ := hg
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (show 0 < (g i - x i) / 2 by linarith))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h1] with k hk
        refine (Set.indicator_of_notMem (fun hmem => ?_) _).symm
        have : g i ≤ x i + 2 * (1 / ((k : ℝ) + 1)) := hmem i
        linarith
  simp only [integral_indicator_const _ (measurableSet_orth _), smul_eq_mul, mul_one] at h
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds (show μ.real (orth x) < μ.real (orth x) + ε by linarith))).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk.le⟩

/-- **Upper semicontinuity** of `E[e^{l·g}; g ≤ c]` in `(Σ,c)`. -/
lemma phi_usc {S0 : Matrix (Fin 2) (Fin 2) ℝ} (hS0 : S0.PosSemidef) (l c0 : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ S in 𝓝[{S | S.PosSemidef}] S0, ∀ c : Fin 2 → ℝ, (∀ i, c i ≤ c0 i + δ) → phi S l c ≤ phi S0 l c0 + ε := by
  have := isProb_gaussCov hS0
  set x0 : Fin 2 → ℝ := fun i => c0 i - (S0 *ᵥ l) i with hx0
  set E0 := exp ((l ⬝ᵥ (S0 *ᵥ l)) / 2) with hE0
  have hE00 : 0 < E0 := exp_pos _
  set e := min 1 (ε / (2 * E0 + 3)) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e * (2 * E0 + 3) ≤ ε := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨η, hη, hηb⟩ := orth_right (μ := gaussCov S0) x0 he0
  set χ : ℝ → ℝ := fun t => max 0 (min 1 t) with hχ
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => le_max_left _ _
  have hχ1 : ∀ t, χ t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  set F : (Fin 2 → ℝ) → ℝ := fun z => χ ((x0 0 + 2 * η - z 0) / η) * χ ((x0 1 + 2 * η - z 1) / η) with hF
  have hFc : Continuous F := by simp only [hF, hχ]; fun_prop
  have hF1 : ∀ z, |F z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (mul_nonneg (hχ0 _) (hχ0 _))]; exact mul_le_one₀ (hχ1 _) (hχ0 _) (hχ1 _)
  have hFlo : ∀ z ∈ orth fun i => x0 i + η, F z = 1 := fun z hz => by
    have h : ∀ i, χ ((x0 i + 2 * η - z i) / η) = 1 := fun i => by
      have h1 : 1 ≤ (x0 i + 2 * η - z i) / η := by rw [le_div_iff₀ hη]; have := hz i; simp only at this; linarith
      simp only [hχ]; rw [min_eq_left h1, max_eq_right zero_le_one]
    simp only [hF, h, mul_one]
  have hFhi : ∀ z, z ∉ (orth fun i => x0 i + 2 * η) → F z = 0 := fun z hz => by
    simp only [orth, Set.mem_ofPred_eq, not_forall, not_le] at hz
    obtain ⟨i, hi⟩ := hz
    have h : χ ((x0 i + 2 * η - z i) / η) = 0 := by
      have h1 : (x0 i + 2 * η - z i) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      simp only [hχ]; exact max_eq_left ((min_le_right _ _).trans h1)
    fin_cases i
    · simp only [hF]; simp only [Fin.zero_eta] at h; rw [h, zero_mul]
    · simp only [hF]; simp only [Fin.mk_one] at h; rw [h, mul_zero]
  have hFi : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosSemidef → Integrable F (gaussCov S) := fun S hS => by
    have := isProb_gaussCov hS
    exact Integrable.of_bound hFc.measurable.aestronglyMeasurable 1 (ae_of_all _ hF1)
  have h0 : ∫ z, F z ∂gaussCov S0 ≤ (gaussCov S0).real (orth x0) + e := by
    refine le_trans ?_ hηb
    rw [← mul_one ((gaussCov S0).real _), ← smul_eq_mul, ← integral_indicator_const _ (measurableSet_orth _)]
    refine integral_mono (hFi S0 hS0) ((integrable_const _).indicator (measurableSet_orth _)) fun z => ?_
    by_cases hz : z ∈ orth fun i => x0 i + 2 * η
    · rw [Set.indicator_of_mem hz]; exact (le_abs_self _).trans (hF1 z)
    · rw [Set.indicator_of_notMem hz, hFhi z hz]
  have hcont := (continuousOn_integral_gaussCov hFc hF1) S0 hS0
  have hev1 := hcont.eventually (gt_mem_nhds (show ∫ z, F z ∂gaussCov S0 < ∫ z, F z ∂gaussCov S0 + e by linarith))
  have hmv : ∀ i, Continuous fun S : Matrix (Fin 2) (Fin 2) ℝ => (S *ᵥ l) i := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).mul continuous_const
  have hev2 : ∀ᶠ S in 𝓝[{S | S.PosSemidef}] S0, ∀ i, (S0 *ᵥ l) i - η / 2 < (S *ᵥ l) i :=
    eventually_all.2 fun i => ((hmv i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by linarith))
  have hq : Continuous fun S : Matrix (Fin 2) (Fin 2) ℝ => exp ((l ⬝ᵥ (S *ᵥ l)) / 2) := by
    have : Continuous fun S : Matrix (Fin 2) (Fin 2) ℝ => l ⬝ᵥ (S *ᵥ l) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (hmv i)
    exact (this.div_const _).rexp
  have hev3 := (hq.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {S | S.PosSemidef}))).eventually
    (gt_mem_nhds (show exp ((l ⬝ᵥ (S0 *ᵥ l)) / 2) < E0 + e by rw [← hE0]; linarith))
  refine ⟨η / 2, by positivity, ?_⟩
  filter_upwards [hev1, hev2, hev3, self_mem_nhdsWithin] with S h1 h2 h3 hS c hc
  have hS' : S.PosSemidef := hS
  have := isProb_gaussCov hS'
  rw [phi_eq hS', phi_eq hS0]
  have h4 : (gaussCov S).real {g | ∀ i, g i ≤ c i - (S *ᵥ l) i} ≤ ∫ z, F z ∂gaussCov S := by
    have hms : MeasurableSet {g : Fin 2 → ℝ | ∀ i, g i ≤ c i - (S *ᵥ l) i} := measurableSet_orth fun i => c i - (S *ᵥ l) i
    rw [← mul_one ((gaussCov S).real _), ← smul_eq_mul, ← integral_indicator_const _ hms]
    refine integral_mono ((integrable_const _).indicator hms) (hFi S hS') fun z => ?_
    by_cases hz : z ∈ {g : Fin 2 → ℝ | ∀ i, g i ≤ c i - (S *ᵥ l) i}
    · rw [Set.indicator_of_mem hz, hFlo z fun i => ?_]
      have a1 : z i ≤ c i - (S *ᵥ l) i := hz i
      have a2 := hc i; have a3 := h2 i
      simp only [hx0]; linarith
    · rw [Set.indicator_of_notMem hz]; exact mul_nonneg (hχ0 _) (hχ0 _)
  have hp0 : (gaussCov S0).real {g | ∀ i, g i ≤ c0 i - (S0 *ᵥ l) i} = (gaussCov S0).real (orth x0) := rfl
  rw [hp0, ← hE0]
  have h5 : (gaussCov S).real {g | ∀ i, g i ≤ c i - (S *ᵥ l) i} ≤ (gaussCov S0).real (orth x0) + 2 * e := by linarith
  have h6 : (gaussCov S0).real (orth x0) ≤ 1 := measureReal_le_one
  have h7 : 0 ≤ (gaussCov S0).real (orth x0) := measureReal_nonneg
  calc _ ≤ (E0 + e) * ((gaussCov S0).real (orth x0) + 2 * e) := mul_le_mul h3.le h5 measureReal_nonneg (by positivity)
    _ ≤ E0 * (gaussCov S0).real (orth x0) + e * (2 * E0 + 3) := by nlinarith
    _ ≤ _ := by linarith

end CubeSM

end GaussianComparison.Limit
