/-
Paper V, `lem:cascade` (i)–(ii): first and second derivatives of `ruelle_log` along a bounded measurable
perturbation `H + t G`, under `RecFin` alone (arbitrary measurable mark and replica spaces).
-/
import GaussianComparison.Cascade.LogZ
import GaussianComparison.Cascade.Genuine

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

open Poisson

lemma sq_le_sq_of_abs_le {x C : ℝ} (h : |x| ≤ C) : x ^ 2 ≤ C ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

lemma integral_tilted_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (h f : α → ℝ) :
    ∫ c, f c ∂μ.tilted h = (∫ c, exp (h c) ∂μ)⁻¹ * ∫ c, exp (h c) * f c ∂μ := by
  rw [integral_tilted, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  simp only [smul_eq_mul, div_eq_inv_mul]
  ring

/-! ### Derivatives of `log ∫ exp (H + t G) dμ` for a finite measure `μ` -/

section TiltDeriv

variable {α : Type*} [MeasurableSpace α]

/-- Bounded perturbation preserves integrability of `exp (H + t G)` and gives `|log Z(t) - log Z(0)| ≤ |t| C`. -/
lemma log_exp_pert_bounds {μ : Measure α} {H G : α → ℝ} {C : ℝ}
    (hH : Measurable H) (hG : Measurable G) (hC : 0 ≤ C) (hGb : ∀ s, |G s| ≤ C)
    (hInt : Integrable (fun s => exp (H s)) μ) (hZ0 : 0 < ∫ s, exp (H s) ∂μ) (t : ℝ) :
    Integrable (fun s => exp (H s + t * G s)) μ ∧
    0 < ∫ s, exp (H s + t * G s) ∂μ ∧
    |log (∫ s, exp (H s + t * G s) ∂μ) - log (∫ s, exp (H s) ∂μ)| ≤ |t| * C := by
  have hle : ∀ s, exp (H s + t * G s) ≤ exp (|t| * C) * exp (H s) := fun s => by
    rw [exp_add, mul_comm (exp (H s))]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (exp_pos _).le
    calc t * G s ≤ |t * G s| := le_abs_self _
      _ = |t| * |G s| := abs_mul t (G s)
      _ ≤ |t| * C := mul_le_mul_of_nonneg_left (hGb s) (abs_nonneg t)
  have hge : ∀ s, exp (-(|t| * C)) * exp (H s) ≤ exp (H s + t * G s) := fun s => by
    rw [exp_add, mul_comm (exp (H s))]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (exp_pos _).le
    have h1 : -(t * G s) ≤ |t| * C := by
      calc -(t * G s) ≤ |t * G s| := neg_le_abs _
        _ = |t| * |G s| := abs_mul t (G s)
        _ ≤ |t| * C := mul_le_mul_of_nonneg_left (hGb s) (abs_nonneg t)
    linarith
  have hm : Measurable fun s => exp (H s + t * G s) := (hH.add (measurable_const.mul hG)).exp
  have hi : Integrable (fun s => exp (H s + t * G s)) μ :=
    (hInt.const_mul (exp (|t| * C))).mono' hm.aestronglyMeasurable (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle s)
  have hZge : exp (-(|t| * C)) * ∫ s, exp (H s) ∂μ ≤ ∫ s, exp (H s + t * G s) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hInt.const_mul _) hi hge
  have hZle : ∫ s, exp (H s + t * G s) ∂μ ≤ exp (|t| * C) * ∫ s, exp (H s) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hi (hInt.const_mul _) hle
  have hZt : 0 < ∫ s, exp (H s + t * G s) ∂μ := lt_of_lt_of_le (mul_pos (exp_pos _) hZ0) hZge
  refine ⟨hi, hZt, abs_le.2 ⟨?_, ?_⟩⟩
  · have := log_le_log (mul_pos (exp_pos _) hZ0) hZge
    rw [log_mul (exp_pos _).ne' hZ0.ne', log_exp] at this; linarith
  · have := log_le_log hZt hZle
    rw [log_mul (exp_pos _).ne' hZ0.ne', log_exp] at this; linarith

private def tZ (μ : Measure α) (H G : α → ℝ) (t : ℝ) : ℝ := ∫ s, exp (H s + t * G s) ∂μ
private def tM1 (μ : Measure α) (H G : α → ℝ) (t : ℝ) : ℝ := (tZ μ H G t)⁻¹ * ∫ s, exp (H s + t * G s) * G s ∂μ
private def tM2 (μ : Measure α) (H G : α → ℝ) (t : ℝ) : ℝ :=
  (tZ μ H G t)⁻¹ * ∫ s, exp (H s + t * G s) * G s ^ 2 ∂μ - tM1 μ H G t ^ 2

/-- First and second derivatives of `t ↦ log ∫ exp (H + t G) dμ` on `(-1, 1)`. -/
lemma log_exp_tilt_deriv {μ : Measure α} {H G : α → ℝ} {C : ℝ}
    (hH : Measurable H) (hG : Measurable G) (hC : 0 ≤ C) (hGb : ∀ s, |G s| ≤ C)
    (hInt : Integrable (fun s => exp (H s)) μ) (hZ0 : 0 < ∫ s, exp (H s) ∂μ) :
    (∀ t, |tM1 μ H G t| ≤ C ∧ |tM2 μ H G t| ≤ 2 * C ^ 2) ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun u => log (tZ μ H G u)) (tM1 μ H G t) t ∧ HasDerivAt (tM1 μ H G) (tM2 μ H G t) t) := by
  have hB : ∀ t, Integrable (fun s => exp (H s + t * G s)) μ ∧ 0 < tZ μ H G t := fun t =>
    ⟨(log_exp_pert_bounds hH hG hC hGb hInt hZ0 t).1, (log_exp_pert_bounds hH hG hC hGb hInt hZ0 t).2.1⟩
  have hInt1 : ∀ t, Integrable (fun s => exp (H s + t * G s) * G s) μ := fun t =>
    ((hB t).1.const_mul C).mono' (((hH.add (measurable_const.mul hG)).exp).mul hG).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hGb s) (exp_pos _).le)
  have hInt2 : ∀ t, Integrable (fun s => exp (H s + t * G s) * G s ^ 2) μ := fun t =>
    ((hB t).1.const_mul (C ^ 2)).mono' (((hH.add (measurable_const.mul hG)).exp).mul (hG.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (sq_nonneg _), mul_comm (C ^ 2)]
        exact mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le (hGb s)) (exp_pos _).le)
  have hM1b : ∀ t, |tM1 μ H G t| ≤ C := fun t => by
    simp only [tM1]
    rw [abs_mul, abs_of_pos (inv_pos.2 (hB t).2)]
    have h1 : |∫ s, exp (H s + t * G s) * G s ∂μ| ≤ C * tZ μ H G t := by
      calc |∫ s, exp (H s + t * G s) * G s ∂μ|
          ≤ ∫ s, |exp (H s + t * G s) * G s| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ s, C * exp (H s + t * G s) ∂μ :=
            integral_mono (hInt1 t).abs ((hB t).1.const_mul C) fun s => by
              dsimp only; rw [abs_mul, abs_of_pos (exp_pos _), mul_comm C]
              exact mul_le_mul_of_nonneg_left (hGb s) (exp_pos _).le
        _ = C * tZ μ H G t := integral_const_mul C _
    calc (tZ μ H G t)⁻¹ * |∫ s, exp (H s + t * G s) * G s ∂μ| ≤ (tZ μ H G t)⁻¹ * (C * tZ μ H G t) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.2 (hB t).2).le
      _ = C := by field_simp [(hB t).2.ne']
  have hM2b : ∀ t, |tM2 μ H G t| ≤ 2 * C ^ 2 := fun t => by
    have h2 : 0 ≤ (tZ μ H G t)⁻¹ * ∫ s, exp (H s + t * G s) * G s ^ 2 ∂μ :=
      mul_nonneg (inv_pos.2 (hB t).2).le (integral_nonneg fun s => mul_nonneg (exp_pos _).le (sq_nonneg _))
    have h3 : (tZ μ H G t)⁻¹ * ∫ s, exp (H s + t * G s) * G s ^ 2 ∂μ ≤ C ^ 2 := by
      have h4 : ∫ s, exp (H s + t * G s) * G s ^ 2 ∂μ ≤ C ^ 2 * tZ μ H G t := by
        unfold tZ; rw [← integral_const_mul]
        exact integral_mono (hInt2 t) ((hB t).1.const_mul _) fun s => by
          dsimp only; rw [mul_comm (C ^ 2)]
          exact mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le (hGb s)) (exp_pos _).le
      calc (tZ μ H G t)⁻¹ * ∫ s, exp (H s + t * G s) * G s ^ 2 ∂μ ≤ (tZ μ H G t)⁻¹ * (C ^ 2 * tZ μ H G t) :=
            mul_le_mul_of_nonneg_left h4 (inv_pos.2 (hB t).2).le
        _ = C ^ 2 := by field_simp [(hB t).2.ne']
    have h4 : tM1 μ H G t ^ 2 ≤ C ^ 2 := sq_le_sq_of_abs_le (hM1b t)
    have h5 : 0 ≤ tM1 μ H G t ^ 2 := sq_nonneg _
    simp only [tM2]
    rw [abs_le]; constructor <;> linarith
  refine ⟨fun t => ⟨hM1b t, hM2b t⟩, fun t ht => ?_⟩
  have hs : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hZ' : HasDerivAt (tZ μ H G) (∫ s, exp (H s + t * G s) * G s ∂μ) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun u s => exp (H s + u * G s))
      (F' := fun u s => exp (H s + u * G s) * G s) hs
      (Eventually.of_forall fun u => ((hH.add (measurable_const.mul hG)).exp).aestronglyMeasurable)
      (hB t).1 (hInt1 t).aestronglyMeasurable
      (Eventually.of_forall fun s u hu => ?_) (hInt.const_mul (exp C * C))
      (Eventually.of_forall fun s u _ => ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      have hub : u * G s ≤ C := by
        calc u * G s ≤ |u * G s| := le_abs_self _
          _ = |u| * |G s| := abs_mul u (G s)
          _ ≤ 1 * C := mul_le_mul (abs_le.2 ⟨hu.1.le, hu.2.le⟩) (hGb s) (abs_nonneg _) zero_le_one
          _ = C := one_mul C
      calc exp (H s + u * G s) * |G s| = exp (u * G s) * exp (H s) * |G s| := by rw [exp_add]; ring
        _ ≤ exp C * exp (H s) * C := mul_le_mul (mul_le_mul_of_nonneg_right (exp_le_exp.2 hub) (exp_pos _).le)
            (hGb s) (abs_nonneg _) (mul_nonneg (exp_pos _).le (exp_pos _).le)
        _ = exp C * C * exp (H s) := by ring
    · have hd : HasDerivAt (fun u => H s + u * G s) (G s) u := by
        simpa [one_mul] using ((hasDerivAt_id u).mul_const (G s)).const_add (H s)
      exact hd.exp
  have hN' : HasDerivAt (fun u => ∫ s, exp (H s + u * G s) * G s ∂μ)
      (∫ s, exp (H s + t * G s) * G s ^ 2 ∂μ) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u s => exp (H s + u * G s) * G s) (F' := fun u s => exp (H s + u * G s) * G s ^ 2) hs
      (Eventually.of_forall fun u => (hInt1 u).aestronglyMeasurable)
      (hInt1 t) (hInt2 t).aestronglyMeasurable
      (Eventually.of_forall fun s u hu => ?_) (hInt.const_mul (exp C * C ^ 2))
      (Eventually.of_forall fun s u _ => ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (sq_nonneg _)]
      have hub : u * G s ≤ C := by
        calc u * G s ≤ |u * G s| := le_abs_self _
          _ = |u| * |G s| := abs_mul u (G s)
          _ ≤ 1 * C := mul_le_mul (abs_le.2 ⟨hu.1.le, hu.2.le⟩) (hGb s) (abs_nonneg _) zero_le_one
          _ = C := one_mul C
      have hG2 : G s ^ 2 ≤ C ^ 2 := sq_le_sq_of_abs_le (hGb s)
      calc exp (H s + u * G s) * G s ^ 2 = exp (u * G s) * exp (H s) * G s ^ 2 := by rw [exp_add]; ring
        _ ≤ exp C * exp (H s) * C ^ 2 := mul_le_mul (mul_le_mul_of_nonneg_right (exp_le_exp.2 hub) (exp_pos _).le)
            hG2 (sq_nonneg _) (mul_nonneg (exp_pos _).le (exp_pos _).le)
        _ = exp C * C ^ 2 * exp (H s) := by ring
    · have hd : HasDerivAt (fun u => H s + u * G s) (G s) u := by
        simpa [one_mul] using ((hasDerivAt_id u).mul_const (G s)).const_add (H s)
      simpa [sq, mul_assoc] using hd.exp.mul_const (G s)
  refine ⟨?_, ?_⟩
  · have hlog := hZ'.log (hB t).2.ne'
    simpa [tM1, div_eq_inv_mul] using hlog
  · have hq := (hZ'.inv (hB t).2.ne').mul hN'
    refine hq.congr_deriv ?_
    simp only [tM1, tM2, Pi.inv_apply]
    field_simp [(hB t).2.ne']
    ring

end TiltDeriv

/-! ### One recursion step of derivatives -/

section StepDeriv

variable {β : Type*} [MeasurableSpace β]

private def sZ (ν : Measure β) (ζ : ℝ) (X : ℝ → β → ℝ) (t : ℝ) : ℝ := ∫ z, exp (ζ * X t z) ∂ν
private def sX (ν : Measure β) (ζ : ℝ) (X : ℝ → β → ℝ) (t : ℝ) : ℝ := ζ⁻¹ * log (sZ ν ζ X t)
private def sD1 (ν : Measure β) (ζ : ℝ) (X D1 : ℝ → β → ℝ) (t : ℝ) : ℝ :=
  (sZ ν ζ X t)⁻¹ * ∫ z, exp (ζ * X t z) * D1 t z ∂ν
private def sD2 (ν : Measure β) (ζ : ℝ) (X D1 D2 : ℝ → β → ℝ) (t : ℝ) : ℝ :=
  (sZ ν ζ X t)⁻¹ * ∫ z, exp (ζ * X t z) * (D2 t z + ζ * D1 t z ^ 2) ∂ν - ζ * sD1 ν ζ X D1 t ^ 2

/-- One level of `X' = ζ⁻¹ log ∫ exp (ζ X) dν`, propagating first and second derivatives on `(-1, 1)`. -/
lemma step_log_exp_deriv {ν : Measure β} [IsProbabilityMeasure ν] {ζ C K : ℝ}
    (hζ : 0 < ζ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    {X D1 D2 : ℝ → β → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hD1m : ∀ t, Measurable (D1 t)) (hD2m : ∀ t, Measurable (D2 t))
    (hInt0 : Integrable (fun z => exp (ζ * X 0 z)) ν)
    (hLip : ∀ᵐ z ∂ν, ∀ t : ℝ, |X t z - X 0 z| ≤ |t| * C)
    (hDer : ∀ᵐ z ∂ν, ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun u => X u z) (D1 t z) t ∧ HasDerivAt (fun u => D1 u z) (D2 t z) t ∧
      |D1 t z| ≤ C ∧ |D2 t z| ≤ K) :
    (∀ t : ℝ, Integrable (fun z => exp (ζ * X t z)) ν ∧ 0 < sZ ν ζ X t ∧ |sX ν ζ X t - sX ν ζ X 0| ≤ |t| * C) ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (sX ν ζ X) (sD1 ν ζ X D1 t) t ∧ HasDerivAt (sD1 ν ζ X D1) (sD2 ν ζ X D1 D2 t) t ∧
      |sD1 ν ζ X D1 t| ≤ C ∧ |sD2 ν ζ X D1 D2 t| ≤ K + 2 * ζ * C ^ 2) := by
  have hZ0 : 0 < sZ ν ζ X 0 := integral_exp_pos hInt0
  have hB : ∀ t : ℝ, Integrable (fun z => exp (ζ * X t z)) ν ∧ 0 < sZ ν ζ X t ∧ |sX ν ζ X t - sX ν ζ X 0| ≤ |t| * C := by
    intro t
    have hle : ∀ᵐ z ∂ν, exp (ζ * X t z) ≤ exp (ζ * (|t| * C)) * exp (ζ * X 0 z) := by
      filter_upwards [hLip] with z hz
      rw [← exp_add]; refine exp_le_exp.2 ?_
      have := (abs_le.1 (hz t)).2; nlinarith
    have hge : ∀ᵐ z ∂ν, exp (-(ζ * (|t| * C))) * exp (ζ * X 0 z) ≤ exp (ζ * X t z) := by
      filter_upwards [hLip] with z hz
      rw [← exp_add]; refine exp_le_exp.2 ?_
      have := (abs_le.1 (hz t)).1; nlinarith
    have hi : Integrable (fun z => exp (ζ * X t z)) ν :=
      (hInt0.const_mul (exp (ζ * (|t| * C)))).mono' (measurable_const.mul (hXm t)).exp.aestronglyMeasurable
        (hle.mono fun z hz => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hz)
    have hZge : exp (-(ζ * (|t| * C))) * sZ ν ζ X 0 ≤ sZ ν ζ X t := by
      unfold sZ; rw [← integral_const_mul]; exact integral_mono_ae (hInt0.const_mul _) hi hge
    have hZle : sZ ν ζ X t ≤ exp (ζ * (|t| * C)) * sZ ν ζ X 0 := by
      unfold sZ; rw [← integral_const_mul]; exact integral_mono_ae hi (hInt0.const_mul _) hle
    have hZt : 0 < sZ ν ζ X t := lt_of_lt_of_le (mul_pos (exp_pos _) hZ0) hZge
    refine ⟨hi, hZt, ?_⟩
    have h1 := log_le_log (mul_pos (exp_pos _) hZ0) hZge
    have h2 := log_le_log hZt hZle
    rw [log_mul (exp_pos _).ne' hZ0.ne', log_exp] at h1 h2
    simp only [sX, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hζ)]
    rw [inv_mul_le_iff₀ hζ, abs_le]
    constructor <;> linarith
  refine ⟨hB, fun t ht => ?_⟩
  have hs : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hInt1 : ∀ u ∈ Ioo (-1 : ℝ) 1, Integrable (fun z => exp (ζ * X u z) * D1 u z) ν := fun u hu =>
    ((hB u).1.const_mul C).mono' ((measurable_const.mul (hXm u)).exp.mul (hD1m u)).aestronglyMeasurable
      (hDer.mono fun z hz => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hz u hu).2.2.1 (exp_pos _).le)
  have hInt2 : ∀ u ∈ Ioo (-1 : ℝ) 1, Integrable (fun z => exp (ζ * X u z) * (D2 u z + ζ * D1 u z ^ 2)) ν := fun u hu =>
    ((hB u).1.const_mul (K + ζ * C ^ 2)).mono'
      ((measurable_const.mul (hXm u)).exp.mul ((hD2m u).add (measurable_const.mul ((hD1m u).pow_const 2)))).aestronglyMeasurable
      (hDer.mono fun z hz => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm (K + ζ * C ^ 2)]
        have h1 := (hz u hu).2.2.1
        have h2 := (hz u hu).2.2.2
        have h3 : |D2 u z + ζ * D1 u z ^ 2| ≤ K + ζ * C ^ 2 := by
          refine (abs_add_le _ _).trans (add_le_add h2 ?_)
          rw [abs_mul, abs_of_pos hζ, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le h1) hζ.le
        exact mul_le_mul_of_nonneg_left h3 (exp_pos _).le)
  have hZ' : HasDerivAt (sZ ν ζ X) (∫ z, exp (ζ * X t z) * (ζ * D1 t z) ∂ν) t := by
    have hm' : AEStronglyMeasurable (fun z => exp (ζ * X t z) * (ζ * D1 t z)) ν :=
      ((measurable_const.mul (hXm t)).exp.mul (measurable_const.mul (hD1m t))).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun u z => exp (ζ * X u z))
      (F' := fun u z => exp (ζ * X u z) * (ζ * D1 u z)) hs
      (Eventually.of_forall fun u => (measurable_const.mul (hXm u)).exp.aestronglyMeasurable)
      (hB t).1 hm' ?_ (hInt0.const_mul (ζ * exp (ζ * C) * C)) ?_).2
    · filter_upwards [hLip, hDer] with z hzL hzD u hu
      have hu1 : |u| ≤ 1 := abs_le.2 ⟨hu.1.le, hu.2.le⟩
      have hXu : ζ * X u z ≤ ζ * X 0 z + ζ * C := by
        have := (abs_le.1 (hzL u)).2
        nlinarith [mul_le_mul_of_nonneg_right hu1 hC]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hζ]
      calc exp (ζ * X u z) * (ζ * |D1 u z|)
          ≤ (exp (ζ * X 0 z) * exp (ζ * C)) * (ζ * C) := by
            rw [← exp_add]
            exact mul_le_mul (exp_le_exp.2 hXu) (mul_le_mul_of_nonneg_left (hzD u hu).2.2.1 hζ.le)
              (mul_nonneg hζ.le (abs_nonneg _)) (exp_pos _).le
        _ = ζ * exp (ζ * C) * C * exp (ζ * X 0 z) := by ring
    · filter_upwards [hDer] with z hzD u hu
      exact ((hzD u hu).1.const_mul ζ).exp
  have hN' : HasDerivAt (fun u => ∫ z, exp (ζ * X u z) * D1 u z ∂ν)
      (∫ z, exp (ζ * X t z) * (D2 t z + ζ * D1 t z ^ 2) ∂ν) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u z => exp (ζ * X u z) * D1 u z)
      (F' := fun u z => exp (ζ * X u z) * (D2 u z + ζ * D1 u z ^ 2)) hs
      (eventually_of_mem hs fun u hu => (hInt1 u hu).aestronglyMeasurable)
      (hInt1 t ht) (hInt2 t ht).aestronglyMeasurable
      ?_ (hInt0.const_mul (exp (ζ * C) * (K + ζ * C ^ 2))) ?_).2
    · filter_upwards [hLip, hDer] with z hzL hzD u hu
      have hu1 : |u| ≤ 1 := abs_le.2 ⟨hu.1.le, hu.2.le⟩
      have hXu : ζ * X u z ≤ ζ * X 0 z + ζ * C := by
        have := (abs_le.1 (hzL u)).2
        nlinarith [mul_le_mul_of_nonneg_right hu1 hC]
      have h1 := (hzD u hu).2.2.1
      have h2 := (hzD u hu).2.2.2
      have h3 : |D2 u z + ζ * D1 u z ^ 2| ≤ K + ζ * C ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add h2 ?_)
        rw [abs_mul, abs_of_pos hζ, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le h1) hζ.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      calc exp (ζ * X u z) * |D2 u z + ζ * D1 u z ^ 2|
          ≤ (exp (ζ * X 0 z) * exp (ζ * C)) * (K + ζ * C ^ 2) := by
            rw [← exp_add]
            exact mul_le_mul (exp_le_exp.2 hXu) h3 (abs_nonneg _) (exp_pos _).le
        _ = exp (ζ * C) * (K + ζ * C ^ 2) * exp (ζ * X 0 z) := by ring
    · filter_upwards [hDer] with z hzD u hu
      have hd1 := ((hzD u hu).1.const_mul ζ).exp
      have hd2 := (hzD u hu).2.1
      have hm := hd1.mul hd2
      refine hm.congr_deriv ?_; ring
  have hD1b : |sD1 ν ζ X D1 t| ≤ C := by
    simp only [sD1]
    rw [abs_mul, abs_of_pos (inv_pos.2 (hB t).2.1)]
    have h1 : |∫ z, exp (ζ * X t z) * D1 t z ∂ν| ≤ C * sZ ν ζ X t := by
      calc |∫ z, exp (ζ * X t z) * D1 t z ∂ν|
          ≤ ∫ z, |exp (ζ * X t z) * D1 t z| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ z, C * exp (ζ * X t z) ∂ν :=
            integral_mono_ae (hInt1 t ht).abs ((hB t).1.const_mul C) (hDer.mono fun z hz => by
              dsimp only; rw [abs_mul, abs_of_pos (exp_pos _), mul_comm C]
              exact mul_le_mul_of_nonneg_left (hz t ht).2.2.1 (exp_pos _).le)
        _ = C * sZ ν ζ X t := integral_const_mul C _
    calc (sZ ν ζ X t)⁻¹ * |∫ z, exp (ζ * X t z) * D1 t z ∂ν| ≤ (sZ ν ζ X t)⁻¹ * (C * sZ ν ζ X t) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.2 (hB t).2.1).le
      _ = C := by field_simp [(hB t).2.1.ne']
  have hD2b : |sD2 ν ζ X D1 D2 t| ≤ K + 2 * ζ * C ^ 2 := by
    have h1 : |(sZ ν ζ X t)⁻¹ * ∫ z, exp (ζ * X t z) * (D2 t z + ζ * D1 t z ^ 2) ∂ν| ≤ K + ζ * C ^ 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 (hB t).2.1)]
      have h2 : |∫ z, exp (ζ * X t z) * (D2 t z + ζ * D1 t z ^ 2) ∂ν| ≤ (K + ζ * C ^ 2) * sZ ν ζ X t := by
        calc |∫ z, exp (ζ * X t z) * (D2 t z + ζ * D1 t z ^ 2) ∂ν|
            ≤ ∫ z, |exp (ζ * X t z) * (D2 t z + ζ * D1 t z ^ 2)| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ z, (K + ζ * C ^ 2) * exp (ζ * X t z) ∂ν :=
              integral_mono_ae (hInt2 t ht).abs ((hB t).1.const_mul _) (hDer.mono fun z hz => by
                dsimp only; rw [abs_mul, abs_of_pos (exp_pos _), mul_comm (K + ζ * C ^ 2)]
                have h1' := (hz t ht).2.2.1
                have h2' := (hz t ht).2.2.2
                have h3 : |D2 t z + ζ * D1 t z ^ 2| ≤ K + ζ * C ^ 2 := by
                  refine (abs_add_le _ _).trans (add_le_add h2' ?_)
                  rw [abs_mul, abs_of_pos hζ, abs_of_nonneg (sq_nonneg _)]
                  exact mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le h1') hζ.le
                exact mul_le_mul_of_nonneg_left h3 (exp_pos _).le)
          _ = (K + ζ * C ^ 2) * sZ ν ζ X t := integral_const_mul _ _
      calc (sZ ν ζ X t)⁻¹ * |∫ z, exp (ζ * X t z) * (D2 t z + ζ * D1 t z ^ 2) ∂ν|
          ≤ (sZ ν ζ X t)⁻¹ * ((K + ζ * C ^ 2) * sZ ν ζ X t) := mul_le_mul_of_nonneg_left h2 (inv_pos.2 (hB t).2.1).le
        _ = K + ζ * C ^ 2 := by field_simp [(hB t).2.1.ne']
    have h2 : |ζ * sD1 ν ζ X D1 t ^ 2| ≤ ζ * C ^ 2 := by
      rw [abs_mul, abs_of_pos hζ, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le hD1b) hζ.le
    calc |sD2 ν ζ X D1 D2 t|
        ≤ |(sZ ν ζ X t)⁻¹ * ∫ z, exp (ζ * X t z) * (D2 t z + ζ * D1 t z ^ 2) ∂ν| + |ζ * sD1 ν ζ X D1 t ^ 2| := abs_sub _ _
      _ ≤ (K + ζ * C ^ 2) + ζ * C ^ 2 := add_le_add h1 h2
      _ = K + 2 * ζ * C ^ 2 := by ring
  have hZeq : ∫ z, exp (ζ * X t z) * (ζ * D1 t z) ∂ν = ζ * ∫ z, exp (ζ * X t z) * D1 t z ∂ν := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  refine ⟨?_, ?_, hD1b, hD2b⟩
  · have hlog := (hZ'.log (hB t).2.1.ne').const_mul ζ⁻¹
    refine hlog.congr_deriv ?_
    rw [hZeq]; simp only [sD1]; field_simp [hζ.ne', (hB t).2.1.ne']
  · have hq := (hZ'.inv (hB t).2.1.ne').mul hN'
    show HasDerivAt (fun u => (sZ ν ζ X u)⁻¹ * ∫ z, exp (ζ * X u z) * D1 u z ∂ν) (sD2 ν ζ X D1 D2 t) t
    refine hq.congr_deriv ?_
    rw [hZeq]; simp only [sD1, sD2, Pi.inv_apply]; field_simp [(hB t).2.1.ne']; ring

end StepDeriv

/-! ### Derivatives along the cascade recursion -/

section RecDerGen

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} [Grid r]

/-- Perturbed exponent `H_t(ω, s) = H(ω, s) + t * G(ω, s)`. -/
def Hpert (H G : Branch M r → S → ℝ) (t : ℝ) (ω : Branch M r) (s : S) : ℝ := H ω s + t * G ω s

/-- Recursive first derivative `D1_m(t, ω) = ∂_t X_{r-m}(t, ω)`. -/
def D1rec (P : ℕ → Measure M) (π₀ : Measure S) (H G : Branch M r → S → ℝ) (t : ℝ) : ℕ → Branch M r → ℝ
  | 0 => fun ω => (∫ s, exp (Hpert H G t ω s) ∂π₀)⁻¹ * ∫ s, exp (Hpert H G t ω s) * G ω s ∂π₀
  | m + 1 => fun ω =>
      let j : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      let ζ := gridZ r (r - m)
      (∫ z, exp (ζ * Xrec P (lfE π₀ (Hpert H G t)) m (Function.update ω j z)) ∂P (r - m))⁻¹ *
        ∫ z, exp (ζ * Xrec P (lfE π₀ (Hpert H G t)) m (Function.update ω j z)) *
          D1rec P π₀ H G t m (Function.update ω j z) ∂P (r - m)

/-- Recursive second derivative `D2_m(t, ω) = ∂_t^2 X_{r-m}(t, ω)`. -/
def D2rec (P : ℕ → Measure M) (π₀ : Measure S) (H G : Branch M r → S → ℝ) (t : ℝ) : ℕ → Branch M r → ℝ
  | 0 => fun ω =>
      (∫ s, exp (Hpert H G t ω s) ∂π₀)⁻¹ * ∫ s, exp (Hpert H G t ω s) * G ω s ^ 2 ∂π₀ -
        D1rec P π₀ H G t 0 ω ^ 2
  | m + 1 => fun ω =>
      let j : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      let ζ := gridZ r (r - m)
      (∫ z, exp (ζ * Xrec P (lfE π₀ (Hpert H G t)) m (Function.update ω j z)) ∂P (r - m))⁻¹ *
        ∫ z, exp (ζ * Xrec P (lfE π₀ (Hpert H G t)) m (Function.update ω j z)) *
          (D2rec P π₀ H G t m (Function.update ω j z) + ζ * D1rec P π₀ H G t m (Function.update ω j z) ^ 2)
          ∂P (r - m) -
        ζ * D1rec P π₀ H G t (m + 1) ω ^ 2

lemma measurable_Hpert {H G : Branch M r → S → ℝ} (hH : Measurable (Function.uncurry H))
    (hG : Measurable (Function.uncurry G)) (t : ℝ) : Measurable (Function.uncurry (Hpert H G t)) :=
  hH.add (measurable_const.mul hG)

lemma measurable_lfE (π₀ : Measure S) [SFinite π₀] {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) : Measurable (lfE π₀ H) :=
  (hH.exp.stronglyMeasurable.integral_prod_right').measurable.log

lemma measurable_update_prod (j : Fin (r + 1)) :
    Measurable fun q : Branch M r × M => Function.update q.1 j q.2 := by
  classical
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = j
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply i).comp measurable_fst

lemma measurable_Xrec (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] {L : Branch M r → ℝ}
    (hL : Measurable L) : ∀ m, Measurable (Xrec P L m)
  | 0 => hL
  | m + 1 => by
      have hm := measurable_Xrec P hL m
      have hj : Measurable fun q : Branch M r × M =>
          exp (gridZ r (r - m) * Xrec P L m (Function.update q.1 ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ q.2)) :=
        (measurable_const.mul (hm.comp (measurable_update_prod _))).exp
      exact measurable_const.mul (hj.stronglyMeasurable.integral_prod_right').measurable.log

lemma measurable_D1rec (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S) [SFinite π₀]
    {H G : Branch M r → S → ℝ} (hH : Measurable (Function.uncurry H)) (hG : Measurable (Function.uncurry G)) (t : ℝ) :
    ∀ m, Measurable (D1rec P π₀ H G t m)
  | 0 => by
      have hHt := measurable_Hpert hH hG t
      exact (hHt.exp.stronglyMeasurable.integral_prod_right').measurable.inv.mul
        ((hHt.exp.mul hG).stronglyMeasurable.integral_prod_right').measurable
  | m + 1 => by
      have hX := measurable_Xrec P (measurable_lfE π₀ (measurable_Hpert hH hG t)) m
      have hD := measurable_D1rec P π₀ hH hG t m
      have hupd := measurable_update_prod (M := M) (r := r) ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      have he : Measurable fun q : Branch M r × M =>
          exp (gridZ r (r - m) * Xrec P (lfE π₀ (Hpert H G t)) m (Function.update q.1 ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ q.2)) :=
        (measurable_const.mul (hX.comp hupd)).exp
      exact (he.stronglyMeasurable.integral_prod_right').measurable.inv.mul
        ((he.mul (hD.comp hupd)).stronglyMeasurable.integral_prod_right').measurable

lemma measurable_D2rec (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S) [SFinite π₀]
    {H G : Branch M r → S → ℝ} (hH : Measurable (Function.uncurry H)) (hG : Measurable (Function.uncurry G)) (t : ℝ) :
    ∀ m, Measurable (D2rec P π₀ H G t m)
  | 0 => by
      have hHt := measurable_Hpert hH hG t
      have hD1 := measurable_D1rec P π₀ hH hG t 0
      exact ((hHt.exp.stronglyMeasurable.integral_prod_right').measurable.inv.mul
        ((hHt.exp.mul (hG.pow_const 2)).stronglyMeasurable.integral_prod_right').measurable).sub (hD1.pow_const 2)
  | m + 1 => by
      have hX := measurable_Xrec P (measurable_lfE π₀ (measurable_Hpert hH hG t)) m
      have hD1 := measurable_D1rec P π₀ hH hG t m
      have hD1' := measurable_D1rec P π₀ hH hG t (m + 1)
      have hD2 := measurable_D2rec P π₀ hH hG t m
      have hupd := measurable_update_prod (M := M) (r := r) ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      have he : Measurable fun q : Branch M r × M =>
          exp (gridZ r (r - m) * Xrec P (lfE π₀ (Hpert H G t)) m (Function.update q.1 ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ q.2)) :=
        (measurable_const.mul (hX.comp hupd)).exp
      exact ((he.stronglyMeasurable.integral_prod_right').measurable.inv.mul
        ((he.mul ((hD2.comp hupd).add (measurable_const.mul ((hD1.comp hupd).pow_const 2)))).stronglyMeasurable.integral_prod_right').measurable).sub
        (measurable_const.mul (hD1'.pow_const 2))

/-- Induction on `m ≤ r`: perturbation bounds and first/second derivatives of `Xrec`. -/
theorem xrec_deriv12 (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S)
    [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H G : Branch M r → S → ℝ} {C : ℝ}
    (hH : Measurable (Function.uncurry H)) (hG : Measurable (Function.uncurry G))
    (hC : 0 ≤ C) (hGb : ∀ ω s, |G ω s| ≤ C) (hfin : RecFin P π₀ H) :
    ∀ m ≤ r, ∀ᵐ ω ∂brLaw P r,
      (∀ t : ℝ, |Xrec P (lfE π₀ (Hpert H G t)) m ω - Xrec P (lfE π₀ H) m ω| ≤ |t| * C) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun u => Xrec P (lfE π₀ (Hpert H G u)) m ω) (D1rec P π₀ H G t m ω) t ∧
        HasDerivAt (fun u => D1rec P π₀ H G u m ω) (D2rec P π₀ H G t m ω) t ∧
        |D1rec P π₀ H G t m ω| ≤ C ∧
        |D2rec P π₀ H G t m ω| ≤ 2 * ((m : ℝ) + 1) * C ^ 2)
  | 0, _ => by
      have : NeZero π₀ := ⟨hπ₀⟩
      filter_upwards [hfin.leaf] with ω hω
      have hHω : Measurable (H ω) := hH.comp (f := fun s : S => (ω, s)) (measurable_const.prodMk measurable_id)
      have hGω : Measurable (G ω) := hG.comp (f := fun s : S => (ω, s)) (measurable_const.prodMk measurable_id)
      have hZ0 : 0 < ∫ s, exp (H ω s) ∂π₀ := integral_exp_pos hω
      have hD := log_exp_tilt_deriv hHω hGω hC (hGb ω) hω hZ0
      refine ⟨fun t => (log_exp_pert_bounds hHω hGω hC (hGb ω) hω hZ0 t).2.2, fun t ht => ?_⟩
      refine ⟨(hD.2 t ht).1, (hD.2 t ht).2, (hD.1 t).1, ?_⟩
      have h2 := (hD.1 t).2
      simpa only [Nat.cast_zero, zero_add, mul_one, D2rec, D1rec, tM2, tM1, tZ, Hpert] using h2
  | m + 1, hm => by
      have hm' : m < r := hm
      set k : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      set ζ := gridZ r (r - m)
      have hζ : 0 < ζ := zt_pos' (by omega)
      have hζ1 : ζ ≤ 1 := by
        exact (gridZ_lt_one r (Nat.sub_le r m)).le
      have ih := ae_update P (xrec_deriv12 P π₀ hπ₀ hH hG hC hGb hfin m hm'.le) k
      filter_upwards [ih, hfin.step m hm'] with ω hω hstep
      have hupd : Measurable (Function.update ω k) :=
        (measurable_update_prod k).comp (measurable_const.prodMk measurable_id)
      have hX0 : ∀ z, Xrec P (lfE π₀ (Hpert H G 0)) m (Function.update ω k z) =
          Xrec P (lfE π₀ H) m (Function.update ω k z) := fun z => by
        congr 1; funext ω'; simp [lfE, Hpert]
      have hInt0 : Integrable (fun z => exp (ζ * Xrec P (lfE π₀ (Hpert H G 0)) m (Function.update ω k z))) (P (r - m)) := by
        simpa only [hX0] using hstep
      have hS := step_log_exp_deriv (ν := P (r - m)) hζ hC (by positivity : 0 ≤ 2 * ((m : ℝ) + 1) * C ^ 2)
        (X := fun t z => Xrec P (lfE π₀ (Hpert H G t)) m (Function.update ω k z))
        (D1 := fun t z => D1rec P π₀ H G t m (Function.update ω k z))
        (D2 := fun t z => D2rec P π₀ H G t m (Function.update ω k z))
        (fun t => (measurable_Xrec P (measurable_lfE π₀ (measurable_Hpert hH hG t)) m).comp hupd)
        (fun t => (measurable_D1rec P π₀ hH hG t m).comp hupd)
        (fun t => (measurable_D2rec P π₀ hH hG t m).comp hupd)
        hInt0
        (hω.mono fun z hz t => by rw [hX0 z]; exact hz.1 t)
        (hω.mono fun z hz t ht => hz.2 t ht)
      have hX0' : Xrec P (lfE π₀ (Hpert H G 0)) (m + 1) ω = Xrec P (lfE π₀ H) (m + 1) ω := by
        congr 1; funext ω'; simp [lfE, Hpert]
      refine ⟨fun t => ?_, fun t ht => ?_⟩
      · rw [← hX0']; exact (hS.1 t).2.2
      · obtain ⟨hd1, hd2, hb1, hb2⟩ := hS.2 t ht
        refine ⟨hd1, hd2, hb1, hb2.trans ?_⟩
        have : 2 * ζ * C ^ 2 ≤ 2 * C ^ 2 := by nlinarith [sq_nonneg C]
        push_cast; linarith

/-- Perturbed `RecFin` holds for every `t : ℝ`. -/
lemma recFin_pert (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S)
    [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H G : Branch M r → S → ℝ} {C : ℝ}
    (hH : Measurable (Function.uncurry H)) (hG : Measurable (Function.uncurry G))
    (hC : 0 ≤ C) (hGb : ∀ ω s, |G ω s| ≤ C) (hfin : RecFin P π₀ H) (t : ℝ) :
    RecFin P π₀ (Hpert H G t) := by
  have : NeZero π₀ := ⟨hπ₀⟩
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  refine ⟨?_, fun m hm => ?_, ?_⟩
  · filter_upwards [hfin.leaf] with ω hω
    exact (log_exp_pert_bounds (hH.comp (f := fun s : S => (ω, s)) (measurable_const.prodMk measurable_id))
      (hG.comp (f := fun s : S => (ω, s)) (measurable_const.prodMk measurable_id)) hC (hGb ω) hω
      (integral_exp_pos hω) t).1
  · set k : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
    set ζ := gridZ r (r - m)
    have hζ : 0 < ζ := zt_pos' (by omega)
    have ih := ae_update P (xrec_deriv12 P π₀ hπ₀ hH hG hC hGb hfin m hm.le) k
    filter_upwards [ih, hfin.step m hm] with ω hω hstep
    have hupd : Measurable (Function.update ω k) :=
      (measurable_update_prod k).comp (measurable_const.prodMk measurable_id)
    refine (hstep.const_mul (exp (ζ * (|t| * C)))).mono'
      (measurable_const.mul ((measurable_Xrec P (measurable_lfE π₀ (measurable_Hpert hH hG t)) m).comp hupd)).exp.aestronglyMeasurable
      (hω.mono fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
    refine exp_le_exp.2 ?_
    have := (abs_le.1 (hz.1 t)).2; nlinarith
  · have hxr := xrec_deriv12 P π₀ hπ₀ hH hG hC hGb hfin r le_rfl
    have hsub : Integrable (fun ω => Xrec P (lfE π₀ (Hpert H G t)) r ω - Xrec P (lfE π₀ H) r ω) (brLaw P r) :=
      (integrable_const (|t| * C)).mono'
        ((measurable_Xrec P (measurable_lfE π₀ (measurable_Hpert hH hG t)) r).sub
          (measurable_Xrec P (measurable_lfE π₀ hH) r)).aestronglyMeasurable
        (hxr.mono fun ω hω => by rw [Real.norm_eq_abs]; exact hω.1 t)
    exact (hsub.add hfin.root).congr (Eventually.of_forall fun ω => by simp)

/-- First and second derivatives of `t ↦ casc P (lfE π₀ (Hpert H G t))` on `(-1, 1)`. -/
theorem casc_deriv12 (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S)
    [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H G : Branch M r → S → ℝ} {C : ℝ}
    (hH : Measurable (Function.uncurry H)) (hG : Measurable (Function.uncurry G))
    (hC : 0 ≤ C) (hGb : ∀ ω s, |G ω s| ≤ C) (hfin : RecFin P π₀ H)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u => casc P (lfE π₀ (Hpert H G u))) (∫ ω, D1rec P π₀ H G t r ω ∂brLaw P r) t ∧
    HasDerivAt (fun u => ∫ ω, D1rec P π₀ H G u r ω ∂brLaw P r) (∫ ω, D2rec P π₀ H G t r ω ∂brLaw P r) t := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have hs : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hxr := xrec_deriv12 P π₀ hπ₀ hH hG hC hGb hfin r le_rfl
  have hD1_int : ∀ u ∈ Ioo (-1 : ℝ) 1, Integrable (D1rec P π₀ H G u r) (brLaw P r) := fun u hu =>
    (integrable_const C).mono' (measurable_D1rec P π₀ hH hG u r).aestronglyMeasurable
      (hxr.mono fun ω hω => by rw [Real.norm_eq_abs]; exact (hω.2 u hu).2.2.1)
  refine ⟨?_, ?_⟩
  · exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Eventually.of_forall fun u => (measurable_Xrec P (measurable_lfE π₀ (measurable_Hpert hH hG u)) r).aestronglyMeasurable)
      (recFin_pert P π₀ hπ₀ hH hG hC hGb hfin t).root
      (measurable_D1rec P π₀ hH hG t r).aestronglyMeasurable
      (hxr.mono fun ω hω u hu => by rw [Real.norm_eq_abs]; exact (hω.2 u hu).2.2.1)
      (integrable_const C)
      (hxr.mono fun ω hω u hu => (hω.2 u hu).1)).2
  · exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (eventually_of_mem hs fun u hu => (hD1_int u hu).aestronglyMeasurable)
      (hD1_int t ht)
      (measurable_D2rec P π₀ hH hG t r).aestronglyMeasurable
      (hxr.mono fun ω hω u hu => by rw [Real.norm_eq_abs]; exact (hω.2 u hu).2.2.2)
      (integrable_const (2 * ((r : ℝ) + 1) * C ^ 2))
      (hxr.mono fun ω hω u hu => (hω.2 u hu).2.1)).2

end RecDerGen

/-! ### Derivatives on the genuine cascade side -/

section GenDer

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} [Grid r]

/-- First derivative integrand `⟨G⟩_{H_t}` on the genuine cascade. -/
def G1gen (π₀ : Measure S) (H G : Branch M r → S → ℝ) (t : ℝ) (x : (List ℕ → ℝ) × (List ℕ → M)) : ℝ :=
  ∫ c, G (br x.2 c.1) c.2 ∂gibbsT π₀ (Hpert H G t) x

/-- Second derivative integrand `⟨G²⟩_{H_t} - ⟨G⟩_{H_t}²` on the genuine cascade. -/
def G2gen (π₀ : Measure S) (H G : Branch M r → S → ℝ) (t : ℝ) (x : (List ℕ → ℝ) × (List ℕ → M)) : ℝ :=
  (∫ c, G (br x.2 c.1) c.2 ^ 2 ∂gibbsT π₀ (Hpert H G t) x) - G1gen π₀ H G t x ^ 2

/-- For `treeLaw P`-a.e. `x`, `exp (H (br x.2 c.1) c.2)` is `treeMeas`-integrable with positive integral,
`treeMeas r x.1 π₀` is a finite measure, and `logZT π₀ H` is integrable on `treeLaw P`. -/
lemma treeMeas_good_ae (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) :
    Integrable (logZT π₀ H) (treeLaw P) ∧
    ∀ᵐ x ∂treeLaw P,
      Integrable (fun c : Leaf r × S => exp (H (br x.2 c.1) c.2)) (treeMeas r x.1 π₀) ∧
      0 < ∫ c : Leaf r × S, exp (H (br x.2 c.1) c.2) ∂treeMeas r x.1 π₀ ∧
      IsFiniteMeasure (treeMeas r x.1 π₀) := by
  set zs := zsList r
  have hzs : ∀ ζ ∈ zs, ζ ∈ Ioo (0 : ℝ) 1 := zsList_mem
  have N := normOK zs hzs (zsList_pw r)
  set Y : (ℕ → M) → ℝ≥0∞ := fun ν => Y0H π₀ H (toB ν)
  have hY0 : Measurable (Y0H π₀ H) := (ENNReal.measurable_ofReal.comp hH.exp).lintegral_prod_right'
  have htoB : Measurable (toB : (ℕ → M) → Branch M r) := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hY : Measurable Y := hY0.comp htoB
  have hYRm : Measurable (YR zs P Y) := measurable_YR0 zs P hY
  have hYR : ∀ ω : Branch M r, YR zs P Y (ω 0) = XE P (Y0H π₀ H) r ω := fun ω => by
    have := YR_eq_XE P (Y0H π₀ H) r le_rfl ω
    simp only [Nat.sub_self, zero_add, add_zero, preB_zero, extB_zero] at this
    exact this
  have hroot : ∀ᵐ ω ∂brLaw P r, YR zs P Y (ω 0) = ENNReal.ofReal (exp (Xrec P (lfE π₀ H) r fun _ => ω 0)) := by
    filter_upwards [XE_eq_exp P π₀ hπ₀ H hfin r le_rfl] with ω h
    rw [hYR ω, h, xrec_root_eq]
  have h0 : ∀ᵐ z ∂P 0, 0 < YR zs P Y z ∧ YR zs P Y z < ⊤ := by
    have h1 := ae_update P hroot 0
    have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
    obtain ⟨ω, hω⟩ := h1.exists
    filter_upwards [hω] with z hz
    simp only [Function.update_self] at hz
    rw [hz]; exact ⟨ENNReal.ofReal_pos.2 (exp_pos _), ENNReal.ofReal_lt_top⟩
  have hgm : Measurable fun z => log (YR zs P Y z).toReal := hYRm.ennreal_toReal.log
  have hmap : (brLaw P r).map (fun ω => ω 0) = P 0 := brLaw_map_eval P 0
  have hl : Integrable (fun z => log (YR zs P Y z).toReal) (P 0) := by
    rw [← hmap, integrable_map_measure hgm.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable]
    refine hfin.root.congr ?_
    filter_upwards [hroot] with ω h
    simp only [Function.comp_apply]
    rw [xrec_root_eq, h, ENNReal.toReal_ofReal (exp_pos _).le, log_exp]
  obtain ⟨hAi, _⟩ := A_log zs P hY hzs N h0 hl
  have hApos : ∀ᵐ x ∂treeL P, TS zs Y x.1 x.2 ∈ Set.Ioo (0 : ℝ≥0∞) ⊤ := by
    refine ae_of_map_eq (measurable_TS0 zs hY)
      ((hYRm.comp measurable_fst).mul ((measurable_UT zs).comp measurable_snd))
      (A_law zs P hY hzs) measurableSet_Ioo ?_
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := P 0) (ν := expL)).ae h0
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := P 0) (ν := expL)).ae (N.pos.and N.fin)
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨ENNReal.mul_pos hq1.1.ne' hq2.1.ne', ENNReal.mul_lt_top hq1.2 hq2.2⟩
  have hepos : ∀ᵐ x ∂treeL P, ∀ u, 0 < x.1 u :=
    (Measure.quasiMeasurePreserving_fst (μ := expL) (ν := markL P)).ae expL_pos
  have hU := (Measure.quasiMeasurePreserving_fst (μ := expL) (ν := markL P)).ae (N.pos.and N.fin)
  have hdec : ∀ᵐ x ∂treeL P, logZT π₀ H x = log (TS zs Y x.1 x.2).toReal - log (UT zs x.1).toReal := by
    filter_upwards [hApos, hepos, hU] with x hA he hU
    exact logZT_eq π₀ H hH (fun u => (he u).le) x.2 hU.1 hU.2 hA.1 hA.2
  have hlogInt : Integrable (logZT π₀ H) (treeLaw P) :=
    (hAi.sub (N.log.comp_fst _)).congr (hdec.mono fun _ h => h.symm)
  refine ⟨hlogInt, ?_⟩
  filter_upwards [hApos, hepos, hU] with x hA he hU
  have he0 : ∀ u, 0 ≤ x.1 u := fun u => (he u).le
  have hAsum : ∑' γ : Leaf r, ENNReal.ofReal (rawW x.1 γ) * Y0H π₀ H (br x.2 γ) = TS zs Y x.1 x.2 :=
    leafSum_eq_TS (gridZ r) r 1 he0 Y x.2
  have hUsum : ∑' γ : Leaf r, ENNReal.ofReal (rawW x.1 γ) = UT zs x.1 := by
    have h1 := leafSum_eq_TS (gridZ r) r 1 he0 (fun _ => (1 : ℝ≥0∞)) x.2
    simp only [mul_one] at h1
    exact h1.trans (TS_const_type _ 1 x.1 x.2 _)
  have hreal : ∑' γ : Leaf r, rawW x.1 γ = (UT zs x.1).toReal := by
    rw [← hUsum, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun γ => (ENNReal.toReal_ofReal (rawG_nonneg (gridZ r) 1 he0 γ)).symm
  have hUr : 0 < (UT zs x.1).toReal := ENNReal.toReal_pos hU.1.ne' hU.2.ne
  have hv : ∀ γ : Leaf r, ENNReal.ofReal (rpcW x.1 γ) = ENNReal.ofReal (rawW x.1 γ) / UT zs x.1 := fun γ => by
    rw [rpcW, hreal, ENNReal.ofReal_div_of_pos hUr, ENNReal.ofReal_toReal hU.2.ne]
  have hm : Measurable fun c : Leaf r × S => exp (H (br x.2 c.1) c.2) :=
    measurable_leafProd fun γ => (hH.comp (f := fun s : S => (br x.2 γ, s)) (measurable_const.prodMk measurable_id)).exp
  have hlint : ∫⁻ c, ENNReal.ofReal (exp (H (br x.2 c.1) c.2)) ∂treeMeas r x.1 π₀ =
      TS zs Y x.1 x.2 / UT zs x.1 := by
    rw [lintegral_treeMeas x.1 π₀ fun γ =>
      (hH.comp (f := fun s : S => (br x.2 γ, s)) (measurable_const.prodMk measurable_id)).exp.ennreal_ofReal]
    rw [← hAsum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun γ => ?_
    rw [hv γ, div_eq_mul_inv, mul_right_comm]; rfl
  have hlt : ∫⁻ c, ENNReal.ofReal (exp (H (br x.2 c.1) c.2)) ∂treeMeas r x.1 π₀ < ⊤ := by
    rw [hlint]; exact ENNReal.div_lt_top hA.2.ne hU.1.ne'
  have hpos : 0 < ∫⁻ c, ENNReal.ofReal (exp (H (br x.2 c.1) c.2)) ∂treeMeas r x.1 π₀ := by
    rw [hlint]; exact ENNReal.div_pos hA.1.ne' hU.2.ne
  have hint : Integrable (fun c : Leaf r × S => exp (H (br x.2 c.1) c.2)) (treeMeas r x.1 π₀) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (exp_pos _).le)]
    exact hlt
  have hZpos : 0 < ∫ c, exp (H (br x.2 c.1) c.2) ∂treeMeas r x.1 π₀ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le) hm.aestronglyMeasurable]
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have hfinM : IsFiniteMeasure (treeMeas r x.1 π₀) := by
    refine ⟨?_⟩
    rw [treeMeas, ← Set.univ_prod_univ, Measure.prod_prod, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, smul_eq_mul, Set.indicator_univ,
      Pi.one_apply, mul_one, hv]
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, hUsum, ENNReal.mul_inv_cancel hU.1.ne' hU.2.ne, one_mul]
    exact measure_lt_top π₀ Set.univ
  exact ⟨hint, hZpos, hfinM⟩

lemma aestronglyMeasurable_G12 (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H G : Branch M r → S → ℝ} {C : ℝ}
    (hH : Measurable (Function.uncurry H)) (hG : Measurable (Function.uncurry G))
    (hC : 0 ≤ C) (hGb : ∀ ω s, |G ω s| ≤ C) (hfin : RecFin P π₀ H) (t : ℝ) :
    AEStronglyMeasurable (G1gen π₀ H G t) (treeLaw P) ∧ AEStronglyMeasurable (G2gen π₀ H G t) (treeLaw P) := by
  have hHt := measurable_Hpert hH hG t
  set fZ : (List ℕ → ℝ) × (List ℕ → M) → ℝ := fun x =>
    (∫⁻ c, ENNReal.ofReal (exp (Hpert H G t (br x.2 c.1) c.2)) ∂treeMeas r x.1 π₀).toReal
  set fPos : (List ℕ → ℝ) × (List ℕ → M) → ℝ := fun x =>
    (∫⁻ c, ENNReal.ofReal (exp (Hpert H G t (br x.2 c.1) c.2) * G (br x.2 c.1) c.2) ∂treeMeas r x.1 π₀).toReal
  set fNeg : (List ℕ → ℝ) × (List ℕ → M) → ℝ := fun x =>
    (∫⁻ c, ENNReal.ofReal (-(exp (Hpert H G t (br x.2 c.1) c.2) * G (br x.2 c.1) c.2)) ∂treeMeas r x.1 π₀).toReal
  set fSq : (List ℕ → ℝ) × (List ℕ → M) → ℝ := fun x =>
    (∫⁻ c, ENNReal.ofReal (exp (Hpert H G t (br x.2 c.1) c.2) * G (br x.2 c.1) c.2 ^ 2) ∂treeMeas r x.1 π₀).toReal
  have hfZ : Measurable fZ := ENNReal.measurable_toReal.comp <|
    measurable_lintegral_treeMeas π₀ measurable_fst fun γ =>
      (hHt.comp (((measurable_br γ).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).exp.ennreal_ofReal
  have hfPos : Measurable fPos := ENNReal.measurable_toReal.comp <|
    measurable_lintegral_treeMeas π₀ measurable_fst fun γ =>
      ((hHt.comp (((measurable_br γ).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).exp.mul
        (hG.comp (((measurable_br γ).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))).ennreal_ofReal
  have hfNeg : Measurable fNeg := ENNReal.measurable_toReal.comp <|
    measurable_lintegral_treeMeas π₀ measurable_fst fun γ =>
      ((hHt.comp (((measurable_br γ).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).exp.mul
        (hG.comp (((measurable_br γ).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))).neg.ennreal_ofReal
  have hfSq : Measurable fSq := ENNReal.measurable_toReal.comp <|
    measurable_lintegral_treeMeas π₀ measurable_fst fun γ =>
      ((hHt.comp (((measurable_br γ).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).exp.mul
        ((hG.comp (((measurable_br γ).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).pow_const 2)).ennreal_ofReal
  have hae : ∀ᵐ x ∂treeLaw P, G1gen π₀ H G t x = (fZ x)⁻¹ * (fPos x - fNeg x) ∧
      G2gen π₀ H G t x = (fZ x)⁻¹ * fSq x - ((fZ x)⁻¹ * (fPos x - fNeg x)) ^ 2 := by
    filter_upwards [(treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2] with x ⟨hInt, hZ0, _⟩
    have hmH : Measurable fun c : Leaf r × S => H (br x.2 c.1) c.2 :=
      measurable_leafProd fun γ => hH.comp (f := fun s : S => (br x.2 γ, s)) (measurable_const.prodMk measurable_id)
    have hmG : Measurable fun c : Leaf r × S => G (br x.2 c.1) c.2 :=
      measurable_leafProd fun γ => hG.comp (f := fun s : S => (br x.2 γ, s)) (measurable_const.prodMk measurable_id)
    have hB := log_exp_pert_bounds hmH hmG hC (fun c => hGb _ _) hInt hZ0 t
    have hInt1 : Integrable (fun c : Leaf r × S => exp (Hpert H G t (br x.2 c.1) c.2) * G (br x.2 c.1) c.2)
        (treeMeas r x.1 π₀) :=
      (hB.1.const_mul C).mono' (((hmH.add (measurable_const.mul hmG)).exp).mul hmG).aestronglyMeasurable
        (Eventually.of_forall fun c => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm C]
          exact mul_le_mul_of_nonneg_left (hGb _ _) (exp_pos _).le)
    have hZeq : ∫ c, exp (Hpert H G t (br x.2 c.1) c.2) ∂treeMeas r x.1 π₀ = fZ x :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le)
        ((hmH.add (measurable_const.mul hmG)).exp).aestronglyMeasurable
    have h1eq : ∫ c, exp (Hpert H G t (br x.2 c.1) c.2) * G (br x.2 c.1) c.2 ∂treeMeas r x.1 π₀ = fPos x - fNeg x :=
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt1
    have h2eq : ∫ c, exp (Hpert H G t (br x.2 c.1) c.2) * G (br x.2 c.1) c.2 ^ 2 ∂treeMeas r x.1 π₀ = fSq x :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
        (((hmH.add (measurable_const.mul hmG)).exp).mul (hmG.pow_const 2)).aestronglyMeasurable
    have hG1 : G1gen π₀ H G t x = (fZ x)⁻¹ * (fPos x - fNeg x) := by
      rw [G1gen, gibbsT, integral_tilted_eq, hZeq, h1eq]
    refine ⟨hG1, ?_⟩
    rw [G2gen, gibbsT, integral_tilted_eq, hZeq, h2eq, hG1]
  exact ⟨((hfZ.inv.mul (hfPos.sub hfNeg)).aestronglyMeasurable).congr (hae.mono fun _ h => h.1.symm),
    (((hfZ.inv.mul hfSq).sub ((hfZ.inv.mul (hfPos.sub hfNeg)).pow_const 2)).aestronglyMeasurable).congr
      (hae.mono fun _ h => h.2.symm)⟩

/-- First and second derivatives of `t ↦ ∫ x, logZT π₀ (Hpert H G t) x ∂treeLaw P` on `(-1, 1)`. -/
theorem logZT_deriv12 (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H G : Branch M r → S → ℝ} {C : ℝ}
    (hH : Measurable (Function.uncurry H)) (hG : Measurable (Function.uncurry G))
    (hC : 0 ≤ C) (hGb : ∀ ω s, |G ω s| ≤ C) (hfin : RecFin P π₀ H)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u => ∫ x, logZT π₀ (Hpert H G u) x ∂treeLaw P) (∫ x, G1gen π₀ H G t x ∂treeLaw P) t ∧
    HasDerivAt (fun u => ∫ x, G1gen π₀ H G u x ∂treeLaw P) (∫ x, G2gen π₀ H G t x ∂treeLaw P) t := by
  have : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => inferInstance
  have : IsProbabilityMeasure (markLaw P) := by unfold markLaw; infer_instance
  have : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  have : IsProbabilityMeasure (treeLaw P) := by unfold treeLaw; infer_instance
  have hs : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  obtain ⟨hlog0, hgood⟩ := treeMeas_good_ae hr P π₀ hπ₀ hH hfin
  have hpt : ∀ᵐ x ∂treeLaw P, ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun v => logZT π₀ (Hpert H G v) x) (G1gen π₀ H G u x) u ∧
      HasDerivAt (fun v => G1gen π₀ H G v x) (G2gen π₀ H G u x) u ∧
      |G1gen π₀ H G u x| ≤ C ∧ |G2gen π₀ H G u x| ≤ 2 * C ^ 2 := by
    filter_upwards [hgood] with x ⟨hInt, hZ0, _⟩
    have hmH : Measurable fun c : Leaf r × S => H (br x.2 c.1) c.2 :=
      measurable_leafProd fun γ => hH.comp (f := fun s : S => (br x.2 γ, s)) (measurable_const.prodMk measurable_id)
    have hmG : Measurable fun c : Leaf r × S => G (br x.2 c.1) c.2 :=
      measurable_leafProd fun γ => hG.comp (f := fun s : S => (br x.2 γ, s)) (measurable_const.prodMk measurable_id)
    have hD := log_exp_tilt_deriv hmH hmG hC (fun c => hGb _ _) hInt hZ0
    have hG1eq : ∀ v, G1gen π₀ H G v x = tM1 (treeMeas r x.1 π₀) (fun c => H (br x.2 c.1) c.2)
        (fun c => G (br x.2 c.1) c.2) v := fun v => by
      rw [G1gen, gibbsT, integral_tilted_eq]; rfl
    have hG2eq : ∀ v, G2gen π₀ H G v x = tM2 (treeMeas r x.1 π₀) (fun c => H (br x.2 c.1) c.2)
        (fun c => G (br x.2 c.1) c.2) v := fun v => by
      rw [G2gen, gibbsT, integral_tilted_eq, hG1eq v]; rfl
    intro u hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hG1eq u]; exact (hD.2 u hu).1
    · rw [show (fun v => G1gen π₀ H G v x) = _ from funext hG1eq, hG2eq u]
      exact (hD.2 u hu).2
    · rw [hG1eq u]; exact (hD.1 u).1
    · rw [hG2eq u]; exact (hD.1 u).2
  have hlog_int : Integrable (logZT π₀ (Hpert H G t)) (treeLaw P) := by
    have hsub : Integrable (fun x => logZT π₀ (Hpert H G t) x - logZT π₀ H x) (treeLaw P) :=
      (integrable_const (|t| * C)).mono'
        ((measurable_logZT π₀ (measurable_Hpert hH hG t)).sub (measurable_logZT π₀ hH)).aestronglyMeasurable
        (hgood.mono fun x ⟨hInt, hZ0, _⟩ => by
          rw [Real.norm_eq_abs]
          have hmH : Measurable fun c : Leaf r × S => H (br x.2 c.1) c.2 :=
            measurable_leafProd fun γ => hH.comp (f := fun s : S => (br x.2 γ, s)) (measurable_const.prodMk measurable_id)
          have hmG : Measurable fun c : Leaf r × S => G (br x.2 c.1) c.2 :=
            measurable_leafProd fun γ => hG.comp (f := fun s : S => (br x.2 γ, s)) (measurable_const.prodMk measurable_id)
          exact (log_exp_pert_bounds hmH hmG hC (fun c => hGb _ _) hInt hZ0 t).2.2)
    exact (hsub.add hlog0).congr (Eventually.of_forall fun x => by simp)
  have hG1_int : ∀ u ∈ Ioo (-1 : ℝ) 1, Integrable (G1gen π₀ H G u) (treeLaw P) := fun u hu =>
    (integrable_const C).mono' (aestronglyMeasurable_G12 hr P π₀ hπ₀ hH hG hC hGb hfin u).1
      (hpt.mono fun x hx => by rw [Real.norm_eq_abs]; exact (hx u hu).2.2.1)
  refine ⟨?_, ?_⟩
  · exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Eventually.of_forall fun u => (measurable_logZT π₀ (measurable_Hpert hH hG u)).aestronglyMeasurable)
      hlog_int (aestronglyMeasurable_G12 hr P π₀ hπ₀ hH hG hC hGb hfin t).1
      (hpt.mono fun x hx u hu => by rw [Real.norm_eq_abs]; exact (hx u hu).2.2.1)
      (integrable_const C)
      (hpt.mono fun x hx u hu => (hx u hu).1)).2
  · exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (eventually_of_mem hs fun u hu => (hG1_int u hu).aestronglyMeasurable)
      (hG1_int t ht) (aestronglyMeasurable_G12 hr P π₀ hπ₀ hH hG hC hGb hfin t).2
      (hpt.mono fun x hx u hu => by rw [Real.norm_eq_abs]; exact (hx u hu).2.2.2)
      (integrable_const (2 * C ^ 2))
      (hpt.mono fun x hx u hu => (hx u hu).2.1)).2

/-- Equating the first and second derivatives of `ruelle_log` at `t = 0`. -/
theorem deriv12_eq (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H G : Branch M r → S → ℝ} {C : ℝ}
    (hH : Measurable (Function.uncurry H)) (hG : Measurable (Function.uncurry G))
    (hC : 0 ≤ C) (hGb : ∀ ω s, |G ω s| ≤ C) (hfin : RecFin P π₀ H) :
    ∫ x, G1gen π₀ H G 0 x ∂treeLaw P = ∫ ω, D1rec P π₀ H G 0 r ω ∂brLaw P r ∧
    ∫ x, G2gen π₀ H G 0 x ∂treeLaw P = ∫ ω, D2rec P π₀ H G 0 r ω ∂brLaw P r := by
  have heq : (fun u : ℝ => ∫ x, logZT π₀ (Hpert H G u) x ∂treeLaw P) =
      fun u => casc P (lfE π₀ (Hpert H G u)) := funext fun u =>
    ruelle_log hr P hP π₀ hπ₀ (Hpert H G u) (measurable_Hpert hH hG u)
      (recFin_pert P π₀ hπ₀ hH hG hC hGb hfin u)
  have h1 : ∀ u ∈ Ioo (-1 : ℝ) 1,
      ∫ x, G1gen π₀ H G u x ∂treeLaw P = ∫ ω, D1rec P π₀ H G u r ω ∂brLaw P r := fun u hu => by
    have hdL := (logZT_deriv12 hr P π₀ hπ₀ hH hG hC hGb hfin hu).1
    have hdR := (casc_deriv12 P π₀ hπ₀ hH hG hC hGb hfin hu).1
    rw [heq] at hdL
    exact hdL.unique hdR
  have h0mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨h1 0 h0mem, ?_⟩
  have hdL := (logZT_deriv12 hr P π₀ hπ₀ hH hG hC hGb hfin h0mem).2
  have hdR := (casc_deriv12 P π₀ hπ₀ hH hG hC hGb hfin h0mem).2
  have heq1 : (fun u => ∫ x, G1gen π₀ H G u x ∂treeLaw P) =ᶠ[𝓝 (0 : ℝ)]
      fun u => ∫ ω, D1rec P π₀ H G u r ω ∂brLaw P r :=
    eventually_of_mem (isOpen_Ioo.mem_nhds h0mem) h1
  exact (hdL.congr_of_eventuallyEq heq1.symm).unique hdR

end GenDer

end GaussianComparison.Cascade
