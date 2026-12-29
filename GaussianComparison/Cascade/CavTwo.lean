/-
Paper V, tools for `app:cavity`: comparison of two Gibbs measures from errors under the two end points only.

For `G_i ∝ e^{H_i} ρ` and `Δ = H₁ − H₀`: `⟨Δ⟩₀ ≤ log Z₁ − log Z₀ ≤ ⟨Δ⟩₁` (Jensen), and the averages of a function of two
replicas bounded by `1` differ by at most `2√(⟨Δ⟩₁ − ⟨Δ⟩₀)`: the difference `⟨Δ⟩₁ − ⟨Δ⟩₀` is the symmetric relative
entropy. So no interpolating family is needed.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavIbp

open MeasureTheory ProbabilityTheory Finset Real

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

lemma log_ratio_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 2 * (a - b) ^ 2 ≤ (a + b) * ((a - b) * (log a - log b)) := by
  -- `log x ≥ 2(x−1)/(x+1)` for `x ≥ 1`
  have key : ∀ a b : ℝ, 0 < b → b ≤ a → 2 * (a - b) ≤ (a + b) * (log a - log b) := fun a b hb hab => by
    have ha : 0 < a := hb.trans_le hab
    set x := a / b
    have hx : 1 ≤ x := (one_le_div hb).2 hab
    have hl : log a - log b = log x := (Real.log_div ha.ne' hb.ne').symm
    have h1 : 2 * (x - 1) ≤ (x + 1) * log x := by
      have := Real.le_log_one_add_of_nonneg (x := x - 1) (by linarith)
      rw [show (1 : ℝ) + (x - 1) = x by ring, div_le_iff₀ (by linarith)] at this
      linarith
    rw [hl]
    have e1 : a = x * b := by simp only [x]; field_simp
    have e2 : 2 * (a - b) = b * (2 * (x - 1)) := by rw [e1]; ring
    have e3 : (a + b) * log x = b * ((x + 1) * log x) := by rw [e1]; ring
    rw [e2, e3]; exact mul_le_mul_of_nonneg_left h1 hb.le
  rcases le_total b a with h | h
  · have := mul_le_mul_of_nonneg_left (key a b hb h) (sub_nonneg.2 h); nlinarith
  · have := mul_le_mul_of_nonneg_left (key b a ha h) (sub_nonneg.2 h); nlinarith

lemma abs_sub_le_klt {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    |a - b| ≤ t / 4 * (a + b) + (a - b) * (log a - log b) / (2 * t) := by
  have h := log_ratio_ge ha hb
  have hab : 0 < a + b := by positivity
  set q := (a - b) * (log a - log b)
  have h2 : (a - b) ^ 2 / (t * (a + b)) ≤ q / (2 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 : |a - b| ≤ t / 4 * (a + b) + (a - b) ^ 2 / (t * (a + b)) := by
    have : t / 4 * (a + b) + (a - b) ^ 2 / (t * (a + b)) - |a - b| = (t * (a + b) / 2 - |a - b|) ^ 2 / (t * (a + b)) := by
      rw [← sq_abs (a - b)]; field_simp; ring
    have h4 : 0 ≤ (t * (a + b) / 2 - |a - b|) ^ 2 / (t * (a + b)) := by positivity
    linarith
  linarith

section Int

variable {C : Type*} [MeasurableSpace C] {μ : Measure C} {f g : C → ℝ}

lemma iadd (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x + g x) μ := hf.add hg
lemma isub (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x - g x) μ := hf.sub hg
lemma icm (hf : Integrable f μ) (c : ℝ) : Integrable (fun x => c * f x) μ := hf.const_mul c
lemma idv (hf : Integrable f μ) (c : ℝ) : Integrable (fun x => f x / c) μ := hf.div_const c

lemma abs_int_le [IsProbabilityMeasure μ] {B : ℝ} (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B) (Filter.Eventually.of_forall hB)
  simpa using this

end Int

section Point

variable {C : Type*} [MeasurableSpace C] {ρ : Measure C} [SFinite ρ] {H₀ H₁ : C → ℝ}

lemma Z_pos_of (hρ : ρ ≠ 0) (hi : Integrable (fun c => exp (H₀ c)) ρ) : 0 < ∫ c, exp (H₀ c) ∂ρ :=
  have : NeZero ρ := ⟨hρ⟩
  integral_exp_pos hi

lemma tilted_int_iff (hi : Integrable (fun c => exp (H₀ c)) ρ) (hρ : ρ ≠ 0) (f : C → ℝ) :
    Integrable f (ρ.tilted H₀) ↔ Integrable (fun c => exp (H₀ c) / (∫ c, exp (H₀ c) ∂ρ) * f c) ρ := by
  have hZ := Z_pos_of hρ hi
  have hm : AEMeasurable (fun c => ENNReal.ofReal (exp (H₀ c) / ∫ c, exp (H₀ c) ∂ρ)) ρ :=
    (hi.1.aemeasurable.div_const _).ennreal_ofReal
  unfold Measure.tilted
  rw [integrable_withDensity_iff_integrable_smul₀' hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun c => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- The lower bound (Jensen). -/
lemma log_ge (hρ : ρ ≠ 0) (h0 : Integrable (fun c => exp (H₀ c)) ρ) (h1 : Integrable (fun c => exp (H₁ c)) ρ)
    (hD : Integrable (fun c => H₁ c - H₀ c) (ρ.tilted H₀)) :
    ∫ c, (H₁ c - H₀ c) ∂ρ.tilted H₀ ≤ log (∫ c, exp (H₁ c) ∂ρ) - log (∫ c, exp (H₀ c) ∂ρ) := by
  have hZ0 := Z_pos_of hρ h0
  have hZ1 := Z_pos_of hρ h1
  have : NeZero ρ := ⟨hρ⟩
  have : IsProbabilityMeasure (ρ.tilted H₀) := isProbabilityMeasure_tilted h0
  set d := ∫ c, (H₁ c - H₀ c) ∂ρ.tilted H₀
  have e : ∫ c, exp (H₁ c - H₀ c) ∂ρ.tilted H₀ = (∫ c, exp (H₁ c) ∂ρ) / ∫ c, exp (H₀ c) ∂ρ := by
    rw [integral_tilted, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    dsimp only
    rw [smul_eq_mul, div_mul_eq_mul_div, ← exp_add]; congr 2; ring
  have hi : Integrable (fun c => exp (H₁ c - H₀ c)) (ρ.tilted H₀) := by
    rw [tilted_int_iff h0 hρ]
    refine (h1.div_const (∫ c, exp (H₀ c) ∂ρ)).congr (Filter.Eventually.of_forall fun c => ?_)
    dsimp only
    rw [div_mul_eq_mul_div, ← exp_add]; congr 2; ring
  have h2 : exp d ≤ ∫ c, exp (H₁ c - H₀ c) ∂ρ.tilted H₀ := by
    have h3 : ∫ c, exp d * (1 + (H₁ c - H₀ c - d)) ∂ρ.tilted H₀ = exp d := by
      rw [integral_const_mul, integral_add (integrable_const _) (isub hD (integrable_const _)),
        integral_sub hD (integrable_const _)]
      simp [d]
    rw [← h3]
    refine integral_mono (((integrable_const _).add (hD.sub (integrable_const _))).const_mul _) hi fun c => ?_
    dsimp only
    have := Real.add_one_le_exp (H₁ c - H₀ c - d)
    calc exp d * (1 + (H₁ c - H₀ c - d)) ≤ exp d * exp (H₁ c - H₀ c - d) :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  rw [e] at h2
  rw [← Real.log_div hZ1.ne' hZ0.ne']
  exact (Real.le_log_iff_exp_le (by positivity)).2 h2

/-- The upper bound. -/
lemma log_le' (hρ : ρ ≠ 0) (h0 : Integrable (fun c => exp (H₀ c)) ρ) (h1 : Integrable (fun c => exp (H₁ c)) ρ)
    (hD : Integrable (fun c => H₁ c - H₀ c) (ρ.tilted H₁)) :
    log (∫ c, exp (H₁ c) ∂ρ) - log (∫ c, exp (H₀ c) ∂ρ) ≤ ∫ c, (H₁ c - H₀ c) ∂ρ.tilted H₁ := by
  have e : ∀ c, H₀ c - H₁ c = -(H₁ c - H₀ c) := fun c => by ring
  have := log_ge (H₀ := H₁) (H₁ := H₀) hρ h1 h0 (by simp only [e]; exact hD.neg)
  simp only [e, integral_neg] at this; linarith

/-- The `L¹` distance of the densities. -/
lemma dens_dist (hρ : ρ ≠ 0) (h0 : Integrable (fun c => exp (H₀ c)) ρ) (h1 : Integrable (fun c => exp (H₁ c)) ρ)
    (hD0 : Integrable (fun c => H₁ c - H₀ c) (ρ.tilted H₀)) (hD1 : Integrable (fun c => H₁ c - H₀ c) (ρ.tilted H₁))
    {t : ℝ} (ht : 0 < t) :
    ∫ c, |exp (H₁ c) / (∫ c, exp (H₁ c) ∂ρ) - exp (H₀ c) / ∫ c, exp (H₀ c) ∂ρ| ∂ρ ≤
      t / 2 + (∫ c, (H₁ c - H₀ c) ∂ρ.tilted H₁ - ∫ c, (H₁ c - H₀ c) ∂ρ.tilted H₀) / (2 * t) := by
  have hZ0 := Z_pos_of hρ h0
  have hZ1 := Z_pos_of hρ h1
  rw [tilted_int_iff h0 hρ] at hD0
  rw [tilted_int_iff h1 hρ] at hD1
  simp only [integral_tilted, smul_eq_mul]
  set Z0 := ∫ c, exp (H₀ c) ∂ρ
  set Z1 := ∫ c, exp (H₁ c) ∂ρ
  have i0 : Integrable (fun c => exp (H₀ c) / Z0) ρ := h0.div_const _
  have i1 : Integrable (fun c => exp (H₁ c) / Z1) ρ := h1.div_const _
  have s0 : ∫ c, exp (H₀ c) / Z0 ∂ρ = 1 := by rw [integral_div]; exact div_self hZ0.ne'
  have s1 : ∫ c, exp (H₁ c) / Z1 ∂ρ = 1 := by rw [integral_div]; exact div_self hZ1.ne'
  set L := log Z0 - log Z1
  have key : ∀ c, |exp (H₁ c) / Z1 - exp (H₀ c) / Z0| ≤ t / 4 * (exp (H₁ c) / Z1 + exp (H₀ c) / Z0) +
      ((exp (H₁ c) / Z1 * (H₁ c - H₀ c) - exp (H₀ c) / Z0 * (H₁ c - H₀ c)) +
        L * (exp (H₁ c) / Z1 - exp (H₀ c) / Z0)) / (2 * t) := fun c => by
    refine (abs_sub_le_klt (div_pos (exp_pos _) hZ1) (div_pos (exp_pos _) hZ0) ht).trans (le_of_eq ?_)
    rw [Real.log_div (exp_pos _).ne' hZ1.ne', Real.log_div (exp_pos _).ne' hZ0.ne', log_exp, log_exp]
    simp only [L]; ring
  have iR : Integrable (fun c => t / 4 * (exp (H₁ c) / Z1 + exp (H₀ c) / Z0) +
      ((exp (H₁ c) / Z1 * (H₁ c - H₀ c) - exp (H₀ c) / Z0 * (H₁ c - H₀ c)) +
        L * (exp (H₁ c) / Z1 - exp (H₀ c) / Z0)) / (2 * t)) ρ :=
    iadd (icm (iadd i1 i0) _) (idv (iadd (isub hD1 hD0) (icm (isub i1 i0) _)) _)
  refine (integral_mono (i1.sub i0).abs iR key).trans (le_of_eq ?_)
  rw [integral_add (icm (iadd i1 i0) _) (idv (iadd (isub hD1 hD0) (icm (isub i1 i0) _)) _),
    integral_const_mul, integral_add i1 i0, integral_div (2 * t), integral_add (isub hD1 hD0) (icm (isub i1 i0) _),
    integral_sub hD1 hD0, integral_const_mul, integral_sub i1 i0, s0, s1]
  ring

/-- Averages of a function of two replicas. -/
lemma two_dist (hρ : ρ ≠ 0) (h0 : Integrable (fun c => exp (H₀ c)) ρ) (h1 : Integrable (fun c => exp (H₁ c)) ρ)
    (hD0 : Integrable (fun c => H₁ c - H₀ c) (ρ.tilted H₀)) (hD1 : Integrable (fun c => H₁ c - H₀ c) (ρ.tilted H₁))
    {F : C → C → ℝ} (hF : Measurable (Function.uncurry F)) (hF1 : ∀ x y, |F x y| ≤ 1) {t : ℝ} (ht : 0 < t) :
    |∫ x, ∫ y, F x y ∂ρ.tilted H₁ ∂ρ.tilted H₁ - ∫ x, ∫ y, F x y ∂ρ.tilted H₀ ∂ρ.tilted H₀| ≤
      t + (∫ c, (H₁ c - H₀ c) ∂ρ.tilted H₁ - ∫ c, (H₁ c - H₀ c) ∂ρ.tilted H₀) / t := by
  have hdd := dens_dist hρ h0 h1 hD0 hD1 ht
  have hZ0 := Z_pos_of hρ h0
  have hZ1 := Z_pos_of hρ h1
  have : NeZero ρ := ⟨hρ⟩
  have P0 : IsProbabilityMeasure (ρ.tilted H₀) := isProbabilityMeasure_tilted h0
  have P1 : IsProbabilityMeasure (ρ.tilted H₁) := isProbabilityMeasure_tilted h1
  set D := ∫ c, |exp (H₁ c) / (∫ c, exp (H₁ c) ∂ρ) - exp (H₀ c) / ∫ c, exp (H₀ c) ∂ρ| ∂ρ
  -- one replica
  have one : ∀ g : C → ℝ, Measurable g → (∀ x, |g x| ≤ 1) → |∫ x, g x ∂ρ.tilted H₁ - ∫ x, g x ∂ρ.tilted H₀| ≤ D := by
    intro g hg hg1
    have ig : ∀ (H : C → ℝ), Integrable (fun c => exp (H c)) ρ →
        Integrable (fun c => exp (H c) / (∫ c, exp (H c) ∂ρ) * g c) ρ := fun H hH => by
      have hZ := Z_pos_of hρ hH
      refine (idv hH (∫ c, exp (H c) ∂ρ)).mono' ((idv hH _).1.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun c => ?_)
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hg1 c)
    simp only [integral_tilted, smul_eq_mul]
    rw [← integral_sub (ig _ h1) (ig _ h0)]
    refine (abs_integral_le_integral_abs).trans (integral_mono ((ig _ h1).sub (ig _ h0)).abs
      ((h1.div_const _).sub (h0.div_const _)).abs fun c => ?_)
    dsimp only
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg1 c)
  have iF : ∀ (μ : Measure C) [IsProbabilityMeasure μ] (x : C), |∫ y, F x y ∂μ| ≤ 1 := fun μ _ x => abs_int_le (hF1 x)
  have mF : ∀ (μ : Measure C) [IsProbabilityMeasure μ], Measurable fun x => ∫ y, F x y ∂μ := fun μ _ =>
    (hF.stronglyMeasurable.integral_prod_right).measurable
  have bF : ∀ (μ ν : Measure C) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], Integrable (fun x => ∫ y, F x y ∂μ) ν := fun μ ν _ _ =>
    (integrable_const (1 : ℝ)).mono' (mF μ).aestronglyMeasurable (Filter.Eventually.of_forall fun x => iF μ x)
  have a1 : |∫ x, ∫ y, F x y ∂ρ.tilted H₁ ∂ρ.tilted H₁ - ∫ x, ∫ y, F x y ∂ρ.tilted H₀ ∂ρ.tilted H₁| ≤ D := by
    rw [← integral_sub (bF _ _) (bF _ _)]
    exact abs_int_le fun x => one (F x) (hF.comp (measurable_const.prodMk measurable_id)) (hF1 x)
  have a2 := one (fun x => ∫ y, F x y ∂ρ.tilted H₀) (mF _) (iF _)
  have hD2 : D + D ≤ t + (∫ c, (H₁ c - H₀ c) ∂ρ.tilted H₁ - ∫ c, (H₁ c - H₀ c) ∂ρ.tilted H₀) / t := by
    refine (add_le_add hdd hdd).trans (le_of_eq ?_)
    field_simp; ring
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end Point

/-! ### In expectation -/

section Exp

variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Ω → Measure C} {H₀ H₁ : Ω → C → ℝ}

/-- The hypotheses of the comparison. -/
structure TwoOK (P : Measure Ω) (ρ : Ω → Measure C) (H₀ H₁ : Ω → C → ℝ) : Prop where
  fin : ∀ᵐ ω ∂P, IsFiniteMeasure (ρ ω) ∧ ρ ω ≠ 0
  int0 : ∀ᵐ ω ∂P, Integrable (fun c => exp (H₀ ω c)) (ρ ω)
  int1 : ∀ᵐ ω ∂P, Integrable (fun c => exp (H₁ ω c)) (ρ ω)
  log0 : Integrable (fun ω => log (∫ c, exp (H₀ ω c) ∂ρ ω)) P
  log1 : Integrable (fun ω => log (∫ c, exp (H₁ ω c) ∂ρ ω)) P
  dD0 : ∀ᵐ ω ∂P, Integrable (fun c => H₁ ω c - H₀ ω c) ((ρ ω).tilted (H₀ ω))
  dD1 : ∀ᵐ ω ∂P, Integrable (fun c => H₁ ω c - H₀ ω c) ((ρ ω).tilted (H₁ ω))
  iD0 : Integrable (fun ω => ∫ c, (H₁ ω c - H₀ ω c) ∂(ρ ω).tilted (H₀ ω)) P
  iD1 : Integrable (fun ω => ∫ c, (H₁ ω c - H₀ ω c) ∂(ρ ω).tilted (H₁ ω)) P

/-- **Comparison from the two end points.** -/
theorem two_sided (h : TwoOK P ρ H₀ H₁) :
    ∫ ω, ∫ c, (H₁ ω c - H₀ ω c) ∂(ρ ω).tilted (H₀ ω) ∂P ≤
      ∫ ω, log (∫ c, exp (H₁ ω c) ∂ρ ω) ∂P - ∫ ω, log (∫ c, exp (H₀ ω c) ∂ρ ω) ∂P ∧
    ∫ ω, log (∫ c, exp (H₁ ω c) ∂ρ ω) ∂P - ∫ ω, log (∫ c, exp (H₀ ω c) ∂ρ ω) ∂P ≤
      ∫ ω, ∫ c, (H₁ ω c - H₀ ω c) ∂(ρ ω).tilted (H₁ ω) ∂P := by
  rw [← integral_sub h.log1 h.log0]
  constructor
  · refine integral_mono_ae h.iD0 (h.log1.sub h.log0) ?_
    filter_upwards [h.fin, h.int0, h.int1, h.dD0] with ω h1 h2 h3 h4
    have := h1.1
    exact log_ge h1.2 h2 h3 h4
  · refine integral_mono_ae (h.log1.sub h.log0) h.iD1 ?_
    filter_upwards [h.fin, h.int0, h.int1, h.dD1] with ω h1 h2 h3 h4
    have := h1.1
    exact log_le' h1.2 h2 h3 h4

theorem two_avg (h : TwoOK P ρ H₀ H₁) {F : Ω → C → C → ℝ} (hF : ∀ ω, Measurable (Function.uncurry (F ω)))
    (hF1 : ∀ ω x y, |F ω x y| ≤ 1)
    (hm0 : AEStronglyMeasurable (fun ω => ∫ x, ∫ y, F ω x y ∂(ρ ω).tilted (H₀ ω) ∂(ρ ω).tilted (H₀ ω)) P)
    (hm1 : AEStronglyMeasurable (fun ω => ∫ x, ∫ y, F ω x y ∂(ρ ω).tilted (H₁ ω) ∂(ρ ω).tilted (H₁ ω)) P) {t : ℝ} (ht : 0 < t) :
    |∫ ω, ∫ x, ∫ y, F ω x y ∂(ρ ω).tilted (H₁ ω) ∂(ρ ω).tilted (H₁ ω) ∂P -
      ∫ ω, ∫ x, ∫ y, F ω x y ∂(ρ ω).tilted (H₀ ω) ∂(ρ ω).tilted (H₀ ω) ∂P| ≤
      t + (∫ ω, ∫ c, (H₁ ω c - H₀ ω c) ∂(ρ ω).tilted (H₁ ω) ∂P - ∫ ω, ∫ c, (H₁ ω c - H₀ ω c) ∂(ρ ω).tilted (H₀ ω) ∂P) / t := by
  have bd : ∀ H : Ω → C → ℝ, (∀ᵐ ω ∂P, Integrable (fun c => exp (H ω c)) (ρ ω)) →
      AEStronglyMeasurable (fun ω => ∫ x, ∫ y, F ω x y ∂(ρ ω).tilted (H ω) ∂(ρ ω).tilted (H ω)) P →
      Integrable (fun ω => ∫ x, ∫ y, F ω x y ∂(ρ ω).tilted (H ω) ∂(ρ ω).tilted (H ω)) P := fun H hi hm => by
    refine (integrable_const (1 : ℝ)).mono' hm ?_
    filter_upwards [h.fin, hi] with ω h1 h2
    have := h1.1
    have : NeZero (ρ ω) := ⟨h1.2⟩
    have : IsProbabilityMeasure ((ρ ω).tilted (H ω)) := isProbabilityMeasure_tilted h2
    exact abs_int_le fun x => abs_int_le (hF1 ω x)
  have i0 := bd H₀ h.int0 hm0
  have i1 := bd H₁ h.int1 hm1
  rw [← integral_sub i1 i0, ← integral_sub h.iD1 h.iD0]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae (isub i1 i0).abs
    (iadd (integrable_const t) (idv (isub h.iD1 h.iD0) t)) ?_).trans (le_of_eq ?_))
  · filter_upwards [h.fin, h.int0, h.int1, h.dD0, h.dD1] with ω h1 h2 h3 h4 h5
    have := h1.1
    exact two_dist h1.2 h2 h3 h4 h5 (hF ω) (hF1 ω) ht
  · rw [integral_add (integrable_const _) (idv (isub h.iD1 h.iD0) t), integral_div t]
    simp

end Exp

end GaussianComparison.Cascade.Cav
