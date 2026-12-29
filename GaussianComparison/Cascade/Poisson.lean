/-
Paper V, `eq:ruelle`, `lem:logZ`: the arrival process of a rate-one Poisson process, built from i.i.d. `Exp(1)` variables
as in `Ruelle.lean` (`arr`), without point-process theory.

* `nuE`: i.i.d. `Exp(1)` variables `e_0, e_1, …`; `Gam e i = e_0 + ⋯ + e_i` (the arrivals `Γ_i`).
* `nuE_cons`: the law of `(e_0, (e_{j+1})_j)` is `Exp(1) ⊗ nuE` (renewal at the first arrival).
* `campbell`: `E Σ_i g(s + Γ_i) = ∫_{x ≥ 0} g(s + x) dx` for `g ≥ 0` (Campbell's formula), from the densities
  `x^i e^{−x}/i!` of the `Γ_i` (`lintegral_Gam`).
-/
import Mathlib

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Poisson

/-- `Exp(1)`. -/
abbrev eM : Measure ℝ := expMeasure 1

instance instEM : IsProbabilityMeasure eM := isProbabilityMeasure_expMeasure one_pos

/-- I.i.d. `Exp(1)` variables. -/
def nuE : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => eM

instance instNuE : IsProbabilityMeasure nuE := by unfold nuE; infer_instance

/-- The arrivals `Γ_i = e_0 + ⋯ + e_i`. -/
def Gam (e : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range (i + 1), e j

/-- `(a, f) ↦ (a, f_0, f_1, …)`. -/
def cn (a : ℝ) (f : ℕ → ℝ) : ℕ → ℝ := fun j => if j = 0 then a else f (j - 1)

lemma measurable_cn : Measurable fun x : ℝ × (ℕ → ℝ) => cn x.1 x.2 := by
  refine measurable_pi_iff.2 fun j => ?_
  unfold cn
  by_cases hj : j = 0
  · simp only [hj, ite_true]; exact measurable_fst
  · simp only [hj, ite_false]; exact (measurable_pi_apply (j - 1)).comp measurable_snd

lemma Gam_cn_zero (a : ℝ) (f : ℕ → ℝ) : Gam (cn a f) 0 = a := by simp [Gam, cn]

lemma Gam_cn_succ (a : ℝ) (f : ℕ → ℝ) (i : ℕ) : Gam (cn a f) (i + 1) = a + Gam f i := by
  unfold Gam
  rw [Finset.sum_range_succ']
  simp only [cn, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ite_true]
  ring

lemma measurable_Gam (i : ℕ) : Measurable fun e : ℕ → ℝ => Gam e i := by
  unfold Gam; fun_prop

/-- The density of `Exp(1)`. -/
lemma lintegral_eM {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂eM = ∫⁻ x, (Ici (0 : ℝ)).indicator (fun x => ENNReal.ofReal (exp (-x))) x * g x := by
  have hd : Measurable (gammaPDF 1 1) := by
    unfold gammaPDF; exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 1)
  rw [show eM = volume.withDensity (gammaPDF 1 1) from rfl, lintegral_withDensity_eq_lintegral_mul _ hd hg]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  congr 1
  have := exponentialPDF_eq 1 x
  simp only [exponentialPDF, exponentialPDFReal, one_mul] at this
  rw [show gammaPDF 1 1 x = ENNReal.ofReal (gammaPDFReal 1 1 x) from rfl, this]
  by_cases hx : 0 ≤ x
  · simp [hx, Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
  · simp [hx, Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx)]

/-- **Renewal at the first arrival**: `nuE` is the law of `cn a f` with `a ~ Exp(1)`, `f ~ nuE` independent. -/
lemma nuE_cons : (eM.prod nuE).map (fun x => cn x.1 x.2) = nuE := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  classical
  rw [Measure.map_apply measurable_cn (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : (fun x : ℝ × (ℕ → ℝ) => cn x.1 x.2) ⁻¹' Set.pi (s : Set ℕ) t =
      (if (0 : ℕ) ∈ s then t 0 else univ) ×ˢ Set.pi ((s.filter (· ≠ 0)).image (· - 1) : Set ℕ)
        (fun j => t (j + 1)) := by
    ext ⟨a, f⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · split_ifs with h0
        · simpa [cn] using h 0 h0
        · trivial
      · rintro j ⟨i, ⟨hi, hi0⟩, rfl⟩
        have := h i hi
        simp only [cn, hi0, ite_false] at this
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
    · rintro ⟨h0, h1⟩ i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa [cn, hi] using h0
      · have := h1 (i - 1) ⟨i, ⟨hi, hi0⟩, rfl⟩
        simp only [cn, hi0, ite_false]
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] at this
  rw [hpre, Measure.prod_prod, nuE, Measure.infinitePi_pi _ fun i _ => ht (i + 1)]
  have himg : ∏ j ∈ (s.filter (· ≠ 0)).image (· - 1), eM (t (j + 1)) = ∏ i ∈ s.filter (· ≠ 0), eM (t i) := by
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_filter.1 hi).2)]
    · intro i hi j hj hij
      have := (Finset.mem_filter.1 hi).2; have := (Finset.mem_filter.1 hj).2
      simp only at hij; omega
  rw [himg]
  have hsplit := Finset.prod_filter_mul_prod_filter_not s (· ≠ 0) (f := fun i => eM (t i))
  rw [← hsplit, mul_comm]
  congr 1
  split_ifs with h0
  · rw [show s.filter (fun i => ¬ i ≠ 0) = {0} by
      ext i; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩]
    simp
  · rw [show s.filter (fun i => ¬ i ≠ 0) = ∅ by
      ext i; simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false, not_and]
      exact fun hi h => h0 (h ▸ hi)]
    simp

lemma lintegral_nuE_cons {G : (ℕ → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e, G e ∂nuE = ∫⁻ a, ∫⁻ f, G (cn a f) ∂nuE ∂eM := by
  conv_lhs => rw [← nuE_cons]
  rw [lintegral_map hG measurable_cn]
  exact lintegral_prod (fun x : ℝ × (ℕ → ℝ) => G (cn x.1 x.2)) (hG.comp measurable_cn).aemeasurable

lemma lintegral_nuE_eval {g : ℝ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ e, g (e 0) ∂nuE = ∫⁻ x, g x ∂eM := by
  have := Measure.infinitePi_map_eval (fun _ : ℕ => eM) 0
  rw [← lintegral_map hg (measurable_pi_apply 0)]
  unfold nuE; rw [this]

/-! ### Campbell's formula -/

/-- The density `x^i e^{−x}/i!` of `Γ_i` on `[0,∞)`. -/
def Kd (i : ℕ) (x : ℝ) : ℝ≥0∞ := (Ici (0 : ℝ)).indicator (fun x => ENNReal.ofReal (x ^ i * exp (-x) / i.factorial)) x

lemma measurable_Kd (i : ℕ) : Measurable (Kd i) := by
  unfold Kd
  exact (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Ici

/-- The convolution of the densities: `∫ K_0(a) K_i(y − a) da = K_{i+1}(y)`. -/
lemma Kd_conv (i : ℕ) (y : ℝ) : ∫⁻ a, Kd 0 a * Kd i (y - a) = Kd (i + 1) y := by
  by_cases hy : 0 ≤ y
  · have hsupp : ∀ a, Kd 0 a * Kd i (y - a) =
        (Icc 0 y).indicator (fun a => ENNReal.ofReal (exp (-y) * ((y - a) ^ i / i.factorial))) a := by
      intro a
      by_cases ha : a ∈ Icc 0 y
      · rw [Set.indicator_of_mem ha]
        simp only [Kd, Set.indicator_of_mem (show a ∈ Ici (0 : ℝ) from ha.1),
          Set.indicator_of_mem (show y - a ∈ Ici (0 : ℝ) from sub_nonneg.2 ha.2)]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show -y = -a + -(y - a) by ring, Real.exp_add]
        simp; ring
      · rw [Set.indicator_of_notMem ha]
        simp only [Set.mem_Icc, not_and_or, not_le] at ha
        rcases ha with ha | ha
        · simp [Kd, Set.indicator_of_notMem (show a ∉ Ici (0 : ℝ) from not_le.2 ha)]
        · simp [Kd, Set.indicator_of_notMem (show y - a ∉ Ici (0 : ℝ) by simp; linarith)]
    simp_rw [hsupp]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x => x ^ i)]
      simp only [sub_self, integral_pow, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      simp only [Kd, Set.indicator_of_mem (show y ∈ Ici (0 : ℝ) from hy), Nat.factorial_succ, Nat.cast_mul]
      congr 1
      have : (i.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun a ha => by
        have := sub_nonneg.2 ha.2; positivity)
  · have h0 : ∀ a, Kd 0 a * Kd i (y - a) = 0 := fun a => by
      by_cases ha : 0 ≤ a
      · simp [Kd, Set.indicator_of_notMem (show y - a ∉ Ici (0 : ℝ) by simp; linarith)]
      · simp [Kd, Set.indicator_of_notMem (show a ∉ Ici (0 : ℝ) from ha)]
    rw [lintegral_congr h0, lintegral_zero]
    simp [Kd, Set.indicator_of_notMem (show y ∉ Ici (0 : ℝ) from hy)]

/-- **The law of `Γ_i`**: `E g(s + Γ_i) = ∫ x^i e^{−x}/i! g(s + x) dx` on `[0,∞)`. -/
lemma lintegral_Gam (i : ℕ) : ∀ (s : ℝ) {g : ℝ → ℝ≥0∞}, Measurable g →
    ∫⁻ e, g (s + Gam e i) ∂nuE = ∫⁻ x, Kd i x * g (s + x) := by
  induction i with
  | zero =>
    intro s g hg
    have e1 : ∀ e : ℕ → ℝ, Gam e 0 = e 0 := fun e => by simp [Gam]
    simp_rw [e1]
    have h1 : Measurable fun x => g (s + x) := hg.comp (measurable_const_add s)
    rw [lintegral_nuE_eval h1, lintegral_eM h1]
    refine lintegral_congr fun x => ?_
    simp [Kd]
  | succ i ih =>
    intro s g hg
    have hG : Measurable fun e : ℕ → ℝ => g (s + Gam e (i + 1)) :=
      hg.comp ((measurable_Gam (i + 1)).const_add s)
    rw [lintegral_nuE_cons hG]
    simp_rw [Gam_cn_succ, ← add_assoc]
    simp_rw [fun a => ih (s + a) hg]
    have hm : Measurable fun a : ℝ => ∫⁻ x, Kd i x * g (s + a + x) := by
      refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => Kd i p.2 * g (s + p.1 + p.2)) ?_
      exact ((measurable_Kd i).comp measurable_snd).mul (hg.comp (by fun_prop))
    rw [lintegral_eM hm]
    have htr : ∀ a, ∫⁻ x, Kd i x * g (s + a + x) = ∫⁻ y, Kd i (y - a) * g (s + y) := fun a => by
      rw [← lintegral_add_right_eq_self (fun x => Kd i x * g (s + a + x)) (-a)]
      refine lintegral_congr fun y => ?_
      simp only [sub_eq_add_neg]; congr 2; ring
    simp_rw [htr]
    have hK0 : (Ici (0 : ℝ)).indicator (fun x => ENNReal.ofReal (exp (-x))) = Kd 0 := by
      funext x; simp [Kd]
    rw [hK0]
    have hmeas : Measurable fun p : ℝ × ℝ => Kd 0 p.1 * (Kd i (p.2 - p.1) * g (s + p.2)) :=
      ((measurable_Kd 0).comp measurable_fst).mul
        (((measurable_Kd i).comp (by fun_prop)).mul (hg.comp (by fun_prop)))
    calc ∫⁻ a, Kd 0 a * ∫⁻ y, Kd i (y - a) * g (s + y)
        = ∫⁻ a, ∫⁻ y, Kd 0 a * (Kd i (y - a) * g (s + y)) := by
          refine lintegral_congr fun a => ?_
          have h1 : Measurable fun y => Kd i (y - a) * g (s + y) :=
            ((measurable_Kd i).comp (by fun_prop)).mul (hg.comp (by fun_prop))
          rw [lintegral_const_mul _ h1]
      _ = ∫⁻ y, ∫⁻ a, Kd 0 a * (Kd i (y - a) * g (s + y)) := lintegral_lintegral_swap hmeas.aemeasurable
      _ = ∫⁻ y, Kd (i + 1) y * g (s + y) := by
          refine lintegral_congr fun y => ?_
          simp_rw [← mul_assoc]
          have h1 : Measurable fun a => Kd 0 a * Kd i (y - a) :=
            (measurable_Kd 0).mul ((measurable_Kd i).comp (by fun_prop))
          rw [lintegral_mul_const _ h1, Kd_conv]

/-- `Σ_i x^i e^{−x}/i! = 1` on `[0,∞)`. -/
lemma tsum_Kd (x : ℝ) : ∑' i, Kd i x = (Ici (0 : ℝ)).indicator 1 x := by
  by_cases hx : 0 ≤ x
  · simp only [Kd, Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), Pi.one_apply]
    have hs : Summable fun i : ℕ => x ^ i * exp (-x) / i.factorial := by
      have := (Real.summable_pow_div_factorial x).mul_right (exp (-x))
      refine this.congr fun i => ?_
      ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs]
    have he : ∑' i : ℕ, x ^ i / i.factorial = exp x := by
      rw [congr_fun Real.exp_eq_exp_ℝ x, congr_fun NormedSpace.exp_eq_tsum_div x]
    have : ∑' i : ℕ, x ^ i * exp (-x) / i.factorial = exp x * exp (-x) := by
      rw [← he, ← tsum_mul_right]
      exact tsum_congr fun i => by ring
    rw [this, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  · simp [Kd, Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx)]

/-- **Campbell's formula**: `E Σ_i g(s + Γ_i) = ∫_{x ≥ 0} g(s + x) dx` for `g ≥ 0`. -/
theorem campbell (s : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ e, ∑' i, g (s + Gam e i) ∂nuE = ∫⁻ x in Ici (0 : ℝ), g (s + x) := by
  have h1 : ∀ i, AEMeasurable (fun e : ℕ → ℝ => g (s + Gam e i)) nuE := fun i =>
    (hg.comp ((measurable_Gam i).const_add s)).aemeasurable
  have h2 : ∀ i, AEMeasurable (fun x => Kd i x * g (s + x)) volume := fun i =>
    ((measurable_Kd i).mul (hg.comp (measurable_const_add s))).aemeasurable
  rw [lintegral_tsum h1]
  simp_rw [fun i => lintegral_Gam i s hg]
  rw [← lintegral_tsum h2,
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.tsum_mul_right, tsum_Kd]
  by_cases hx : 0 ≤ x
  · simp [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
  · simp [Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx)]

/-! ### The Laplace functional -/

lemma integral_nuE_cons {G : (ℕ → ℝ) → ℝ} (hG : Measurable G) {C : ℝ} (hb : ∀ e, |G e| ≤ C) :
    ∫ e, G e ∂nuE = ∫ a, ∫ f, G (cn a f) ∂nuE ∂eM := by
  conv_lhs => rw [← nuE_cons]
  rw [integral_map measurable_cn.aemeasurable hG.aestronglyMeasurable]
  refine integral_prod (fun x : ℝ × (ℕ → ℝ) => G (cn x.1 x.2)) ?_
  exact Integrable.of_bound (hG.comp measurable_cn).aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb _)

/-- The density of `Exp(1)`, for bounded integrands. -/
lemma integral_eM {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂eM = ∫ x in Ici (0 : ℝ), exp (-x) * g x := by
  have hd : Measurable (gammaPDF 1 1) := by
    unfold gammaPDF; exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 1)
  rw [show eM = volume.withDensity (gammaPDF 1 1) from rfl,
    integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have := exponentialPDF_eq 1 x
  simp only [exponentialPDF, exponentialPDFReal, one_mul] at this
  simp only [smul_eq_mul]
  rw [show gammaPDF 1 1 x = ENNReal.ofReal (gammaPDFReal 1 1 x) from rfl, this]
  by_cases hx : 0 ≤ x
  · simp [hx, Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), (exp_pos _).le]
  · simp [hx, Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx)]

section Laplace

variable {h : ℝ → ℝ}

/-- `F_n(s) = E ∏_{i<n} h(s + Γ_i)`. -/
def Fn (h : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ := ∫ e, ∏ i ∈ range n, h (s + Gam e i) ∂nuE

/-- The hypotheses on `h`. -/
structure LapOK (h : ℝ → ℝ) : Prop where
  cont : Continuous h
  nonneg : ∀ x, 0 ≤ h x
  le_one : ∀ x, h x ≤ 1
  int : IntegrableOn (fun x => 1 - h x) (Ioi 0)

variable (hh : LapOK h)
include hh

lemma prod_mem (n : ℕ) (y : ℕ → ℝ) : 0 ≤ ∏ i ∈ range n, h (y i) ∧ ∏ i ∈ range n, h (y i) ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => hh.nonneg _, Finset.prod_le_one₀ (fun i _ => hh.nonneg _) fun i _ => hh.le_one _⟩

lemma measurable_prodG (n : ℕ) : Measurable fun p : ℝ × (ℕ → ℝ) => ∏ i ∈ range n, h (p.1 + Gam p.2 i) :=
  Finset.measurable_prod _ fun i _ => hh.cont.measurable.comp (measurable_fst.add ((measurable_Gam i).comp measurable_snd))

lemma Fn_mem (n : ℕ) (s : ℝ) : 0 ≤ Fn h n s ∧ Fn h n s ≤ 1 := by
  refine ⟨integral_nonneg fun e => (prod_mem hh n _).1, ?_⟩
  calc Fn h n s ≤ ∫ _e, (1 : ℝ) ∂nuE := integral_mono_of_nonneg (Eventually.of_forall fun e => (prod_mem hh n _).1)
        (integrable_const _) (Eventually.of_forall fun e => (prod_mem hh n _).2)
    _ = 1 := by simp

lemma measurable_Fn (n : ℕ) : Measurable (Fn h n) :=
  ((measurable_prodG hh n).stronglyMeasurable.integral_prod_right' (ν := nuE)).measurable

lemma Fn_anti (n : ℕ) (s : ℝ) : Fn h (n + 1) s ≤ Fn h n s := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun e => (prod_mem hh _ _).1) ?_
    (Eventually.of_forall fun e => ?_)
  · exact Integrable.of_bound ((measurable_prodG hh n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun e => by
        rw [Real.norm_eq_abs, abs_of_nonneg (prod_mem hh n _).1]; exact (prod_mem hh n _).2)
  · simp only
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (prod_mem hh n _).1 (hh.le_one _)

/-- The recursion `F_{n+1}(s) = E h(s + e) F_n(s + e)`. -/
lemma Fn_succ (n : ℕ) (s : ℝ) : Fn h (n + 1) s = ∫ a, h (s + a) * Fn h n (s + a) ∂eM := by
  unfold Fn
  have hm : Measurable fun e : ℕ → ℝ => ∏ i ∈ range (n + 1), h (s + Gam e i) :=
    (measurable_prodG hh (n + 1)).comp (measurable_const.prodMk measurable_id)
  rw [integral_nuE_cons hm (C := 1)
    fun e => by rw [abs_of_nonneg (prod_mem hh _ _).1]; exact (prod_mem hh _ _).2]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun f => ?_)
  simp only
  rw [Finset.prod_range_succ', Gam_cn_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Gam_cn_succ, add_assoc]

/-- `F = lim F_n = inf_n F_n`. -/
def Flim (h : ℝ → ℝ) (s : ℝ) : ℝ := ⨅ n, Fn h n s

omit hh in
lemma bdd_Fn (hh : LapOK h) (s : ℝ) : BddBelow (Set.range fun n => Fn h n s) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact (Fn_mem hh n s).1⟩

lemma Fn_tendsto (s : ℝ) : Tendsto (fun n => Fn h n s) atTop (𝓝 (Flim h s)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => Fn_anti hh n s) (bdd_Fn hh s)

lemma Flim_mem (s : ℝ) : 0 ≤ Flim h s ∧ Flim h s ≤ 1 :=
  ⟨le_ciInf fun n => (Fn_mem hh n s).1, (ciInf_le (bdd_Fn hh s) 0).trans (Fn_mem hh 0 s).2⟩

lemma measurable_Flim : Measurable (Flim h) :=
  measurable_of_tendsto_metrizable (fun n => measurable_Fn hh n) (tendsto_pi_nhds.2 fun s => Fn_tendsto hh s)

/-- The renewal equation `F(s) = E h(s + e) F(s + e)`. -/
lemma Flim_eq (s : ℝ) : Flim h s = ∫ a, h (s + a) * Flim h (s + a) ∂eM := by
  have h1 : Tendsto (fun n => Fn h (n + 1) s) atTop (𝓝 (Flim h s)) :=
    (Fn_tendsto hh s).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => ∫ a, h (s + a) * Fn h n (s + a) ∂eM) atTop
      (𝓝 (∫ a, h (s + a) * Flim h (s + a) ∂eM)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_) (integrable_const _)
      (fun n => Eventually.of_forall fun a => ?_) (Eventually.of_forall fun a => ?_)
    · exact ((hh.cont.measurable.comp (measurable_const_add s)).mul
        ((measurable_Fn hh n).comp (measurable_const_add s))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh.nonneg _) (Fn_mem hh n _).1)]
      calc h (s + a) * Fn h n (s + a) ≤ 1 * 1 := mul_le_mul (hh.le_one _) (Fn_mem hh n _).2 (Fn_mem hh n _).1 zero_le_one
        _ = 1 := one_mul 1
    · exact (Fn_tendsto hh (s + a)).const_mul _
  simp_rw [Fn_succ hh] at h1
  exact tendsto_nhds_unique h1 h2

omit hh in
/-- `1 − ∏_{i<n} y_i ≤ Σ_{i<n} (1 − y_i)` for `y_i ∈ [0,1]`. -/
lemma one_sub_prod_le (n : ℕ) {y : ℕ → ℝ} (h0 : ∀ i, 0 ≤ y i) (h1 : ∀ i, y i ≤ 1) :
    1 - ∏ i ∈ range n, y i ≤ ∑ i ∈ range n, (1 - y i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hp : 0 ≤ ∏ i ∈ range n, y i := Finset.prod_nonneg fun i _ => h0 i
    have hp1 : ∏ i ∈ range n, y i ≤ 1 := Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i
    nlinarith [h0 n, h1 n]

/-- The lower bound `F(s) ≥ 1 − ∫_{y > s} (1 − h)`, from Campbell's formula. -/
lemma Flim_lower {s : ℝ} (hs : 0 ≤ s) : 1 - ∫ y in Ioi s, (1 - h y) ≤ Flim h s := by
  refine le_ciInf fun n => ?_
  have hg : Measurable fun y => ENNReal.ofReal (1 - h y) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hh.cont.measurable)
  have hint : IntegrableOn (fun y => 1 - h y) (Ioi s) := hh.int.mono_set (Ioi_subset_Ioi hs)
  have hpos : ∀ y, 0 ≤ 1 - h y := fun y => sub_nonneg.2 (hh.le_one y)
  -- `∫_{y > s} (1 − h) = ∫⁻ Σ_i (1 − h(s + Γ_i))`
  have hcamp : ENNReal.ofReal (∫ y in Ioi s, (1 - h y)) = ∫⁻ e, ∑' i, ENNReal.ofReal (1 - h (s + Gam e i)) ∂nuE := by
    rw [campbell s (g := fun y => ENNReal.ofReal (1 - h y)) hg, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall hpos), ← setLIntegral_congr Ioi_ae_eq_Ici,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_right_eq_self ((Ioi s).indicator fun y => ENNReal.ofReal (1 - h y)) s]
    refine lintegral_congr fun x => ?_
    by_cases h0 : 0 < x
    · rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h0),
        Set.indicator_of_mem (show x + s ∈ Ioi s by simpa using h0), add_comm]
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) by simpa using h0),
        Set.indicator_of_notMem (show x + s ∉ Ioi s by simpa using h0)]
  -- `1 − F_n(s) ≤ E Σ_{i<n} (1 − h(s + Γ_i)) ≤ ∫_{y > s} (1 − h)`
  have hm : Measurable fun e : ℕ → ℝ => ∏ i ∈ range n, h (s + Gam e i) :=
    (measurable_prodG hh n).comp (measurable_const.prodMk measurable_id)
  have hms : Measurable fun e : ℕ → ℝ => ∑ i ∈ range n, (1 - h (s + Gam e i)) :=
    Finset.measurable_sum _ fun i _ => measurable_const.sub (hh.cont.measurable.comp ((measurable_Gam i).const_add s))
  have hsum_nn : ∀ e, 0 ≤ ∑ i ∈ range n, (1 - h (s + Gam e i)) := fun e => Finset.sum_nonneg fun i _ => hpos _
  have hle : ∫ e, ∑ i ∈ range n, (1 - h (s + Gam e i)) ∂nuE ≤ ∫ y in Ioi s, (1 - h y) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hsum_nn) hms.aestronglyMeasurable]
    rw [← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun y _ => hpos y)]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
    rw [hcamp]
    refine lintegral_mono fun e => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hpos _]
    exact Summable.sum_le_tsum _ (fun _ _ => zero_le) CompleteLattice.summable
  have hint1 : Integrable (fun e : ℕ → ℝ => ∏ i ∈ range n, h (s + Gam e i)) nuE :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun e => by
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_mem hh n _).1]; exact (prod_mem hh n _).2)
  have hint2 : Integrable (fun e : ℕ → ℝ => ∑ i ∈ range n, (1 - h (s + Gam e i))) nuE :=
    Integrable.of_bound hms.aestronglyMeasurable n (Eventually.of_forall fun e => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hsum_nn e)]
      calc ∑ i ∈ range n, (1 - h (s + Gam e i)) ≤ ∑ i ∈ range n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by linarith [hh.nonneg (s + Gam e i)]
        _ = n := by simp)
  have : 1 - Fn h n s ≤ ∫ e, ∑ i ∈ range n, (1 - h (s + Gam e i)) ∂nuE := by
    have e1 : 1 - Fn h n s = ∫ e, (1 - ∏ i ∈ range n, h (s + Gam e i)) ∂nuE := by
      rw [integral_sub (integrable_const _) hint1]; simp [Fn]
    rw [e1]
    exact integral_mono ((integrable_const _).sub hint1) hint2 fun e =>
      one_sub_prod_le n (y := fun i => h (s + Gam e i)) (fun i => hh.nonneg _) fun i => hh.le_one _
  linarith

/-! ### Solving the renewal equation -/

/-- `k(y) = e^{−y} h(y) F(y)`. -/
def kF (h : ℝ → ℝ) (y : ℝ) : ℝ := exp (-y) * h y * Flim h y

lemma measurable_kF : Measurable (kF h) :=
  (measurable_exp.comp measurable_neg).mul hh.cont.measurable |>.mul (measurable_Flim hh)

lemma kF_bd (y : ℝ) : |kF h y| ≤ exp (-y) := by
  unfold kF
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (hh.nonneg _)) (Flim_mem hh y).1)]
  calc exp (-y) * h y * Flim h y ≤ exp (-y) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hh.le_one _) (exp_pos _).le) (Flim_mem hh y).2
          (Flim_mem hh y).1 (by positivity)
    _ = exp (-y) := by ring

lemma kF_int (c : ℝ) : IntegrableOn (kF h) (Ioi c) :=
  Integrable.mono' (integrableOn_exp_neg_Ioi c) (measurable_kF hh).aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact kF_bd hh y)

lemma kF_ii (a b : ℝ) : IntervalIntegrable (kF h) volume a b := by
  rw [intervalIntegrable_iff]
  exact (kF_int hh (min a b)).mono_set Ioc_subset_Ioi_self

/-- `e^{−s} F(s) = ∫_{y > s} k(y) dy`. -/
lemma G_eq (s : ℝ) : exp (-s) * Flim h s = ∫ y in Ioi s, kF h y := by
  have hm : Measurable fun a => h (s + a) * Flim h (s + a) :=
    (hh.cont.measurable.comp (measurable_const_add s)).mul ((measurable_Flim hh).comp (measurable_const_add s))
  rw [Flim_eq hh s, integral_eM hm, ← integral_const_mul, ← setIntegral_congr_set Ioi_ae_eq_Ici]
  have e1 : ∀ x, exp (-s) * (exp (-x) * (h (s + x) * Flim h (s + x))) = kF h (s + x) := fun x => by
    simp only [kF, neg_add, Real.exp_add]; ring
  simp_rw [e1]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi s).indicator (kF h)) s]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases h0 : 0 < x
  · simp only
    rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h0),
      Set.indicator_of_mem (show x + s ∈ Ioi s by simpa using h0), add_comm]
  · simp only
    rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) by simpa using h0),
      Set.indicator_of_notMem (show x + s ∉ Ioi s by simpa using h0)]

lemma G_prim (s : ℝ) : exp (-s) * Flim h s = Flim h 0 - ∫ y in (0 : ℝ)..s, kF h y := by
  have := intervalIntegral.integral_Ioi_sub_Ioi' (kF_int hh 0) (kF_int hh s)
  have h0 := G_eq hh 0
  rw [neg_zero, Real.exp_zero, one_mul] at h0
  rw [G_eq hh s, ← this, ← h0]; ring

lemma Flim_cont : Continuous (Flim h) := by
  have e : Flim h = fun s => exp s * (Flim h 0 - ∫ y in (0 : ℝ)..s, kF h y) := by
    funext s
    rw [← G_prim hh s, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [e]
  exact continuous_exp.mul (continuous_const.sub (intervalIntegral.continuous_primitive (kF_ii hh) 0))

lemma kF_cont : Continuous (kF h) :=
  ((continuous_exp.comp continuous_neg).mul hh.cont).mul (Flim_cont hh)

/-- The solution: `F(s) = F(0) exp ∫_0^s (1 − h)`. -/
lemma Flim_sol (s : ℝ) : Flim h s = Flim h 0 * exp (∫ y in (0 : ℝ)..s, (1 - h y)) := by
  set P : ℝ → ℝ := fun s => ∫ y in (0 : ℝ)..s, kF h y
  set Hh : ℝ → ℝ := fun s => ∫ y in (0 : ℝ)..s, h y
  have hP : ∀ s, HasDerivAt P (kF h s) s := fun s => ((kF_cont hh).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hH : ∀ s, HasDerivAt Hh (h s) s := fun s => (hh.cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  set Φ : ℝ → ℝ := fun s => (Flim h 0 - P s) * exp (Hh s)
  have hΦ : ∀ s, HasDerivAt Φ (-kF h s * exp (Hh s) + (Flim h 0 - P s) * (exp (Hh s) * h s)) s := fun s =>
    ((hasDerivAt_const s (Flim h 0)).sub (hP s)).mul ((hH s).exp) |>.congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hΦ0 : ∀ s, deriv Φ s = 0 := fun s => by
    rw [(hΦ s).deriv]
    have := G_prim hh s
    simp only [P] at this ⊢
    rw [← this]; simp only [kF]; ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hΦ s).differentiableAt) hΦ0 s 0
  simp only [Φ, P, Hh, intervalIntegral.integral_same, sub_zero, Real.exp_zero, mul_one] at hc
  rw [← G_prim hh s] at hc
  have e2 : ∫ y in (0 : ℝ)..s, (1 - h y) = s - ∫ y in (0 : ℝ)..s, h y := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hh.cont.intervalIntegrable _ _)]
    simp
  rw [e2, Real.exp_sub, ← hc]
  field_simp
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- `F(0) = exp(−∫_0^∞ (1 − h))`. -/
lemma Flim_zero : Flim h 0 = exp (-∫ x in Ioi 0, (1 - h x)) := by
  set I := ∫ x in Ioi 0, (1 - h x)
  have hJ : Tendsto (fun s => ∫ y in (0 : ℝ)..s, (1 - h y)) atTop (𝓝 I) :=
    intervalIntegral_tendsto_integral_Ioi 0 hh.int tendsto_id
  have h1 : Tendsto (Flim h) atTop (𝓝 (Flim h 0 * exp I)) := by
    have := (Real.continuous_exp.tendsto I |>.comp hJ).const_mul (Flim h 0)
    exact this.congr' (Eventually.of_forall fun s => (Flim_sol hh s).symm)
  have h2 : Tendsto (Flim h) atTop (𝓝 1) := by
    have ht : Tendsto (fun s => ∫ y in Ioi s, (1 - h y)) atTop (𝓝 0) := by
      have := hJ.const_sub I
      rw [sub_self] at this
      refine this.congr' (eventually_ge_atTop 0 |>.mono fun s hs => ?_)
      rw [← intervalIntegral.integral_Ioi_sub_Ioi hh.int hs]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.const_sub (1 : ℝ)) tendsto_const_nhds
      (eventually_ge_atTop 0 |>.mono fun s hs => Flim_lower hh hs)
      (Eventually.of_forall fun s => (Flim_mem hh s).2)
  have := tendsto_nhds_unique h1 h2
  rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_left this

/-- **The Laplace functional of the arrivals**: `E ∏_{i<n} h(Γ_i) → exp(−∫_0^∞ (1 − h))` for continuous `h` with values
in `[0,1]` and `1 − h` integrable on `(0,∞)`. -/
theorem laplace :
    Tendsto (fun n => ∫ e, ∏ i ∈ range n, h (Gam e i) ∂nuE) atTop (𝓝 (exp (-∫ x in Ioi 0, (1 - h x)))) := by
  rw [← Flim_zero hh]
  simpa [Fn] using Fn_tendsto hh 0

end Laplace

/-! ### The stable integral -/

section Stable

variable {ζ : ℝ}

/-- `k(y) = 1 − exp(−y^{−1/ζ})`. -/
def kS (ζ : ℝ) (y : ℝ) : ℝ := 1 - exp (-(y ^ (-1 / ζ)))

lemma kS_mem {y : ℝ} (hy : 0 ≤ y) : 0 ≤ kS ζ y ∧ kS ζ y ≤ 1 := by
  unfold kS
  have h0 : 0 ≤ y ^ (-1 / ζ) := rpow_nonneg hy _
  refine ⟨?_, by linarith [exp_pos (-(y ^ (-1 / ζ)))]⟩
  have : exp (-(y ^ (-1 / ζ))) ≤ 1 := exp_le_one_iff.2 (by linarith)
  linarith

lemma measurable_kS : Measurable (kS ζ) := by unfold kS; fun_prop

/-- `k` is integrable on `(0,∞)` for `ζ ∈ (0,1)`. -/
lemma kS_int (hζ : ζ ∈ Ioo (0 : ℝ) 1) : IntegrableOn (kS ζ) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · refine Integrable.of_bound (C := 1) measurable_kS.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (kS_mem hy.1.le).1]; exact (kS_mem hy.1.le).2
  · have hlt : -1 / ζ < -1 := by
      rw [div_lt_iff₀ hζ.1]; nlinarith [hζ.2]
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one) measurable_kS.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
    have hy0 : (0 : ℝ) ≤ y := le_of_lt (lt_trans zero_lt_one hy)
    rw [Real.norm_eq_abs, abs_of_nonneg (kS_mem hy0).1]
    unfold kS
    linarith [add_one_le_exp (-(y ^ (-1 / ζ)))]

/-- `K_ζ = ∫_0^∞ (1 − exp(−y^{−1/ζ})) dy` (which is `Γ(1−ζ)`; the value is not needed). -/
def Kζ (ζ : ℝ) : ℝ := ∫ y in Ioi 0, kS ζ y

lemma Kζ_nonneg : 0 ≤ Kζ ζ := setIntegral_nonneg measurableSet_Ioi fun y hy => (kS_mem (le_of_lt hy)).1

/-- **Scaling**: `∫_0^∞ (1 − exp(−a x^{−1/ζ})) dx = a^ζ K_ζ` for `a ≥ 0`. -/
lemma int_scale (hζ : ζ ∈ Ioo (0 : ℝ) 1) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi 0, (1 - exp (-(a * x ^ (-1 / ζ)))) = a ^ ζ * Kζ ζ := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [zero_rpow hζ.1.ne']
  set b := a ^ ζ
  have hb : 0 < b := rpow_pos_of_pos ha ζ
  have key : ∀ y, 0 < y → 1 - exp (-(a * (b * y) ^ (-1 / ζ))) = kS ζ y := fun y hy => by
    unfold kS
    rw [mul_rpow hb.le hy.le, ← rpow_mul ha.le, show ζ * (-1 / ζ) = -1 by have := hζ.1.ne'; field_simp, ← mul_assoc,
      rpow_neg_one, mul_inv_cancel₀ ha.ne', one_mul]
  have := integral_comp_mul_left_Ioi' (fun x => 1 - exp (-(a * x ^ (-1 / ζ)))) 0 hb
  rw [mul_zero] at this
  rw [← this, smul_eq_mul, Kζ]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => key y hy

/-- The same in `ℝ≥0∞`. -/
lemma lint_scale (hζ : ζ ∈ Ioo (0 : ℝ) 1) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (1 - exp (-(a * x ^ (-1 / ζ)))) = ENNReal.ofReal (a ^ ζ * Kζ ζ) := by
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ 1 - exp (-(a * x ^ (-1 / ζ))) := fun x hx => by
    have : 0 ≤ a * x ^ (-1 / ζ) := mul_nonneg ha (rpow_nonneg (le_of_lt hx) _)
    linarith [exp_le_one_iff.2 (show -(a * x ^ (-1 / ζ)) ≤ 0 by linarith)]
  have hint : IntegrableOn (fun x => 1 - exp (-(a * x ^ (-1 / ζ)))) (Ioi 0) := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    set b := a ^ ζ
    have hb : 0 < b := rpow_pos_of_pos ha' ζ
    have hk : Integrable ((Ioi (0 : ℝ)).indicator (kS ζ)) := (integrable_indicator_iff measurableSet_Ioi).2 (kS_int hζ)
    have hk' := hk.comp_mul_left' (inv_ne_zero hb.ne')
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hk'.congr (Eventually.of_forall fun x => ?_)
    simp only
    by_cases hx : 0 < x
    · have hx' : 0 < b⁻¹ * x := mul_pos (inv_pos.2 hb) hx
      rw [Set.indicator_of_mem (show b⁻¹ * x ∈ Ioi (0 : ℝ) from hx'), Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
      unfold kS
      rw [mul_rpow (inv_pos.2 hb).le hx.le, inv_rpow hb.le, ← rpow_neg hb.le, ← rpow_mul ha'.le,
        show ζ * -(-1 / ζ) = 1 by have := hζ.1.ne'; field_simp, rpow_one]
    · have hx' : ¬ 0 < b⁻¹ * x := fun h => hx (by
        have := (mul_pos_iff_of_pos_left (inv_pos.2 hb)).1 h; exact this)
      rw [Set.indicator_of_notMem (show b⁻¹ * x ∉ Ioi (0 : ℝ) from hx'),
        Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall hnn)), int_scale hζ ha]

/-! ### Marks -/

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {Z : Ω → ℝ}

/-- The hypotheses on the marks: `Z ≥ 0`, `E Z^ζ < ∞`, `ζ ∈ (0,1)`. -/
structure MarkOK (ρ : Measure Ω) (Z : Ω → ℝ) (ζ : ℝ) : Prop where
  meas : Measurable Z
  nonneg : ∀ ω, 0 ≤ Z ω
  mom : Integrable (fun ω => Z ω ^ ζ) ρ
  hζ : ζ ∈ Ioo (0 : ℝ) 1

/-- `φ(a) = E e^{−aZ}`. -/
def phiZ (ρ : Measure Ω) (Z : Ω → ℝ) (a : ℝ) : ℝ := ∫ ω, exp (-(a * Z ω)) ∂ρ

/-- `P(Z = 0) = lim_{a→∞} φ(a)`. -/
def p0Z (ρ : Measure Ω) (Z : Ω → ℝ) : ℝ := ρ.real {ω | Z ω = 0}

/-- `h_t(x) = φ(t x^{−1/ζ})` for `x > 0`, and `P(Z = 0)` for `x ≤ 0`. -/
def hS (ρ : Measure Ω) (Z : Ω → ℝ) (ζ t x : ℝ) : ℝ := if 0 < x then phiZ ρ Z (t * x ^ (-1 / ζ)) else p0Z ρ Z

variable (hZ : MarkOK ρ Z ζ)
include hZ

lemma meas_expZ (a : ℝ) : Measurable fun ω => exp (-(a * Z ω)) := (measurable_const.mul hZ.meas).neg.exp

lemma exp_mem {a : ℝ} (ha : 0 ≤ a) (ω : Ω) : 0 ≤ exp (-(a * Z ω)) ∧ exp (-(a * Z ω)) ≤ 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.2 (by nlinarith [hZ.nonneg ω])⟩

lemma int_expZ {a : ℝ} (ha : 0 ≤ a) : Integrable (fun ω => exp (-(a * Z ω))) ρ :=
  Integrable.of_bound (meas_expZ hZ a).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (exp_mem hZ ha ω).1]; exact (exp_mem hZ ha ω).2)

lemma phiZ_mem {a : ℝ} (ha : 0 ≤ a) : 0 ≤ phiZ ρ Z a ∧ phiZ ρ Z a ≤ 1 := by
  refine ⟨integral_nonneg fun ω => (exp_mem hZ ha ω).1, ?_⟩
  calc phiZ ρ Z a ≤ ∫ _ω, (1 : ℝ) ∂ρ := integral_mono (int_expZ hZ ha) (integrable_const _) fun ω => (exp_mem hZ ha ω).2
    _ = 1 := by simp

lemma phiZ_contOn : ContinuousOn (phiZ ρ Z) (Ici 0) :=
  continuousOn_of_dominated (F := fun a ω => exp (-(a * Z ω))) (bound := fun _ => (1 : ℝ))
    (fun a _ => (meas_expZ hZ a).aestronglyMeasurable)
    (fun a ha => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (exp_mem hZ ha ω).1]; exact (exp_mem hZ ha ω).2)
    (integrable_const _) (Eventually.of_forall fun ω => (by fun_prop : Continuous fun a : ℝ => exp (-(a * Z ω))).continuousOn)

lemma phiZ_tendsto : Tendsto (phiZ ρ Z) atTop (𝓝 (p0Z ρ Z)) := by
  have hmeas : MeasurableSet {ω | Z ω = 0} := hZ.meas (measurableSet_singleton 0)
  have := tendsto_integral_filter_of_dominated_convergence (μ := ρ) (l := atTop) (fun _ => (1 : ℝ))
    (F := fun a ω => exp (-(a * Z ω))) (f := {ω | Z ω = 0}.indicator 1)
    (Eventually.of_forall fun a => (meas_expZ hZ a).aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun a ha => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (exp_mem hZ ha ω).1]; exact (exp_mem hZ ha ω).2)
    (integrable_const _)
    (Eventually.of_forall fun ω => by
      rcases (hZ.nonneg ω).eq_or_lt with h0 | hω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | Z ω = 0} from h0.symm)]
        simp [← h0]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z ω = 0} from hω.ne')]
        have : Tendsto (fun a : ℝ => -(a * Z ω)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hω)
        exact Real.tendsto_exp_atBot.comp this)
  rw [integral_indicator_one hmeas] at this
  exact this

lemma p0Z_mem : 0 ≤ p0Z ρ Z ∧ p0Z ρ Z ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

lemma hS_cont {t : ℝ} (ht : 0 < t) : Continuous (hS ρ Z ζ t) := by
  have hpos : ∀ x, 0 < x → 0 ≤ t * x ^ (-1 / ζ) := fun x hx => mul_nonneg ht.le (rpow_nonneg hx.le _)
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (continuousAt_const (y := p0Z ρ Z)).congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [hS, not_lt.2 (le_of_lt (show y < 0 from hy))]
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (continuousWithinAt_const (b := p0Z ρ Z)).congr (fun y hy => ?_) (by simp [hS])
      simp [hS, not_lt.2 (show y ≤ 0 from hy)]
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      have hval : hS ρ Z ζ t 0 = p0Z ρ Z := by simp [hS]
      rw [ContinuousWithinAt, hval]
      have h1 : Tendsto (fun x : ℝ => t * x ^ (-1 / ζ)) (𝓝[>] 0) atTop := by
        have hc : 0 < 1 / ζ := one_div_pos.2 hZ.hζ.1
        have h2 : Tendsto (fun x : ℝ => x⁻¹ ^ (1 / ζ)) (𝓝[>] 0) atTop :=
          (tendsto_rpow_atTop hc).comp tendsto_inv_nhdsGT_zero
        refine (h2.const_mul_atTop ht).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [inv_rpow (le_of_lt hx), ← rpow_neg (le_of_lt hx), neg_div]
      refine (phiZ_tendsto hZ |>.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [hS, show (0 : ℝ) < x from hx]
  · have h1 : ContinuousAt (fun x : ℝ => t * x ^ (-1 / ζ)) x :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx.ne'))
    have h2 : ContinuousAt (phiZ ρ Z) (t * x ^ (-1 / ζ)) :=
      (phiZ_contOn hZ).continuousAt (Ici_mem_nhds (mul_pos ht (rpow_pos_of_pos hx _)))
    refine (ContinuousAt.comp (g := phiZ ρ Z) (f := fun x : ℝ => t * x ^ (-1 / ζ)) h2 h1).congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [hS, show (0 : ℝ) < y from hy]

/-- `∫_0^∞ (1 − h_t) = t^ζ K_ζ E Z^ζ`, in `ℝ≥0∞`. -/
lemma lint_hS {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (1 - hS ρ Z ζ t x) = ENNReal.ofReal (t ^ ζ * Kζ ζ * ∫ ω, Z ω ^ ζ ∂ρ) := by
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (1 - hS ρ Z ζ t x) =
      ∫⁻ ω, ENNReal.ofReal (1 - exp (-((t * Z ω) * x ^ (-1 / ζ)))) ∂ρ := fun x hx => by
    have ha : 0 ≤ t * x ^ (-1 / ζ) := mul_nonneg ht.le (rpow_nonneg (le_of_lt hx) _)
    simp only [hS, show (0 : ℝ) < x from hx, ite_true, phiZ]
    have hi : Integrable (fun ω => 1 - exp (-(t * x ^ (-1 / ζ) * Z ω))) ρ := (integrable_const _).sub (int_expZ hZ ha)
    rw [show (1 : ℝ) - ∫ ω, exp (-(t * x ^ (-1 / ζ) * Z ω)) ∂ρ = ∫ ω, (1 - exp (-(t * x ^ (-1 / ζ) * Z ω))) ∂ρ by
      rw [integral_sub (integrable_const _) (int_expZ hZ ha)]; simp,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => sub_nonneg.2 (exp_mem hZ ha ω).2)]
    refine lintegral_congr fun ω => ?_
    congr 3; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
  have hm : Measurable fun p : ℝ × Ω => ENNReal.ofReal (1 - exp (-((t * Z p.2) * p.1 ^ (-1 / ζ)))) := by
    have : Measurable fun p : ℝ × Ω => p.1 ^ (-1 / ζ) := measurable_fst.pow_const _
    exact ENNReal.measurable_ofReal.comp (measurable_const.sub
      ((measurable_const.mul (hZ.meas.comp measurable_snd)).mul this).neg.exp)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [fun ω => lint_scale hZ.hζ (mul_nonneg ht.le (hZ.nonneg ω))]
  have hint : Integrable (fun ω => (t * Z ω) ^ ζ * Kζ ζ) ρ := by
    have : (fun ω => (t * Z ω) ^ ζ * Kζ ζ) = fun ω => (t ^ ζ * Kζ ζ) * Z ω ^ ζ := funext fun ω => by
      rw [mul_rpow ht.le (hZ.nonneg ω)]; ring
    rw [this]; exact hZ.mom.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω =>
    mul_nonneg (rpow_nonneg (mul_nonneg ht.le (hZ.nonneg ω)) _) Kζ_nonneg)]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [mul_rpow ht.le (hZ.nonneg ω)]; ring

lemma hS_mem {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 ≤ hS ρ Z ζ t x ∧ hS ρ Z ζ t x ≤ 1 := by
  unfold hS
  split_ifs with hx
  · exact phiZ_mem hZ (mul_nonneg ht.le (rpow_nonneg hx.le _))
  · exact p0Z_mem hZ

lemma hS_lap {t : ℝ} (ht : 0 < t) : LapOK (hS ρ Z ζ t) := by
  refine ⟨hS_cont hZ ht, fun x => (hS_mem hZ ht x).1, fun x => (hS_mem hZ ht x).2, ?_⟩
  have hfin := lint_hS hZ ht
  have hnn : ∀ x, 0 ≤ 1 - hS ρ Z ζ t x := fun x => sub_nonneg.2 (hS_mem hZ ht x).2
  have hmeas : Measurable fun x => 1 - hS ρ Z ζ t x := measurable_const.sub (hS_cont hZ ht).measurable
  refine (integrable_toReal_of_lintegral_ne_top (μ := volume.restrict (Ioi 0))
    (ENNReal.measurable_ofReal.comp hmeas).aemeasurable (by simp only [Function.comp_def]; rw [hfin]; exact ENNReal.ofReal_ne_top)).congr
    (Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (hnn x)]

lemma int_hS {t : ℝ} (ht : 0 < t) : ∫ x in Ioi 0, (1 - hS ρ Z ζ t x) = t ^ ζ * Kζ ζ * ∫ ω, Z ω ^ ζ ∂ρ := by
  have hnn : ∀ x, 0 ≤ 1 - hS ρ Z ζ t x := fun x => sub_nonneg.2 (hS_mem hZ ht x).2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
    (measurable_const.sub (hS_cont hZ ht).measurable).aestronglyMeasurable, lint_hS hZ ht,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (rpow_nonneg ht.le _) Kζ_nonneg)
      (integral_nonneg fun ω => rpow_nonneg (hZ.nonneg ω) _))]

/-! ### The Laplace transform of the weighted sum -/

/-- `e^{−ts}` on `[0,∞]`, with `e^{−t∞} = 0`. -/
def gL (t : ℝ) (s : ℝ≥0∞) : ℝ := if s = ⊤ then 0 else exp (-(t * s.toReal))

omit hZ in
lemma gL_mem {t : ℝ} (ht : 0 ≤ t) (s : ℝ≥0∞) : 0 ≤ gL t s ∧ gL t s ≤ 1 := by
  unfold gL; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(exp_pos _).le, exp_le_one_iff.2 (by nlinarith [ENNReal.toReal_nonneg (a := s)])⟩

omit hZ in
lemma gL_cont {t : ℝ} (ht : 0 < t) : Continuous (gL t) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = ⊤
  · subst hs
    rw [ContinuousAt, show gL t ⊤ = 0 by simp [gL], Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ exp (-(t * N)) < ε := by
      obtain ⟨N, hN⟩ := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop ht))).eventually (gt_mem_nhds hε) |>.exists
      refine ⟨max N 0, le_max_right _ _, lt_of_le_of_lt (exp_le_exp.2 ?_) hN⟩
      simp only [Function.comp, id]; nlinarith [le_max_left N 0]
    filter_upwards [Ioi_mem_nhds (show ENNReal.ofReal N < ⊤ from ENNReal.ofReal_lt_top)] with s' hs'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gL_mem ht.le s').1]
    unfold gL; split_ifs with h
    · exact hε
    · refine lt_of_le_of_lt (exp_le_exp.2 ?_) hN
      have : N ≤ s'.toReal := by
        exact ((ENNReal.ofReal_lt_iff_lt_toReal hN0 h).1 hs').le
      nlinarith
  · have h1 : ContinuousAt (fun s : ℝ≥0∞ => exp (-(t * s.toReal))) s :=
      (Real.continuous_exp.continuousAt).comp ((continuousAt_const.mul (ENNReal.continuousAt_toReal hs)).neg)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with s' hs'
    simp [gL, hs']

omit hZ in
lemma gL_sum {t : ℝ} {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    gL t (∑ i ∈ range n, ENNReal.ofReal (a i)) = exp (-(t * ∑ i ∈ range n, a i)) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => ha i]
  simp [gL, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => ha i)]

/-- The weights `Γ_i^{−1/ζ}` (clamped at `0`, which happens on a null set only). -/
def wS (ζ : ℝ) (e : ℕ → ℝ) (i : ℕ) : ℝ := max (Gam e i) 0 ^ (-1 / ζ)

omit hZ in
lemma wS_nonneg (e : ℕ → ℝ) (i : ℕ) : 0 ≤ wS ζ e i := rpow_nonneg (le_max_right _ _) _

omit hZ in
lemma measurable_wS (i : ℕ) : Measurable fun e => wS ζ e i := ((measurable_Gam i).max measurable_const).pow_const _

/-- The joint law of the arrivals and of i.i.d. marks. -/
def muS (ρ : Measure Ω) : Measure ((ℕ → ℝ) × (ℕ → Ω)) := nuE.prod (Measure.infinitePi fun _ : ℕ => ρ)

omit hZ in
instance instMuS : IsProbabilityMeasure (muS ρ) := by unfold muS; infer_instance

/-- `S_Z = Σ_i Γ_i^{−1/ζ} Z_i`, in `[0,∞]`. -/
def SZ (Z : Ω → ℝ) (ζ : ℝ) (x : (ℕ → ℝ) × (ℕ → Ω)) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (wS ζ x.1 i * Z (x.2 i))

lemma measurable_SZ : Measurable (SZ Z ζ) :=
  Measurable.tsum fun i => ENNReal.measurable_ofReal.comp
    (((measurable_wS i).comp measurable_fst).mul (hZ.meas.comp ((measurable_pi_apply i).comp measurable_snd)))

omit hZ in
/-- Independent coordinates: `E ∏_{i<n} g_i(ω_i) = ∏_{i<n} E g_i`. -/
lemma integral_iid_prod (g : ℕ → Ω → ℝ) (hg : ∀ i, Measurable (g i)) (n : ℕ) :
    ∫ ω, ∏ i ∈ range n, g i (ω i) ∂(Measure.infinitePi fun _ : ℕ => ρ) = ∏ i ∈ range n, ∫ x, g i x ∂ρ := by
  have hf : AEStronglyMeasurable (fun y : (i : range n) → Ω => ∏ i : range n, g i (y i))
      (Measure.pi fun _ : range n => ρ) :=
    (Finset.measurable_prod (f := fun (i : range n) (y : (i : range n) → Ω) => g i (y i)) univ
      fun i _ => (hg i).comp (measurable_pi_apply i)).aestronglyMeasurable
  have := integral_restrict_infinitePi (μ := fun _ : ℕ => ρ) hf
  simp only [Finset.restrict] at this
  rw [← Finset.prod_coe_sort (range n) fun i => ∫ x, g i x ∂ρ,
    ← integral_fintype_prod_eq_prod (fun i : range n => g i), ← this]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact (Finset.prod_coe_sort (range n) fun i => g i (ω i)).symm

omit hZ in
lemma nuE_pos : ∀ᵐ e ∂nuE, ∀ j, 0 < e j := by
  refine ae_all_iff.2 fun j => ?_
  have hm := Measure.infinitePi_map_eval (fun _ : ℕ => eM) j
  have h0 : ∀ᵐ x ∂eM, 0 < x := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 < a} = Set.Iic 0 := by ext; simp
    rw [this, show eM = volume.withDensity (gammaPDF 1 1) from rfl, withDensity_apply _ measurableSet_Iic,
      ← setLIntegral_congr Iio_ae_eq_Iic]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have : ∀ᵐ x ∂(nuE.map fun e => e j), 0 < x := by unfold nuE; rw [hm]; exact h0
  exact ae_of_ae_map (measurable_pi_apply j).aemeasurable this

omit hZ in
lemma Gam_pos {e : ℕ → ℝ} (he : ∀ j, 0 < e j) (i : ℕ) : 0 < Gam e i :=
  Finset.sum_pos (fun j _ => he j) ⟨0, by simp⟩

/-- **The Laplace transform of `S_Z`**: `E e^{−t S_Z} = exp(−t^ζ K_ζ E Z^ζ)` for `t > 0`. -/
theorem lap_SZ {t : ℝ} (ht : 0 < t) :
    ∫ x, gL t (SZ Z ζ x) ∂muS ρ = exp (-(t ^ ζ * Kζ ζ * ∫ ω, Z ω ^ ζ ∂ρ)) := by
  set a : (ℕ → ℝ) × (ℕ → Ω) → ℕ → ℝ := fun x i => wS ζ x.1 i * Z (x.2 i)
  have ha : ∀ x i, 0 ≤ a x i := fun x i => mul_nonneg (wS_nonneg _ _) (hZ.nonneg _)
  have hma : ∀ i, Measurable fun x => a x i := fun i =>
    ((measurable_wS i).comp measurable_fst).mul (hZ.meas.comp ((measurable_pi_apply i).comp measurable_snd))
  -- partial sums
  have hpart : ∀ n, ∫ x, exp (-(t * ∑ i ∈ range n, a x i)) ∂muS ρ =
      ∫ e, ∏ i ∈ range n, phiZ ρ Z (t * wS ζ e i) ∂nuE := fun n => by
    have hm : Measurable fun x => exp (-(t * ∑ i ∈ range n, a x i)) :=
      (measurable_const.mul (Finset.measurable_sum _ fun i _ => hma i)).neg.exp
    have hb : ∀ x, ‖exp (-(t * ∑ i ∈ range n, a x i))‖ ≤ 1 := fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2 (by nlinarith [Finset.sum_nonneg fun i (_ : i ∈ range n) => ha x i])
    rw [muS, integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hb))]
    refine integral_congr_ae (Eventually.of_forall fun e => ?_)
    simp only [a]
    have : ∀ ω : ℕ → Ω, exp (-(t * ∑ i ∈ range n, wS ζ e i * Z (ω i))) =
        ∏ i ∈ range n, exp (-(t * wS ζ e i * Z (ω i))) := fun ω => by
      rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [this]
    exact integral_iid_prod (g := fun i z => exp (-(t * wS ζ e i * Z z))) (fun i => meas_expZ hZ _) n
  -- the right side converges by `laplace`
  have hR : Tendsto (fun n => ∫ e, ∏ i ∈ range n, phiZ ρ Z (t * wS ζ e i) ∂nuE) atTop
      (𝓝 (exp (-(t ^ ζ * Kζ ζ * ∫ ω, Z ω ^ ζ ∂ρ)))) := by
    rw [← int_hS hZ ht]
    refine (laplace (hS_lap hZ ht)).congr fun n => integral_congr_ae ?_
    filter_upwards [nuE_pos] with e he
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hS, Gam_pos he i, wS, max_eq_left (Gam_pos he i).le]
  -- the left side converges to `E gL_t(S_Z)`
  have hL : Tendsto (fun n => ∫ x, exp (-(t * ∑ i ∈ range n, a x i)) ∂muS ρ) atTop
      (𝓝 (∫ x, gL t (SZ Z ζ x) ∂muS ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_) (integrable_const _)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact (measurable_const.mul (Finset.measurable_sum _ fun i _ => hma i)).neg.exp.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2 (by nlinarith [Finset.sum_nonneg fun i (_ : i ∈ range n) => ha x i])
    · simp_rw [← gL_sum (t := t) (ha x)]
      exact ((gL_cont ht).tendsto _).comp (ENNReal.tendsto_nat_tsum _)
  simp_rw [hpart] at hL
  exact tendsto_nhds_unique hL hR

end Stable

/-! ### Uniqueness of Laplace transforms on `[0,∞]` -/

section Unique

open scoped BoundedContinuousFunction Pointwise

lemma gL_mul (t u : ℝ) (s : ℝ≥0∞) : gL t s * gL u s = gL (t + u) s := by
  unfold gL; split_ifs
  · simp
  · rw [← Real.exp_add]; congr 1; ring

/-- `s ↦ e^{−ts}` as a bounded continuous function, `t > 0`. -/
def gB (t : Ioi (0 : ℝ)) : ℝ≥0∞ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨gL t, gL_cont t.2⟩ 1 fun x y => by
    have hx := gL_mem (le_of_lt t.2) x; have hy := gL_mem (le_of_lt t.2) y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    rw [abs_le]; constructor <;> linarith

lemma gB_apply (t : Ioi (0 : ℝ)) (s : ℝ≥0∞) : gB t s = gL t s := rfl

/-- The generators: `1` and the `e^{−t·}`. -/
def GLs : Set (ℝ≥0∞ →ᵇ ℝ) := insert 1 (Set.range gB)

lemma GLs_mul {f g : ℝ≥0∞ →ᵇ ℝ} (hf : f ∈ GLs) (hg : g ∈ GLs) : f * g ∈ GLs := by
  rcases hf with rfl | ⟨t, rfl⟩
  · rw [one_mul]; exact hg
  rcases hg with rfl | ⟨u, rfl⟩
  · rw [mul_one]; exact Or.inr ⟨t, rfl⟩
  refine Or.inr ⟨⟨t + u, Set.mem_Ioi.2 (add_pos t.2 u.2)⟩, ?_⟩
  ext s
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, gB_apply]
  exact (gL_mul t u s).symm

lemma star_GL : star GLs = GLs := by
  ext f
  simp only [Set.mem_star]
  have : star f = f := by ext x; simp
  rw [this]

/-- `GLs` as a submonoid. -/
def GLm : Submonoid (ℝ≥0∞ →ᵇ ℝ) where
  carrier := GLs
  mul_mem' := GLs_mul
  one_mem' := Set.mem_insert _ _

/-- **Uniqueness**: probability measures on `[0,∞]` with the same Laplace transform agree. -/
theorem ext_gL {P P' : Measure ℝ≥0∞} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : ∀ t : ℝ, 0 < t → ∫ s, gL t s ∂P = ∫ s, gL t s ∂P') : P = P' := by
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := StarAlgebra.adjoin ℝ GLs) ?_ ?_
  · intro x y hxy
    refine ⟨_, ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ (gB ⟨1, Set.mem_Ioi.2 one_pos⟩),
      ⟨gB ⟨1, Set.mem_Ioi.2 one_pos⟩, StarAlgebra.subset_adjoin ℝ GLs (Or.inr ⟨_, rfl⟩), rfl⟩, rfl⟩, ?_⟩
    simp only [BoundedContinuousFunction.toContinuousMapStarₐ_apply_apply, gB_apply]
    unfold gL
    intro he
    by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤
    · exact hxy (hx.trans hy.symm)
    · simp [hx, hy] at he; exact (exp_pos _).ne' he.symm
    · simp [hx, hy] at he
    · simp only [hx, hy, ite_false, Real.exp_eq_exp, neg_inj, one_mul] at he
      exact hxy ((ENNReal.toReal_eq_toReal_iff' hx hy).1 he)
  · intro g hg
    have hg' : g ∈ Submodule.span ℝ (Submonoid.closure (GLs ∪ star GLs) : Set (ℝ≥0∞ →ᵇ ℝ)) := by
      rw [← StarAlgebra.adjoin_eq_span]; exact hg
    rw [star_GL, Set.union_self] at hg'
    have hcl : (Submonoid.closure GLs : Set (ℝ≥0∞ →ᵇ ℝ)) ⊆ GLs := fun x hx =>
      (Submonoid.closure_le (S := GLm)).2 (fun y hy => hy) hx
    have hg'' := Submodule.span_mono hcl hg'
    refine Submodule.span_induction (p := fun g _ => ∫ x, g x ∂P = ∫ x, g x ∂P') ?_ ?_ ?_ ?_ hg''
    · rintro f (rfl | ⟨t, rfl⟩)
      · simp
      · exact h t t.2
    · simp
    · intro f g _ _ hf hg
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (f.integrable P) (g.integrable P), integral_add (f.integrable P') (g.integrable P'), hf, hg]
    · intro c f _ hf
      simp only [BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hf]

end Unique

/-! ### The law of the weighted sum -/

section Law

variable {ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {Z : Ω → ℝ}

/-- `S_1 = Σ_i Γ_i^{−1/ζ}`, a function of the arrivals only. -/
def S1 (ζ : ℝ) (e : ℕ → ℝ) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (wS ζ e i)

lemma measurable_S1 : Measurable (S1 ζ) :=
  Measurable.tsum fun i => ENNReal.measurable_ofReal.comp (measurable_wS i)

/-- The unit marks. -/
lemma markOK_one (hζ : ζ ∈ Ioo (0 : ℝ) 1) : MarkOK (Measure.dirac ()) (fun _ : Unit => (1 : ℝ)) ζ :=
  ⟨measurable_const, fun _ => zero_le_one, by simp, hζ⟩

lemma integral_fst_muS {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {f : (ℕ → ℝ) → ℝ} (hf : Measurable f) : ∫ x, f x.1 ∂muS ρ = ∫ e, f e ∂nuE := by
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable, muS, Measure.map_fst_prod]
  simp

lemma lap_S1 (hζ : ζ ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    ∫ e, gL t (S1 ζ e) ∂nuE = exp (-(t ^ ζ * Kζ ζ)) := by
  have := lap_SZ (markOK_one hζ) ht
  simp only [one_rpow, integral_const, probReal_univ, smul_eq_mul, mul_one] at this
  have hm : Measurable fun e => gL t (S1 ζ e) := (gL_cont ht).measurable.comp measurable_S1
  rw [← this, ← integral_fst_muS (ρ := Measure.dirac ()) hm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [SZ, S1]

/-- `c = (E Z^ζ)^{1/ζ}`. -/
def cZ (ρ : Measure Ω) (Z : Ω → ℝ) (ζ : ℝ) : ℝ := (∫ ω, Z ω ^ ζ ∂ρ) ^ (1 / ζ)

lemma gL_smul {t c : ℝ} (hc : 0 < c) (s : ℝ≥0∞) : gL t (ENNReal.ofReal c * s) = gL (t * c) s := by
  unfold gL
  by_cases hs : s = ⊤
  · simp [hs, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
  · have : ENNReal.ofReal c * s ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
    simp only [hs, this, if_false, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
    congr 1; ring

/-- **The law of `S_Z`** (invariance of Poisson processes under independent marks):
`S_Z = Σ_i Γ_i^{−1/ζ} Z_i` has the law of `(E Z^ζ)^{1/ζ} S_1`. -/
theorem law_SZ (hZ : MarkOK ρ Z ζ) :
    (muS ρ).map (SZ Z ζ) = nuE.map fun e => ENNReal.ofReal (cZ ρ Z ζ) * S1 ζ e := by
  have hm1 : Measurable fun e => ENNReal.ofReal (cZ ρ Z ζ) * S1 ζ e := measurable_const.mul measurable_S1
  refine ext_gL fun t ht => ?_
  rw [integral_map (measurable_SZ hZ).aemeasurable (gL_cont ht).measurable.aestronglyMeasurable,
    integral_map hm1.aemeasurable (gL_cont ht).measurable.aestronglyMeasurable, lap_SZ hZ ht]
  set m := ∫ ω, Z ω ^ ζ ∂ρ
  have hm0 : 0 ≤ m := integral_nonneg fun ω => rpow_nonneg (hZ.nonneg ω) _
  rcases hm0.eq_or_lt with hm | hm
  · have : cZ ρ Z ζ = 0 := by
      unfold cZ; rw [show ∫ ω, Z ω ^ ζ ∂ρ = 0 from hm.symm, zero_rpow (one_div_pos.2 hZ.hζ.1).ne']
    rw [← hm]
    simp only [this, ENNReal.ofReal_zero, zero_mul, mul_zero, neg_zero, Real.exp_zero]
    simp [gL]
  · have hc : 0 < cZ ρ Z ζ := rpow_pos_of_pos hm _
    simp_rw [gL_smul hc]
    have hcm : cZ ρ Z ζ ^ ζ = m := by
      unfold cZ; rw [← rpow_mul hm.le, one_div_mul_cancel hZ.hζ.1.ne', rpow_one]
    rw [lap_S1 hZ.hζ (mul_pos ht hc), mul_rpow ht.le hc.le, hcm]
    ring_nf

/-- `S_1 < ∞` almost surely. -/
lemma S1_lt_top (hζ : ζ ∈ Ioo (0 : ℝ) 1) : ∀ᵐ e ∂nuE, S1 ζ e < ⊤ := by
  have hle : ∀ t : ℝ, 0 < t → exp (-(t ^ ζ * Kζ ζ)) ≤ (nuE {e | S1 ζ e < ⊤}).toReal := fun t ht => by
    rw [← lap_S1 hζ ht, ← Measure.real_def, ← integral_indicator_one (measurableSet_lt measurable_S1 measurable_const)]
    refine integral_mono (Integrable.of_bound ((gL_cont ht).measurable.comp measurable_S1).aestronglyMeasurable 1
      (Eventually.of_forall fun e => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gL_mem ht.le _).1]; exact (gL_mem ht.le _).2))
      ((integrable_const 1).indicator (measurableSet_lt measurable_S1 measurable_const)) fun e => ?_
    by_cases he : S1 ζ e < ⊤
    · rw [Set.indicator_of_mem (show e ∈ {e | S1 ζ e < ⊤} from he)]; exact (gL_mem ht.le _).2
    · rw [Set.indicator_of_notMem (show e ∉ {e | S1 ζ e < ⊤} from he)]
      simp [gL, not_lt.1 he |> top_le_iff.1]
  have hlim : Tendsto (fun t : ℝ => exp (-(t ^ ζ * Kζ ζ))) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun t : ℝ => t ^ ζ) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuous_rpow_const hζ.1.le) |>.tendsto 0)
      rw [zero_rpow hζ.1.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := (Real.continuous_exp.tendsto _).comp ((this.mul_const (Kζ ζ)).neg)
    simpa [Function.comp_def] using this
  have h1 : 1 ≤ (nuE {e | S1 ζ e < ⊤}).toReal :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hle t ht)
  have h2 : nuE {e | S1 ζ e < ⊤} = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]; exact h1
  have hc : nuE {e | S1 ζ e < ⊤}ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_lt measurable_S1 measurable_const), h2, tsub_self]
  rw [ae_iff]
  exact hc

/-! ### Marks in `[0,∞]` -/

lemma wS_pos {e : ℕ → ℝ} (he : ∀ j, 0 < e j) (i : ℕ) : 0 < wS ζ e i := by
  unfold wS; rw [max_eq_left (Gam_pos he i).le]; exact rpow_pos_of_pos (Gam_pos he i) _

/-- `S_1 > 0` almost surely. -/
lemma S1_pos : ∀ᵐ e ∂nuE, 0 < S1 ζ e := by
  filter_upwards [nuE_pos] with e he
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (wS_pos he 0)) (ENNReal.le_tsum (f := fun i => ENNReal.ofReal (wS ζ e i)) 0)

/-- `S_Z` for marks in `[0,∞]`. -/
def SZe (Z : Ω → ℝ≥0∞) (ζ : ℝ) (x : (ℕ → ℝ) × (ℕ → Ω)) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (wS ζ x.1 i) * Z (x.2 i)

lemma measurable_SZe {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) : Measurable (SZe Z ζ) :=
  Measurable.tsum fun i => (ENNReal.measurable_ofReal.comp ((measurable_wS i).comp measurable_fst)).mul
    (hZ.comp ((measurable_pi_apply i).comp measurable_snd))

lemma muS_ae_marks {p : Ω → Prop} (hp : ∀ᵐ ω ∂ρ, p ω) : ∀ᵐ x ∂muS ρ, ∀ i, p (x.2 i) := by
  have h1 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ρ), ∀ i, p (ω i) := by
    refine ae_all_iff.2 fun i => ?_
    have hm := Measure.infinitePi_map_eval (fun _ : ℕ => ρ) i
    rw [← hm] at hp
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hp
  exact (Measure.quasiMeasurePreserving_snd (μ := nuE) (ν := Measure.infinitePi fun _ : ℕ => ρ)).ae h1

lemma muS_ae_arr {p : (ℕ → ℝ) → Prop} (hp : ∀ᵐ e ∂nuE, p e) : ∀ᵐ x ∂muS ρ, p x.1 :=
  (Measure.quasiMeasurePreserving_fst (μ := nuE) (ν := Measure.infinitePi fun _ : ℕ => ρ)).ae hp

/-- The law of `S_Z` for marks in `[0,∞]` with `E Z^ζ < ∞`. -/
lemma law_SZe_fin (hζ : ζ ∈ Ioo (0 : ℝ) 1) {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) (hfin : ∫⁻ ω, Z ω ^ ζ ∂ρ < ⊤) :
    (muS ρ).map (SZe Z ζ) = nuE.map fun e => (∫⁻ ω, Z ω ^ ζ ∂ρ) ^ (1 / ζ) * S1 ζ e := by
  have hlt : ∀ᵐ ω ∂ρ, Z ω < ⊤ := by
    filter_upwards [ae_lt_top' ((hZ.pow_const ζ).aemeasurable) hfin.ne] with ω hω
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_rpow_of_pos hζ.1] at hω
    exact lt_irrefl _ hω
  set Zr : Ω → ℝ := fun ω => (Z ω).toReal
  have hZr : MarkOK ρ Zr ζ := by
    refine ⟨hZ.ennreal_toReal, fun ω => ENNReal.toReal_nonneg, ?_, hζ⟩
    refine (integrable_toReal_of_lintegral_ne_top (hZ.pow_const ζ).aemeasurable hfin.ne).congr ?_
    filter_upwards [hlt] with ω hω
    simp only [Zr, ← ENNReal.toReal_rpow]
  have hmom : ∫⁻ ω, Z ω ^ ζ ∂ρ = ENNReal.ofReal (∫ ω, Zr ω ^ ζ ∂ρ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hZr.mom (Eventually.of_forall fun ω => rpow_nonneg (hZr.nonneg ω) _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hlt] with ω hω
    simp only [Zr]
    rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hζ.1.le hω.ne), ENNReal.toReal_rpow]
  have hc : (∫⁻ ω, Z ω ^ ζ ∂ρ) ^ (1 / ζ) = ENNReal.ofReal (cZ ρ Zr ζ) := by
    rw [hmom, cZ, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω => rpow_nonneg (hZr.nonneg ω) _)
      (one_div_pos.2 hζ.1).le]
  rw [hc, ← law_SZ hZr]
  refine Measure.map_congr ?_
  filter_upwards [muS_ae_marks hlt] with x hx
  unfold SZe SZ
  refine tsum_congr fun i => ?_
  rw [ENNReal.ofReal_mul (wS_nonneg _ _), ENNReal.ofReal_toReal (hx i).ne]

/-- **The law of `S_Z` for marks in `[0,∞]`**, with no moment assumption: `S_Z` has the law of
`(E Z^ζ)^{1/ζ} S_1`, computed in `[0,∞]`. -/
theorem law_SZe (hζ : ζ ∈ Ioo (0 : ℝ) 1) {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) :
    (muS ρ).map (SZe Z ζ) = nuE.map fun e => (∫⁻ ω, Z ω ^ ζ ∂ρ) ^ (1 / ζ) * S1 ζ e := by
  have hm1 : ∀ c : ℝ≥0∞, Measurable fun e => c * S1 ζ e := fun c => measurable_const.mul measurable_S1
  by_cases hfin : ∫⁻ ω, Z ω ^ ζ ∂ρ < ⊤
  · exact law_SZe_fin hζ hZ hfin
  rw [not_lt, top_le_iff] at hfin
  rw [hfin, ENNReal.top_rpow_of_pos (one_div_pos.2 hζ.1)]
  have hR : nuE.map (fun e => ⊤ * S1 ζ e) = Measure.dirac ⊤ := by
    rw [Measure.map_congr (g := fun _ => (⊤ : ℝ≥0∞)) ?_, Measure.map_const, measure_univ, one_smul]
    filter_upwards [S1_pos (ζ := ζ)] with e he
    exact ENNReal.top_mul he.ne'
  rw [hR]
  set ZN : ℕ → Ω → ℝ≥0∞ := fun N ω => min (Z ω) N
  have hZN : ∀ N, Measurable (ZN N) := fun N => hZ.min measurable_const
  have hle : ∀ N x, SZe (ZN N) ζ x ≤ SZe Z ζ x := fun N x =>
    ENNReal.tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le'
  have hfinN : ∀ N : ℕ, ∫⁻ ω, ZN N ω ^ ζ ∂ρ < ⊤ := fun N => by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.rpow_le_rpow (min_le_right _ _) hζ.1.le) ?_
    simp [ENNReal.rpow_ne_top_of_nonneg hζ.1.le (ENNReal.natCast_ne_top N), lt_top_iff_ne_top]
  have hmonoN : Monotone fun N : ℕ => ∫⁻ ω, ZN N ω ^ ζ ∂ρ := fun N M hNM =>
    lintegral_mono fun ω => ENNReal.rpow_le_rpow (min_le_min_left _ (by exact_mod_cast hNM)) hζ.1.le
  have hsup : Tendsto (fun N : ℕ => ∫⁻ ω, ZN N ω ^ ζ ∂ρ) atTop (𝓝 ⊤) := by
    rw [← hfin]
    refine lintegral_tendsto_of_tendsto_of_monotone (fun N => ((hZN N).pow_const ζ).aemeasurable)
      (Eventually.of_forall fun ω N M hNM => ENNReal.rpow_le_rpow (min_le_min_left _ (by exact_mod_cast hNM))
        hζ.1.le) (Eventually.of_forall fun ω => ?_)
    refine ((ENNReal.continuous_rpow_const.tendsto _).comp ?_)
    by_cases hω : Z ω = ⊤
    · simp only [ZN, hω, min_eq_right le_top]; exact ENNReal.tendsto_nat_nhds_top
    · refine tendsto_nhds_of_eventually_eq ?_
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hω
      filter_upwards [eventually_ge_atTop N] with M hM
      exact min_eq_left (hN.le.trans (by exact_mod_cast hM))
  set cN : ℕ → ℝ≥0∞ := fun N => (∫⁻ ω, ZN N ω ^ ζ ∂ρ) ^ (1 / ζ)
  have hcN : Tendsto cN atTop (𝓝 ⊤) := by
    have := (ENNReal.continuous_rpow_const (y := 1 / ζ)).tendsto ⊤ |>.comp hsup
    rwa [ENNReal.top_rpow_of_pos (one_div_pos.2 hζ.1)] at this
  have hcmono : Monotone cN := fun N M h => ENNReal.rpow_le_rpow (hmonoN h) (one_div_pos.2 hζ.1).le
  -- for every finite level `K`, `P(S_Z ≤ K) = 0`
  have hK : ∀ K : ℕ, (muS ρ) {x | SZe Z ζ x ≤ K} = 0 := fun K => by
    have hbd : ∀ N : ℕ, (muS ρ) {x | SZe Z ζ x ≤ K} ≤ nuE {e | cN N * S1 ζ e ≤ K} := fun N => by
      have hlaw := law_SZe_fin (ρ := ρ) hζ (hZN N) (hfinN N)
      calc (muS ρ) {x | SZe Z ζ x ≤ K} ≤ (muS ρ) (SZe (ZN N) ζ ⁻¹' Set.Iic (K : ℝ≥0∞)) :=
            measure_mono fun x hx => le_trans (hle N x) hx
        _ = ((muS ρ).map (SZe (ZN N) ζ)) (Set.Iic (K : ℝ≥0∞)) := by
            rw [Measure.map_apply (measurable_SZe (hZN N)) measurableSet_Iic]
        _ = nuE {e | cN N * S1 ζ e ≤ K} := by
            rw [hlaw, Measure.map_apply (hm1 _) measurableSet_Iic]; rfl
    have hanti : Antitone fun N => {e | cN N * S1 ζ e ≤ K} := fun N M h e he =>
      le_trans (mul_le_mul_of_nonneg_right (hcmono h) zero_le') he
    have hlim := tendsto_measure_iInter_atTop (μ := nuE)
      (fun N => (measurableSet_le (hm1 _) measurable_const).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have hnull : nuE (⋂ N, {e | cN N * S1 ζ e ≤ K}) = 0 := by
      refine measure_mono_null (fun e he => ?_) (show nuE {e | ¬ 0 < S1 ζ e} = 0 from ae_iff.1 S1_pos)
      intro hpos
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at he
      have ht : Tendsto (fun N => cN N * S1 ζ e) atTop (𝓝 ⊤) := by
        have := ENNReal.Tendsto.mul_const (b := S1 ζ e) hcN (Or.inl ENNReal.top_ne_zero)
        rwa [ENNReal.top_mul hpos.ne'] at this
      obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds (ENNReal.natCast_lt_top K))).exists
      exact absurd (he N) (not_le.2 hN)
    rw [hnull] at hlim
    exact le_antisymm (ge_of_tendsto' hlim hbd) (zero_le')
  have hS : ∀ᵐ x ∂muS ρ, SZe Z ζ x = ⊤ := by
    have : {x | ¬ SZe Z ζ x = ⊤} ⊆ ⋃ K : ℕ, {x | SZe Z ζ x ≤ K} := fun x hx => by
      obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hx
      exact Set.mem_iUnion.2 ⟨K, hK.le⟩
    exact ae_iff.2 (measure_mono_null this (measure_iUnion_null hK))
  rw [Measure.map_congr hS, Measure.map_const, measure_univ, one_smul]

end Law

end GaussianComparison.Cascade.Poisson
