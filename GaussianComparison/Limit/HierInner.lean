/-
Paper III, `cor:hierad`, Step 3: the averaged inner term is monotone in `B₀`.

**Status: proved** (no `sorry`).

`I2 κ B n = (1/n) E log E₁ e^{−κ√n|√B h⁽⁰⁾ + √(1−B) h⁽¹⁾|}` is non-increasing in `B ∈ [0,1]` (`I2_anti`): split
the leaf field into two independent parts and use Jensen's inequality for the logarithm. Together with the pointwise
limit `I2_lim` on a grid this gives an upper bound uniform in `B` (`I2_unif`).
-/
import GaussianComparison.Limit.HierSign

open Finset Real MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

variable {n p : ℕ}

lemma map_add_one (a b : ℝ) : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => a * q.1 + b * q.2) =
    (gaussianReal 0 1).map (fun z => √(a ^ 2 + b ^ 2) * z) := by
  have h : ∀ c : ℝ, (gaussianReal 0 1).map (fun z => c * z) = gaussianReal 0 (Real.toNNReal (c ^ 2)) := fun c => by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg c)]
  have h1 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => a * q.1 + b * q.2) =
      (gaussianReal 0 1).map (fun z => a * z) ∗ (gaussianReal 0 1).map (fun z => b * z) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h1, h, h, h, gaussianReal_conv_gaussianReal, Real.sq_sqrt (by positivity), add_zero,
    Real.toNNReal_add (sq_nonneg _) (sq_nonneg _)]

/-- `a x + b y` has the law of `√(a²+b²) z`. -/
lemma map_add_pi (a b : ℝ) : ((gaussPi n).prod (gaussPi n)).map
    (fun x : (Fin n → ℝ) × (Fin n → ℝ) => fun k => a * x.1 k + b * x.2 k) =
    (gaussPi n).map (fun z k => √(a ^ 2 + b ^ 2) * z k) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => gaussianReal 0 1) fun _ => gaussianReal 0 1).map_eq
  have : ∀ a b : ℝ, SigmaFinite (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => a * q.1 + b * q.2)) :=
    fun a b => by
      rw [map_add_one, gaussianReal_map_const_mul]; infer_instance
  have : ∀ c : ℝ, SigmaFinite ((gaussianReal 0 1).map (fun z => c * z)) := fun c => by
      rw [gaussianReal_map_const_mul]; infer_instance
  change ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)).map _ = _
  rw [← h1, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  have e1 := Measure.pi_map_pi (μ := fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun _ => fun q : ℝ × ℝ => a * q.1 + b * q.2) (fun _ => by fun_prop)
  have e2 := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun _ => fun z : ℝ => √(a ^ 2 + b ^ 2) * z) (fun _ => by fun_prop)
  simp only [map_add_one] at e1
  exact e1.trans e2.symm

lemma measurable_mul_pi (c : ℝ) : Measurable fun (z : Fin n → ℝ) k => c * z k := by fun_prop

lemma integrable_logZin (hn : 0 < n) {κ : ℝ} (B0 : ℝ) (hκ : 0 < κ) :
    Integrable (fun h : Fin n → ℝ => log (Zin κ B0 h)) (gaussPi n) := by
  have hnr : ∀ h : Fin n → ℝ, nrm h ≤ ∑ k, |h k| := fun h => by
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k => |h k|) fun _ _ => abs_nonneg _
    simpa [sq_abs] using this
  have hi : Integrable (fun h : Fin n → ℝ => ∑ k, |h k|) (gaussPi n) :=
    integrable_finsetSum _ fun k _ => by
      have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
        ((memLp_id_gaussianReal 1).integrable (by norm_num)).abs
      exact (measurePreserving_eval (fun _ : Fin n => gaussianReal (0 : ℝ) 1) k).integrable_comp_of_integrable h1
  refine ((integrable_const |log (Zin κ B0 (fun _ : Fin n => (0 : ℝ)))|).add
    (hi.const_mul (κ * (√n * √B0)))).mono' (measurable_Zin κ B0).log.aestronglyMeasurable (ae_of_all _ fun h => ?_)
  obtain ⟨u, hu, hgu⟩ := exists_unit hn h
  have h2 := logZin_lip (B0 := B0) hκ hu (nrm h) 0
  rw [show (fun k => nrm h * u k) = h from funext fun k => (hgu k).symm,
    show (fun k => 0 * u k) = fun _ => (0 : ℝ) from funext fun k => zero_mul _, sub_zero,
    abs_of_nonneg (show 0 ≤ nrm h from Real.sqrt_nonneg _)] at h2
  rw [Real.norm_eq_abs]
  have h3 := abs_sub_abs_le_abs_sub (log (Zin κ B0 h)) (log (Zin κ B0 fun _ : Fin n => (0 : ℝ)))
  have h4 := mul_le_mul_of_nonneg_left (hnr h) (by positivity : 0 ≤ κ * (√n * √B0))
  simp only [Pi.add_apply]
  linarith

/-- Jensen: `E log X ≤ log E X`. -/
lemma integral_log_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : ∀ ω, 0 < X ω) (hi : Integrable X μ) (hl : Integrable (fun ω => log (X ω)) μ) :
    ∫ ω, log (X ω) ∂μ ≤ log (∫ ω, X ω ∂μ) := by
  have hm : 0 < ∫ ω, X ω ∂μ := by
    refine (integral_pos_iff_support_of_nonneg (fun ω => (hX ω).le) hi).2 ?_
    rw [show Function.support X = Set.univ from Set.eq_univ_of_forall fun ω => (hX ω).ne']; simp
  set m := ∫ ω, X ω ∂μ with hmd
  have h : ∀ ω, log (X ω) ≤ X ω / m - 1 + log m := fun ω => by
    have := Real.log_le_sub_one_of_pos (div_pos (hX ω) hm)
    rw [Real.log_div (hX ω).ne' hm.ne'] at this; linarith
  have h2 := integral_mono hl (((hi.div_const m).sub (integrable_const (1 : ℝ))).add (integrable_const (log m))) h
  refine h2.trans (le_of_eq ?_)
  rw [integral_add' ((hi.div_const m).sub (integrable_const (1 : ℝ))) (integrable_const _),
    integral_sub' (hi.div_const m) (integrable_const (1 : ℝ)), integral_div, ← hmd]
  simp [div_self hm.ne']

set_option maxHeartbeats 800000 in
/-- The averaged inner term is non-increasing in `B₀`. -/
lemma logZin_anti (hn : 0 < n) {κ B B' : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (hBB : B ≤ B') (hB' : B' ≤ 1) :
    ∫ h, log (Zin κ B' h) ∂gaussPi n ≤ ∫ h, log (Zin κ B h) ∂gaussPi n := by
  set F : (Fin n → ℝ) → ℝ := fun y => exp (-κ * (√n * nrm y)) with hF
  have hFm : Measurable F := by have := measurable_nrm (m := n); fun_prop
  have hF1 : ∀ y, F y ≤ 1 := fun y => by
    simp only [hF]; rw [exp_le_one_iff]
    have : 0 ≤ κ * (√n * nrm y) := by unfold nrm; positivity
    linarith
  set G : (Fin n → ℝ) → ℝ := fun y => ∫ z, F (fun k => y k + √(1 - B') * z k) ∂gaussPi n with hG
  have hGi : ∀ y : Fin n → ℝ, Integrable (fun z : Fin n → ℝ => F (fun k => y k + √(1 - B') * z k)) (gaussPi n) := fun y =>
    Integrable.of_bound (hFm.comp (g := F) (f := fun (z : Fin n → ℝ) (k : Fin n) => (y : Fin n → ℝ) k + √(1 - B') * z k)
      (by fun_prop)).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hF1 _)
  have hGpos : ∀ y, 0 < G y := fun y => integral_exp_pos (hGi y)
  have hG1 : ∀ y, G y ≤ 1 := fun y => by
    have := integral_mono (hGi y) (integrable_const (μ := gaussPi n) (1 : ℝ)) fun z => hF1 _
    simpa using this
  have hGm : Measurable G := by
    have h : Measurable fun x : (Fin n → ℝ) × (Fin n → ℝ) => F (fun k => x.1 k + √(1 - B') * x.2 k) := hFm.comp (by fun_prop)
    exact (h.stronglyMeasurable.integral_prod_right' (ν := gaussPi n)).measurable
  have hZ' : ∀ h, Zin κ B' h = G (fun k => √B' * h k) := fun h => rfl
  have hZ : ∀ h, Zin κ B h = ∫ z, G (fun k => √B * h k + √(B' - B) * z k) ∂gaussPi n := fun h => by
    have hint : Integrable (fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
        F (fun k => √B * h k + (√(B' - B) * x.1 k + √(1 - B') * x.2 k))) ((gaussPi n).prod (gaussPi n)) :=
      Integrable.of_bound (hFm.comp (by fun_prop)).aestronglyMeasurable 1 (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hF1 _)
    have h1 := integral_prod _ hint
    have h2 : ∫ x : (Fin n → ℝ) × (Fin n → ℝ), F (fun k => √B * h k + (√(B' - B) * x.1 k + √(1 - B') * x.2 k))
        ∂(gaussPi n).prod (gaussPi n) = Zin κ B h := by
      have hm : Measurable fun y : Fin n → ℝ => F (fun k => √B * h k + y k) := hFm.comp (by fun_prop)
      have h3 := integral_map (μ := (gaussPi n).prod (gaussPi n))
        (φ := fun x : (Fin n → ℝ) × (Fin n → ℝ) => fun k => √(B' - B) * x.1 k + √(1 - B') * x.2 k)
        (by fun_prop) hm.aestronglyMeasurable
      rw [← h3, map_add_pi, integral_map (measurable_mul_pi _).aemeasurable hm.aestronglyMeasurable, Real.sq_sqrt (sub_nonneg.2 hBB),
        Real.sq_sqrt (sub_nonneg.2 hB'), show B' - B + (1 - B') = 1 - B by ring]
      rfl
    rw [← h2, h1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hG, add_assoc]
  have hlG : Integrable (fun h : Fin n → ℝ => log (G (fun k => √B' * h k))) (gaussPi n) := integrable_logZin hn B' hκ
  have hsqB : √(√B ^ 2 + √(B' - B) ^ 2) = √B' := by
    rw [Real.sq_sqrt hB, Real.sq_sqrt (sub_nonneg.2 hBB)]; congr 1; ring
  have hmap := map_add_pi (n := n) √B √(B' - B)
  rw [hsqB] at hmap
  have hlGm : Measurable fun y => log (G y) := hGm.log
  have hP : Integrable (fun x : (Fin n → ℝ) × (Fin n → ℝ) => log (G (fun k => √B * x.1 k + √(B' - B) * x.2 k)))
      ((gaussPi n).prod (gaussPi n)) := by
    have h1 := (integrable_map_measure (μ := gaussPi n) (f := fun (z : Fin n → ℝ) k => √B' * z k) hlGm.aestronglyMeasurable
      (measurable_mul_pi _).aemeasurable).2 hlG
    rw [← hmap] at h1
    exact (integrable_map_measure hlGm.aestronglyMeasurable (by fun_prop)).1 h1
  have hE : ∫ h, log (Zin κ B' h) ∂gaussPi n =
      ∫ h, ∫ z, log (G (fun k => √B * h k + √(B' - B) * z k)) ∂gaussPi n ∂gaussPi n := by
    rw [← integral_prod _ hP]
    have h1 := integral_map (μ := (gaussPi n).prod (gaussPi n))
      (φ := fun x : (Fin n → ℝ) × (Fin n → ℝ) => fun k => √B * x.1 k + √(B' - B) * x.2 k)
      (by fun_prop) hlGm.aestronglyMeasurable
    rw [← h1, hmap, integral_map (measurable_mul_pi _).aemeasurable hlGm.aestronglyMeasurable]
    rfl
  rw [hE]
  refine integral_mono_ae hP.integral_prod_left (integrable_logZin hn B hκ) ?_
  filter_upwards [hP.prod_right_ae] with h hh
  show _ ≤ log (Zin κ B h)
  rw [hZ h]
  refine integral_log_le (fun z => hGpos _) ?_ hh
  refine Integrable.of_bound (hGm.comp (by fun_prop)).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (hGpos _)]; exact hG1 _

/-- An upper bound for the inner and quadratic terms, uniform in `B ∈ [0,1]`. -/
lemma I2_unif {κ c S ε : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) (hε : 0 < ε)
    (hS : ∀ B ∈ Set.Icc (0 : ℝ) 1, Jin B κ - c * B ≤ S) :
    ∀ᶠ n : ℕ in atTop, ∀ B ∈ Set.Icc (0 : ℝ) 1, -κ⁻¹ * I2 κ B n - c * B ≤ S + ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * c / ε)
  set N := K + 1 with hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hcN : c / N ≤ ε / 2 := by
    rw [div_le_iff₀ hN0]
    rw [div_lt_iff₀ hε] at hK
    have : (N : ℝ) = K + 1 := by simp [hN]
    rw [this]; nlinarith
  have hgrid : ∀ i ∈ Finset.range (N + 1), ∀ᶠ n : ℕ in atTop, |I2 κ ((i : ℝ) / N) n + κ * Jin ((i : ℝ) / N) κ| ≤ κ * (ε / 2) :=
    fun i hi => by
      have hi' : (i : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range_succ_iff.1 hi)
      exact (I2_lim ⟨by positivity, (div_le_one hN0).2 hi'⟩ hκ (by positivity)).mono fun n h => h.2
  filter_upwards [(Filter.eventually_all_finset _).2 hgrid, eventually_gt_atTop 0] with n h hn B hB
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set i := ⌈B * N⌉₊ with hi
  have hBN : 0 ≤ B * N := mul_nonneg hB.1 hN0.le
  have h1 : B * N ≤ i := Nat.le_ceil _
  have h2 : (i : ℝ) < B * N + 1 := Nat.ceil_lt_add_one hBN
  have hiN : i ≤ N := Nat.ceil_le.2 (by nlinarith [hB.2])
  have hiN' : (i : ℝ) ≤ N := by exact_mod_cast hiN
  have hb1 : B ≤ i / N := by rw [le_div_iff₀ hN0]; exact h1
  have hb2 : (i : ℝ) / N ≤ B + 1 / N := by rw [div_le_iff₀ hN0, add_mul, one_div, inv_mul_cancel₀ hN0.ne']; exact h2.le
  have hb3 : (i : ℝ) / N ≤ 1 := (div_le_one hN0).2 hiN'
  have h3 := (abs_le.1 (h i (Finset.mem_range_succ_iff.2 hiN))).1
  have h4 := hS (i / N) ⟨by positivity, hb3⟩
  have h5 : I2 κ ((i : ℝ) / N) n ≤ I2 κ B n := by
    unfold I2; rw [integral_div, integral_div]
    exact div_le_div_of_nonneg_right (logZin_anti hn hκ hB.1 hb1 hb3) hn0.le
  have h6 : -κ⁻¹ * I2 κ B n ≤ Jin ((i : ℝ) / N) κ + ε / 2 := by
    have : -I2 κ B n ≤ κ * (Jin ((i : ℝ) / N) κ + ε / 2) := by linarith
    calc -κ⁻¹ * I2 κ B n = κ⁻¹ * -I2 κ B n := by ring
      _ ≤ κ⁻¹ * (κ * (Jin ((i : ℝ) / N) κ + ε / 2)) := mul_le_mul_of_nonneg_left this (inv_pos.2 hκ).le
      _ = _ := by field_simp
  have h7 := mul_le_mul_of_nonneg_left hb2 hc
  have h8 : c * (B + 1 / N) = c * B + c / N := by ring
  linarith

end HierCode

end GaussianComparison.Limit
