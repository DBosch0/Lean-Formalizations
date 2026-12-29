/-
Paper V, `app:conc`: second-order expansion of the free energies of the recursion `eq:ruelle` in a bounded tilt.

For a bounded `u : S → ℝ`, let `F_l(t)` be the free energy at depth `l` with exponent `H + t u`. Then
`|F_l(t) − F_l(0) − t Ẽ[u | 𝒢_l] − (t²/2) B_l| ≤ C t³` for `0 ≤ t ≤ 1`, uniformly in the marks and in `|u| ≤ U`, with
`B_l = Ẽ[u² | 𝒢_l] − δ Σ_{i>l} Ẽ[Ẽ[u|𝒢_i]² | 𝒢_l] − ζ_{l+1} Ẽ[u | 𝒢_l]²` (`xrec_taylor`).
-/
import GaussianComparison.Cascade.ConcStep1
import GaussianComparison.Cascade.LogConc

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### The expansion of one logarithm -/

lemma abs_exp_sub_quad (x : ℝ) : |exp x - 1 - x - x ^ 2 / 2| ≤ |x| ^ 3 * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 3
  have e : Complex.exp x - ∑ m ∈ Finset.range 3, (x : ℂ) ^ m / (m.factorial : ℂ) =
      ((exp x - 1 - x - x ^ 2 / 2 : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [e, Complex.norm_real, Complex.norm_real] at h
  exact h

lemma abs_log_sub_quad {y : ℝ} (hy : |y| ≤ 1 / 2) : |log (1 + y) - y + y ^ 2 / 2| ≤ 2 * |y| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 2
  rw [abs_neg] at h
  have e : ∑ i ∈ Finset.range 2, (-y) ^ (i + 1) / ((i : ℝ) + 1) + log (1 - -y) = log (1 + y) - y + y ^ 2 / 2 := by
    simp [Finset.sum_range_succ]; ring
  rw [e] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h3 := pow_nonneg (abs_nonneg y) 3
  have : |y| ^ 3 * |y| ≤ |y| ^ 3 * (1 / 2) := mul_le_mul_of_nonneg_left hy h3
  norm_num
  linarith

set_option maxHeartbeats 1000000 in
/-- The scalar part of `cum_step`. -/
lemma cum_scalar {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) {D C1 : ℝ} (hD : 0 ≤ D) (hC1 : 0 ≤ C1) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (t A A2 Bb Z : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → |A| ≤ D → |A2| ≤ D ^ 2 → |Bb| ≤ D →
      |Z - 1 - ζ * t * A - t ^ 2 / 2 * (ζ * Bb + ζ ^ 2 * A2)| ≤ C1 * t ^ 3 → |log Z| ≤ ζ * (3 * D) * t →
      |ζ⁻¹ * log Z - t * A - t ^ 2 / 2 * (Bb + ζ * (A2 - A ^ 2))| ≤ K' * t ^ 3 := by
  set C2 := 2 * D + D ^ 2 + C1
  have hC2 : 0 ≤ C2 := by positivity
  set E := C1 + 2 * C2 ^ 3 + C2 * (D + D ^ 2 + C1) + 8 * (C2 + 1) ^ 3 * (6 * D + D ^ 2)
  refine ⟨ζ⁻¹ * E, by positivity, fun t A A2 Bb Z ht hA hA2 hB hZ hlZ => ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have hAb := abs_le.1 hA
  have hA2b := abs_le.1 hA2
  have hBb := abs_le.1 hB
  have hζD : ζ * D ≤ D := by nlinarith
  have hζ2 : ζ ^ 2 ≤ 1 := by nlinarith
  have hA2' : A ^ 2 ≤ D ^ 2 := sq_le_sq' hAb.1 hAb.2
  suffices H : |log Z - ζ * t * A - t ^ 2 / 2 * (ζ * Bb + ζ ^ 2 * (A2 - A ^ 2))| ≤ E * t ^ 3 by
    have e : ζ⁻¹ * log Z - t * A - t ^ 2 / 2 * (Bb + ζ * (A2 - A ^ 2)) =
        ζ⁻¹ * (log Z - ζ * t * A - t ^ 2 / 2 * (ζ * Bb + ζ ^ 2 * (A2 - A ^ 2))) := by field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hζ), mul_assoc ζ⁻¹ E]
    exact mul_le_mul_of_nonneg_left H (inv_pos.2 hζ).le
  set q := ζ * Bb + ζ ^ 2 * A2
  have hq : |q| ≤ D + D ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hζ]; nlinarith [abs_nonneg Bb]
    · rw [abs_mul, abs_of_nonneg (sq_nonneg ζ)]; nlinarith [abs_nonneg A2]
  have hζA : |ζ * A| ≤ D := by rw [abs_mul, abs_of_pos hζ]; nlinarith [abs_nonneg A]
  set y := Z - 1
  have hy1 : |y - t * (ζ * A)| ≤ (D + D ^ 2 + C1) * t ^ 2 := by
    have h1 : y - t * (ζ * A) = (Z - 1 - ζ * t * A - t ^ 2 / 2 * q) + t ^ 2 / 2 * q := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    have h2 : |t ^ 2 / 2 * q| ≤ t ^ 2 * (D + D ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left hq (sq_nonneg t)
      nlinarith [abs_nonneg q, sq_nonneg t]
    have h3 := mul_le_mul_of_nonneg_left ht3 hC1
    linarith
  have hy : |y| ≤ C2 * t := by
    have h1 : y = (y - t * (ζ * A)) + t * (ζ * A) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    have h2 : |t * (ζ * A)| ≤ t * D := by rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_mul_of_nonneg_left hζA ht0
    have h3 := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ D + D ^ 2 + C1 by positivity)
    simp only [C2]; linarith
  have hysq : |y ^ 2 - t ^ 2 * (ζ * A) ^ 2| ≤ 2 * C2 * (D + D ^ 2 + C1) * t ^ 3 := by
    have h1 : y ^ 2 - t ^ 2 * (ζ * A) ^ 2 = (y - t * (ζ * A)) * (y + t * (ζ * A)) := by ring
    rw [h1, abs_mul]
    have h2 : |y + t * (ζ * A)| ≤ 2 * C2 * t := by
      refine (abs_add_le _ _).trans ?_
      have h2 : |t * (ζ * A)| ≤ t * D := by rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_mul_of_nonneg_left hζA ht0
      have : D * t ≤ C2 * t := mul_le_mul_of_nonneg_right (by simp only [C2]; nlinarith [sq_nonneg D]) ht0
      linarith
    calc _ ≤ ((D + D ^ 2 + C1) * t ^ 2) * (2 * C2 * t) := mul_le_mul hy1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  by_cases hs : |y| ≤ 1 / 2
  · have hl := abs_log_sub_quad hs
    have hy3 : |y| ^ 3 ≤ C2 ^ 3 * t ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 3
    have e : log Z - ζ * t * A - t ^ 2 / 2 * (ζ * Bb + ζ ^ 2 * (A2 - A ^ 2)) =
        (log (1 + y) - y + y ^ 2 / 2) + (Z - 1 - ζ * t * A - t ^ 2 / 2 * q) -
          (y ^ 2 - t ^ 2 * (ζ * A) ^ 2) / 2 := by
      simp only [y, q]; rw [add_sub_cancel]; ring
    rw [e]
    have a1 := abs_le.1 hl
    have a2 := abs_le.1 hZ
    have a3 := abs_le.1 hysq
    have hpos : 0 ≤ 8 * (C2 + 1) ^ 3 * (6 * D + D ^ 2) * t ^ 3 := by positivity
    rw [abs_le]
    have hE : E * t ^ 3 = C1 * t ^ 3 + 2 * (C2 ^ 3 * t ^ 3) + (2 * C2 * (D + D ^ 2 + C1) * t ^ 3) / 2 +
        8 * (C2 + 1) ^ 3 * (6 * D + D ^ 2) * t ^ 3 := by simp only [E]; ring
    rw [hE]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  · push Not at hs
    have ht4 : 1 ≤ 2 * (C2 + 1) * t := by nlinarith
    have ht5 : 1 ≤ 8 * (C2 + 1) ^ 3 * t ^ 3 := by
      have := one_le_pow₀ ht4 (n := 3)
      calc (1 : ℝ) ≤ (2 * (C2 + 1) * t) ^ 3 := this
        _ = _ := by ring
    have h6 : |log Z - ζ * t * A - t ^ 2 / 2 * (ζ * Bb + ζ ^ 2 * (A2 - A ^ 2))| ≤ 6 * D + D ^ 2 := by
      have b1 : |log Z| ≤ 3 * D := hlZ.trans (by
        have : ζ * (3 * D) ≤ 3 * D := by nlinarith
        calc ζ * (3 * D) * t ≤ ζ * (3 * D) * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
          _ ≤ _ := by linarith)
      have b2 : |ζ * t * A| ≤ D := by
        rw [show ζ * t * A = t * (ζ * A) by ring, abs_mul, abs_of_nonneg ht0]
        nlinarith [abs_nonneg (ζ * A)]
      have b3 : |t ^ 2 / 2 * (ζ * Bb + ζ ^ 2 * (A2 - A ^ 2))| ≤ D + D ^ 2 := by
        have c1 : |ζ * Bb + ζ ^ 2 * (A2 - A ^ 2)| ≤ 2 * (D + D ^ 2) := by
          refine (abs_add_le _ _).trans ?_
          have d1 : |ζ * Bb| ≤ D := by rw [abs_mul, abs_of_pos hζ]; nlinarith [abs_nonneg Bb]
          have d2 : |ζ ^ 2 * (A2 - A ^ 2)| ≤ 2 * D ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ζ)]
            have : |A2 - A ^ 2| ≤ 2 * D ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg A]
            nlinarith [abs_nonneg (A2 - A ^ 2)]
          linarith
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have : t ^ 2 / 2 ≤ 1 / 2 := by nlinarith
        nlinarith [abs_nonneg (ζ * Bb + ζ ^ 2 * (A2 - A ^ 2))]
      have := abs_sub (log Z - ζ * t * A) (t ^ 2 / 2 * (ζ * Bb + ζ ^ 2 * (A2 - A ^ 2)))
      have := abs_sub (log Z) (ζ * t * A)
      linarith
    refine h6.trans ?_
    have h7 : 6 * D + D ^ 2 ≤ (8 * (C2 + 1) ^ 3 * t ^ 3) * (6 * D + D ^ 2) :=
      le_mul_of_one_le_left (by positivity) ht5
    have h8 : 0 ≤ (C1 + 2 * C2 ^ 3 + C2 * (D + D ^ 2 + C1)) * t ^ 3 := by positivity
    have hE : E * t ^ 3 = (C1 + 2 * C2 ^ 3 + C2 * (D + D ^ 2 + C1)) * t ^ 3 +
        (8 * (C2 + 1) ^ 3 * t ^ 3) * (6 * D + D ^ 2) := by simp only [E]; ring
    rw [hE]; linarith

lemma abs_int_le {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν] {g : E → ℝ} {C : ℝ}
    (h : ∀ e, |g e| ≤ C) : |∫ e, g e ∂ν| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := g) (Eventually.of_forall h)

/-- **One logarithm**: if `f = t a + (t²/2) b + O(t³)`, then
`ζ⁻¹ log E e^{ζ f} = t E a + (t²/2)(E b + ζ Var a) + O(t³)`. -/
lemma cum_step {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (a b f : E → ℝ)
      (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → Measurable a → Measurable b → Measurable f → (∀ e, |a e| ≤ D) → (∀ e, |b e| ≤ D) →
      (∀ e, |f e - t * a e - t ^ 2 / 2 * b e| ≤ D * t ^ 3) →
      |ζ⁻¹ * log (∫ e, exp (ζ * f e) ∂ν) - t * ∫ e, a e ∂ν -
        t ^ 2 / 2 * (∫ e, b e ∂ν + ζ * (∫ e, a e ^ 2 ∂ν - (∫ e, a e ∂ν) ^ 2))| ≤ K' * t ^ 3 := by
  set C1 := (3 * D) ^ 3 * exp (3 * D) + D + (3 * D + D) * (2 * D)
  obtain ⟨K', hK', H⟩ := cum_scalar hζ hζ1 hD (show 0 ≤ C1 by positivity)
  refine ⟨K', hK', fun ν _ a b f t ht ha hb hf hab hbb hfb => ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have ia : Integrable a ν := (OB.mk ha hab).integrable ν
  have ib : Integrable b ν := (OB.mk hb hbb).integrable ν
  have a2b : ∀ e, |a e ^ 2| ≤ D ^ 2 := fun e => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hab e) 2
  have ia2 : Integrable (fun e => a e ^ 2) ν := (OB.mk (ha.pow_const 2) a2b).integrable ν
  have hd1 : ∀ e, |f e - t * a e| ≤ 2 * D * t ^ 2 := fun e => by
    have h1 := abs_le.1 (hfb e)
    have h2 := abs_le.1 (hbb e)
    have h3 := mul_le_mul_of_nonneg_left ht3 hD
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  have hfD : ∀ e, |f e| ≤ 3 * D * t := fun e => by
    have h1 := abs_le.1 (hd1 e)
    have h2 := abs_le.1 (hab e)
    have h3 := mul_le_mul_of_nonneg_left ht2 hD
    rw [abs_le]; constructor <;> nlinarith
  have hfD' : ∀ e, |ζ * f e| ≤ ζ * (3 * D) * t := fun e => by
    rw [abs_mul, abs_of_pos hζ, mul_assoc]; exact mul_le_mul_of_nonneg_left (hfD e) hζ.le
  have hsm : ∀ e, |ζ * f e| ≤ 3 * D * t := fun e => (hfD' e).trans (by
    have : 0 ≤ 3 * D * t := by positivity
    nlinarith)
  have ie : Integrable (fun e => exp (ζ * f e)) ν :=
    (OB.mk (C := exp (3 * D * t)) (hf.const_mul ζ).exp fun e => by
      rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.2 ((le_abs_self _).trans (hsm e))).integrable ν
  refine H t _ _ _ _ ⟨ht0, ht1⟩ ?_ ?_ ?_ ?_ ?_
  · exact abs_int_le hab
  · exact abs_int_le a2b
  · exact abs_int_le hbb
  · have hpt : ∀ e, |exp (ζ * f e) - 1 - ζ * t * a e - t ^ 2 / 2 * (ζ * b e + ζ ^ 2 * a e ^ 2)| ≤ C1 * t ^ 3 := by
      intro e
      have h1 := abs_exp_sub_quad (ζ * f e)
      have h2 : |ζ * f e| ^ 3 * exp |ζ * f e| ≤ (3 * D) ^ 3 * exp (3 * D) * t ^ 3 := by
        have e1 := pow_le_pow_left₀ (abs_nonneg _) (hsm e) 3
        have e2 : exp |ζ * f e| ≤ exp (3 * D) := exp_le_exp.2 ((hsm e).trans (by nlinarith))
        calc _ ≤ (3 * D * t) ^ 3 * exp (3 * D) := mul_le_mul e1 e2 (exp_pos _).le (by positivity)
          _ = _ := by ring
      have h3 : |ζ * (f e - t * a e - t ^ 2 / 2 * b e)| ≤ D * t ^ 3 := by
        rw [abs_mul, abs_of_pos hζ]
        nlinarith [abs_nonneg (f e - t * a e - t ^ 2 / 2 * b e), hfb e]
      have h4 : |ζ ^ 2 / 2 * (f e ^ 2 - t ^ 2 * a e ^ 2)| ≤ (3 * D + D) * (2 * D) * t ^ 3 := by
        have e1 : f e ^ 2 - t ^ 2 * a e ^ 2 = (f e + t * a e) * (f e - t * a e) := by ring
        have e2 : |f e + t * a e| ≤ (3 * D + D) * t := by
          refine (abs_add_le _ _).trans ?_
          have := hfD e
          have : |t * a e| ≤ t * D := by rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_mul_of_nonneg_left (hab e) ht0
          linarith
        have e3 : |f e ^ 2 - t ^ 2 * a e ^ 2| ≤ (3 * D + D) * (2 * D) * t ^ 3 := by
          rw [e1, abs_mul]
          calc _ ≤ ((3 * D + D) * t) * (2 * D * t ^ 2) := mul_le_mul e2 (hd1 e) (abs_nonneg _) (by positivity)
            _ = _ := by ring
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have : ζ ^ 2 / 2 ≤ 1 := by nlinarith
        nlinarith [abs_nonneg (f e ^ 2 - t ^ 2 * a e ^ 2)]
      have e0 : exp (ζ * f e) - 1 - ζ * t * a e - t ^ 2 / 2 * (ζ * b e + ζ ^ 2 * a e ^ 2) =
          (exp (ζ * f e) - 1 - ζ * f e - (ζ * f e) ^ 2 / 2) + ζ * (f e - t * a e - t ^ 2 / 2 * b e) +
            ζ ^ 2 / 2 * (f e ^ 2 - t ^ 2 * a e ^ 2) := by ring
      rw [e0]
      refine (abs_add_three _ _ _).trans ?_
      simp only [C1]; linarith
    have iq : Integrable (fun e => ζ * b e + ζ ^ 2 * a e ^ 2) ν := (ib.const_mul ζ).add (ia2.const_mul _)
    have ei : (∫ e, exp (ζ * f e) ∂ν) - 1 - ζ * t * ∫ e, a e ∂ν -
        t ^ 2 / 2 * (ζ * ∫ e, b e ∂ν + ζ ^ 2 * ∫ e, a e ^ 2 ∂ν) =
        ∫ e, (exp (ζ * f e) - 1 - ζ * t * a e - t ^ 2 / 2 * (ζ * b e + ζ ^ 2 * a e ^ 2)) ∂ν := by
      have i1 : Integrable (fun e => exp (ζ * f e) - 1) ν := ie.sub (integrable_const 1)
      have i2 : Integrable (fun e => exp (ζ * f e) - 1 - ζ * t * a e) ν := i1.sub (ia.const_mul _)
      have i3 : Integrable (fun e => t ^ 2 / 2 * (ζ * b e + ζ ^ 2 * a e ^ 2)) ν := iq.const_mul _
      have q1 : ∫ e, (ζ * b e + ζ ^ 2 * a e ^ 2) ∂ν = ζ * ∫ e, b e ∂ν + ζ ^ 2 * ∫ e, a e ^ 2 ∂ν := by
        rw [integral_add (ib.const_mul ζ) (ia2.const_mul _), integral_const_mul, integral_const_mul]
      rw [integral_sub i2 i3, integral_sub i1 (ia.const_mul _), integral_sub ie (integrable_const 1),
        integral_const_mul, integral_const_mul, q1]
      simp
    rw [ei]
    exact abs_int_le hpt
  · have hpos : 0 < ∫ e, exp (ζ * f e) ∂ν := integral_exp_pos ie
    rw [abs_le]
    constructor
    · rw [Real.le_log_iff_exp_le hpos]
      have := integral_mono (μ := ν) (integrable_const (exp (-(ζ * (3 * D) * t)))) ie fun e =>
        exp_le_exp.2 (abs_le.1 (hfD' e)).1
      simpa using this
    · rw [Real.log_le_iff_le_exp hpos]
      have := integral_mono (μ := ν) ie (integrable_const (exp (ζ * (3 * D) * t))) fun e =>
        exp_le_exp.2 (abs_le.1 (hfD' e)).2
      simpa using this

/-! ### One step of the conditional expectation -/

section Step

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] {r : ℕ} {P : ℕ → Measure M} {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {L : Branch M r → ℝ} (hL : LipB K L)
include hK hP hL

/-- The conditional law of the mark at depth `i` given the marks above, as a tilted law. -/
lemma dcond_step {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) {φ : Branch M r → ℝ} {C : ℝ} (hφ : OB C φ) (hu : UpTo i φ)
    (ω : Branch M r) :
    dcond P L (i - 1) φ ω = ∫ z, φ (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z)
      ∂(P i).tilted fun z => zt r i * Xrec P L (r - i) (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z) := by
  have := hP.prob
  set j : Fin (r + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have hζ := zt_pos (r := r) (l := i) (by omega)
  have hint := (hL.xrec hK hP (r - i) (by omega)).integrable_exp_update hK hP (zt r i) ω j i
  have hpos := integral_exp_pos hint
  have hd : ∀ η, dcond P L i φ η = φ η := fun η => by
    have := dcond_of_upTo_mul (P := P) (L := L) (φ := fun _ => 1) hu η
    simpa only [mul_one, dcond_one hK hP hL hi _ 1] using this
  rw [dcond_split hK hP hL (EGf.of_OB hφ) (Nat.sub_le i 1) hi]
  have hI : Ioc (i - 1) i = {i} := by ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
  have hup : UpTo i fun η => exp (lgW P L (Ioc (i - 1) i) η) * φ η := fun η η' h => by
    simp only
    rw [hu η η' h, lgW_upTo L (I := Ioc (i - 1) i) (l := i) (fun m hm => by
      rw [hI, Finset.mem_singleton] at hm; omega) hi η η' h]
  have hsp : ∀ ω', exp (lgW P L (Ioc (i - 1) i) (spl ω ω' (i - 1))) * dcond P L i φ (spl ω ω' (i - 1)) =
      Wt P L i (Function.update ω j (ω' j)) * φ (Function.update ω j (ω' j)) := fun ω' => by
    rw [hd]
    have h3 := hup (spl ω ω' (i - 1)) (Function.update ω j (ω' j)) fun m hm => by
      by_cases hmj : m = j
      · subst hmj; simp only [Function.update_self, spl]
        rw [if_neg]; simp only [j]; omega
      · rw [Function.update_of_ne hmj, spl_le]
        have : (m : ℕ) ≠ i := fun e => hmj (Fin.ext e)
        omega
    simp only at h3
    rw [h3, hI, ← prod_Wt, Finset.prod_singleton]
  simp only [hsp]
  have hev : MeasurePreserving (Function.eval j) (brLaw P r) (P j) :=
    measurePreserving_eval (fun l : Fin (r + 1) => P l) j
  have hWm : Measurable (Wt P L i) := by
    have := (lgW_lip (I := {i}) hK hP hL (Finset.singleton_subset_iff.2 (Finset.mem_Icc.2 ⟨h1, hi⟩))).continuous.measurable.exp
    have e : (fun η => exp (lgW P L {i} η)) = Wt P L i := funext fun η => by rw [← prod_Wt, Finset.prod_singleton]
    rwa [e] at this
  have hm : Measurable fun z => Wt P L i (Function.update ω j z) * φ (Function.update ω j z) :=
    (hWm.mul hφ.1).comp (measurable_update ω)
  have := integral_map (μ := brLaw P r) (φ := Function.eval j) hev.measurable.aemeasurable
    (f := fun z => Wt P L i (Function.update ω j z) * φ (Function.update ω j z)) hm.aestronglyMeasurable
  rw [hev.map_eq] at this
  rw [show (∫ ω', Wt P L i (Function.update ω j (ω' j)) * φ (Function.update ω j (ω' j)) ∂brLaw P r) =
    ∫ z, Wt P L i (Function.update ω j z) * φ (Function.update ω j z) ∂P i from this.symm, integral_tilted]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hx : Xrec P L (r - i + 1) (Function.update ω j z) = Xrec P L (r - i + 1) ω := by
    refine xrec_congr _ (by omega) fun m hm => Function.update_of_ne ?_ _ _
    intro hji; rw [hji] at hm; simp only [j] at hm; omega
  simp only [smul_eq_mul]
  rw [Wt, show gridZ r = zt r from rfl, hx, xrec_depth L h1 hi, mul_sub, ← mul_assoc, mul_inv_cancel₀ hζ.ne', one_mul, Real.exp_sub,
    Real.exp_log hpos]

end Step

/-! ### The expansion of the recursion -/

section Taylor

variable {M S : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]

/-- The exponent `H + t u`. -/
def Htl (H : Branch M r → S → ℝ) (u : S → ℝ) (t : ℝ) (ω : Branch M r) (s : S) : ℝ := H ω s + t * u s

/-- `Ẽ[u | 𝒢_l]`. -/
def mU (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (u : S → ℝ) (l : ℕ) : Branch M r → ℝ :=
  condB P π₀ H l fun x => u x.2

/-- The second derivative `Ẽ[u² | 𝒢_l] − δ Σ_{i>l} Ẽ[Ẽ[u|𝒢_i]² | 𝒢_l] − ζ_{l+1} Ẽ[u | 𝒢_l]²`. -/
def qU (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (u : S → ℝ) (l : ℕ) (ω : Branch M r) : ℝ :=
  condB P π₀ H l (fun x => u x.2 ^ 2) ω - dl r * ∑ i ∈ Ioc l r, dcond P (lfE π₀ H) l (fun η => mU P π₀ H u i η ^ 2) ω -
    zt r (l + 1) * mU P π₀ H u l ω ^ 2

lemma htl_ok (h : HOK H K C₀) {u : S → ℝ} {U : ℝ} (hu : Measurable u) (hU : ∀ s, |u s| ≤ U) (t : ℝ) :
    HOK (Htl H u t) K (C₀ + |t| * U) where
  hK := h.hK
  meas := h.meas.add ((hu.comp measurable_snd).const_mul t)
  lip s ω ω' := by have := h.lip s ω ω'; simp only [Htl]; linarith
  bd0 s := (abs_add_le _ _).trans (add_le_add (h.bd0 s) (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hU s) (abs_nonneg t)))

lemma mU_upTo (u : S → ℝ) (l : ℕ) : UpTo l (mU P π₀ H u l) := fun ω ω' e => by
  simp only [mU]; rw [condB_eq, condB_eq]; exact dcond_upTo _ l ω ω' e

variable (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {U : ℝ} (hU0 : 0 ≤ U)
include h hP hπ₀ hU0

lemma mU_OB {u : S → ℝ} (hu : Measurable u) (hU : ∀ s, |u s| ≤ U) {l : ℕ} (hl : l ≤ r) : OB U (mU P π₀ H u l) :=
  h.condB_OB hP hπ₀ hl ⟨hu.comp measurable_snd, fun x => hU x.2⟩

lemma mU_sq_OB {u : S → ℝ} (hu : Measurable u) (hU : ∀ s, |u s| ≤ U) {l : ℕ} (hl : l ≤ r) :
    OB (U ^ 2) fun η => mU P π₀ H u l η ^ 2 := by
  have := (mU_OB h hP hπ₀ hU0 hu hU hl).mul (mU_OB h hP hπ₀ hU0 hu hU hl)
  simpa only [pow_two] using this

lemma u2_OB {u : S → ℝ} (hu : Measurable u) (hU : ∀ s, |u s| ≤ U) : OB (U ^ 2) fun x : Branch M r × S => u x.2 ^ 2 :=
  ⟨(hu.comp measurable_snd).pow_const 2, fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hU _) 2⟩

lemma qU_OB {u : S → ℝ} (hu : Measurable u) (hU : ∀ s, |u s| ≤ U) {l : ℕ} (hl : l ≤ r) :
    OB (3 * U ^ 2) (qU P π₀ H u l) := by
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have h1 := h.condB_OB hP hπ₀ hl (u2_OB h hP hπ₀ hU0 hu hU)
  have h2 : ∀ i ∈ Ioc l r, OB (U ^ 2) (dcond P (lfE π₀ H) l fun η => mU P π₀ H u i η ^ 2) := fun i hi => by
    have := mU_sq_OB h hP hπ₀ hU0 hu hU (Finset.mem_Ioc.1 hi).2
    exact ⟨dcond_measurable h.hK hP hL this.1 l, dcond_bdd h.hK hP hL this.1 this.2 hl⟩
  have h3 := mU_sq_OB h hP hπ₀ hU0 hu hU hl
  refine ⟨(h1.1.sub ((Finset.measurable_sum _ fun i hi => (h2 i hi).1).const_mul _)).sub (h3.1.const_mul _), fun ω => ?_⟩
  have a1 := abs_le.1 (h1.2 ω)
  have a3 := abs_le.1 (h3.2 ω)
  have a2 : |dl r * ∑ i ∈ Ioc l r, dcond P (lfE π₀ H) l (fun η => mU P π₀ H u i η ^ 2) ω| ≤ dl r * ((r : ℝ) - l) * U ^ 2 := by
    rw [abs_mul, abs_of_pos (dl_pos r), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (dl_pos r).le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => (h2 i hi).2 ω).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_Ioc_cast l r hl]
  have hz := zt_succ_add r l hl
  have hz0 := zt_nonneg r (l + 1)
  have a4 : |zt r (l + 1) * mU P π₀ H u l ω ^ 2| ≤ zt r (l + 1) * U ^ 2 := by
    rw [abs_mul, abs_of_nonneg hz0]; exact mul_le_mul_of_nonneg_left (h3.2 ω) hz0
  have a2 := abs_le.1 a2
  have a4 := abs_le.1 a4
  have e : dl r * ((r : ℝ) - l) * U ^ 2 + zt r (l + 1) * U ^ 2 = U ^ 2 := by rw [← add_mul, hz, one_mul]
  have := sq_nonneg U
  simp only [qU]
  rw [abs_le]; constructor <;> linarith

lemma qU_upTo (u : S → ℝ) {l : ℕ} (hl : l ≤ r) : UpTo l (qU P π₀ H u l) := fun ω ω' e => by
  have h1 : ∀ g : Branch M r × S → ℝ, condB P π₀ H l g ω = condB P π₀ H l g ω' := fun g => by
    rw [condB_eq, condB_eq]; exact dcond_upTo _ l ω ω' e
  simp only [qU, mU]
  rw [h1, h1, Finset.sum_congr rfl fun i _ => dcond_upTo (P := P) (L := lfE π₀ H) _ l ω ω' e]

lemma mU_step {u : S → ℝ} (hu : Measurable u) (hU : ∀ s, |u s| ≤ U) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) (ω : Branch M r) :
    dcond P (lfE π₀ H) (i - 1) (mU P π₀ H u i) ω = mU P π₀ H u (i - 1) ω := by
  have ha := (OB.mk (C := U) (hu.comp measurable_snd) fun x : Branch M r × S => hU x.2).av h hπ₀
  simp only [mU, condB_eq]
  exact dcond_dcond h.hK hP (h.lfE_lip hπ₀) ha.1 ha.2 (Nat.sub_le i 1) hi ω

/-- `B_{i−1} = Ẽ[B_i | 𝒢_{i−1}] + ζ_i (Ẽ[A_i² | 𝒢_{i−1}] − A_{i−1}²)`. -/
lemma qU_step {u : S → ℝ} (hu : Measurable u) (hU : ∀ s, |u s| ≤ U) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) (ω : Branch M r) :
    qU P π₀ H u (i - 1) ω = dcond P (lfE π₀ H) (i - 1) (qU P π₀ H u i) ω +
      zt r i * (dcond P (lfE π₀ H) (i - 1) (fun η => mU P π₀ H u i η ^ 2) ω - mU P π₀ H u (i - 1) ω ^ 2) := by
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have o1 := h.condB_OB hP hπ₀ hi (u2_OB h hP hπ₀ hU0 hu hU)
  have o3 := mU_sq_OB h hP hπ₀ hU0 hu hU hi
  have o2 : ∀ m ∈ Ioc i r, OB (U ^ 2) (dcond P (lfE π₀ H) i fun η => mU P π₀ H u m η ^ 2) := fun m hm => by
    have := mU_sq_OB h hP hπ₀ hU0 hu hU (Finset.mem_Ioc.1 hm).2
    exact ⟨dcond_measurable hK hP hL this.1 i, dcond_bdd hK hP hL this.1 this.2 hi⟩
  have e1 : dcond P (lfE π₀ H) (i - 1) (qU P π₀ H u i) ω =
      dcond P (lfE π₀ H) (i - 1) (condB P π₀ H i fun x => u x.2 ^ 2) ω -
        dl r * ∑ m ∈ Ioc i r, dcond P (lfE π₀ H) (i - 1) (dcond P (lfE π₀ H) i fun η => mU P π₀ H u m η ^ 2) ω -
        zt r (i + 1) * dcond P (lfE π₀ H) (i - 1) (fun η => mU P π₀ H u i η ^ 2) ω := by
    have g1 := EGf.of_OB o1
    have g2 : EGf fun ω => dl r * ∑ m ∈ Ioc i r, dcond P (lfE π₀ H) i (fun η => mU P π₀ H u m η ^ 2) ω :=
      (EGf.sum _ fun m hm => EGf.of_OB (o2 m hm)).const_mul _
    have g3 := (EGf.of_OB o3).const_mul (zt r (i + 1))
    rw [show qU P π₀ H u i = fun ω => condB P π₀ H i (fun x => u x.2 ^ 2) ω - dl r * ∑ m ∈ Ioc i r,
        dcond P (lfE π₀ H) i (fun η => mU P π₀ H u m η ^ 2) ω - zt r (i + 1) * mU P π₀ H u i ω ^ 2 from rfl]
    rw [dcond_sub hK hP hL (g1.sub g2) g3, dcond_sub hK hP hL g1 g2, dcond_const_mul hK hP hL,
      dcond_const_mul hK hP hL, dcond_sum hK hP hL _ fun m hm => EGf.of_OB (o2 m hm)]
  have e2 : dcond P (lfE π₀ H) (i - 1) (condB P π₀ H i fun x => u x.2 ^ 2) ω =
      condB P π₀ H (i - 1) (fun x => u x.2 ^ 2) ω := by
    have ha := (u2_OB (r := r) h hP hπ₀ hU0 hu hU).av h hπ₀
    rw [condB_eq, ← dcond_dcond hK hP hL ha.1 ha.2 (Nat.sub_le i 1) hi ω]
    exact dcond_congr hK hP hL (fun η => condB_eq _ _ _) _ _
  have e3 : ∀ m ∈ Ioc i r, dcond P (lfE π₀ H) (i - 1) (dcond P (lfE π₀ H) i fun η => mU P π₀ H u m η ^ 2) ω =
      dcond P (lfE π₀ H) (i - 1) (fun η => mU P π₀ H u m η ^ 2) ω := fun m hm => by
    have := mU_sq_OB h hP hπ₀ hU0 hu hU (Finset.mem_Ioc.1 hm).2
    exact dcond_dcond hK hP hL this.1 this.2 (Nat.sub_le i 1) hi ω
  rw [e1, e2, Finset.sum_congr rfl e3]
  have hins : Ioc (i - 1) r = insert i (Ioc i r) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  simp only [qU]
  rw [hins, Finset.sum_insert (by simp), Nat.sub_add_cancel h1]
  have hz : zt r (i + 1) = zt r i + dl r := by simp only [zt]; push_cast; ring
  rw [hz]; ring

/-- **Second-order expansion of the free energies in a bounded tilt**, uniformly in the marks. -/
theorem xrec_taylor : ∀ m ≤ r, ∃ K' : ℝ, 0 ≤ K' ∧ ∀ u : S → ℝ, Measurable u → (∀ s, |u s| ≤ U) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω : Branch M r,
      |Xrec P (lfE π₀ (Htl H u t)) m ω - Xrec P (lfE π₀ H) m ω - t * mU P π₀ H u (r - m) ω -
        t ^ 2 / 2 * qU P π₀ H u (r - m) ω| ≤ K' * t ^ 3 := by
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨K', hK', H1⟩ := cum_step (ζ := 1) one_pos le_rfl hU0
    refine ⟨K', hK', fun u hu hU t ht ω => ?_⟩
    have := tilted_prob hπ₀ (h.int (π₀ := π₀)) ω
    have h1 := H1 (π₀.tilted (H ω)) u (fun _ => 0) (fun s => t * u s) t ht hu measurable_const (hu.const_mul t) hU
      (fun _ => by simpa using hU0) (fun s => by
        have : 0 ≤ U * t ^ 3 := mul_nonneg hU0 (pow_nonneg ht.1 3)
        simpa using this)
    have e1 : ∫ s, exp (1 * (t * u s)) ∂π₀.tilted (H ω) = (∫ s, exp (Htl H u t ω s) ∂π₀) / ∫ s, exp (H ω s) ∂π₀ := by
      rw [integral_tilted, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [Htl, smul_eq_mul, one_mul, exp_add]; ring
    rw [e1, Real.log_div ((htl_ok h hu hU t).Z_pos hπ₀ ω).ne' (h.Z_pos hπ₀ ω).ne'] at h1
    have e2 : mU P π₀ H u (r - 0) ω = ∫ s, u s ∂π₀.tilted (H ω) := by
      rw [mU, Nat.sub_zero, condB_eq, dcond_top _ _ hP]; rfl
    have e3 : qU P π₀ H u (r - 0) ω = ∫ s, u s ^ 2 ∂π₀.tilted (H ω) - (∫ s, u s ∂π₀.tilted (H ω)) ^ 2 := by
      have hz := zt_succ_add r r le_rfl
      rw [sub_self, mul_zero, zero_add] at hz
      rw [← e2]
      simp only [qU, Nat.sub_zero]
      rw [hz, condB_eq, dcond_top _ _ hP]
      simp [av]
    rw [e2, e3]
    simp only [Xrec, lfE]
    simpa using h1
  | succ m ih =>
    intro hm
    obtain ⟨K₁, hK₁, H1⟩ := ih (by omega)
    set i := r - m
    have h1i : 1 ≤ i := by omega
    have hir : i ≤ r := by omega
    have him : r - i = m := by omega
    have hζ := zt_pos (r := r) (l := i) (by omega)
    have hζ1 : zt r i ≤ 1 := by
      have := zt_succ_add r i hir
      have h2 : zt r (i + 1) = zt r i + dl r := by simp only [zt]; push_cast; ring
      have h3 : 0 ≤ dl r * ((r : ℝ) - i) := mul_nonneg (dl_pos r).le (sub_nonneg.2 (by exact_mod_cast hir))
      have := dl_pos r
      linarith
    set D := U + 3 * U ^ 2 + K₁
    have hD : 0 ≤ D := by positivity
    obtain ⟨K', hK', H2⟩ := cum_step hζ hζ1 hD
    refine ⟨K', hK', fun u hu hU t ht ω => ?_⟩
    have hprob := hP.prob i
    set j : Fin (r + 1) := ⟨i, Nat.lt_succ_of_le hir⟩
    have hLt := (htl_ok h hu hU t).lfE_lip (π₀ := π₀) hπ₀
    have X0 := hL.xrec hK hP m (by omega)
    have Xt := hLt.xrec hK hP m (by omega)
    have i0 := X0.integrable_exp_update hK hP (zt r i) ω j i
    have it := Xt.integrable_exp_update hK hP (zt r i) ω j i
    have : IsProbabilityMeasure ((P i).tilted fun z => zt r i * Xrec P (lfE π₀ H) m (Function.update ω j z)) :=
      isProbabilityMeasure_tilted i0
    have oA := mU_OB h hP hπ₀ hU0 hu hU hir
    have oB := qU_OB h hP hπ₀ hU0 hu hU hir
    have oA2 := mU_sq_OB h hP hπ₀ hU0 hu hU hir
    have hup := measurable_update ω (a := j)
    have hU2 := sq_nonneg U
    have h2 := H2 ((P i).tilted fun z => zt r i * Xrec P (lfE π₀ H) m (Function.update ω j z))
      (fun z => mU P π₀ H u i (Function.update ω j z)) (fun z => qU P π₀ H u i (Function.update ω j z))
      (fun z => Xrec P (lfE π₀ (Htl H u t)) m (Function.update ω j z) - Xrec P (lfE π₀ H) m (Function.update ω j z))
      t ht (oA.1.comp hup) (oB.1.comp hup) ((Xt.continuous.measurable.comp hup).sub (X0.continuous.measurable.comp hup))
      (fun z => (oA.2 _).trans (by simp only [D]; linarith)) (fun z => (oB.2 _).trans (by simp only [D]; linarith))
      (fun z => (H1 u hu hU t ht _).trans (mul_le_mul_of_nonneg_right (by simp only [D]; linarith) (pow_nonneg ht.1 3)))
    have hu1 : UpTo i (mU P π₀ H u i) := mU_upTo u i
    have s1 := dcond_step hK hP hL h1i hir oA hu1 ω
    have s2 := dcond_step hK hP hL h1i hir oA2 (fun a b e => by simp only [hu1 a b e]) ω
    have s3 := dcond_step hK hP hL h1i hir oB (qU_upTo h hP hπ₀ hU0 u hir) ω
    rw [him] at s1 s2 s3
    rw [← s1, ← s2, ← s3, mU_step h hP hπ₀ hU0 hu hU h1i hir, ← qU_step h hP hπ₀ hU0 hu hU h1i hir] at h2
    have e1 : ∫ z, exp (zt r i * (Xrec P (lfE π₀ (Htl H u t)) m (Function.update ω j z) -
        Xrec P (lfE π₀ H) m (Function.update ω j z)))
          ∂((P i).tilted fun z => zt r i * Xrec P (lfE π₀ H) m (Function.update ω j z)) =
        (∫ z, exp (zt r i * Xrec P (lfE π₀ (Htl H u t)) m (Function.update ω j z)) ∂P i) /
          ∫ z, exp (zt r i * Xrec P (lfE π₀ H) m (Function.update ω j z)) ∂P i := by
      rw [integral_tilted, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [smul_eq_mul, mul_sub, exp_sub]
      field_simp
    rw [e1, Real.log_div (integral_exp_pos it).ne' (integral_exp_pos i0).ne', mul_sub] at h2
    have hi1 : r - (m + 1) = i - 1 := by omega
    rw [hi1]
    exact h2

end Taylor

end GaussianComparison.Cascade
