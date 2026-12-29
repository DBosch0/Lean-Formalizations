/-
Paper V, tools for `app:cavity`: the Poisson law. `E[n F(n)] = N E[F(n+1)]` (`pois_shift`), `E a^n = e^{N(a−1)}` (`pois_pow`),
and `E|n − N| ≤ √N` (`pois_dev`).

Everything here is proved.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Nat

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {N : ℝ≥0}

/-- The weights. -/
def pw (N : ℝ≥0) (n : ℕ) : ℝ := exp (-N) * N ^ n / (n)!

lemma pw_nonneg (n : ℕ) : 0 ≤ pw N n := by unfold pw; positivity

lemma pw_succ (n : ℕ) : pw N (n + 1) * ((n : ℝ) + 1) = N * pw N n := by
  unfold pw
  rw [Nat.factorial_succ]; push_cast
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  have : ((n)! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma pois_int (F : ℕ → ℝ) : ∫ n, F n ∂poissonMeasure N = ∑' n, pw N n * F n := integral_poissonMeasure N F

lemma pois_iff (F : ℕ → ℝ) : Integrable F (poissonMeasure N) ↔ Summable fun n => pw N n * |F n| := integrable_poissonMeasure_iff

/-- **`E[n F(n)] = N E[F(n+1)]`.** -/
theorem pois_shift (F : ℕ → ℝ) : ∫ n, (n : ℝ) * F n ∂poissonMeasure N = N * ∫ n, F (n + 1) ∂poissonMeasure N := by
  rw [pois_int, pois_int, ← tsum_mul_left]
  have e : ∀ n, pw N (n + 1) * (((n + 1 : ℕ) : ℝ) * F (n + 1)) = N * (pw N n * F (n + 1)) := fun n => by
    push_cast; rw [← mul_assoc, pw_succ]; ring
  by_cases h : Summable fun n : ℕ => pw N n * (((n : ℕ) : ℝ) * F n)
  · rw [h.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    exact tsum_congr e
  · rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable]
    intro h'
    refine h ((summable_nat_add_iff 1).1 (h'.congr fun n => (e n).symm))

lemma pois_shift_int {F : ℕ → ℝ} (hN : 0 < N) :
    Integrable (fun n : ℕ => (n : ℝ) * F n) (poissonMeasure N) ↔ Integrable (fun n => F (n + 1)) (poissonMeasure N) := by
  rw [pois_iff, pois_iff, ← summable_nat_add_iff 1]
  have e : ∀ n, pw N (n + 1) * |((n + 1 : ℕ) : ℝ) * F (n + 1)| = N * (pw N n * |F (n + 1)|) := fun n => by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
    push_cast; rw [← mul_assoc, pw_succ]; ring
  simp only [e]
  exact summable_mul_left_iff (by exact_mod_cast hN.ne')

/-- **`E a^n = e^{N(a−1)}`.** -/
theorem pois_pow {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun n => a ^ n) (poissonMeasure N) ∧ ∫ n, a ^ n ∂poissonMeasure N = exp (N * (a - 1)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((N : ℝ) * a)).mul_left (exp (-(N : ℝ)))
  have e : ∀ n : ℕ, exp (-(N : ℝ)) * (((N : ℝ) * a) ^ n / (n)!) = pw N n * a ^ n := fun n => by
    unfold pw; rw [mul_pow]; ring
  simp only [e] at h
  refine ⟨(pois_iff _).2 (h.summable.congr fun n => by rw [abs_of_nonneg (pow_nonneg ha n)]), ?_⟩
  rw [pois_int, h.tsum_eq, ← exp_eq_exp_ℝ, ← exp_add]; congr 1; ring

/-- Functions of at most exponential growth are integrable. -/
lemma pois_int_of {F : ℕ → ℝ} {K a : ℝ} (ha : 0 ≤ a) (h : ∀ n, |F n| ≤ K * a ^ n) : Integrable F (poissonMeasure N) :=
  ((pois_pow (N := N) ha).1.const_mul K).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall h)

lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le

/-- `E n = N`, `E n² = N(N+1)`. -/
lemma pois_mom : Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure N) ∧ ∫ n, (n : ℝ) ∂poissonMeasure N = N ∧
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure N) ∧ ∫ n, (n : ℝ) ^ 2 ∂poissonMeasure N = N * (N + 1) := by
  have i1 : Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure N) :=
    pois_int_of (K := 1) two_pos.le fun n => by rw [Nat.abs_cast, one_mul]; exact nat_le_two_pow n
  have i2 : Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure N) :=
    pois_int_of (K := 1) (a := 4) (by norm_num) fun n => by
      rw [abs_of_nonneg (sq_nonneg _), one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_le_two_pow n) 2
  have e1 : ∫ n, (n : ℝ) ∂poissonMeasure N = N := by
    have := pois_shift (N := N) fun _ => 1
    simpa using this
  refine ⟨i1, e1, i2, ?_⟩
  have := pois_shift (N := N) fun n => n
  simp only [← pow_two] at this
  rw [this]
  push_cast
  rw [integral_add i1 (integrable_const _), e1]; simp

/-- **`E|n − N| ≤ √N`.** -/
theorem pois_dev : Integrable (fun n : ℕ => |(n : ℝ) - N|) (poissonMeasure N) ∧ ∫ n, |(n : ℝ) - N| ∂poissonMeasure N ≤ √N := by
  obtain ⟨i1, e1, i2, e2⟩ := pois_mom (N := N)
  have i3 := (i1.sub (integrable_const (N : ℝ))).abs
  refine ⟨i3, ?_⟩
  rcases eq_or_ne N 0 with h0 | h0
  · subst h0
    have : ∫ n, |(n : ℝ) - ((0 : ℝ≥0) : ℝ)| ∂poissonMeasure 0 = ∫ n, (n : ℝ) ∂poissonMeasure 0 :=
      integral_congr_ae (Eventually.of_forall fun n => by simp)
    rw [this, e1]; simp
  have hN : (0 : ℝ) < N := by exact_mod_cast pos_iff_ne_zero.2 h0
  have hs := Real.sqrt_pos.2 hN
  have h : ∀ n : ℕ, |(n : ℝ) - N| ≤ (2 * √N)⁻¹ * ((n : ℝ) ^ 2 - 2 * N * n + N ^ 2) + √N / 2 := fun n => by
    have : 0 ≤ (|(n : ℝ) - N| - √N) ^ 2 := sq_nonneg _
    have e : (n : ℝ) ^ 2 - 2 * N * n + N ^ 2 = |(n : ℝ) - N| ^ 2 := by rw [sq_abs]; ring
    rw [e, inv_mul_eq_div, div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt hN.le]
  have i4 : Integrable (fun n : ℕ => (n : ℝ) ^ 2 - 2 * N * n) (poissonMeasure N) := i2.sub (i1.const_mul _)
  have i5 : Integrable (fun n : ℕ => (n : ℝ) ^ 2 - 2 * N * n + N ^ 2) (poissonMeasure N) := i4.add (integrable_const _)
  refine (integral_mono i3 ((i5.const_mul _).add (integrable_const _)) h).trans (le_of_eq ?_)
  rw [integral_add' (i5.const_mul _) (integrable_const _), integral_const_mul, integral_add i4 (integrable_const _),
    integral_sub i2 (i1.const_mul _), integral_const_mul, e1, e2]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have := Real.sq_sqrt hN.le
  field_simp
  nlinarith

end GaussianComparison.Cascade.Cav
