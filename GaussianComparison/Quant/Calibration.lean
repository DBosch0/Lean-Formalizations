import Mathlib

/-! Paper VI. Finite calibration, conditional on the indicated moment identities.
The probability laws supplying those identities are proved in the notes. -/
open MeasureTheory
namespace GaussianComparison.Quant

/-- The sum of the nested regression risks. The coefficient matrix of the
quadratic loss in innovation coordinates is Mᵀ Σ M. -/
theorem innovation_risk {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (η : ι → Ω → ℝ) (K : ι → ι → ℝ) (v : ℝ)
    (hint : ∀ i j, Integrable (fun ω => η i ω * η j ω) μ)
    (hdiag : ∀ i, ∫ ω, η i ω * η i ω ∂μ = v)
    (hoff : ∀ i j, i ≠ j → ∫ ω, η i ω * η j ω ∂μ = 0) :
    (∫ ω, ∑ i, ∑ j, K i j * (η i ω * η j ω) ∂μ) = v * ∑ i, K i i := by
  classical
  have hi (i j : ι) := (hint i j).const_mul (K i j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_eq_single i]
  · rw [integral_const_mul, hdiag, mul_comm]
  · intro j _ hj
    rw [integral_const_mul, hoff i j (Ne.symm hj), mul_zero]
  · simp

/-- The population risk and pivot score have the same mean. The hypotheses
are the marginal excess-risk and residual moments of Gaussian least squares.
No independence across regressions is needed. -/
theorem finite_calibration {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (n scale : ℝ) (d k : ι → ℝ)
    (excess pivot : ι → Ω → ℝ)
    (hn : ∀ i, k i + 1 < n) (hn0 : 0 < n)
    (he : ∀ i, Integrable (excess i) μ)
    (hp : ∀ i, Integrable (pivot i) μ)
    (hme : ∀ i, ∫ ω, excess i ω ∂μ = d i * k i / (n - k i - 1))
    (hmp : ∀ i, ∫ ω, pivot i ω ∂μ = d i * (n - k i) / n) :
    (∫ ω, scale * ∑ i, (d i + excess i ω) ∂μ) =
      scale * ∑ i, d i * (n - 1) / (n - k i - 1) ∧
    (∫ ω, scale * ∑ i, (n / (n - k i) * ((n - 1) / (n - k i - 1))) * pivot i ω ∂μ) =
      scale * ∑ i, d i * (n - 1) / (n - k i - 1) := by
  constructor
  · rw [integral_const_mul, integral_finsetSum (f := fun i ω => d i + excess i ω) _ (fun i _ => (integrable_const (d i)).add (he i))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_add (integrable_const _) (he i), integral_const, probReal_univ, one_smul, hme]
    have h : 0 < n - k i - 1 := by linarith [hn i]
    field_simp
    ring
  · rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hp i).const_mul _)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, hmp]
    have h : 0 < n - k i := by linarith [hn i]
    field_simp

/-- The squared partial correlation needed to justify one more predictor. -/
theorem add_predictor {d n k r : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (hn : k + 2 < n) :
    d * (1 - r^2) * (n - 1) / (n - k - 2) < d * (n - 1) / (n - k - 1) ↔
      1 / (n - k - 1) < r^2 := by
  have h1 : 0 < n - 1 := by linarith
  have h2 : 0 < n - k - 2 := by linarith
  have h3 : 0 < n - k - 1 := by linarith
  field_simp
  constructor <;> intro h <;> linarith

/-- A deterministic same-draw comparison on the simultaneous event. -/
theorem selection {D : Type*} (risk score mean : D → ℝ) (a b c f : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (low : ∀ i, a * mean i ≤ score i)
    (high : ∀ i, score i ≤ b * mean i)
    (upper : ∀ i, risk i ≤ c * mean i)
    (lower : ∀ i, mean i ≤ f * risk i)
    (i j : D) (hsel : score i ≤ score j) :
    risk i ≤ c * (b / a) * f * risk j := by
  have hm : mean i ≤ b * mean j / a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact (low i).trans (hsel.trans (high j))
  calc
    risk i ≤ c * (b * mean j / a) := (upper i).trans (mul_le_mul_of_nonneg_left hm hc)
    _ ≤ c * (b * (f * risk j) / a) := by gcongr; exact lower j
    _ = _ := by ring

end GaussianComparison.Quant
