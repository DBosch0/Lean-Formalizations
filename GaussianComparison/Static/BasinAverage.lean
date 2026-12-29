import GaussianComparison.Static.SkewDec
open MeasureTheory Real
namespace GaussianComparison.Static

/-- Average the two products on the right of skewdec_bound over disorder and time.
Y is the disorder mean after taking absolute value outside the disorder expectation,
or the conditional skew average itself on the joint probability space. -/
theorem basin_average {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y V T : Ω → ℝ} {β m n p k c βs : ℝ} (hb : 0 < β) (hm : 0 < m)
    (hn : 0 < n) (hp : 0 < p) (hk : 0 ≤ k) (hs : 0 < βs)
    (hi : Integrable V P) (hj : Integrable T P)
    (h : ∀ᵐ ω ∂P, n/2 * |Y ω| ≤ √(n/p) * V ω + (k+1)/(4*p) * T ω)
    (hv : (∫ ω, V ω ∂P) ≤ c/(β*m))
    (ht : (∫ ω, T ω ∂P) ≤ c^2*k*p/(βs*β*m)) :
    β*n*m/2 * (∫ ω, |Y ω| ∂P) ≤ c*√(n/p) + c^2*k*(k+1)/(4*βs) := by
  have H := integral_mono_of_nonneg
    (ae_of_all P (fun ω => mul_nonneg (half_pos hn).le (abs_nonneg (Y ω))))
    ((hi.const_mul (√(n/p))).add (hj.const_mul ((k+1)/(4*p)))) h
  simp only [Pi.add_apply] at H
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at H
  have h1 := mul_le_mul_of_nonneg_left hv (sqrt_nonneg (n/p))
  have h2 := mul_le_mul_of_nonneg_left ht (show 0 ≤ (k+1)/(4*p) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (H.trans (add_le_add h1 h2)) (mul_pos hb hm).le
  convert h3 using 1
  · ring
  · field_simp
end GaussianComparison.Static
