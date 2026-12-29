import GaussianComparison.Cascade.SoftmaxCurvature

/-! A finite regular tree can be labelled by the product of the cyclic groups
on the children at each depth. Translation of all the labels preserves common
prefixes. The correction from the matrix-weighted inequality may be averaged
over this group, leaving a field on spins alone. -/
open Finset MeasureTheory
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw
variable {I G Ω : Type*} [Fintype I] [Fintype G] [AddGroup G]

theorem variance_convex (p v : I → ℝ) (hp : ∑ i, p i = 1) (h0 : ∀ i, 0 ≤ p i) :
    ConvexOn ℝ Set.univ (fun c : I → ℝ => cov p (v+c) (v+c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [cov_center hp, smul_eq_mul, mul_sum, ← sum_add_distrib]
  have ec (i : I) : ctr p (v + (a • x + b • y)) i =
      a * ctr p (v+x) i + b * ctr p (v+y) i := by
    have e : v + (a • x + b • y) = a • (v+x) + b • (v+y) := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -v j * hab
    rw [e]
    simp only [ctr, mean, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
      mul_left_comm (p _) a, mul_left_comm (p _) b, ← mul_sum]
    ring
  refine sum_le_sum fun i _ => ?_
  rw [ec]
  generalize ctr p (v+x) i = X
  generalize ctr p (v+y) i = Y
  have hc := mul_nonneg (mul_nonneg (mul_nonneg (h0 i) ha) hb) (sq_nonneg (X-Y))
  linear_combination hc + (p i * (a * X^2 + b * Y^2)) * hab

omit [Fintype I] in
theorem average_leaf (F : (G × I → ℝ) → ℝ) (hF : ConvexOn ℝ Set.univ F)
    (c : G × I → ℝ) (hinv : ∀ g : G, F (fun x => c (g+x.1,x.2)) = F c) :
    ∃ z : I → ℝ, F (fun x => z x.2) ≤ F c := by
  let w : ℝ := (Fintype.card G : ℝ)⁻¹
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hw : ∑ _g : G, w = 1 := by simp [w,hcard]
  let M (g : G) (x : G × I) := c (g+x.1,x.2)
  have hj := hF.map_sum_le (t := univ) (w := fun _ : G => w) (p := M)
    (fun _ _ => by unfold w; positivity) hw (fun _ _ => Set.mem_univ _)
  let z := fun i => w * ∑ g : G, c (g,i)
  have he : ∑ g, w • M g = fun x => z x.2 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, ← mul_sum, z]
    exact congrArg (w * ·) (Equiv.sum_comp (Equiv.addRight x.1) (fun g => c (g,x.2)))
  refine ⟨z, ?_⟩
  rw [he] at hj
  refine hj.trans_eq ?_
  simp only [M, hinv, smul_eq_mul, ← sum_mul, hw, one_mul]

/-- Expected variance with random Gibbs weights. The invariance assumption
is needed only after integration over the marks. -/
theorem expected_leaf [MeasurableSpace Ω] (ρ : Measure Ω)
    (p v : Ω → G × I → ℝ) (hp : ∀ ω, ∑ i, p ω i = 1)
    (h0 : ∀ ω i, 0 ≤ p ω i)
    (hint : ∀ c, Integrable (fun ω => cov (p ω) (v ω+c) (v ω+c)) ρ)
    (c : G × I → ℝ)
    (hinv : ∀ g : G, let d := fun x : G × I => c (g+x.1,x.2)
      (∫ ω, cov (p ω) (v ω+d) (v ω+d) ∂ρ) = ∫ ω, cov (p ω) (v ω+c) (v ω+c) ∂ρ) :
    ∃ z : I → ℝ, let d := fun x : G × I => z x.2
      (∫ ω, cov (p ω) (v ω+d) (v ω+d) ∂ρ) ≤ ∫ ω, cov (p ω) (v ω+c) (v ω+c) ∂ρ := by
  apply average_leaf (fun d => ∫ ω, cov (p ω) (v ω+d) (v ω+d) ∂ρ) _ c hinv
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint x).const_mul _) ((hint y).const_mul _)]
  exact integral_mono (hint _) (((hint x).const_mul _).add ((hint y).const_mul _))
    fun ω => (variance_convex (p ω) (v ω) (hp ω) (h0 ω)).2 hx hy ha hb hab

end GaussianComparison.Cascade.FixedLaw
