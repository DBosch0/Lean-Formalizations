import Mathlib

/-! Sharp probability of repeatedly observing a favourable ratio. -/
namespace GaussianComparison.Quant.Ratio
open MeasureTheory ProbabilityTheory
noncomputable section

/-- The positive root exists and is unique. -/
theorem root {r k : ℝ} (hr : 1 < r) (hk : 0 < k) :
    ∃! y : ℝ, 0 < y ∧ y^2 + k*r*y = r-1 := by
  let d := Real.sqrt ((k*r)^2 + 4*(r-1))
  have hd : d^2 = (k*r)^2 + 4*(r-1) := Real.sq_sqrt (by nlinarith [sq_nonneg (k*r)])
  have h : k*r < d := by
    have : 0 ≤ d := Real.sqrt_nonneg _
    nlinarith
  refine ⟨(d-k*r)/2, ⟨by linarith, by linarith⟩, ?_⟩
  rintro z ⟨hz,he⟩
  have : 0 < k*r := mul_pos hk (by linarith)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z-(d-k*r)/2)*(z+(d-k*r)/2+k*r) = 0 by
    nlinarith)).resolve_right
  linarith

private theorem dual {r k y : ℝ} (hr : 1 < r) (hy : 0 < y)
    (eq : y^2 + k*r*y = r-1) :
    let t := k/y
    let D := t+k*y
    k^2 + t^2 + 2*D/r = (D^2 + 2*D*(1-k*y))/(1+y^2) := by
  intro t D
  have hr' : 0 < r := by linarith
  unfold D t
  field_simp
  ring_nf
  grind

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The event rA ≤ B includes A = 0, in accordance with the infinite ratio
convention. The proof integrates a quadratic majorant tight on both atoms. -/
theorem upper {r k y μ : ℝ} (hr : 1 < r) (hk : 0 < k) (hy : 0 < y)
    (eq : y^2 + k*r*y = r-1) (hμ : 0 < μ) {A B : Ω → ℝ}
    (ha : Integrable A P) (hb : Integrable B P) (hb0 : ∀ ω, 0 ≤ B ω)
    (hma : ∫ ω, A ω ∂P = μ) (hmb : ∫ ω, B ω ∂P ≤ μ)
    (hi : Integrable (fun ω => (A ω - μ)^2) P)
    (hv : ∫ ω, (A ω - μ)^2 ∂P ≤ (k*μ)^2)
    (hs : MeasurableSet {ω | r*A ω ≤ B ω}) :
    P.real {ω | r*A ω ≤ B ω} ≤ 1/(1+y^2) := by
  let t := k/y
  let D := t+k*y
  let C := D^2 + 2*D*(1-k*y)
  have hr' : 0 < r := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hd : 0 < D := by unfold D; positivity
  have hlo : 0 < 1-k*y := pos_of_mul_pos_right
    (show 0 < r*(1-k*y) by nlinarith [sq_nonneg y]) hr'.le
  have hc : 0 < C := by unfold C; positivity
  let S := {ω | r*A ω ≤ B ω}
  let F := fun ω => (A ω - μ)^2 - (2*t*μ)*(A ω - μ) + (t*μ)^2 + (2*D*μ/r)*B ω
  have hF : Integrable F P := ((hi.sub ((ha.sub (integrable_const μ)).const_mul _)).add
    (integrable_const _)).add (hb.const_mul _)
  have bound : ∀ ω, S.indicator (fun _ => C*μ^2) ω ≤ F ω := by
    intro ω
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h]
      change r*A ω ≤ B ω at h
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*D*μ/r by positivity)
      rw [← mul_assoc, div_mul_cancel₀ _ hr'.ne'] at h'
      unfold F C
      refine le_trans ?_ (add_le_add_right h' _)
      unfold D
      nlinarith only [sq_nonneg (A ω - (1-k*y)*μ)]
    · rw [Set.indicator_of_notMem h]
      unfold F
      nlinarith only [sq_nonneg (A ω - μ - t*μ),
        mul_nonneg (show 0 ≤ 2*D*μ/r by positivity) (hb0 ω)]
  have h := integral_mono ((integrable_const _).indicator hs) hF bound
  unfold F at h
  rw [integral_indicator_const _ hs, smul_eq_mul,
    integral_add (by exact ((hi.sub' ((ha.sub' (integrable_const μ)).const_mul _)).add
      (integrable_const _))) (hb.const_mul _),
    integral_add (hi.sub' ((ha.sub' (integrable_const μ)).const_mul _)) (integrable_const _),
    integral_sub hi ((ha.sub' (integrable_const μ)).const_mul _),
    integral_const_mul, integral_const_mul, integral_sub ha (integrable_const μ),
    hma] at h
  simp only [integral_const, probReal_univ, one_smul, sub_self, mul_zero, sub_zero] at h
  apply le_of_mul_le_mul_right _ (show 0 < C*μ^2 by positivity)
  refine h.trans ?_
  refine (add_le_add (add_le_add_left hv _) (mul_le_mul_of_nonneg_left hmb
    (show 0 ≤ 2*D*μ/r by positivity))).trans_eq ?_
  have hd' : k^2 + t^2 + 2*D/r = C/(1+y^2) := dual hr hy eq
  linear_combination μ^2 * hd'

/-- Product probability for independent copies of any event. -/
theorem copies (m : ℕ) (S : Set Ω) :
    (Measure.pi (fun _ : Fin m => P)).real {ω | ∀ i, ω i ∈ S} = P.real S ^ m := by
  rw [show {ω : Fin m → Ω | ∀ i, ω i ∈ S} = Set.pi Set.univ (fun _ => S) by
    ext; simp [Set.mem_pi], measureReal_def, Measure.pi_pi]
  simp [measureReal_def]

theorem repeated_upper (m : ℕ) {r k y μ : ℝ} (hr : 1 < r) (hk : 0 < k) (hy : 0 < y)
    (eq : y^2 + k*r*y = r-1) (hμ : 0 < μ) {A B : Ω → ℝ}
    (ha : Integrable A P) (hb : Integrable B P) (hb0 : ∀ ω, 0 ≤ B ω)
    (hma : ∫ ω, A ω ∂P = μ) (hmb : ∫ ω, B ω ∂P ≤ μ)
    (hi : Integrable (fun ω => (A ω - μ)^2) P)
    (hv : ∫ ω, (A ω - μ)^2 ∂P ≤ (k*μ)^2)
    (hA : Measurable A) (hB : Measurable B) :
    (Measure.pi (fun _ : Fin m => P)).real {ω | ∀ i, r*A (ω i) ≤ B (ω i)} ≤
      (1/(1+y^2))^m := by
  refine (copies (P := P) m {ω | r*A ω ≤ B ω}).trans_le ?_
  exact pow_le_pow_left₀ measureReal_nonneg (upper hr hk hy eq hμ ha hb hb0 hma hmb hi hv
    (measurableSet_le (measurable_const.mul hA) hB)) m

/-- The upper envelope is attained for every sample size by a single law. -/
theorem attain {r k y : ℝ} (hr : 1 < r) (hk : 0 < k) (hy : 0 < y)
    (eq : y^2 + k*r*y = r-1) :
    ∃ (Q : Measure Bool) (A B : Bool → ℝ), IsProbabilityMeasure Q ∧
      (∀ ω, 0 ≤ A ω ∧ 0 ≤ B ω) ∧ (∫ ω, A ω ∂Q) = 1 ∧ (∫ ω, B ω ∂Q) = 1 ∧
      (∫ ω, (A ω - 1)^2 ∂Q) = k^2 ∧
      ∀ m : ℕ, (Measure.pi (fun _ : Fin m => Q)).real
        {ω | ∀ i, r*A (ω i) ≤ B (ω i)} = (1/(1+y^2))^m := by
  let p : unitInterval := ⟨1/(1+y^2), by
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩⟩
  let Q := bernoulliMeasure true false p
  let A := fun b : Bool => if b then 1-k*y else 1+k/y
  let B := fun b : Bool => if b then 1+y^2 else 0
  have hr' : 0 < r := by linarith
  have h : r*(1-k*y) = 1+y^2 := by linarith
  have h0 : 0 < 1-k*y := pos_of_mul_pos_right (h.symm ▸ (by positivity : 0 < 1+y^2)) hr'.le
  refine ⟨Q,A,B, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_|_) <;> simp [A,B] <;> first | positivity | exact ⟨by linarith, by positivity⟩
  · unfold Q
    rw [integral_bernoulliMeasure]
    simp [A,p]
    field_simp
    ring
  · unfold Q
    rw [integral_bernoulliMeasure]
    simp [B,p, show 1+y^2 ≠ 0 by positivity]
  · unfold Q
    rw [integral_bernoulliMeasure]
    simp [A,p]
    field_simp
    ring
  · intro m
    have prob : Q.real {ω | r*A ω ≤ B ω} = 1/(1+y^2) := by
      apply bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) p
      · exact Set.Finite.measurableSet (Set.toFinite _)
      · exact h.le
      · exact not_le.mpr (show 0 < r*(1+k/y) by positivity)
    exact (copies (P := Q) m {ω | r*A ω ≤ B ω}).trans (congrArg (· ^ m) prob)
end
end GaussianComparison.Quant.Ratio
