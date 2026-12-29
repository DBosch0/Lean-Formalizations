import GaussianComparison.Attention.ShortcutTail

/-! Paper VII, Appendix B. Uniform real bounds on the reduced integrands. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Real Set
noncomputable section

def radialWeight (z : Fields) := 1 + (z.1^2 + z.2^2)

def RealEnvelope (F : Fields → ℝ) : Prop :=
  Continuous F ∧ ∀ z, |F z| ≤ 16 * (radialWeight z)^2

theorem weight_one (z : Fields) : 1 ≤ radialWeight z := by
  unfold radialWeight
  exact le_add_of_nonneg_right (by positivity)

theorem RealEnvelope.integrable {F : Fields → ℝ} (h : RealEnvelope F) :
    Integrable F axisLaw2 := by
  have hi := (pair_moment_sum (1/4) 4).1
  apply ((hi.add (integrable_const (1:ℝ))).const_mul (64:ℝ)).mono' h.1.aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs]
  refine (h.2 z).trans ?_
  simp only [Pi.add_apply,radialWeight]
  nlinarith [sq_nonneg (z.1^2-z.2^2),sq_nonneg (z.1^2+z.2^2-1)]

def boxMean (F : Fields → ℝ) := ∫ z in box2 5, density2 (1/4) z * F z

theorem RealEnvelope.tail {F : Fields → ℝ} (h : RealEnvelope F) :
    |(∫ z, F z ∂axisLaw2) - boxMean F| < 2.1 * 10^(-15 : ℤ) := by
  refine lt_of_le_of_lt (quartic_tail h.integrable (K := 36) (by norm_num) ?_) (by norm_num)
  intro z hz
  refine (h.2 z).trans ?_
  have hu : radialWeight z ≤ 26/25 * (z.1^2+z.2^2) := by unfold radialWeight; linarith
  have h2 := pow_le_pow_left₀ (show 0 ≤ radialWeight z by linarith [weight_one z]) hu 2
  nlinarith [sq_nonneg (z.1^2-z.2^2),sq_nonneg (z.1^2+z.2^2)]

theorem true_unit (z : Fields) : trueTarget z ∈ Icc (0:ℝ) 1 := by
  unfold trueTarget teacherField
  obtain ⟨a,b⟩ := abs_le.mp (deviation_bound (teacherLogit z))
  constructor <;> linarith

theorem mean_unit (z : Fields) : meanTarget z ∈ Icc (0:ℝ) 1 := by
  unfold meanTarget
  constructor <;> linarith [teacher_moments.1, teacher_upper.1]


private theorem weight_sq (z : Fields) : radialWeight z ≤ radialWeight z ^ 2 := by
  nlinarith [weight_one z]

private theorem shift_sq {a : ℝ} (ha : |a| ≤ 1) (z : Fields) :
    (axisShift a z).1^2 ≤ 2*radialWeight z ∧ (axisShift a z).2^2 ≤ 2*radialWeight z := by
  have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h
  simp only [axisShift,radialWeight]
  constructor <;> nlinarith [sq_nonneg (a-z.1),sq_nonneg (a+z.2)]

private theorem field_logit_bound {z p : Fields} (hp : p.1^2 ≤ 2*radialWeight z)
    (hy : p.2^2 ≤ 2*radialWeight z) : |teacherLogit p| ≤ 4*radialWeight z := by
  unfold teacherLogit
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (p.1+p.2),sq_nonneg (p.1-p.2)]

theorem axial_envelopes {L T : Fields → ℝ} (hc : Continuous L) (ht : Continuous T)
    (hl : ∀ z, |L z| ≤ 4*radialWeight z) (hb : ∀ z, T z ∈ Icc (0:ℝ) 1) (q : ℝ) :
    RealEnvelope (fun z => L z * logisticFactor (T z) (q*L z)) ∧
    RealEnvelope (fun z => L z^2 * logisticSlope (T z) (q*L z)) := by
  refine ⟨⟨by unfold logisticFactor; fun_prop,fun z => ?_⟩,
    ⟨by unfold logisticSlope; fun_prop,fun z => ?_⟩⟩
  · rw [abs_mul]
    have hw := weight_one z
    exact (mul_le_mul (hl z) (logisticFactor_bounds (hb z) _).1
      (abs_nonneg _) (by linarith)).trans (by linarith [weight_sq z])
  · rw [abs_mul, abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hl z) 2)
      (logisticFactor_bounds (hb z) _).2 (abs_nonneg _) (by positivity)).trans
        (by nlinarith [sq_nonneg (radialWeight z)])

theorem shifted_envelopes {a : ℝ} (ha : |a| ≤ 1) (q : ℝ) :
    RealEnvelope (fun z => shiftedAxis a z * logisticFactor (meanTarget z) (q*shiftedAxis a z)) ∧
    RealEnvelope (fun z => shiftedAxis a z^2 * logisticSlope (meanTarget z) (q*shiftedAxis a z)) :=
  axial_envelopes (T := meanTarget) (shiftedAxis_moments a).cont continuous_const
    (fun z => field_logit_bound (shift_sq ha z).1 (shift_sq ha z).2) mean_unit q

private theorem target_continuous : Continuous trueTarget := by
  unfold trueTarget teacherField deviationAt teacherLogit
  fun_prop

private theorem unshifted_sq (z : Fields) :
    z.1^2 ≤ 2*radialWeight z ∧ z.2^2 ≤ 2*radialWeight z := by
  unfold radialWeight
  constructor <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]

theorem semantic_envelopes (q : ℝ) :
    RealEnvelope (fun z => teacherLogit z * logisticFactor (trueTarget z) (q*teacherLogit z)) ∧
    RealEnvelope (fun z => teacherLogit z^2 * logisticSlope (trueTarget z) (q*teacherLogit z)) :=
  axial_envelopes (L := teacherLogit) (by unfold teacherLogit; fun_prop) target_continuous
    (fun z => field_logit_bound (unshifted_sq z).1 (unshifted_sq z).2) true_unit q


private theorem weighted_envelope {G : Fields → ℝ} (hc : Continuous G)
    (h : ∀ z, |G z| ≤ radialWeight z) : RealEnvelope (fun z => trueTarget z * G z) := by
  refine ⟨target_continuous.mul hc,fun z => ?_⟩
  rw [abs_mul,abs_of_nonneg (true_unit z).1]
  exact (mul_le_mul (true_unit z).2 (h z) (abs_nonneg _) zero_le_one).trans
    (by linarith [weight_sq z,weight_one z])

theorem moment_envelopes : RealEnvelope trueTarget ∧
    RealEnvelope (fun z => trueTarget z * z.1^2) ∧
    RealEnvelope (fun z => trueTarget z * z.2^2) ∧
    RealEnvelope (fun z => trueTarget z * (z.1*z.2)) := by
  refine ⟨⟨target_continuous,fun z => ?_⟩,
    weighted_envelope (by fun_prop) (fun z => ?_),
    weighted_envelope (by fun_prop) (fun z => ?_),
    weighted_envelope (by fun_prop) (fun z => ?_)⟩
  · rw [abs_of_nonneg (true_unit z).1]
    linarith [(true_unit z).2,weight_one z,weight_sq z]
  all_goals
    unfold radialWeight
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (z.1-z.2),sq_nonneg (z.1+z.2)]

private theorem linear_bounds {z p : Fields} (hp : p.1^2 ≤ 2*radialWeight z)
    (hy : p.2^2 ≤ 2*radialWeight z) :
    (2*p.1-p.2)^2+p.1^2 ≤ 20*radialWeight z ∧ (3*p.1-p.2)^2 ≤ 32*radialWeight z := by
  constructor <;> nlinarith [sq_nonneg (p.1+p.2)]

private theorem avg_bound {z p : Fields} {q d t : ℝ} (hq : |q| ≤ 1) (hd : |d| ≤ 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : p.1^2 ≤ 2*radialWeight z) (hy : p.2^2 ≤ 2*radialWeight z) :
    |avgTest q t d p| ≤ 16*(radialWeight z)^2 := by
  have hw := weight_one z
  obtain ⟨ha,hb⟩ := linear_bounds hp hy
  have hd2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,one_pow] at hd2
  have hm : |meanW q d p| ≤ 37 * radialWeight z := by
    unfold meanW
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2*p.1-p.2)^2+p.1^2),
      abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_nonneg (sq_nonneg d),
      abs_of_nonneg (sq_nonneg (3*p.1-p.2))]
    calc
      _ ≤ 1*(20*radialWeight z)/4 + 1*1*(32*radialWeight z) := by gcongr
      _ = _ := by ring
  have hn : |meanZ d| ≤ 9/2 := by unfold meanZ; rw [abs_le]; constructor <;> nlinarith
  obtain ⟨hf,hs⟩ := logisticFactor_bounds ht (q*teacherLogit p)
  unfold avgTest
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ 5/16*(37*radialWeight z) + 1/4*(9/2) := by gcongr
    _ ≤ _ := by linarith [weight_sq z]


theorem semantic_test_envelope {q d : ℝ} (hq : |q| ≤ 1) (hd : |d| ≤ 1) :
    RealEnvelope (semanticTest q d) := by
  refine ⟨?_,fun z => avg_bound hq hd (true_unit z) (unshifted_sq z).1 (unshifted_sq z).2⟩
  unfold semanticTest avgTest meanW logisticSlope logisticFactor teacherLogit
  have := target_continuous
  fun_prop

theorem residual_envelope {q : ℝ} (hq : |q| ≤ 1) : RealEnvelope (residualTest q) := by
  have h := shift_sq (a := 1) (by norm_num)
  refine ⟨?_,fun z => avg_bound hq (by norm_num : |(0:ℝ)| ≤ 1) (mean_unit z) (h z).1 (h z).2⟩
  unfold residualTest avgTest meanW logisticSlope logisticFactor meanTarget teacherLogit axisShift
  fun_prop

private theorem row_bound {q : ℝ} {p z : Fields} (hq : |q| ≤ 1)
    (hp : p.1^2 ≤ 2*radialWeight z) (hy : p.2^2 ≤ 2*radialWeight z) (y : Fields) :
    |testRow q (trueTarget y) p y| ≤ (8*radialWeight z)*(y.1^2+y.2^2) := by
  have hw := weight_one z
  have hs : 0 ≤ y.1^2+y.2^2 := by positivity
  have hm : |quadW q p y| ≤ (20*radialWeight z)*(y.1^2+y.2^2) := by
    unfold quadW
    rw [abs_mul,abs_of_nonneg (sq_nonneg ((2*p.1-p.2)*y.1-p.1*y.2))]
    refine (mul_le_of_le_one_left (sq_nonneg _) hq).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (linear_bounds hp hy).1 hs)
    nlinarith only [sq_nonneg ((2*p.1-p.2)*y.2+p.1*y.1)]
  have hn : |quadZ y| ≤ 4*(y.1^2+y.2^2) := by
    unfold quadZ
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (y.1+y.2),sq_nonneg (y.1-y.2)]
  obtain ⟨hf,hd⟩ := logisticFactor_bounds (true_unit y) (q*teacherLogit p)
  unfold testRow
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ 5/16*((20*radialWeight z)*(y.1^2+y.2^2)) + 1/4*(4*(y.1^2+y.2^2)) := by gcongr
    _ ≤ _ := by nlinarith only [hs,mul_le_mul_of_nonneg_right hw hs]

theorem position_envelope {q : ℝ} (hq : |q| ≤ 1) : RealEnvelope (positionTest q) := by
  constructor
  · unfold positionTest teacherTest avgTest meanW logisticSlope logisticFactor targetCorrection
      teacherLogit targetW axisShift
    fun_prop
  intro z
  obtain ⟨hp,hy⟩ := shift_sq (a := 1) (by norm_num) z
  obtain ⟨i,m⟩ := pair_moment_sum (1/4) 2
  unfold positionTest
  rw [← teacherTest_mean,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (i.const_mul (8*radialWeight z))
    (ae_of_all _ fun y => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact row_bound hq hp hy y
  rw [integral_const_mul,m,(gaussian_moments 0 (1/4)).1]
  norm_num
  linarith [weight_one z,weight_sq z]


theorem RealEnvelope.scaled_tail {F : Fields → ℝ} (h : RealEnvelope F)
    {c : ℝ} (hc : |c| ≤ 4) :
    |c * (∫ z, F z ∂axisLaw2) - c * boxMean F| < 8.4 * 10^(-15 : ℤ) := by
  rw [← mul_sub,abs_mul]
  have he := mul_le_mul_of_nonneg_right hc (abs_nonneg ((∫ z, F z ∂axisLaw2) - boxMean F))
  exact he.trans_lt (by linarith [h.tail])

theorem box_multiplier {F : Fields → ℝ} (h : RealEnvelope F) (ρ : ℝ) :
    |multiplier ρ F - (1-2*ρ-2*boxMean F)| < 4.2 * 10^(-15 : ℤ) := by
  unfold multiplier
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_sub_comm (boxMean F)]
  norm_num
  have ht := h.tail
  norm_num at ht
  linarith

end
end GaussianComparison.Attention.Shortcut
