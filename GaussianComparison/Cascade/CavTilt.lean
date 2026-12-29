/-
Paper V, tools for `app:cavity`: comparison of two exponential changes of a random probability measure.

`tilt_cmp`: if `E⟨e^{4|W_i|}⟩ ≤ C` and `E⟨(W₁ − W₂)²⟩ ≤ D`, then `E log⟨e^{W₁}⟩` and `E log⟨e^{W₂}⟩` differ by at most
`tD/2 + 8C/t` for every `t > 0`, and the averages of bounded functions of two replicas by at most four times this.

Everything here is proved.
-/
import Mathlib

open Real MeasureTheory Filter Topology ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {S : Type*} [MeasurableSpace S]

/-- `⟨e^W⟩`. -/
def XX (ν : Measure S) (W : S → ℝ) : ℝ := ∫ x, exp (W x) ∂ν

/-- The average of a function of two replicas for the measure `∝ e^W dν`. -/
def RA (ν : Measure S) (W : S → ℝ) (φ : S → S → ℝ) : ℝ :=
  (∫ x, ∫ y, φ x y * (exp (W x) * exp (W y)) ∂ν ∂ν) / XX ν W ^ 2

lemma abs_exp_sub_le (a b : ℝ) : |exp a - exp b| ≤ |a - b| * (exp |a| + exp |b|) := by
  have key : ∀ a b : ℝ, b ≤ a → exp a - exp b ≤ (a - b) * exp a := fun a b h => by
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : exp b = exp a * exp (b - a) := by rw [← exp_add]; ring_nf
    nlinarith [exp_pos a]
  have ha := exp_le_exp.2 (le_abs_self a)
  have hb := exp_le_exp.2 (le_abs_self b)
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact (key a b h).trans (mul_le_mul_of_nonneg_left (by linarith [exp_pos |b|]) (sub_nonneg.2 h))
  · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact (key b a h).trans (mul_le_mul_of_nonneg_left (by linarith [exp_pos |a|]) (sub_nonneg.2 h))

/-- `(∫f)² ≤ ∫f²`. -/
lemma sq_int_le (ν : Measure S) [IsProbabilityMeasure ν] {f : S → ℝ} (hf : Integrable f ν) (hf2 : Integrable (fun x => f x ^ 2) ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  set m := ∫ x, f x ∂ν
  have h0 := integral_nonneg (μ := ν) (f := fun x => (f x - m) ^ 2) fun x => sq_nonneg _
  have e : ∫ x, (f x - m) ^ 2 ∂ν = ∫ x, f x ^ 2 ∂ν - 2 * m * m + m ^ 2 := by
    have h1 : ∀ x, (f x - m) ^ 2 = f x ^ 2 - (2 * m) * f x + m ^ 2 := fun x => by ring
    simp_rw [h1]
    have i1 : Integrable (fun x => f x ^ 2 - (2 * m) * f x) ν := hf2.sub (hf.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_sub hf2 (hf.const_mul _), integral_const_mul]
    simp [m]
  rw [e] at h0; nlinarith

section Point

variable (ν : Measure S) [IsProbabilityMeasure ν] {W W₁ W₂ : S → ℝ}

lemma int_exp_mul (hW : Measurable W) (h : Integrable (fun x => exp (4 * |W x|)) ν) {a : ℝ} (ha : |a| ≤ 4) :
    Integrable (fun x => exp (a * |W x|)) ν :=
  h.mono' (by fun_prop) (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_right ((le_abs_self a).trans ha) (abs_nonneg _)))

lemma int_exp (hW : Measurable W) (h : Integrable (fun x => exp (4 * |W x|)) ν) : Integrable (fun x => exp (W x)) ν :=
  (int_exp_mul ν hW h (a := 1) (by norm_num)).mono' (by fun_prop) (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), one_mul]; exact exp_le_exp.2 (le_abs_self _))

lemma XX_pos (hW : Measurable W) (h : Integrable (fun x => exp (4 * |W x|)) ν) : 0 < XX ν W :=
  integral_exp_pos (int_exp ν hW h)

/-- `1/⟨e^W⟩ ≤ ⟨e^{|W|}⟩`. -/
lemma XX_inv_le (hW : Measurable W) (h : Integrable (fun x => exp (4 * |W x|)) ν) :
    (XX ν W)⁻¹ ≤ ∫ x, exp |W x| ∂ν := by
  have h0 := XX_pos ν hW h
  have h1 := int_exp ν hW h
  have h2 : Integrable (fun x => exp |W x|) ν := by simpa using int_exp_mul ν hW h (a := 1) (by norm_num)
  -- `2 ≤ X⁻¹ e^{W} + X e^{-W}`
  have key : ∀ x, 2 * (XX ν W)⁻¹ ≤ (XX ν W)⁻¹ ^ 2 * exp (W x) + exp |W x| := fun x => by
    have e1 : exp (-W x) ≤ exp |W x| := exp_le_exp.2 (neg_le_abs _)
    have e2 : exp (W x) * exp (-W x) = 1 := by rw [← exp_add]; simp
    have e3 := exp_pos (W x)
    have e4 : 0 ≤ (XX ν W)⁻¹ ^ 2 * exp (W x) + exp (-W x) - 2 * (XX ν W)⁻¹ := by
      have : (XX ν W)⁻¹ ^ 2 * exp (W x) + exp (-W x) - 2 * (XX ν W)⁻¹ = exp (-W x) * ((XX ν W)⁻¹ * exp (W x) - 1) ^ 2 := by
        linear_combination (-(XX ν W)⁻¹ ^ 2 * exp (W x) + 2 * (XX ν W)⁻¹) * e2
      rw [this]; positivity
    linarith
  have h3 := integral_mono (μ := ν) (integrable_const _) ((h1.const_mul _).add h2) key
  rw [integral_const, integral_add' (h1.const_mul _) h2, integral_const_mul] at h3
  have h4 : (XX ν W)⁻¹ ^ 2 * ∫ x, exp (W x) ∂ν = (XX ν W)⁻¹ := by
    show (XX ν W)⁻¹ ^ 2 * XX ν W = _
    field_simp
  simp only [probReal_univ, smul_eq_mul, one_mul] at h3
  rw [h4] at h3; linarith

/-- The error functional. -/
def Uf (W₁ W₂ : S → ℝ) (x : S) : ℝ := exp |W₁ x| + exp |W₂ x|

/-- The bound at `t`. -/
def Bt (W₁ W₂ : S → ℝ) (t : ℝ) : ℝ :=
  t / 2 * ∫ x, (W₁ x - W₂ x) ^ 2 ∂ν + 4 / t * (∫ x, exp (4 * |W₁ x|) ∂ν + ∫ x, exp (4 * |W₂ x|) ∂ν)

variable (h1m : Measurable W₁) (h2m : Measurable W₂) (h1 : Integrable (fun x => exp (4 * |W₁ x|)) ν)
  (h2 : Integrable (fun x => exp (4 * |W₂ x|)) ν)
include h1m h2m h1 h2

omit [IsProbabilityMeasure ν] in
lemma int_sq : Integrable (fun x => (W₁ x - W₂ x) ^ 2) ν := by
  refine (h1.add h2).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have k : ∀ a : ℝ, 2 * a ^ 2 ≤ exp (4 * |a|) := fun a => by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 4 * |a| by positivity)
    nlinarith [sq_abs a, abs_nonneg a]
  have := k (W₁ x); have := k (W₂ x)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (W₁ x + W₂ x)]

lemma int_U : Integrable (Uf W₁ W₂) ν := by
  have a := int_exp_mul ν h1m h1 (a := 1) (by norm_num)
  have b := int_exp_mul ν h2m h2 (a := 1) (by norm_num)
  simp only [one_mul] at a b
  exact a.add b

omit [IsProbabilityMeasure ν] in
lemma U_pow (x : S) : Uf W₁ W₂ x ^ 4 ≤ 8 * (exp (4 * |W₁ x|) + exp (4 * |W₂ x|)) := by
  have e : ∀ a : ℝ, exp (4 * a) = exp a ^ 4 := fun a => by rw [← exp_nat_mul]; norm_num
  rw [e, e]; unfold Uf
  generalize exp |W₁ x| = a; generalize exp |W₂ x| = b
  nlinarith [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a + b), mul_nonneg (sq_nonneg (a - b)) (sq_nonneg (a + b)),
    sq_nonneg (a ^ 2 + b ^ 2 - 2 * a * b), sq_nonneg (a * b), mul_nonneg (sq_nonneg (a-b)) (sq_nonneg (a-b)), sq_nonneg (a^2+b^2)]

lemma int_U2 : Integrable (fun x => Uf W₁ W₂ x ^ 2) ν := by
  have hm : Measurable (Uf W₁ W₂) := by unfold Uf; fun_prop
  refine ((((h1.add h2).const_mul 8).add (integrable_const 1))).mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := U_pow ν h1m h2m h1 h2 x
  simp only [Pi.add_apply] at this ⊢
  nlinarith [sq_nonneg (Uf W₁ W₂ x ^ 2 - 1)]

lemma int_DU : Integrable (fun x => |W₁ x - W₂ x| * Uf W₁ W₂ x) ν := by
  have hm : Measurable (Uf W₁ W₂) := by unfold Uf; fun_prop
  refine ((int_sq ν h1m h2m h1 h2).add (int_U2 ν h1m h2m h1 h2)).mono'
    ((h1m.sub h2m).abs.mul hm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  simp only [Pi.add_apply]
  nlinarith [sq_abs (W₁ x - W₂ x), sq_abs (Uf W₁ W₂ x), sq_nonneg (|W₁ x - W₂ x| - |Uf W₁ W₂ x|), abs_nonneg (W₁ x - W₂ x),
    abs_nonneg (Uf W₁ W₂ x)]

/-- `⟨|W₁−W₂|U⟩⟨U⟩ ≤ B_t`. -/
lemma DU_le {t : ℝ} (ht : 0 < t) :
    (∫ x, |W₁ x - W₂ x| * Uf W₁ W₂ x ∂ν) * ∫ x, Uf W₁ W₂ x ∂ν ≤ Bt ν W₁ W₂ t := by
  have hm : Measurable (Uf W₁ W₂) := by unfold Uf; fun_prop
  have hU := int_U ν h1m h2m h1 h2
  have hU2 := int_U2 ν h1m h2m h1 h2
  have hD := int_sq ν h1m h2m h1 h2
  set m := ∫ x, Uf W₁ W₂ x ∂ν
  set q := ∫ x, Uf W₁ W₂ x ^ 2 ∂ν
  have hm0 : 0 ≤ m := integral_nonneg fun x => by unfold Uf; positivity
  have hmq : m ^ 2 ≤ q := sq_int_le ν hU hU2
  have hq4 : q ^ 2 ≤ 8 * (∫ x, exp (4 * |W₁ x|) ∂ν + ∫ x, exp (4 * |W₂ x|) ∂ν) := by
    have hi : Integrable (fun x => Uf W₁ W₂ x ^ 4) ν := ((h1.add h2).const_mul 8).mono' (hm.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact U_pow ν h1m h2m h1 h2 x)
    have a1 : ∫ x, Uf W₁ W₂ x ^ 4 ∂ν ≤ 8 * (∫ x, exp (4 * |W₁ x|) ∂ν + ∫ x, exp (4 * |W₂ x|) ∂ν) := by
      rw [← integral_add h1 h2, ← integral_const_mul]
      exact integral_mono hi ((h1.add h2).const_mul 8) fun x => U_pow ν h1m h2m h1 h2 x
    have hi' : Integrable (fun x => (Uf W₁ W₂ x ^ 2) ^ 2) ν := by simpa only [← pow_mul] using hi
    have := sq_int_le ν hU2 hi'
    simp only [← pow_mul] at this
    exact this.trans a1
  have hDU := int_DU ν h1m h2m h1 h2
  have b1 : (∫ x, |W₁ x - W₂ x| * Uf W₁ W₂ x ∂ν) * m ≤ t / 2 * ∫ x, (W₁ x - W₂ x) ^ 2 ∂ν + m ^ 2 / (2 * t) * q := by
    rw [← integral_mul_const, ← integral_const_mul, ← integral_const_mul (m ^ 2 / (2 * t)),
      ← integral_add (hD.const_mul _) (hU2.const_mul _)]
    refine integral_mono (hDU.mul_const m) ((hD.const_mul _).add (hU2.const_mul _)) fun x => ?_
    have e : t / 2 * (W₁ x - W₂ x) ^ 2 + m ^ 2 / (2 * t) * Uf W₁ W₂ x ^ 2 - |W₁ x - W₂ x| * Uf W₁ W₂ x * m =
        (t * |W₁ x - W₂ x| - m * Uf W₁ W₂ x) ^ 2 / (2 * t) := by
      rw [← sq_abs (W₁ x - W₂ x)]; field_simp; ring
    have : 0 ≤ (t * |W₁ x - W₂ x| - m * Uf W₁ W₂ x) ^ 2 / (2 * t) := by positivity
    simp only [Pi.add_apply]
    linarith
  have hq0 : 0 ≤ q := (sq_nonneg m).trans hmq
  have b2 : m ^ 2 / (2 * t) * q ≤ 4 / t * (∫ x, exp (4 * |W₁ x|) ∂ν + ∫ x, exp (4 * |W₂ x|) ∂ν) := by
    have : m ^ 2 * q ≤ q ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ht]
    nlinarith
  unfold Bt; linarith

lemma XX_sub_le : |XX ν W₁ - XX ν W₂| ≤ ∫ x, |W₁ x - W₂ x| * Uf W₁ W₂ x ∂ν := by
  unfold XX
  rw [← integral_sub (int_exp ν h1m h1) (int_exp ν h2m h2)]
  refine (abs_integral_le_integral_abs).trans (integral_mono ((int_exp ν h1m h1).sub (int_exp ν h2m h2)).abs
    (int_DU ν h1m h2m h1 h2) fun x => abs_exp_sub_le _ _)

lemma inv_le_U : (XX ν W₁)⁻¹ ≤ ∫ x, Uf W₁ W₂ x ∂ν ∧ (XX ν W₂)⁻¹ ≤ ∫ x, Uf W₁ W₂ x ∂ν := by
  have a := int_exp_mul ν h1m h1 (a := 1) (by norm_num)
  have b := int_exp_mul ν h2m h2 (a := 1) (by norm_num)
  simp only [one_mul] at a b
  have hU := int_U ν h1m h2m h1 h2
  exact ⟨(XX_inv_le ν h1m h1).trans (integral_mono a hU fun x => by unfold Uf; linarith [exp_pos |W₂ x|]),
    (XX_inv_le ν h2m h2).trans (integral_mono b hU fun x => by unfold Uf; linarith [exp_pos |W₁ x|])⟩

/-- Logarithms. -/
lemma log_XX_sub_le {t : ℝ} (ht : 0 < t) : |log (XX ν W₁) - log (XX ν W₂)| ≤ Bt ν W₁ W₂ t := by
  have p1 := XX_pos ν h1m h1
  have p2 := XX_pos ν h2m h2
  have hD := XX_sub_le ν h1m h2m h1 h2
  obtain ⟨i1, i2⟩ := inv_le_U ν h1m h2m h1 h2
  refine le_trans ?_ (DU_le ν h1m h2m h1 h2 ht)
  have hD0 : 0 ≤ ∫ x, |W₁ x - W₂ x| * Uf W₁ W₂ x ∂ν := (abs_nonneg _).trans hD
  have key : ∀ a b : ℝ, 0 < a → 0 < b → log a - log b ≤ |a - b| * b⁻¹ := fun a b ha hb => by
    rw [← Real.log_div ha.ne' hb.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : a / b - 1 = (a - b) * b⁻¹ := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  rw [abs_sub_le_iff]
  constructor
  · exact (key _ _ p1 p2).trans (mul_le_mul hD i2 (by positivity) hD0)
  · refine (key _ _ p2 p1).trans ?_
    rw [abs_sub_comm]; exact mul_le_mul hD i1 (by positivity) hD0

omit h1m h2m h1 h2 in
lemma abs_log_XX_le (hW : Measurable W) (h : Integrable (fun x => exp (4 * |W x|)) ν) :
    |log (XX ν W)| ≤ ∫ x, exp (4 * |W x|) ∂ν := by
  have p := XX_pos ν hW h
  have a := int_exp_mul ν hW h (a := 1) (by norm_num)
  simp only [one_mul] at a
  have b1 : ∫ x, exp |W x| ∂ν ≤ ∫ x, exp (4 * |W x|) ∂ν :=
    integral_mono a h fun x => exp_le_exp.2 (by linarith [abs_nonneg (W x)])
  have b2 : XX ν W ≤ ∫ x, exp |W x| ∂ν := integral_mono (int_exp ν hW h) a fun x => exp_le_exp.2 (le_abs_self _)
  have b3 := XX_inv_le ν hW h
  rw [abs_le]
  constructor
  · have := Real.log_le_sub_one_of_pos (inv_pos.2 p)
    rw [Real.log_inv] at this; linarith
  · have := Real.log_le_sub_one_of_pos p; linarith

/-- The normalised densities are close in `L¹`. -/
lemma dens_le : ∫ x, |exp (W₁ x) / XX ν W₁ - exp (W₂ x) / XX ν W₂| ∂ν ≤
    2 * ((∫ x, |W₁ x - W₂ x| * Uf W₁ W₂ x ∂ν) * ∫ x, Uf W₁ W₂ x ∂ν) := by
  have p1 := XX_pos ν h1m h1
  have p2 := XX_pos ν h2m h2
  have hD := XX_sub_le ν h1m h2m h1 h2
  obtain ⟨i1, i2⟩ := inv_le_U ν h1m h2m h1 h2
  have hDU := int_DU ν h1m h2m h1 h2
  have e2 := int_exp ν h2m h2
  set D := ∫ x, |W₁ x - W₂ x| * Uf W₁ W₂ x ∂ν
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have b1 : ∫ x, |exp (W₁ x) / XX ν W₁ - exp (W₂ x) / XX ν W₂| ∂ν ≤ (XX ν W₁)⁻¹ * D + (XX ν W₁)⁻¹ * D := by
    have key : ∀ x, |exp (W₁ x) / XX ν W₁ - exp (W₂ x) / XX ν W₂| ≤
        (XX ν W₁)⁻¹ * (|W₁ x - W₂ x| * Uf W₁ W₂ x) + ((XX ν W₁)⁻¹ * D * (XX ν W₂)⁻¹) * exp (W₂ x) := fun x => by
      have e : exp (W₁ x) / XX ν W₁ - exp (W₂ x) / XX ν W₂ = (XX ν W₁)⁻¹ * (exp (W₁ x) - exp (W₂ x)) +
          (XX ν W₁)⁻¹ * (XX ν W₂ - XX ν W₁) * (XX ν W₂)⁻¹ * exp (W₂ x) := by field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (inv_pos.2 p1)]
        exact mul_le_mul_of_nonneg_left (abs_exp_sub_le _ _) (inv_pos.2 p1).le
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 p1), abs_of_pos (inv_pos.2 p2), abs_of_pos (exp_pos _),
          abs_sub_comm]
        gcongr
    have i := integral_mono_of_nonneg (μ := ν) (Eventually.of_forall fun x => abs_nonneg _)
      ((hDU.const_mul (XX ν W₁)⁻¹).add (e2.const_mul ((XX ν W₁)⁻¹ * D * (XX ν W₂)⁻¹))) (Eventually.of_forall key)
    rw [integral_add' (hDU.const_mul _) (e2.const_mul _), integral_const_mul, integral_const_mul] at i
    refine i.trans (le_of_eq ?_)
    have : (XX ν W₁)⁻¹ * D * (XX ν W₂)⁻¹ * ∫ x, exp (W₂ x) ∂ν = (XX ν W₁)⁻¹ * D := by
      show _ * XX ν W₂ = _; field_simp
    rw [this]
  have : (XX ν W₁)⁻¹ * D ≤ D * ∫ x, Uf W₁ W₂ x ∂ν := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left i1 hD0
  linarith

omit h1m h2m h1 h2 in
/-- `RA` through the normalised density. -/
lemma RA_eq (hW : Measurable W) (h : Integrable (fun x => exp (4 * |W x|)) ν) (φ : S → S → ℝ) :
    RA ν W φ = ∫ x, ∫ y, φ x y * ((exp (W x) / XX ν W) * (exp (W y) / XX ν W)) ∂ν ∂ν := by
  have p := (XX_pos ν hW h).ne'
  unfold RA
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  field_simp

omit h1m h2m h1 h2 in
lemma abs_RA_le (hW : Measurable W) (h : Integrable (fun x => exp (4 * |W x|)) ν) {φ : S → S → ℝ}
    {M : ℝ} (hφ1 : ∀ x y, |φ x y| ≤ M) : |RA ν W φ| ≤ M := by
  have p := XX_pos ν hW h
  have e := int_exp ν hW h
  have hd : ∫ x, exp (W x) / XX ν W ∂ν = 1 := by rw [integral_div]; exact div_self p.ne'
  have hi : Integrable (fun x => exp (W x) / XX ν W) ν := e.div_const _
  rw [RA_eq ν hW h]
  have hM : ∀ x, |∫ y, φ x y * ((exp (W x) / XX ν W) * (exp (W y) / XX ν W)) ∂ν| ≤ M * (exp (W x) / XX ν W) := fun x => by
    refine (abs_integral_le_integral_abs).trans ?_
    calc _ ≤ ∫ y, (M * (exp (W x) / XX ν W)) * (exp (W y) / XX ν W) ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) (hi.const_mul _)
            (Eventually.of_forall fun y => ?_)
          dsimp only
          have q : 0 ≤ (exp (W x) / XX ν W) * (exp (W y) / XX ν W) := by positivity
          rw [abs_mul, abs_of_nonneg q, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hφ1 x y) q
      _ = _ := by rw [integral_const_mul, hd, mul_one]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
    (hi.const_mul M) (Eventually.of_forall hM)).trans (le_of_eq ?_))
  rw [integral_const_mul, hd, mul_one]

/-- Averages. -/
lemma RA_sub_le {φ : S → S → ℝ} (hφ : Measurable (Function.uncurry φ)) (hφ1 : ∀ x y, |φ x y| ≤ 1) {t : ℝ} (ht : 0 < t) :
    |RA ν W₁ φ - RA ν W₂ φ| ≤ 4 * Bt ν W₁ W₂ t := by
  have p1 := XX_pos ν h1m h1
  have p2 := XX_pos ν h2m h2
  set f₁ := fun x => exp (W₁ x) / XX ν W₁
  set f₂ := fun x => exp (W₂ x) / XX ν W₂
  have i1 : Integrable f₁ ν := (int_exp ν h1m h1).div_const _
  have i2 : Integrable f₂ ν := (int_exp ν h2m h2).div_const _
  have s1 : ∫ x, f₁ x ∂ν = 1 := by simp only [f₁]; rw [integral_div]; exact div_self p1.ne'
  have s2 : ∫ x, f₂ x ∂ν = 1 := by simp only [f₂]; rw [integral_div]; exact div_self p2.ne'
  have f0 : ∀ x, 0 ≤ f₂ x := fun x => by simp only [f₂]; positivity
  have f0' : ∀ x, 0 ≤ f₁ x := fun x => by simp only [f₁]; positivity
  set L := ∫ x, |f₁ x - f₂ x| ∂ν
  have iL : Integrable (fun x => |f₁ x - f₂ x|) ν := (i1.sub i2).abs
  have hL : L ≤ 2 * Bt ν W₁ W₂ t := (dens_le ν h1m h2m h1 h2).trans (by linarith [DU_le ν h1m h2m h1 h2 ht])
  rw [RA_eq ν h1m h1, RA_eq ν h2m h2]
  have m1 : Measurable f₁ := h1m.exp.div_const _
  have m2 : Measurable f₂ := h2m.exp.div_const _
  have hint : ∀ {g h : S → ℝ}, Integrable g ν → Integrable h ν → Measurable g → Measurable h →
      Integrable (fun q : S × S => φ q.1 q.2 * (g q.1 * h q.2)) (ν.prod ν) := fun {g h} ig ih mg mh => by
    refine (ig.mul_prod ih).norm.mono' (hφ.mul ((mg.comp measurable_fst).mul (mh.comp measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 _ _)
  have j1 := hint i1 i1 m1 m1
  have j2 := hint i2 i2 m2 m2
  have e1 := integral_prod _ j1
  have e2 := integral_prod _ j2
  dsimp only at e1 e2
  show |(∫ x, ∫ y, φ x y * (f₁ x * f₁ y) ∂ν ∂ν) - ∫ x, ∫ y, φ x y * (f₂ x * f₂ y) ∂ν ∂ν| ≤ _
  rw [← e1, ← e2, ← integral_sub j1 j2]
  have ib : Integrable (fun q : S × S => |f₁ q.1 - f₂ q.1| * f₁ q.2 + f₂ q.1 * |f₁ q.2 - f₂ q.2|) (ν.prod ν) :=
    (iL.mul_prod i1).add (i2.mul_prod iL)
  calc _ ≤ ∫ q : S × S, (|f₁ q.1 - f₂ q.1| * f₁ q.2 + f₂ q.1 * |f₁ q.2 - f₂ q.2|) ∂(ν.prod ν) := by
        refine (abs_integral_le_integral_abs).trans (integral_mono (j1.sub j2).abs ib fun q => ?_)
        dsimp only
        have e : φ q.1 q.2 * (f₁ q.1 * f₁ q.2) - φ q.1 q.2 * (f₂ q.1 * f₂ q.2) =
          φ q.1 q.2 * ((f₁ q.1 - f₂ q.1) * f₁ q.2 + f₂ q.1 * (f₁ q.2 - f₂ q.2)) := by ring
        rw [e, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (hφ1 _ _)).trans ((abs_add_le _ _).trans (le_of_eq ?_))
        rw [abs_mul, abs_mul, abs_of_nonneg (f0' _), abs_of_nonneg (f0 _)]
    _ = L + L := by
        rw [integral_add (iL.mul_prod i1) (i2.mul_prod iL), integral_prod_mul (fun x => |f₁ x - f₂ x|) f₁,
          integral_prod_mul f₂ fun x => |f₁ x - f₂ x|, s1, s2, mul_one, one_mul]
    _ ≤ _ := by linarith

end Point

/-! ### Averaging over the disorder -/

section Rand

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (κ : Kernel Ω S) [IsMarkovKernel κ]
  {W W₁ W₂ : Ω → S → ℝ}

lemma sm_XX (hW : Measurable (Function.uncurry W)) : StronglyMeasurable fun ω => XX (κ ω) (W ω) :=
  StronglyMeasurable.integral_kernel_prod_right (f := fun ω x => exp (W ω x)) hW.exp.stronglyMeasurable

lemma sm_RA (hW : Measurable (Function.uncurry W)) {φ : Ω → S → S → ℝ}
    (hφ : Measurable fun q : Ω × S × S => φ q.1 q.2.1 q.2.2) : Measurable fun ω => RA (κ ω) (W ω) (φ ω) := by
  have h1 : StronglyMeasurable fun q : Ω × S => ∫ y, φ q.1 q.2 y * (exp (W q.1 q.2) * exp (W q.1 y)) ∂κ q.1 := by
    have hm : Measurable fun q : (Ω × S) × S => φ q.1.1 q.1.2 q.2 * (exp (W q.1.1 q.1.2) * exp (W q.1.1 q.2)) :=
      (hφ.comp (f := fun q : (Ω × S) × S => (q.1.1, q.1.2, q.2)) (by fun_prop)).mul
        ((hW.comp (f := fun q : (Ω × S) × S => (q.1.1, q.1.2)) (by fun_prop)).exp.mul
          (hW.comp (f := fun q : (Ω × S) × S => (q.1.1, q.2)) (by fun_prop)).exp)
    exact StronglyMeasurable.integral_kernel_prod_right (κ := κ.comap Prod.fst measurable_fst)
      (f := fun (q : Ω × S) y => φ q.1 q.2 y * (exp (W q.1 q.2) * exp (W q.1 y))) hm.stronglyMeasurable
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ)
    (f := fun ω x => ∫ y, φ ω x y * (exp (W ω x) * exp (W ω y)) ∂κ ω) h1).measurable.div ((sm_XX κ hW).measurable.pow_const 2)

/-- `E⟨e^{4|W|}⟩ ≤ C`. -/
structure EB (W : Ω → S → ℝ) (C : ℝ) : Prop where
  meas : Measurable (Function.uncurry W)
  int : Integrable (fun q : Ω × S => exp (4 * |W q.1 q.2|)) (P ⊗ₘ κ)
  bd : ∫ q, exp (4 * |W q.1 q.2|) ∂(P ⊗ₘ κ) ≤ C

variable {P κ} {C : ℝ}

omit [IsProbabilityMeasure P] in
lemma int_cp [SFinite P] {f : Ω × S → ℝ} (h : Integrable f (P ⊗ₘ κ)) (h0 : ∀ q, 0 ≤ f q) :
    Integrable (fun ω => ∫ x, f (ω, x) ∂κ ω) P := by
  have := ((Measure.integrable_compProd_iff h.aestronglyMeasurable).1 h).2
  simpa only [Real.norm_of_nonneg (h0 _)] using this

lemma EB.ae (h : EB P κ W C) : ∀ᵐ ω ∂P, Integrable (fun x => exp (4 * |W ω x|)) (κ ω) :=
  ((Measure.integrable_compProd_iff h.int.aestronglyMeasurable).1 h.int).1

lemma EB.int2 (h : EB P κ W C) : Integrable (fun ω => ∫ x, exp (4 * |W ω x|) ∂κ ω) P := int_cp h.int fun q => (exp_pos _).le

lemma EB.eq (h : EB P κ W C) : ∫ ω, ∫ x, exp (4 * |W ω x|) ∂κ ω ∂P ≤ C := by
  rw [← Measure.integral_compProd h.int]; exact h.bd

lemma EB.log_int (h : EB P κ W C) : Integrable (fun ω => log (XX (κ ω) (W ω))) P :=
  h.int2.mono' ((sm_XX κ h.meas).measurable.log).aestronglyMeasurable (by
    filter_upwards [h.ae] with ω hω
    exact abs_log_XX_le (κ ω) (h.meas.comp measurable_prodMk_left) hω)

lemma EB.RA_int (h : EB P κ W C) {φ : Ω → S → S → ℝ} (hφ : Measurable fun q : Ω × S × S => φ q.1 q.2.1 q.2.2) {M : ℝ}
    (hφ1 : ∀ ω x y, |φ ω x y| ≤ M) : Integrable (fun ω => RA (κ ω) (W ω) (φ ω)) P :=
  (integrable_const M).mono' (sm_RA κ h.meas hφ).aestronglyMeasurable (by
    filter_upwards [h.ae] with ω hω
    exact abs_RA_le (κ ω) (h.meas.comp measurable_prodMk_left) hω (hφ1 ω))

lemma EB.sq_int (h₁ : EB P κ W₁ C) (h₂ : EB P κ W₂ C) :
    Integrable (fun q : Ω × S => (W₁ q.1 q.2 - W₂ q.1 q.2) ^ 2) (P ⊗ₘ κ) :=
  int_sq (P ⊗ₘ κ) (W₁ := Function.uncurry W₁) (W₂ := Function.uncurry W₂) h₁.meas h₂.meas h₁.int h₂.int

/-- **Comparison of two exponential changes.** -/
theorem tilt_cmp (h₁ : EB P κ W₁ C) (h₂ : EB P κ W₂ C) {D : ℝ}
    (hD : ∫ q, (W₁ q.1 q.2 - W₂ q.1 q.2) ^ 2 ∂(P ⊗ₘ κ) ≤ D) {t : ℝ} (ht : 0 < t) :
    |∫ ω, log (XX (κ ω) (W₁ ω)) ∂P - ∫ ω, log (XX (κ ω) (W₂ ω)) ∂P| ≤ t / 2 * D + 8 * C / t ∧
    ∀ φ : Ω → S → S → ℝ, (Measurable fun q : Ω × S × S => φ q.1 q.2.1 q.2.2) → (∀ ω x y, |φ ω x y| ≤ 1) →
      |∫ ω, RA (κ ω) (W₁ ω) (φ ω) ∂P - ∫ ω, RA (κ ω) (W₂ ω) (φ ω) ∂P| ≤ 4 * (t / 2 * D + 8 * C / t) := by
  have hsq := h₁.sq_int h₂
  have iB : Integrable (fun ω => Bt (κ ω) (W₁ ω) (W₂ ω) t) P :=
    ((int_cp hsq fun q => sq_nonneg _).const_mul (t / 2)).add ((h₁.int2.add h₂.int2).const_mul (4 / t))
  have eB : ∫ ω, Bt (κ ω) (W₁ ω) (W₂ ω) t ∂P ≤ t / 2 * D + 8 * C / t := by
    have i1 : Integrable (fun ω => t / 2 * ∫ x, (W₁ ω x - W₂ ω x) ^ 2 ∂κ ω) P :=
      (int_cp hsq fun q => sq_nonneg _).const_mul (t / 2)
    have i2 : Integrable (fun ω => 4 / t * (∫ x, exp (4 * |W₁ ω x|) ∂κ ω + ∫ x, exp (4 * |W₂ ω x|) ∂κ ω)) P :=
      (h₁.int2.add h₂.int2).const_mul (4 / t)
    unfold Bt
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_add h₁.int2 h₂.int2,
      ← Measure.integral_compProd hsq]
    have a := h₁.eq
    have b := h₂.eq
    have : 8 * C / t = 4 / t * (C + C) := by ring
    rw [this]; gcongr
  have m1 : ∀ ω, Measurable (W₁ ω) := fun ω => h₁.meas.comp measurable_prodMk_left
  have m2 : ∀ ω, Measurable (W₂ ω) := fun ω => h₂.meas.comp measurable_prodMk_left
  constructor
  · rw [← integral_sub h₁.log_int h₂.log_int]
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ eB)
    refine integral_mono_ae (h₁.log_int.sub h₂.log_int).abs iB ?_
    filter_upwards [h₁.ae, h₂.ae] with ω a b
    exact log_XX_sub_le (κ ω) (m1 ω) (m2 ω) a b ht
  · intro φ hφ hφ1
    rw [← integral_sub (h₁.RA_int hφ hφ1) (h₂.RA_int hφ hφ1)]
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ (mul_le_mul_of_nonneg_left eB (by norm_num)))
    rw [← integral_const_mul]
    refine integral_mono_ae ((h₁.RA_int hφ hφ1).sub (h₂.RA_int hφ hφ1)).abs (iB.const_mul 4) ?_
    filter_upwards [h₁.ae, h₂.ae] with ω a b
    have hm : Measurable (Function.uncurry (φ ω)) := hφ.comp (f := fun q : S × S => (ω, q.1, q.2)) (by fun_prop)
    exact RA_sub_le (κ ω) (m1 ω) (m2 ω) a b hm (hφ1 ω) ht

end Rand

end GaussianComparison.Cascade.Cav
