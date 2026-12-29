import GaussianComparison.Attention.ShortcutOrder
import GaussianComparison.Attention.ShortcutTaylor

/-! Paper VII, Section 2. Lower bounds on the two teacher moments. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Real Filter
noncomputable section

def deviationAt (a : ℝ) := 0.7*(sigmoid a - 1/2)+0.03
def teacherLogit (z : ℝ × ℝ) := z.1*(z.1-z.2)
def teacherField (z : ℝ × ℝ) := deviationAt (teacherLogit z)
def tau (μ : Measure ℝ) := ∫ z, teacherField z ∂μ.prod μ
def beta (μ : Measure ℝ) := ∫ z, teacherField z * teacherLogit z ∂μ.prod μ

theorem deviation_bound (a : ℝ) : |deviationAt a| ≤ 1/2 := by
  unfold deviationAt
  rw [abs_le]
  constructor <;> linarith [sigmoid_pos a,sigmoid_lt_one a]

theorem deviation_weighted (a : ℝ) : 0.03*a ≤ deviationAt a * a := by
  unfold deviationAt
  rcases le_total a 0 with h|h
  · have he := sigmoid_le h
    rw [sigmoid_zero] at he
    nlinarith
  · have he := sigmoid_le h
    rw [sigmoid_zero] at he
    nlinarith

theorem deviation_pair (x y : ℝ) :
    0.06 ≤ teacherField (x,y) + teacherField (x,-y) := by
  have h := sigmoid_le (show -(x*(x-y)) ≤ x*(x- -y) by nlinarith [sq_nonneg x])
  rw [sigmoid_neg] at h
  simp only [teacherField,deviationAt,teacherLogit]
  linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem field_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable teacherField (μ.prod μ) := by
  apply (integrable_const (1/2 : ℝ)).mono'
  · apply Continuous.aestronglyMeasurable
    unfold teacherField deviationAt teacherLogit
    fun_prop
  exact ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact deviation_bound _

theorem symmetric_pair (hs : MeasurePreserving (fun x : ℝ => -x) μ μ)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f (μ.prod μ)) :
    (∫ z : ℝ × ℝ, f z + f (z.1,-z.2) ∂μ.prod μ) = 2 * ∫ z, f z ∂μ.prod μ := by
  have h := (MeasurePreserving.id μ).prod hs
  have h1 : Integrable (fun z : ℝ × ℝ => f (z.1,-z.2)) (μ.prod μ) :=
    h.integrable_comp_of_integrable hf
  have h2 : (∫ z : ℝ × ℝ, f (z.1,-z.2) ∂μ.prod μ) = ∫ z, f z ∂μ.prod μ := by
    change (∫ z, f (Prod.map id (fun x : ℝ => -x) z) ∂μ.prod μ) = _
    simpa only [h.map_eq] using
      (integral_map h.measurable.aemeasurable
        (show AEStronglyMeasurable f ((μ.prod μ).map _) by rw [h.map_eq]; exact hf.aestronglyMeasurable)).symm
  rw [integral_add hf h1,h2,two_mul]

theorem tau_lower (hs : MeasurePreserving (fun x : ℝ => -x) μ μ) : 0.03 ≤ tau μ := by
  have h := (MeasurePreserving.id μ).prod hs
  have h0 := field_integrable μ
  have h1 : Integrable (fun z : ℝ × ℝ => teacherField (z.1,-z.2)) (μ.prod μ) :=
    h.integrable_comp_of_integrable h0
  have he := integral_mono (integrable_const (0.06 : ℝ)) (h0.add h1)
    (fun z => deviation_pair z.1 z.2)
  change (∫ _ : ℝ × ℝ, (0.06:ℝ) ∂μ.prod μ) ≤
    ∫ z, teacherField z + teacherField (z.1,-z.2) ∂μ.prod μ at he
  rw [symmetric_pair hs h0,integral_const,probReal_univ,one_smul] at he
  unfold tau
  linarith


theorem logit_integrable (hi : Integrable (fun x : ℝ => x^2) μ) :
    Integrable teacherLogit (μ.prod μ) := by
  refine (((hi.comp_fst μ).const_mul 2).add (hi.comp_snd μ)).mono' ?_ (ae_of_all _ fun a => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold teacherLogit
    fun_prop
  rw [Real.norm_eq_abs,abs_le]
  simp only [teacherLogit,Pi.add_apply]
  constructor <;> nlinarith [sq_nonneg (a.1+a.2),sq_nonneg (a.1-a.2)]

theorem beta_lower (hs : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (hi : Integrable (fun x : ℝ => x^2) μ) :
    0.03 * (∫ x, x^2 ∂μ) ≤ beta μ := by
  have hl := logit_integrable hi
  have h1 : Integrable (fun z => teacherField z * teacherLogit z) (μ.prod μ) := by
    refine hl.norm.mono' ?_ (ae_of_all _ fun a => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold teacherField deviationAt teacherLogit
      fun_prop
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((deviation_bound _).trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have he : (∫ z, teacherLogit z ∂μ.prod μ) = ∫ x, x^2 ∂μ := by
    have h := symmetric_pair hs hl
    have eq (z : ℝ × ℝ) : teacherLogit z + teacherLogit (z.1,-z.2) = 2*z.1^2 := by
      simp only [teacherLogit]
      ring
    simp_rw [eq] at h
    rw [integral_const_mul,integral_fun_fst (fun x : ℝ => x^2),probReal_univ,one_smul] at h
    linarith
  rw [← he,← integral_const_mul]
  exact integral_mono (hl.const_mul _) h1 (fun z => deviation_weighted _)

abbrev teacherLaw := gaussianReal 0 (1/4)

theorem teacher_moments : 0.03 ≤ tau teacherLaw ∧ 0.0075 ≤ beta teacherLaw := by
  have hs : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 (1/4))
      (gaussianReal 0 (1/4)) := ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩
  have hi : Integrable (fun x : ℝ => x^2) (gaussianReal 0 (1/4)) :=
    (IsGaussian.memLp_id _ 2 (by norm_num)).integrable_sq
  refine ⟨tau_lower hs,?_⟩
  have he : (∫ x, x^2 ∂gaussianReal 0 (1/4)) = (1/4 : ℝ) := by
    have hh := variance_eq_integral (μ := gaussianReal 0 (1/4)) (X := fun x => x)
      measurable_id.aemeasurable
    rw [variance_fun_id_gaussianReal,integral_id_gaussianReal] at hh
    simpa using hh.symm
  have h := beta_lower hs hi
  rw [he] at h
  exact le_trans (by norm_num) h


open Topology

theorem gaussian_order_from_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m c : E →ₗ[ℝ] ℝ) (w : E) (R : E → ℝ) (D : E → Bool → E)
    (α : ℝ) (hα : 1 ≤ α) (hm : m w ≠ 0) (hc : c w ≠ 0)
    (decomp : ∀ x, ‖x‖^2 = m x^2+c x^2+R x)
    (bound : let ρ := 1-0.02/α
             let B := ρ+tau teacherLaw/4
             remainderBounds m c R D (B+2*tau teacherLaw) B (ρ+beta teacherLaw))
    (T : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : List Bool, s.length = T → s ≠ sortedGates s →
      |c (s.foldl D (ε • w))| < |c ((sortedGates s).foldl D (ε • w))| := by
  obtain ⟨ha,hb,hg⟩ := population_gap hα teacher_moments.1 teacher_moments.2
  exact order_from_bounds m c w decomp bound ha hb hg hm hc T

end
end GaussianComparison.Attention.Shortcut
