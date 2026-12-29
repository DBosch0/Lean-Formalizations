import GaussianComparison.Attention.ShortcutGaussian

/-! Paper VII, Proposition 2.1. The population objective on independent Gaussian rows. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Real
open scoped NNReal InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shiftedToken (g : E) (p : E × E) := (1/2:ℝ) • p.1 + g
def shiftedDiff (g : E) (p : E × E) := shiftedToken g p - shiftedToken (-g) p.swap
def targetField (v : E) (p : E × E) := teacherField (field v p.1,field v p.2)
def inputs (g w : E) (p : E × E) :=
  (field w p.1 + ⟪g,w⟫_ℝ,field w p.2 + -⟪g,w⟫_ℝ)

theorem input_logit (g w : E) (p : E × E) :
    logit (shiftedToken g p) (shiftedDiff g p) w = teacherLogit (inputs g w p) := by
  simp only [logit,shiftedToken,shiftedDiff,inputs,teacherLogit,field,innerSL_apply_apply,
    inner_add_left,inner_sub_left,inner_neg_left,real_inner_smul_left,Prod.fst_swap]
  rw [real_inner_comm w p.1,real_inner_comm w p.2]

theorem target_bound (v : E) (p : E × E) : |targetField v p| ≤ 1/2 := deviation_bound _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
abbrev tokenLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  (stdGaussian E).prod (stdGaussian E)

theorem inputs_law (g w : E) : MeasurePreserving (inputs g w) (tokenLaw E)
    ((gaussianReal ⟪g,w⟫_ℝ (fieldVar w)).prod (gaussianReal (-⟪g,w⟫_ℝ) (fieldVar w))) :=
  (shifted_law w _).prod (shifted_law w _)

theorem population_fourth (g w : E) :
    fourthMoment (tokenLaw E) (shiftedToken g) (shiftedDiff g) w =
      4*(‖w‖^2/4)^2 + 14*(‖w‖^2/4)*⟪g,w⟫_ℝ^2 + 4*⟪g,w⟫_ℝ^4 := by
  have h := inputs_law g w
  unfold fourthMoment
  simp_rw [input_logit]
  rw [← integral_map h.measurable.aemeasurable
    (f := fun z => teacherLogit z ^ 2) (by unfold teacherLogit; fun_prop),h.map_eq,
    field_fourth,fieldVar_coe]

theorem weighted_integrable (g v w : E) :
    Integrable (fun p => targetField v p * teacherLogit (inputs g w p)) (tokenLaw E) := by
  have hl : Integrable teacherLogit
      ((gaussianReal ⟪g,w⟫_ℝ (fieldVar w)).prod (gaussianReal (-⟪g,w⟫_ℝ) (fieldVar w))) := by
    refine ((((gaussian_powers _ _ 2).comp_fst _).const_mul 2).add
      ((gaussian_powers _ _ 2).comp_snd _)).mono' ?_ (ae_of_all _ fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold teacherLogit
      fun_prop
    rw [Real.norm_eq_abs,abs_le]
    simp only [teacherLogit,Pi.add_apply]
    constructor <;> nlinarith [sq_nonneg (z.1+z.2),sq_nonneg (z.1-z.2)]
  refine ((inputs_law g w).integrable_comp_of_integrable hl).norm.mono' ?_ (ae_of_all _ fun p => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold targetField inputs teacherField teacherLogit deviationAt
    fun_prop
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ((target_bound _ _).trans (by norm_num))


theorem population_weighted (g v w : E) (hv : ‖v‖ = 1) :
    weightedMoment (tokenLaw E) (shiftedToken g) (shiftedDiff g) (targetField v) w =
    tau teacherLaw * ‖w‖^2/4 + 2*tau teacherLaw*⟪g,w⟫_ℝ^2 +
      (beta teacherLaw - tau teacherLaw/4)*⟪v,w⟫_ℝ^2 := by
  let c := ⟪v,w⟫_ℝ
  let a := ⟪g,w⟫_ℝ
  let r := w - c • v
  have ho : ⟪v,r⟫_ℝ = 0 := by
    simp [r,c,inner_sub_right,inner_smul_right,hv]
  have hn : ‖r‖^2 = ‖w‖^2-c^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [r,inner_sub_right,inner_sub_left,inner_smul_right,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hv,real_inner_comm w v,c]
    ring
  let F := fun p : E × E => ((field v p.1,field v p.2),(field r p.1,field r p.2))
  have hf : MeasurePreserving F (tokenLaw E) ((pairLaw (1/4)).prod (pairLaw (fieldVar r))) :=
    (group_pairs _ _).comp ((field_split v r hv ho).prod (field_split v r hv ho))
  have hfield (p : E) : field r p = field w p - c*field v p := by
    simp only [field,r,innerSL_apply_apply,real_inner_smul_left,inner_sub_left]
    ring
  let f := Function.uncurry (coupled a c)
  have he (p : E × E) : f (F p) = targetField v p * teacherLogit (inputs g w p) := by
    simp only [f,Function.uncurry,coupled,F,targetField,inputs,hfield]
    congr 2
    unfold a
    congr 1 <;> ring
  have hm : AEStronglyMeasurable f ((pairLaw (1/4)).prod (pairLaw (fieldVar r))) := by
    apply Continuous.aestronglyMeasurable
    change Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ => coupled a c p.1 p.2)
    unfold coupled teacherField teacherLogit deviationAt
    fun_prop
  have hi := (hf.integrable_comp hm).mp (by
    simp only [Function.comp_def,he]
    exact weighted_integrable g v w)
  unfold weightedMoment
  simp_rw [input_logit,← he]
  rw [← integral_map hf.measurable.aemeasurable (f := f) (by rw [hf.map_eq]; exact hm),
    hf.map_eq]
  have H := field_weighted a c (fieldVar r) hi
  rw [fieldVar_coe,hn] at H
  exact H.trans (by unfold a c; ring)


theorem token_moment (g : E) :
    Integrable (fun p => (‖shiftedToken g p‖*‖shiftedDiff g p‖)^3) (tokenLaw E) := by
  have hi := IsGaussian.memLp_id (stdGaussian E) (↑(6:ℕ)) (by simp)
  have hx : MemLp (shiftedToken g) (↑(6:ℕ)) (tokenLaw E) :=
    ((hi.comp_measurePreserving measurePreserving_fst).const_smul (1/2:ℝ)).add (memLp_const g)
  have hy : MemLp (fun p : E × E => shiftedToken (-g) p.swap) (↑(6:ℕ)) (tokenLaw E) :=
    ((hi.comp_measurePreserving measurePreserving_snd).const_smul (1/2:ℝ)).add (memLp_const (-g))
  have hp : MemLp (shiftedDiff g) (↑(6:ℕ)) (tokenLaw E) := hx.sub hy
  refine ((hx.integrable_norm_pow (by decide)).add (hp.integrable_norm_pow (by decide))).mono'
    ?_ (ae_of_all _ fun p => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold shiftedDiff shiftedToken
    fun_prop
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖shiftedToken g p‖^3 - ‖shiftedDiff g p‖^3),
    sq_nonneg (‖shiftedToken g p‖^3 + ‖shiftedDiff g p‖^3)]

def rowAverage (g v w : E) :=
  meanRow (tokenLaw E) (shiftedToken g) (shiftedDiff g) (targetField v) w
def rowError (g v w : E) :=
  meanError (tokenLaw E) (shiftedToken g) (shiftedDiff g) (targetField v) w
def errorConstant (g : E) := rowMoment (tokenLaw E) (shiftedToken g) (shiftedDiff g)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shifted_cont (g : E) : Continuous (shiftedToken g) ∧ Continuous (shiftedDiff g) := by
  constructor
  · unfold shiftedToken
    fun_prop
  · unfold shiftedDiff shiftedToken
    fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem target_cont (v : E) : Continuous (targetField v) := by
  unfold targetField teacherField teacherLogit deviationAt
  fun_prop

theorem row_expansion (g v w : E) (hv : ‖v‖ = 1) :
    rowAverage g v w - rowAverage g v 0 =
      -(tau teacherLaw * ‖w‖^2/4 + 2*tau teacherLaw*⟪g,w⟫_ℝ^2 +
        (beta teacherLaw - tau teacherLaw/4)*⟪v,w⟫_ℝ^2)/2 +
      (4*(‖w‖^2/4)^2 + 14*(‖w‖^2/4)*⟪g,w⟫_ℝ^2 + 4*⟪g,w⟫_ℝ^4)/16 +
      rowError g v w := by
  unfold rowAverage
  rw [mean_row_expansion (shifted_cont g).1 (shifted_cont g).2 (target_cont v)
    (target_bound v) (token_moment g),population_weighted _ _ _ hv,population_fourth]
  rfl


def population (g v : E) (ρ : ℝ) (w : E) :=
  1/4*(rowAverage g v w + rowAverage (-g) v w) + ρ/2 * ‖w‖^2

def sampleRow (g v w : E) (p : E × E) :=
  residual (targetField v p) (logit (shiftedToken g p) (shiftedDiff g p) w)^2

theorem population_integral (g v : E) (ρ : ℝ) (w : E) :
    population g v ρ w =
    1/4*(∫ p, sampleRow g v w p + sampleRow (-g) v w p.swap ∂tokenLaw E) + ρ/2 * ‖w‖^2 := by
  have hi (d : E) : Integrable (sampleRow d v w) (tokenLaw E) :=
    row_integrable (shifted_cont d).1 (shifted_cont d).2 (target_cont v) (target_bound v) w
  have hs : MeasurePreserving Prod.swap (tokenLaw E) (tokenLaw E) := Measure.measurePreserving_swap
  have h : Integrable (fun p : E × E => sampleRow (-g) v w p.swap) (tokenLaw E) :=
    hs.integrable_comp_of_integrable (hi _)
  rw [integral_add (hi _) h,hs.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (sampleRow (-g) v w)]
  rfl

def popError (g v : E) (w : E) :=
  (1/4:ℝ)*(rowError g v w + rowError (-g) v w)

def popConstant (g : E) := (errorConstant g + errorConstant (-g))/16

theorem pop_sixth (g v w : E) : |popError g v w| ≤ popConstant g * ‖w‖^6 := by
  have h (d : E) : |rowError d v w| ≤ errorConstant d/4*‖w‖^6 :=
    mean_sixth (target_bound v) (token_moment d) w
  rw [popError,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (h g) (h (-g))))
    (by norm_num : (0:ℝ) ≤ 1/4)).trans
  unfold popConstant
  exact le_of_eq (by ring)

theorem pop_differentiable (g v w : E) :
    HasFDerivAt (popError g v)
      ((1/4:ℝ) • (fderiv ℝ (rowError g v) w + fderiv ℝ (rowError (-g) v) w)) w := by
  have h (d : E) : DifferentiableAt ℝ (rowError d v) w :=
    (mean_deriv (shifted_cont d).1 (shifted_cont d).2 (target_cont v)
      (target_bound v) (token_moment d) w).differentiableAt
  exact ((h g).hasFDerivAt.add (h (-g)).hasFDerivAt).const_mul (1/4:ℝ)

theorem pop_fifth (g v w : E) :
    ‖gradient (popError g v) w‖ ≤ 2*popConstant g * ‖w‖^5 := by
  have h (d : E) : ‖fderiv ℝ (rowError d v) w‖ ≤ errorConstant d/2*‖w‖^5 :=
    mean_fifth (shifted_cont d).1 (shifted_cont d).2 (target_cont v) (target_bound v)
      (token_moment d) w
  simp only [gradient,LinearIsometryEquiv.norm_map,(pop_differentiable g v w).fderiv,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h g) (h (-g))))
    (by norm_num : (0:ℝ) ≤ 1/4)).trans
  unfold popConstant
  exact le_of_eq (by ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def popPolynomial (g v : E) (ρ : ℝ) (w : E) :=
  ρ/2 * ‖w‖^2 -
    1/4*(tau teacherLaw * ‖w‖^2/4 + 2*tau teacherLaw*⟪g,w⟫_ℝ^2 +
      (beta teacherLaw - tau teacherLaw/4)*⟪v,w⟫_ℝ^2) +
    1/32*(4*(‖w‖^2/4)^2 + 14*(‖w‖^2/4)*⟪g,w⟫_ℝ^2 + 4*⟪g,w⟫_ℝ^4)

/-- Proposition 2.1 for any additive vector g and any ridge coefficient. -/
theorem population_expansion (g v : E) (ρ : ℝ) (hv : ‖v‖ = 1) (w : E) :
    population g v ρ w - population g v ρ 0 =
      popPolynomial g v ρ w + popError g v w ∧
    |popError g v w| ≤ popConstant g * ‖w‖^6 ∧
    ‖gradient (popError g v) w‖ ≤ 2*popConstant g * ‖w‖^5 := by
  refine ⟨?_,pop_sixth _ _ _,pop_fifth _ _ _⟩
  have h := row_expansion (-g) v w hv
  rw [inner_neg_left] at h
  unfold population popPolynomial popError
  rw [norm_zero]
  linarith only [row_expansion g v w hv,h]

end
end GaussianComparison.Attention.Shortcut
