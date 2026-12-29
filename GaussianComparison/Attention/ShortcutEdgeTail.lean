import GaussianComparison.Attention.ShortcutEdgeArea

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Set
noncomputable section

def edgeTilt (x : ℝ) := exp (8*x)+exp (-8*x)
def edgeGuard (z : Fields) := (1.04*exp (-20))*(edgeTilt z.1+edgeTilt z.2)

theorem edge_tilt_integral :
    Integrable edgeTilt teacherLaw ∧ (∫ x, edgeTilt x ∂teacherLaw) = 2*exp 8 := by
  have hi (a : ℝ) : Integrable (fun x => exp (a*x)) teacherLaw :=
    integrable_exp_mul_gaussianReal a
  have he (a : ℝ) : (∫ x, exp (a*x) ∂teacherLaw) = exp (a^2/8) := by
    change mgf id (gaussianReal 0 (1/4)) a = _
    rw [mgf_id_gaussianReal]
    norm_num
    ring
  exact ⟨(hi 8).add (hi (-8)),by
    unfold edgeTilt
    rw [integral_add (hi 8) (hi (-8)),he,he]
    norm_num
    ring⟩

theorem edge_guard_integral :
    Integrable edgeGuard axisLaw2 ∧ (∫ z, edgeGuard z ∂axisLaw2) < 0.000026 := by
  obtain ⟨hi,he⟩ := edge_tilt_integral
  have h₁ := hi.comp_fst teacherLaw
  have h₂ := hi.comp_snd teacherLaw
  refine ⟨(h₁.add h₂).const_mul _,?_⟩
  change (∫ z, (1.04*exp (-20))*(edgeTilt z.1+edgeTilt z.2) ∂teacherLaw.prod teacherLaw) < _
  rw [integral_const_mul,integral_add h₁ h₂,integral_fun_fst,integral_fun_snd]
  simp only [probReal_univ,one_smul,he]
  have hs : exp (-12) ≤ 1/(2.718:ℝ)^12 := by
    rw [exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    simpa using pow_le_pow_left₀ (by norm_num) (show 2.718 ≤ exp 1 by linarith [exp_one_gt_d9]) 12
      |>.trans_eq (exp_natCast_mul 12 1).symm
  have ht : exp (-20)*exp 8 = exp (-12) := by rw [← exp_add]; norm_num
  linarith

theorem edge_guard_outside {z : Fields} (hz : z ∉ box2 2.5) : 1.04 ≤ edgeGuard z := by
  have hi (x : ℝ) : 0 < edgeTilt x := by unfold edgeTilt; positivity
  have he (x : ℝ) (hx : x < -2.5 ∨ 2.5 < x) : exp 20 ≤ edgeTilt x := by
    unfold edgeTilt
    rcases hx with h|h
    · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by linarith))
    · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith)) (exp_pos _).le
  have ht : exp 20 ≤ edgeTilt z.1+edgeTilt z.2 := by
    simp only [box2,mem_prod,mem_Icc] at hz
    by_cases h : -2.5 ≤ z.1 ∧ z.1 ≤ 2.5
    · exact le_add_of_nonneg_of_le (hi _).le (he _ (by grind))
    · exact le_add_of_le_of_nonneg (he _ (by grind)) (hi _).le
  unfold edgeGuard
  rw [exp_neg,mul_assoc]
  exact le_mul_of_one_le_right (by norm_num) ((one_le_inv_mul₀ (exp_pos _)).mpr ht)


theorem edge_gaussian_bound (t : Bool) :
    (∫ z, edgeFunction t z ∂axisLaw2) <
      2/768^2 * edgeScale t * (∑ i ∈ Finset.range 1921, edgeRow t i : ℕ) + 0.000026 := by
  obtain ⟨hi,he⟩ := edge_guard_integral
  have hv : (1/4:NNReal) ≠ 0 := by norm_num
  obtain ⟨hd,ht⟩ := pair_density hv edgeGuard
  have hg := ht.mp hi
  have hm : MeasurableSet (box2 2.5) := measurableSet_Icc.prod measurableSet_Icc
  rw [(pair_density hv (edgeFunction t)).1]
  change (∫ z, edgeIntegrand t z) < _
  by_cases hc : Integrable (edgeIntegrand t)
  · rw [← integral_add_compl hm hc]
    refine add_lt_add_of_le_of_lt (edge_integral_sum t) ?_
    rw [← integral_indicator hm.compl]
    refine lt_of_le_of_lt (integral_mono ((hc.indicator hm.compl)) hg ?_) (hd.symm.trans_lt he)
    intro z
    have hpos : 0 ≤ density2 (1/4) z := by unfold density2; positivity
    by_cases hz : z ∈ box2 2.5
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz)]
      have h : 0 < edgeGuard z := by unfold edgeGuard edgeTilt; positivity
      exact mul_nonneg hpos h.le
    · rw [Set.indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_left ((edge_function_range t z).2.trans
        (edge_guard_outside hz)) hpos
  · rw [integral_undef hc]
    have := edge_scale_pos t
    positivity


theorem edge_function_continuous (t : Bool) : Continuous (edgeFunction t) := by
  have hc : Continuous (fun z : Fields => teacherField z) := by
    unfold teacherField deviationAt teacherLogit
    fun_prop
  have hs : Continuous (fun z : Fields => teacherField z.swap) := hc.comp continuous_swap
  have hl : Continuous (fun z : Fields => edgeLambda (teacherField z+teacherField z.swap)
      (teacherField z-teacherField z.swap)) := by unfold edgeLambda; fun_prop
  unfold edgeFunction
  cases t
  · simp only [edgeMoment,Bool.false_eq_true,↓reduceIte]
    fun_prop
  · simp only [edgeMoment,↓reduceIte,spectralCost]
    refine Continuous.div (continuous_const.mul hl)
      (continuous_const.mul (continuous_const.sub hl)) ?_
    intro z
    refine mul_ne_zero (by norm_num : (800:ℝ) ≠ 0) (sub_ne_zero.mpr ?_)
    exact ne_of_gt ((edge_lambda_range z).2.1.trans_lt (by norm_num : (0.45:ℝ) < 0.505))

theorem edge_function_integrable (t : Bool) : Integrable (edgeFunction t) axisLaw2 := by
  apply (integrable_const (1.04:ℝ)).mono' (edge_function_continuous t).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (edge_function_range t z).1]
  exact (edge_function_range t z).2


theorem edge_position_identity : rawU 2 + rawG 2 = ∫ z, edgeFunction false z ∂axisLaw2 := by
  have hg := (contrast_mom.power (q := id) continuous_id 2).dot contrast_mom
  have he (z : Fields) : blockTrace z 2 / 4 =
      edgeFunction false z - pairDot (probePower id contrast 2 z) (contrast z) := by
    simp [edgeFunction,edgeMoment,blockTrace,blockIter,Function.iterate_succ_apply',
      pairDot,probePower,probe,contrast,blockMul]
    ring
  rw [rawU_trace,← integral_div]
  simp_rw [he]
  rw [integral_sub (edge_function_integrable false) hg]
  exact sub_add_cancel _ _


theorem edge_origin : EdgeCert 0 1
    64809504445280000001296190088905600000006480950444528000000000000000000000000000000000000000000000000000000000000000000000000000000
    7974305892392168331114755340677843366619902815045839216833095526922283000000000000000000000000 := by
  apply edge_checked
  unfold edgeCheck
  decide +kernel

theorem EdgeCert.total {a b n : ℕ} (h : EdgeCert 0 n a b) (t : Bool) :
    (∑ i ∈ Finset.range n, edgeRow t i) = if t then b else a := by
  simpa only [Nat.zero_add] using h t

theorem edge_moments_of_sums (h : EdgeCert 1 1920
    263409173485326983407400659970094140781048902160303630630799259861428349195197393737205640069848656959374656545561534832367937654772141200
    11405961936166505089934188859728761428071594462043410498866681682401709573924297865400883616066005621) :
    rawU 2 + rawG 2 < 0.017796 ∧ (∫ z, edgeFunction true z ∂axisLaw2) < 0.024649 := by
  have ht := edge_origin.join h
  rw [edge_position_identity]
  constructor
  · refine (edge_gaussian_bound false).trans ?_
    rw [ht.total]
    norm_num [edgeScale,edgeDenom,gridScale]
  · refine (edge_gaussian_bound true).trans ?_
    rw [ht.total]
    norm_num [edgeScale,edgeDenom,gridScale]

end
end GaussianComparison.Attention.Shortcut
