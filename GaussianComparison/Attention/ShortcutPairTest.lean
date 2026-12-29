import GaussianComparison.Attention.ShortcutAnalyticSlices
/-! Paper VII, Section 10. Scalar tests for a left null vector of the design derivative. -/
namespace GaussianComparison.Attention.Shortcut
open Real Set Filter Module MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mixedLogit (x p w a : E) := ⟪x,w⟫_ℝ * ⟪p,a⟫_ℝ + ⟪p,w⟫_ℝ * ⟪x,a⟫_ℝ

def rowTest (x p w q a b : E) (t : ℝ) :=
  logitSlope (t+1/2) (sigmoid (logit x p w)) *
    (mixedLogit x p w a + mixedLogit x p q b) +
  slopeDerivative (t+1/2) (sigmoid (logit x p w)) *
    mixedLogit x p w q * mixedLogit x p w b

def pairTest (v u : E) (d : ℝ) (X : E × E) (w q a b : E) :=
  let R := gaussianExample v d X
  R.k * (rowTest (R.x+u) (R.p+2 • u) w q a b R.t +
    rowTest (R.y-u) (-(R.p+2 • u)) w q a b R.s)

theorem mixed_inner (x p w a : E) : ⟪symOp x p w,a⟫_ℝ = mixedLogit x p w a := by
  simp only [sym_apply,inner_add_left,real_inner_smul_left,mixedLogit]

theorem row_test_eq (x p w q a b : E) (k t : ℝ) :
    ⟪rowGrad x p k t w,a⟫_ℝ + ⟪fderiv ℝ (rowGrad x p k t) w q,b⟫_ℝ =
      k * rowTest x p w q a b t := by
  let c := fun l => k * logitSlope (t+1/2) (sigmoid l)
  have he : score k t = c := by
    funext l
    unfold c score residual logitSlope
    ring
  have hh := ((logit_slope_deriv (t+1/2) (logit x p w)).const_mul k).comp_hasFDerivAt
    w (logit_deriv x p w)
  have hd := (hh.smul (symOp x p).hasFDerivAt).fderiv
  unfold rowGrad
  rw [he]
  change ⟪c (logit x p w) • symOp x p w,a⟫_ℝ +
    ⟪fderiv ℝ (fun z => c (logit x p z) • symOp x p z) w q,b⟫_ℝ = _
  change fderiv ℝ (fun z => c (logit x p z) • symOp x p z) w = _ at hd
  rw [hd]
  simp only [c,Function.comp_apply,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_left,real_inner_smul_left,
    innerSL_apply_apply,mixed_inner,rowTest,smul_eq_mul]
  ring

theorem row_smooth (x p : E) (k t : ℝ) : ContDiff ℝ ⊤ (rowGrad x p k t) := by
  unfold rowGrad score residual logit
  simp only [← innerSL_apply_apply,Real.sigmoid_def]
  fun_prop (disch := intros; positivity)

theorem pair_test_eq (v u : E) (d : ℝ) (X : E × E) (w q a b : E) :
    ⟪(gaussianExample v d X).grad u w,a⟫_ℝ +
    ⟪fderiv ℝ ((gaussianExample v d X).grad u) w q,b⟫_ℝ = pairTest v u d X w q a b := by
  let R := gaussianExample v d X
  have h (x p : E) (k t : ℝ) := ((row_smooth x p k t).differentiable (by simp) w).hasFDerivAt
  have hh := ((h (R.x+u) (R.p+2 • u) R.k R.t).add
    (h (R.y-u) (-(R.p+2 • u)) R.k R.s)).fderiv
  change fderiv ℝ (R.grad u) w = _ at hh
  change ⟪R.grad u w,a⟫_ℝ + ⟪fderiv ℝ (R.grad u) w q,b⟫_ℝ = _
  rw [hh,Example.grad,add_apply,inner_add_left,inner_add_left]
  change _ = R.k * (_ + _)
  linarith only [row_test_eq (R.x+u) (R.p+2 • u) w q a b R.k R.t,
    row_test_eq (R.y-u) (-(R.p+2 • u)) w q a b R.k R.s]

@[local fun_prop] private theorem test_inner {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : F → E} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun z => ⟪f z,g z⟫_ℝ) := ContDiff.inner ℝ hf hg

set_option maxHeartbeats 1500000 in
theorem analytic_pair_test (v u : E) (d : ℝ) :
    ContDiff ℝ ⊤ (fun x : (E × E) × E × E × E × E =>
      pairTest v u d x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold pairTest rowTest Example.p gaussianExample targetField teacherField teacherLogit
    deviationAt slopeDerivative logitSlope mixedLogit logit
  simp only [← real_inner_self_eq_norm_sq,Real.sigmoid_def,Prod.swap]
  fun_prop (disch := intros; positivity)

def translationScore (v u : E) (d : ℝ) (X : E × E) (w : E) :=
  let R := gaussianExample v d X
  R.k * ⟪R.p+2 • u,w⟫_ℝ *
    (logitSlope (R.t+1/2) (sigmoid (logit (R.x+u) (R.p+2 • u) w)) -
     logitSlope (R.s+1/2) (sigmoid (logit (R.y-u) (-(R.p+2 • u)) w)))

theorem translation_analytic (v u : E) (d : ℝ) :
    ContDiff ℝ ⊤ (fun x : (E × E) × E => translationScore v u d x.1 x.2) := by
  unfold translationScore Example.p gaussianExample targetField teacherField teacherLogit
    deviationAt logitSlope logit
  simp only [← real_inner_self_eq_norm_sq,Real.sigmoid_def,Prod.swap]
  fun_prop (disch := intros; positivity)

theorem row_translation (x p w q a b z : E) (t : ℝ)
    (hw : ⟪z,w⟫_ℝ = 0) (hq : ⟪z,q⟫_ℝ = 0) (hb : ⟪z,b⟫_ℝ = 0) :
    rowTest (x+z) p w q a b t = rowTest x p w q a b t +
      logitSlope (t+1/2) (sigmoid (logit x p w)) * ⟪p,w⟫_ℝ * ⟪z,a⟫_ℝ := by
  simp only [rowTest,logit,mixedLogit,inner_add_left,hw,hq,hb,add_zero]
  ring

theorem pair_translation (v u : E) (d : ℝ) (X : E × E) (w q a b z : E)
    (hw : ⟪z,w⟫_ℝ = 0) (hq : ⟪z,q⟫_ℝ = 0) (hb : ⟪z,b⟫_ℝ = 0) (hv : ⟪z,v⟫_ℝ = 0) :
    pairTest v u d (X.1+(2:ℝ) • z,X.2+(2:ℝ) • z) w q a b =
      pairTest v u d X w q a b + translationScore v u d X w * ⟪z,a⟫_ℝ := by
  have he (x : E) : (1/2:ℝ) • (x+(2:ℝ) • z) = (1/2:ℝ) • x+z := by
    rw [smul_add,smul_smul]; norm_num
  have hf (x : E) : field v (x+(2:ℝ) • z) = field v x := by
    simp [field,inner_add_right,real_inner_smul_right,show ⟪v,z⟫_ℝ = 0 by rw [real_inner_comm,hv]]
  have ha (x : E) : x+z+u = x+u+z := by abel
  have hs (x : E) : x+z-u = x-u+z := by abel
  simp only [pairTest,translationScore,Example.p,gaussianExample,targetField,Prod.swap,hf,he,
    add_sub_add_right_eq_sub,ha,hs,row_translation _ _ _ _ _ _ _ _ hw hq hb,inner_neg_left]
  ring

theorem sigmoid_large {l : ℝ} (hl : 100 ≤ l) : 0.99 ≤ sigmoid l := by
  rw [sigmoid_def,exp_neg,← one_div,le_div_iff₀ (by positivity)]
  have he : (exp l)⁻¹ ≤ 1/100 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp l])
  linarith

def rawPair (x y : E) := ((2:ℝ) • x,(2:ℝ) • y)

theorem raw_example (v x y : E) (d : ℝ) :
    gaussianExample v d (rawPair x y) =
      ⟨x,y,‖x-y‖^2/d,teacherField (⟪v,x⟫_ℝ,⟪v,y⟫_ℝ),
        teacherField (⟪v,y⟫_ℝ,⟪v,x⟫_ℝ)⟩ := by
  simp only [rawPair,gaussianExample,smul_smul,targetField,field,innerSL_apply_apply,
    real_inner_smul_left,real_inner_smul_right,Prod.swap]
  norm_num [← mul_assoc]

theorem translation_witness {v u w : E} (hv : ⟪v,u⟫_ℝ = 0) (hw : w ≠ 0)
    {d : ℝ} (hd : 0 < d) : ∃ X, translationScore v u d X w ≠ 0 := by
  let R := 10 + 2*|⟪u,w⟫_ℝ|
  have hr : 10 ≤ R := by unfold R; linarith [abs_nonneg ⟪u,w⟫_ℝ]
  have hr' : 2*⟪u,w⟫_ℝ < R := by unfold R; linarith [le_abs_self ⟪u,w⟫_ℝ]
  let x := (R/‖w‖^2) • w - u
  have hx : ⟪x+u,w⟫_ℝ = R := by
    unfold x
    rw [sub_add_cancel,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ _ (by positivity)
  have hn : x-u ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,inner_add_left] at hx
    linarith
  have hp : x-u+2 • u = x+u := by rw [two_smul]; abel
  refine ⟨rawPair x u,?_⟩
  unfold translationScore
  rw [raw_example]
  simp only [Example.p,hp,logit,hx,sub_self,inner_zero_left,zero_mul,hv,teacherField,
    teacherLogit,sigmoid_zero]
  have hz : 0.99 ≤ sigmoid (R*R) := sigmoid_large (by nlinarith)
  have ht : deviationAt (⟪v,x⟫_ℝ * (⟪v,x⟫_ℝ-0))+1/2 ≤ 0.88 := by
    unfold deviationAt
    linarith [sigmoid_le_one (⟪v,x⟫_ℝ * (⟪v,x⟫_ℝ-0))]
  have ht' : 0 < logitSlope (deviationAt (⟪v,x⟫_ℝ * (⟪v,x⟫_ℝ-0))+1/2) (sigmoid (R*R)) :=
    mul_pos (mul_pos (by linarith) (sigmoid_pos _)) (sub_pos.mpr (sigmoid_lt_one _))
  have hh : logitSlope (deviationAt 0+1/2) (2:ℝ)⁻¹ < 0 := by
    norm_num [logitSlope,deviationAt,sigmoid_zero]
  exact mul_ne_zero (mul_ne_zero (by positivity) (by linarith))
    (sub_ne_zero.mpr (ne_of_gt (hh.trans ht')))

attribute [local irreducible] pairTest translationScore

theorem pair_translation_deriv (v u : E) (d : ℝ) (X : E × E) (w q a b z : E)
    (hw : ⟪z,w⟫_ℝ = 0) (hq : ⟪z,q⟫_ℝ = 0) (hb : ⟪z,b⟫_ℝ = 0) (hv : ⟪z,v⟫_ℝ = 0)
    (hg : fderiv ℝ (fun Y => pairTest v u d Y w q a b) X = 0) :
    translationScore v u d X w * ⟪z,a⟫_ℝ = 0 := by
  let f := fun Y => pairTest v u d Y w q a b
  have hf : ContDiff ℝ ⊤ f :=
    (analytic_pair_test v u d).comp (show ContDiff ℝ ⊤ (fun Y : E × E => (Y,w,q,a,b)) by fun_prop)
  have hh : HasFDerivAt f (0 : (E × E) →L[ℝ] ℝ) X :=
    by rw [← hg]; exact (hf.differentiable (by simp) X).hasFDerivAt
  let p := fun t : ℝ => (X.1+(2:ℝ) • t • z,X.2+(2:ℝ) • t • z)
  have hp : DifferentiableAt ℝ p 0 := by unfold p; fun_prop
  have he : (f ∘ p) = fun t => pairTest v u d X w q a b +
      t * (translationScore v u d X w * ⟪z,a⟫_ℝ) := by
    funext t
    unfold Function.comp p f
    rw [pair_translation v u d X w q a b (t • z) (by simp [real_inner_smul_left,hw]) (by simp [real_inner_smul_left,hq])
      (by simp [real_inner_smul_left,hb]) (by simp [real_inner_smul_left,hv]),real_inner_smul_left]
    ring
  have ht : HasFDerivAt f (0 : (E × E) →L[ℝ] ℝ) (p 0) := by simpa [p] using hh
  have hl := ht.comp_hasDerivAt 0 hp.hasDerivAt
  rw [he] at hl
  have hr := ((hasDerivAt_id' (0:ℝ)).mul_const
    (translationScore v u d X w * ⟪z,a⟫_ℝ)).const_add (pairTest v u d X w q a b)
  simpa using hr.unique hl

theorem generic_translation [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {v u : E} (hv : ⟪v,u⟫_ℝ = 0) {d : ℝ} (hd : 0 < d)
    (hn : finrank ℝ E < n) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, ∀ w : E, w ≠ 0 →
      ∃ i, translationScore v u d (X i) w ≠ 0 := by
  filter_upwards [gaussian_analytic_exclusion (translation_analytic v u d) hn] with X h
  exact fun w hw => h w (translation_witness hv hw hd)

end
end GaussianComparison.Attention.Shortcut
