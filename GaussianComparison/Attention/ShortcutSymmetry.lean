import GaussianComparison.Attention.ShortcutAxial

/-! Orthogonal equivariance of the exact population update in Section 5. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u v g : E}

theorem rowAverage_rotate (R : E ≃ₗᵢ[ℝ] E) (g v w : E) :
    rowAverage (R g) (R v) (R w) = rowAverage g v w := by
  have hm : MeasurePreserving R (stdGaussian E) (stdGaussian E) :=
    ⟨R.continuous.measurable,stdGaussian_map R⟩
  have hi : Integrable (sampleRow (R g) (R v) (R w)) (tokenLaw E) :=
    row_integrable (shifted_cont _).1 (shifted_cont _).2 (target_cont _) (target_bound _) _
  change (∫ p, sampleRow (R g) (R v) (R w) p ∂tokenLaw E) =
    ∫ p, sampleRow g v w p ∂tokenLaw E
  rw [← transferReal (hm.prod hm) hi.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with p
  simp only [sampleRow,input_logit,inputs,targetField,Prod.map_fst,Prod.map_snd,
    field,innerSL_apply_apply,real_inner_smul_left,R.inner_map_map]

theorem population_rotate (R : E ≃ₗᵢ[ℝ] E) (g v w : E) (ρ : ℝ) :
    population (R g) (R v) ρ (R w) = population g v ρ w := by
  unfold population
  rw [← map_neg,rowAverage_rotate,rowAverage_rotate,R.norm_map]

theorem population_neg_teacher (g v w : E) (ρ : ℝ) :
    population g (-v) ρ w = population g v ρ w := by
  have he : targetField (-v) = targetField v := by
    funext p
    unfold targetField teacherField
    congr 1
    simp only [teacherLogit,field,innerSL_apply_apply,real_inner_smul_left,inner_neg_left]
    ring
  simp only [population,rowAverage,he]

theorem population_neg_gate (g v w : E) (ρ : ℝ) :
    population (-g) v ρ w = population g v ρ w := by
  unfold population
  rw [neg_neg,add_comm (rowAverage (-g) v w)]

theorem population_symmetric (R : E ≃ₗᵢ[ℝ] E) (hg : R g = g ∨ R g = -g)
    (hv : R v = v ∨ R v = -v) (ρ : ℝ) (w : E) :
    population g v ρ (R w) = population g v ρ w := by
  have h := population_rotate R g v w ρ
  rcases hg with hg|hg <;> rcases hv with hv|hv <;>
    simpa only [hg,hv,population_neg_gate,population_neg_teacher] using h

theorem population_diff (g v : E) (ρ : ℝ) (hv : ‖v‖ = 1) (w : E) :
    DifferentiableAt ℝ (population g v ρ) w := by
  have he : population g v ρ = fun x =>
      popPolynomial g v ρ x + popError g v x + population g v ρ 0 := by
    funext x
    exact sub_eq_iff_eq_add.mp (population_expansion g v ρ hv x).1
  rw [he]
  exact (((poly_deriv g v ρ w).add (pop_differentiable g v w)).add_const _).differentiableAt

omit [MeasurableSpace E] [BorelSpace E] in
theorem symmetric_gradient (R : E ≃ₗᵢ[ℝ] E) {f : E → ℝ} (hd : Differentiable ℝ f)
    (hs : ∀ w, f (R w) = f w) (w : E) : gradient f (R w) = R (gradient f w) := by
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  have he : f ∘ R = f := funext hs
  have h := (hd (R w)).hasFDerivAt.comp w L.hasFDerivAt
  rw [he] at h
  apply ext_inner_right ℝ
  intro y
  obtain ⟨x,rfl⟩ := R.surjective y
  rw [R.inner_map_map]
  change toDual ℝ E (gradient f (R w)) (R x) = toDual ℝ E (gradient f w) x
  rw [toDual_gradient,toDual_gradient,h.fderiv]
  rfl

theorem popStep_rotate (R : E ≃ₗᵢ[ℝ] E) (hu : R u = u ∨ R u = -u)
    (hv : R v = v ∨ R v = -v) (hn : ‖v‖ = 1) (ρ : ℝ) (w : E) (b : Bool) :
    popStep u v ρ (R w) b = R (popStep u v ρ w b) := by
  have hg : R (if b then u else 0) = (if b then u else 0) ∨
      R (if b then u else 0) = -(if b then u else 0) := by
    cases b
    · exact Or.inl (map_zero R)
    · exact hu
  unfold popStep
  rw [symmetric_gradient R (population_diff _ _ ρ hn) (population_symmetric R hg hv ρ),
    map_sub,map_smul]


theorem popStep_mem (K : Submodule ℝ E) (hu : u ∈ K ∨ u ∈ Kᗮ) (hv : v ∈ K ∨ v ∈ Kᗮ)
    (hn : ‖v‖ = 1) (ρ : ℝ) {w : E} (hw : w ∈ K) (b : Bool) :
    popStep u v ρ w b ∈ K := by
  have he (x : E) (hx : x ∈ K ∨ x ∈ Kᗮ) :
      K.reflection x = x ∨ K.reflection x = -x :=
    hx.imp Submodule.reflection_mem_subspace_eq_self
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
  apply (Submodule.reflection_eq_self_iff _).mp
  rw [← popStep_rotate _ (he u hu) (he v hv) hn,Submodule.reflection_mem_subspace_eq_self hw]

theorem axis_step_of_deriv (a : E) (ha : ‖a‖ = 1)
    (hu : u = a ∨ ⟪a,u⟫_ℝ = 0) (hv : v = a ∨ ⟪a,v⟫_ℝ = 0)
    (hn : ‖v‖ = 1) (ρ z p : ℝ) (b : Bool)
    (hd : HasDerivAt (fun t : ℝ => population (if b then u else 0) v ρ (t • a)) p z) :
    popStep u v ρ (z • a) b = (z-2*p) • a := by
  let K := Submodule.span ℝ ({a} : Set E)
  have hm : a ∈ K := Submodule.mem_span_singleton_self a
  have he (x : E) (hx : x = a ∨ ⟪a,x⟫_ℝ = 0) : x ∈ K ∨ x ∈ Kᗮ :=
    hx.imp (fun e : x = a => by rw [e]; exact hm) Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  have hw := popStep_mem K (he u hu) (he v hv) hn ρ (K.smul_mem z hm) b
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hw
  let f := population (if b then u else 0) v ρ
  have hl : HasDerivAt (fun t : ℝ => t • a) a z := by
    simpa using (hasDerivAt_id' z).smul_const a
  have hd' := (population_diff (if b then u else 0) v ρ hn (z • a)).hasFDerivAt.comp_hasDerivAt z hl
  have hp : ⟪gradient f (z • a),a⟫_ℝ = p := by
    change toDual ℝ E (gradient f (z • a)) a = _
    rw [toDual_gradient]
    exact hd'.unique hd
  have heq := congrArg (fun x => ⟪x,a⟫_ℝ) hc
  change ⟪c • a,a⟫_ℝ = ⟪z • a - (2:ℝ) • gradient f (z • a),a⟫_ℝ at heq
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,ha,one_pow,mul_one,hp] at heq
  rw [← hc,heq]


theorem rowAverage_neg (g v w : E) : rowAverage (-g) v w = rowAverage g v w := by
  have h := rowAverage_rotate (LinearIsometryEquiv.neg ℝ (E := E)) g v w
  change rowAverage (-g) (-v) (-w) = _ at h
  have he : targetField (-v) = targetField v := by
    funext p
    unfold targetField teacherField
    congr 1
    simp only [teacherLogit,field,innerSL_apply_apply,real_inner_smul_left,inner_neg_left]
    ring
  have hl (x p : E) : logit x p (-w) = logit x p w := by
    simp [logit,inner_neg_right]
  simpa only [rowAverage,meanRow,he,hl] using h

theorem population_axis (g v a : E) (ha : ‖a‖ = 1) (ρ z : ℝ) :
    population g v ρ (z • a) = rowAverage g v (z • a)/2 + ρ/2*z^2 := by
  rw [population,rowAverage_neg,norm_smul,ha,mul_one,Real.norm_eq_abs,sq_abs]
  ring

def axisCost (L T : ℝ × ℝ → ℝ) (q : ℝ) :=
  ∫ z, (Real.sigmoid (q*L z)-T z)^2 ∂pairLaw (1/4)

open Filter Topology Set Real

theorem axisCost_deriv {L T : ℝ × ℝ → ℝ} (hc : Continuous L) (ht : Continuous T)
    (hb : ∀ z, T z ∈ Icc 0 1) (hi : Integrable L (pairLaw (1/4)))
    (q : ℝ) : HasDerivAt (axisCost L T) (-(axialGain L T q)/2) q := by
  let F := fun (x : ℝ) z => (sigmoid (x*L z)-T z)^2
  let G := fun (x : ℝ) z => 2*(L z * logisticFactor (T z) (x*L z))
  have hf (x : ℝ) : Continuous (F x) := by unfold F; fun_prop
  have hg (x : ℝ) : Continuous (G x) := by unfold G logisticFactor; fun_prop
  have hi' : Integrable (F q) (pairLaw (1/4)) := by
    refine (integrable_const 1).mono' (hf q).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h : |sigmoid (q*L z)-T z| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hb z).2,sigmoid_nonneg (q*L z)],by linarith [(hb z).1,sigmoid_le_one (q*L z)]⟩
    simp only [F,Real.norm_eq_abs,abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have he : Integrable (G q) (pairLaw (1/4)) ∧
      HasDerivAt (axisCost L T) (∫ z, G q z ∂pairLaw (1/4)) q := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (s := Set.univ) univ_mem (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
      hi' (hg q).aestronglyMeasurable (ae_of_all _ fun z x _ => ?_) hi.abs
      (ae_of_all _ fun z x _ => ?_)
    · simp only [G,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [mul_le_mul_of_nonneg_left (logisticFactor_bounds (hb z) (x*L z)).1
        (abs_nonneg (L z)),abs_nonneg (L z)]
    · unfold G F logisticFactor
      convert (((hasDerivAt_sigmoid (x*L z)).comp x
        ((hasDerivAt_id' x).mul_const (L z))).sub_const (T z)).pow 2 using 1
      all_goals first | rfl | (simp; ring)
  have H := he.2
  unfold G at H
  rw [integral_const_mul] at H
  convert H using 1
  unfold axialGain
  ring

theorem population_axis_step (a : E) (ha : ‖a‖ = 1)
    (hu : u = a ∨ ⟪a,u⟫_ℝ = 0) (hv : v = a ∨ ⟪a,v⟫_ℝ = 0)
    (hn : ‖v‖ = 1) (ρ z : ℝ) (b : Bool)
    {L T : ℝ × ℝ → ℝ} {C : ℝ}
    (hd : HasDerivAt (axisCost L T) (-(axialGain L T (z^2))/2) (z^2))
    (hr : ∀ t : ℝ, rowAverage (if b then u else 0) v (t • a) = axisCost L T (t^2)+C) :
    popStep u v ρ (z • a) b = (axisStep (axialGain L T) (2*ρ) z) • a := by
  have he : (fun t : ℝ => population (if b then u else 0) v ρ (t • a)) =
      fun t : ℝ => (axisCost L T (t^2)+C)/2 + ρ/2*t^2 := by
    ext t
    rw [population_axis _ _ _ ha,hr]
  have hp : HasDerivAt (fun t : ℝ => population (if b then u else 0) v ρ (t • a))
      (ρ*z-axialGain L T (z^2)*z/2) z := by
    rw [he]
    have hz := (hasDerivAt_id' z).pow 2
    convert (((hd.comp z hz).add_const C).div_const 2).add (hz.const_mul (ρ/2)) using 1
    all_goals first | rfl | (simp; ring)
  rw [axis_step_of_deriv a ha hu hv hn ρ z _ b hp]
  congr 1
  unfold axisStep
  ring


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scaled_input (g a : E) (z : ℝ) (p : E × E) :
    teacherLogit (inputs g (z • a) p) = z^2*shiftedAxis ⟪g,a⟫_ℝ (readPair a p) := by
  simp only [inputs,shiftedAxis,teacherLogit,readPair,field,innerSL_apply_apply,
    real_inner_smul_left,inner_smul_right]
  ring

theorem semantic_row (h : Axes u v) (hg : ⟪g,v⟫_ℝ = 0) (z : ℝ) :
    rowAverage g v (z • v) = axisCost teacherLogit trueTarget (z^2) := by
  have hp : MeasurePreserving (readPair v) (tokenLaw E) (pairLaw (1/4)) :=
    measurePreserving_snd.comp (twoFields_law h)
  have hc : Continuous (fun p => (sigmoid (z^2*teacherLogit p)-trueTarget p)^2) := by
    unfold trueTarget teacherField teacherLogit deviationAt
    fun_prop
  unfold axisCost
  rw [← transferReal hp hc.aestronglyMeasurable]
  unfold rowAverage meanRow
  apply integral_congr_ae
  filter_upwards with p
  rw [input_logit,scaled_input,hg]
  have he : shiftedAxis 0 = teacherLogit := by ext y; simp [shiftedAxis]
  rw [he]
  change (sigmoid _ - 1/2 - teacherField (readPair v p))^2 = _
  unfold trueTarget
  ring

theorem popStep_semantic (h : Axes u v) (ρ z : ℝ) (b : Bool) :
    popStep u v ρ (z • v) b = axisStep semGain (2*ρ) z • v := by
  refine population_axis_step v h.unitV (.inr (by rw [real_inner_comm,h.orth])) (.inl rfl)
    h.unitV ρ z b (L := teacherLogit) (T := trueTarget) (C := 0) ?_ ?_
  · apply axisCost_deriv _ _ _ (logit_integrable (gaussian_powers 0 (1/4) 2))
    · unfold teacherLogit; fun_prop
    · unfold trueTarget teacherField deviationAt teacherLogit; fun_prop
    · intro y
      unfold trueTarget teacherField
      obtain ⟨a,c⟩ := abs_le.mp (deviation_bound (teacherLogit y))
      constructor <;> linarith
  · intro t
    rw [add_zero]
    exact semantic_row h (by cases b <;> simp [h.orth]) t


def teacherVariance := ∫ z, (tau teacherLaw-teacherField z)^2 ∂pairLaw (1/4)

theorem teacher_variance_split (x : ℝ) :
    (∫ z, (x-1/2-teacherField z)^2 ∂pairLaw (1/4)) =
    (x-(1/2+tau teacherLaw))^2 + teacherVariance := by
  let t := tau teacherLaw
  let y := x-(1/2+t)
  have hi : Integrable (fun z => t-teacherField z) (pairLaw (1/4)) :=
    (integrable_const _).sub (field_integrable teacherLaw)
  have hj : Integrable (fun z => (t-teacherField z)^2) (pairLaw (1/4)) := by
    refine (integrable_const ((|t|+1/2)^2)).mono' ?_ (ae_of_all _ fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold teacherField teacherLogit deviationAt
      fun_prop
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add le_rfl (deviation_bound _))) 2
  have he (z : ℝ × ℝ) : (x-1/2-teacherField z)^2 =
      y^2 + 2*y*(t-teacherField z) + (t-teacherField z)^2 := by unfold y; ring
  have hz : (∫ z, t-teacherField z ∂pairLaw (1/4)) = 0 := by
    erw [integral_sub (integrable_const _) (field_integrable teacherLaw),integral_const,
      probReal_univ,one_smul]
    exact sub_self _
  simp_rw [he]
  have hsum := (integrable_const (μ := pairLaw (1/4)) (y^2)).add (hi.const_mul (2*y))
  erw [integral_add hsum hj,integral_add (integrable_const (y^2)) (hi.const_mul (2*y))]
  rw [integral_const_mul (2*y),hz,integral_const,probReal_univ,one_smul,mul_zero,add_zero]
  rfl

private theorem split_product (F : Quad → ℝ) (hi : Integrable F fourLaw)
    (f : ℝ × ℝ → ℝ) (C : ℝ) (hj : ∀ y, (∫ w, F (y,w) ∂pairLaw (1/4)) = f y + C) :
    (∫ p, F p ∂fourLaw) = (∫ y, f y ∂pairLaw (1/4)) + C := by
  have hk : Integrable f (pairLaw (1/4)) := by
    have hc := hi.integral_prod_left
    simp_rw [hj] at hc
    simpa only [Pi.sub_def,add_sub_cancel_right] using hc.sub (integrable_const C)
  rw [integral_prod F hi]
  simp_rw [hj]
  rw [integral_add hk (integrable_const C),integral_const,probReal_univ,one_smul]

def indepCost (L : ℝ × ℝ → ℝ) (q : ℝ) (p : Quad) :=
  (sigmoid (q*L p.1)-1/2-teacherField p.2)^2

private theorem mean_indepCost (L : ℝ × ℝ → ℝ) (q : ℝ)
    (hi : Integrable (indepCost L q) fourLaw) :
    (∫ p, indepCost L q p ∂fourLaw) = axisCost L meanTarget q + teacherVariance := by
  unfold axisCost
  apply split_product _ hi
  intro y
  simp only [indepCost,meanTarget]
  exact teacher_variance_split (sigmoid (q*L y))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem position_sample (u v g : E) (z : ℝ) (p : E × E) :
    indepCost (shiftedAxis ⟪g,u⟫_ℝ) (z^2) (twoFields u v p) = sampleRow g v (z • u) p := by
  simp only [sampleRow,input_logit,scaled_input,residual,indepCost,twoFields,readPair,targetField]

theorem position_row (h : Axes u v) (g : E) (z : ℝ) :
    rowAverage g v (z • u) =
      axisCost (shiftedAxis ⟪g,u⟫_ℝ) meanTarget (z^2)+teacherVariance := by
  let L := shiftedAxis ⟪g,u⟫_ℝ
  have hf : Continuous (indepCost L (z^2)) := by
    have hc := (shiftedAxis_moments ⟪g,u⟫_ℝ).cont
    unfold indepCost L teacherField deviationAt
    have hc' : Continuous teacherLogit := by unfold teacherLogit; fun_prop
    fun_prop
  have ht := twoFields_law h
  have hi : Integrable (indepCost L (z^2)) fourLaw := by
    apply (ht.integrable_comp hf.aestronglyMeasurable).mp
    simp only [Function.comp_def,L,position_sample]
    exact row_integrable (shifted_cont g).1 (shifted_cont g).2 (target_cont v) (target_bound v) (z • u)
  change (∫ p, sampleRow g v (z • u) p ∂tokenLaw E) = _
  simp_rw [← position_sample]
  exact (transferReal ht hi.aestronglyMeasurable).trans (mean_indepCost L (z^2) hi)

theorem popStep_position (h : Axes u v) (ρ z : ℝ) (b : Bool) :
    popStep u v ρ (z • u) b = axisStep (if b then posGain else offAxisGain) (2*ρ) z • u := by
  let g := if b then u else 0
  have he : (if b then posGain else offAxisGain) = axialGain (shiftedAxis ⟪g,u⟫_ℝ) meanTarget := by
    cases b <;> simp [g,h.unitU,posGain,offAxisGain]
  rw [he]
  refine population_axis_step u h.unitU (.inl rfl) (.inr h.orth) h.unitV ρ z b
    (C := teacherVariance) ?_ (position_row h g)
  have hl := shiftedAxis_moments ⟪g,u⟫_ℝ
  refine axisCost_deriv hl.cont (show Continuous meanTarget from continuous_const) ?_
    ((hl.lp 1 (by simp)).integrable le_rfl) _
  intro y
  unfold meanTarget
  constructor <;> linarith [teacher_moments.1,teacher_upper.1]


omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem AxisSolution.lift {B : ℝ → ℝ} {δ Q s a b r : ℝ}
    (h : AxisSolution B δ Q s a b r) (u : E) (F : E → E)
    (hf : ∀ z : ℝ, F (z • u) = axisStep B δ z • u) :
    F (r • u) = r • u ∧
      ∀ z : ℝ, 0 < z → z^2 ≤ Q →
      Tendsto (fun n : ℕ => F^[n] (z • u)) atTop (𝓝 (r • u)) := by
  constructor
  · rw [hf,axisStep,h.root,show (1:ℝ)-δ+δ = 1 by ring,mul_one]
  intro z hz hq
  have he (n : ℕ) : F^[n] (z • u) = (axisStep B δ)^[n] z • u := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,hf,Function.iterate_succ_apply']
  simp_rw [he]
  exact (h.bounds.converges h.positive h.within h.root hz hq).smul tendsto_const_nhds

def logisticMap (u v : E) (ρ : ℝ) (b : Bool) (w : E) := popStep u v ρ w b

def axisLimit (F : E → E) (a : E) (r Q : ℝ) :=
  F (r • a) = r • a ∧ ∀ z : ℝ, 0 < z → z^2 ≤ Q →
    Tendsto (fun n : ℕ => F^[n] (z • a)) atTop (𝓝 (r • a))

theorem LogisticAxes.limits {ρ M N S : ℝ} (H : LogisticAxes (2*ρ) M N S)
    (h : Axes u v) :
    axisLimit (logisticMap u v ρ true) u M (1/4) ∧
    axisLimit (logisticMap u v ρ false) u N (1/4) ∧
    ∀ b, axisLimit (logisticMap u v ρ b) v S (3/4) :=
  ⟨H.pos.lift u _ (fun z => popStep_position h ρ z true),
    H.off.lift u _ (fun z => popStep_position h ρ z false),
    fun b => H.sem.lift v _ (fun z => popStep_semantic h ρ z b)⟩


theorem popStep_odd (u v : E) (hn : ‖v‖ = 1) (ρ : ℝ) (w : E) (b : Bool) :
    popStep u v ρ (-w) b = -popStep u v ρ w b :=
  popStep_rotate (LinearIsometryEquiv.neg ℝ) (u := u) (.inr rfl) (.inr rfl) hn ρ w b

theorem popStep_flip (a : E) (ha : ‖a‖ = 1)
    (hu : u = a ∨ ⟪a,u⟫_ℝ = 0) (hv : v = a ∨ ⟪a,v⟫_ℝ = 0)
    (hn : ‖v‖ = 1) (ρ : ℝ) (w : E) (b : Bool) :
    popStep u v ρ (w - (2*⟪a,w⟫_ℝ) • a) b =
      popStep u v ρ w b - (2*⟪a,popStep u v ρ w b⟫_ℝ) • a := by
  let K := Submodule.span ℝ ({a} : Set E)
  have he (x : E) (hx : x = a ∨ ⟪a,x⟫_ℝ = 0) :
      K.reflection x = x ∨ K.reflection x = -x := by
    rcases hx with rfl|hx
    · exact Or.inl (Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_span_singleton_self _))
    · exact Or.inr (Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx))
  have hr (x : E) : x - (2*⟪a,x⟫_ℝ) • a = -(K.reflection x) := by
    unfold K
    rw [Submodule.reflection_singleton_apply,neg_sub,ha]
    simp [mul_smul,two_smul]
  rw [hr,hr,popStep_odd _ _ hn,popStep_rotate _ (he u hu) (he v hv) hn]

theorem popStep_zero_coordinate (a : E) (ha : ‖a‖ = 1)
    (hu : u = a ∨ ⟪a,u⟫_ℝ = 0) (hv : v = a ∨ ⟪a,v⟫_ℝ = 0)
    (hn : ‖v‖ = 1) (ρ : ℝ) {w : E} (hw : ⟪a,w⟫_ℝ = 0) (b : Bool) :
    ⟪a,popStep u v ρ w b⟫_ℝ = 0 := by
  have he := congrArg (fun x => ⟪a,x⟫_ℝ) (popStep_flip a ha hu hv hn ρ w b)
  simp only [hw,mul_zero,zero_smul,sub_zero,inner_sub_right,inner_smul_right,
    real_inner_self_eq_norm_sq,ha,one_pow,mul_one] at he
  linarith

end
end GaussianComparison.Attention.Shortcut
