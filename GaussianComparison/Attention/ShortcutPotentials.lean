import GaussianComparison.Attention.ShortcutResponse

/-! Paper VII. The exact finite-dimensional quadratic and quartic potentials. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Module
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E}

theorem resolve_axis (h : Axes u v) (x : E) :
    ∃ (w : E) (b : ℝ), Axes v w ∧ x = ⟪v,x⟫_ℝ • v + b • w ∧
      b^2 = ‖x‖^2-⟪v,x⟫_ℝ^2 := by
  let r := x - ⟪v,x⟫_ℝ • v
  have hr : ⟪v,r⟫_ℝ = 0 := by simp [r,inner_sub_right,inner_smul_right,h.unitV]
  have hn : ‖r‖^2 = ‖x‖^2-⟪v,x⟫_ℝ^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [r,inner_sub_right,inner_sub_left,inner_smul_right,real_inner_smul_left,
      real_inner_self_eq_norm_sq,h.unitV,real_inner_comm x v]
    ring
  have he : x = ⟪v,x⟫_ℝ • v + r := by unfold r; abel
  by_cases hz : r = 0
  · exact ⟨u,‖r‖,⟨h.unitV,h.unitU,by rw [real_inner_comm,h.orth]⟩,
      he.trans (by rw [hz,norm_zero,zero_smul]),hn⟩
  have hp := norm_ne_zero_iff.mpr hz
  refine ⟨‖r‖⁻¹ • r,‖r‖,⟨h.unitV,?_,?_⟩,he.trans ?_,hn⟩
  · simp [norm_smul,hp]
  · rw [inner_smul_right,hr,mul_zero]
  · rw [smul_inv_smul₀ hp]

theorem align_axis (h : Axes u v) (x : E) :
    ∃ w e : E, Axes w e ∧ x = ‖x‖ • w := by
  by_cases hx : x = 0
  · exact ⟨u,v,h,by simp [hx]⟩
  have hp := norm_ne_zero_iff.mpr hx
  let w := ‖x‖⁻¹ • x
  have hw : ‖w‖ = 1 := by simp [w,norm_smul,hp]
  let R := (Submodule.span ℝ ({u-w} : Set E))ᗮ.reflection
  have he : R u = w := Submodule.reflection_sub (h.unitU.trans hw.symm)
  refine ⟨w,R v,⟨hw,(R.norm_map _).trans h.unitV,?_⟩,by unfold w; rw [smul_inv_smul₀ hp]⟩
  rw [← he,R.inner_map_map,h.orth]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℝ}

theorem projected_tilt (h : Axes u v) (hd : d = finrank ℝ E) (hp : 0 < d)
    {F : Response} (hf : Regular F) :
    Integrable (fun p => gramWeight d p * F (twoFields u v p)) (tokenLaw E) ∧
    (∫ p, gramWeight d p * F (twoFields u v p) ∂tokenLaw E) = tilt d F := by
  rw [tilt_formula d hf]
  exact weighted_projection h (response_admissible hf) hd hp

def rowQ (v g x : E) (d : ℝ) (p : E × E) :=
  gramWeight d p * (targetField v p * teacherLogit (inputs g x p))
def rowU (g x : E) (d : ℝ) (p : E × E) :=
  gramWeight d p * teacherLogit (inputs g x p)^2

theorem rowQ_mean (h : Axes u v) (hd : d = finrank ℝ E) (hp : 0 < d) (g x : E) :
    Integrable (rowQ v g x d) (tokenLaw E) ∧
    (∫ p, rowQ v g x d p ∂tokenLaw E) =
      ((tiltB d-1)*‖x‖^2+(tiltC d-tiltB d)*⟪v,x⟫_ℝ^2+(tiltA d-tiltB d)*⟪g,x⟫_ℝ^2)/2 := by
  obtain ⟨w,b,hw,hx,hb⟩ := resolve_axis h x
  have he (y : E) : field x y = ⟪v,x⟫_ℝ * field v y + b * field w y := by
    conv => lhs; rw [hx]
    simp only [field,innerSL_apply_apply,real_inner_smul_left,inner_add_left]
    ring
  have eq : rowQ v g x d = fun p => gramWeight d p *
      responseQ ⟪v,x⟫_ℝ b ⟪g,x⟫_ℝ (twoFields v w p) := by
    funext p
    simp only [rowQ,inputs,targetField,responseQ,twoFields,readPair,he,sub_eq_add_neg]
  rw [eq]
  obtain ⟨hi,hm⟩ := projected_tilt hw hd hp (regularQ ⟪v,x⟫_ℝ b ⟪g,x⟫_ℝ)
  refine ⟨hi,hm.trans ?_⟩
  rw [tiltQ,hb]
  unfold tiltA tiltB tiltC
  ring

theorem rowU_mean (h : Axes u v) (hd : d = finrank ℝ E) (hp : 0 < d) (g x : E) :
    Integrable (rowU g x d) (tokenLaw E) ∧
    (∫ p, rowU g x d p ∂tokenLaw E) =
      2*tiltD d*‖x‖^4 + 4*tiltJ d*‖x‖^2*⟪g,x⟫_ℝ^2 + 4*⟪g,x⟫_ℝ^4*tilt d (fun _ => 1) := by
  obtain ⟨w,e,hw,hx⟩ := align_axis h x
  have he (y : E) : field x y = ‖x‖ * field w y := by
    conv => lhs; rw [hx]
    simp only [field,innerSL_apply_apply,real_inner_smul_left]
    ring
  have eq : rowU g x d = fun p => gramWeight d p *
      responseU ‖x‖ ⟪g,x⟫_ℝ (twoFields w e p) := by
    funext p
    simp only [rowU,inputs,responseU,twoFields,readPair,he,sub_eq_add_neg]
  rw [eq]
  obtain ⟨hi,hm⟩ := projected_tilt hw hd hp (regularU ‖x‖ ⟪g,x⟫_ℝ)
  refine ⟨hi,hm.trans ?_⟩
  rw [tiltU]
  unfold tiltD tiltJ
  ring


def potQ (v g x : E) (d : ℝ) (p : E × E) :=
  rowQ v g x d p + rowQ v (-g) x d p.swap
def potU (g x : E) (d : ℝ) (p : E × E) :=
  rowU g x d p + rowU (-g) x d p.swap

private theorem combine_rows {f g : E × E → ℝ} {a : ℝ}
    (hf : Integrable f (tokenLaw E) ∧ (∫ p, f p ∂tokenLaw E) = a)
    (hg : Integrable g (tokenLaw E) ∧ (∫ p, g p ∂tokenLaw E) = a) :
    Integrable (fun p => f p + g p.swap) (tokenLaw E) ∧
    (∫ p, f p + g p.swap ∂tokenLaw E) = 2*a := by
  have hs : MeasurePreserving Prod.swap (tokenLaw E) (tokenLaw E) :=
    Measure.measurePreserving_swap
  have hi := hs.integrable_comp_of_integrable hg.1
  refine ⟨hf.1.add hi,?_⟩
  erw [integral_add hf.1 hi,transferReal hs hg.1.aestronglyMeasurable,hf.2,hg.2,two_mul]

theorem potQ_mean (h : Axes u v) (hd : d = finrank ℝ E) (hp : 0 < d) (g x : E) :
    Integrable (potQ v g x d) (tokenLaw E) ∧
    (∫ p, potQ v g x d p ∂tokenLaw E) =
      (tiltB d-1)*‖x‖^2+(tiltC d-tiltB d)*⟪v,x⟫_ℝ^2+(tiltA d-tiltB d)*⟪g,x⟫_ℝ^2 := by
  have hn := rowQ_mean h hd hp (-g) x
  rw [inner_neg_left,neg_sq] at hn
  have H := combine_rows (rowQ_mean h hd hp g x) hn
  exact ⟨H.1,H.2.trans (by ring)⟩

theorem potU_mean (h : Axes u v) (hd : d = finrank ℝ E) (hp : 0 < d) (g x : E) :
    Integrable (potU g x d) (tokenLaw E) ∧
    (∫ p, potU g x d p ∂tokenLaw E) =
      4*tiltD d*‖x‖^4 + 8*tiltJ d*‖x‖^2*⟪g,x⟫_ℝ^2 + 8*⟪g,x⟫_ℝ^4*tilt d (fun _ => 1) := by
  have hn := rowU_mean h hd hp (-g) x
  rw [inner_neg_left,neg_sq,show (-⟪g,x⟫_ℝ)^4 = ⟪g,x⟫_ℝ^4 by ring] at hn
  have H := combine_rows (rowU_mean h hd hp g x) hn
  exact ⟨H.1,H.2.trans (by ring)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pair_inputs (g x : E) (p : E × E) :
    let X := gaussianExample v d p
    teacherLogit (inputs g x p) = logit (X.x+g) (X.p+2 • g) x ∧
    teacherLogit (inputs (-g) x p.swap) = logit (X.y-g) (-(X.p+2 • g)) x ∧
    gramWeight d p.swap = X.k := by
  dsimp only
  rw [← input_logit,← input_logit]
  simp only [shiftedDiff,shiftedToken,Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,neg_neg,Example.p,
    gaussianExample,gramWeight,norm_sub_rev ((1/2:ℝ) • p.2) ((1/2:ℝ) • p.1)]
  refine ⟨?_,?_,trivial⟩
  · congr 1
    module
  · congr 1 <;> module


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem polarizeQ (v g x y : E) (d : ℝ) (p : E × E) :
    potQ v g (x+y) d p - potQ v g (x-y) d p =
      4 * ⟪y,(coefficients (gaussianExample v d p) g).1 x⟫_ℝ := by
  have eq (w : E) :
      let X := gaussianExample v d p
      potQ v g w d p = X.k * (X.t * logit (X.x+g) (X.p+2 • g) w +
        X.s * logit (X.y-g) (-(X.p+2 • g)) w) := by
    obtain ⟨a,b,c⟩ := pair_inputs (v := v) (d := d) g w p
    dsimp only
    unfold potQ rowQ
    rw [a,b,c,mul_add]
    rfl
  rw [eq,eq]
  generalize gaussianExample v d p = X
  simp only [coefficients,Example.hess,smul_apply,sym_apply,inner_smul_right,
    inner_add_right,logit,inner_sub_right,inner_neg_left,inner_neg_right,Example.weighted,Example.total,
    inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_comm y]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem polarize_row (a b x y : E) (k : ℝ) :
    8*(k*logit a b (x+y)^2-k*logit a b (x-y)^2) -
    (k*logit a b (x+(2:ℝ) • y)^2-k*logit a b (x-(2:ℝ) • y)^2) =
      -192*⟪y,rowThird a b k x x x⟫_ℝ := by
  simp only [rowThird,smul_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,sym_apply,logit,inner_add_right,inner_sub_right,
    inner_smul_right,real_inner_comm y]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem polarizeU (v g x y : E) (d : ℝ) (p : E × E) :
    8*(potU g (x+y) d p-potU g (x-y) d p) -
    (potU g (x+(2:ℝ) • y) d p-potU g (x-(2:ℝ) • y) d p) =
      -192*⟪y,(coefficients (gaussianExample v d p) g).2.1 x x x⟫_ℝ := by
  have eq (w : E) :
      let X := gaussianExample v d p
      potU g w d p = X.k * logit (X.x+g) (X.p+2 • g) w ^ 2 +
        X.k * logit (X.y-g) (-(X.p+2 • g)) w ^ 2 := by
    obtain ⟨a,b,c⟩ := pair_inputs (v := v) (d := d) g w p
    dsimp only
    unfold potU rowU
    rw [a,b,c]
    rfl
  simp_rw [eq]
  generalize gaussianExample v d p = X
  simp only [coefficients,pairThird,add_apply,inner_add_right]
  linarith only [polarize_row (X.x+g) (X.p+2 • g) x y X.k,
    polarize_row (X.y-g) (-(X.p+2 • g)) x y X.k]


theorem reference_linear_eval (u v x y : E) (d : ℝ) (b : Bool) :
    4 * ⟪y,(gaussianReference u v d b).1 x⟫_ℝ =
      ∫ p, potQ v (positionGate u b) (x+y) d p - potQ v (positionGate u b) (x-y) d p
        ∂tokenLaw E := by
  let L : Coefficients E →L[ℝ] ℝ := (innerSL ℝ y).comp
    ((ContinuousLinearMap.apply ℝ E x).comp (ContinuousLinearMap.fst ℝ _ _))
  have hi := (gaussian_coefficients v d (positionGate u) b 1 (by simp)).integrable le_rfl
  simp_rw [polarizeQ]
  rw [integral_const_mul]
  exact congrArg (fun t : ℝ => 4*t) (L.integral_comp_comm hi).symm

theorem reference_cubic_eval (u v x : E) (d : ℝ) (b : Bool) :
    -192 * ⟪v,(gaussianReference u v d b).2.1 x x x⟫_ℝ =
      ∫ p, 8*(potU (positionGate u b) (x+v) d p - potU (positionGate u b) (x-v) d p) -
       (potU (positionGate u b) (x+(2:ℝ) • v) d p - potU (positionGate u b) (x-(2:ℝ) • v) d p)
        ∂tokenLaw E := by
  let T : Coefficients E →L[ℝ] CubicMap E :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let L : Coefficients E →L[ℝ] ℝ := (innerSL ℝ v).comp
    ((ContinuousLinearMap.apply ℝ E x).comp ((ContinuousLinearMap.apply ℝ (RealCLM E E) x).comp
    ((ContinuousLinearMap.apply ℝ (RealCLM E (RealCLM E E)) x).comp T)))
  have hi := (gaussian_coefficients v d (positionGate u) b 1 (by simp)).integrable le_rfl
  simp_rw [polarizeU v]
  rw [integral_const_mul]
  exact congrArg (fun t : ℝ => -192*t) (L.integral_comp_comm hi).symm

theorem reference_linear_form (h : Axes u v) (hd : d = finrank ℝ E) (hp : 0 < d)
    (x : E) (b : Bool) : coeffStep 0 (gaussianReference u v d b) x =
      diagStep u v (tiltA d) (tiltB d) (tiltC d) x b := by
  apply ext_inner_left ℝ
  intro y
  have H := reference_linear_eval u v x y d b
  have ha := potQ_mean h hd hp (positionGate u b) (x+y)
  have hb := potQ_mean h hd hp (positionGate u b) (x-y)
  rw [integral_sub ha.1 hb.1,ha.2,hb.2,norm_add_sq_real,norm_sub_sq_real,
    inner_add_right,inner_sub_right,inner_add_right,inner_sub_right] at H
  simp only [coeffStep,diagStep,normal_apply,inner_add_right,inner_sub_right,
    inner_smul_right,real_inner_comm x y,real_inner_comm u y,real_inner_comm v y]
  cases b <;> simp only [positionGate,Bool.false_eq_true,ite_false,ite_true,inner_zero_left] at H ⊢ <;>
    linarith only [H]


theorem reference_cubic_form (h : Axes u v) (hd : d = finrank ℝ E) (hp : 0 < d)
    (x : E) (b : Bool) : ⟪v,(gaussianReference u v d b).2.1 x x x⟫_ℝ =
      plainThird u v (tiltD d) (tiltJ d) x b := by
  have H := reference_cubic_eval u v x d b
  have ha := potU_mean h hd hp (positionGate u b) (x+v)
  have hb := potU_mean h hd hp (positionGate u b) (x-v)
  have hc := potU_mean h hd hp (positionGate u b) (x+(2:ℝ) • v)
  have he := potU_mean h hd hp (positionGate u b) (x-(2:ℝ) • v)
  erw [integral_sub ((ha.1.sub hb.1).const_mul 8) (hc.1.sub he.1),integral_const_mul,
    integral_sub ha.1 hb.1,integral_sub hc.1 he.1,ha.2,hb.2,hc.2,he.2] at H
  have ho : ⟪positionGate u b,v⟫_ℝ = 0 := by cases b <;> simp [positionGate,h.orth]
  simp only [show 4 = 2*2 by rfl, pow_mul _ 2 2,norm_add_sq_real,norm_sub_sq_real,
    inner_add_right,inner_sub_right,inner_smul_right,ho,real_inner_comm v x,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at H
  cases b <;> simp only [plainThird,positionGate,Bool.false_eq_true,ite_false,ite_true,
    inner_zero_left] at H ⊢ <;> linarith only [H]

open Filter Topology
theorem reference_eventually :
    ∀ᶠ d : ℝ in atTop, ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u v : E), Axes u v → d = finrank ℝ E →
      referenceCoefficients u v d := by
  filter_upwards [five_margins,eventually_gt_atTop (0:ℝ)] with d hm hp
  intro E _ _ _ _ _ u v h hd
  obtain ⟨a,b,c,e,j⟩ := hm
  exact ⟨_,_,_,_,_,a,b,c,e,j,reference_linear_form h hd hp,reference_cubic_form h hd hp⟩


/-- Theorem 3.2. A single dimension cutoff works across all axes, initial
directions and finite-dimensional real inner product spaces. -/
theorem growing_horizons :
    ∃ D : ℝ, ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (d : ℝ), D ≤ d → d = finrank ℝ E → ∀ u v w : E, Axes u v →
      ⟪u,w⟫_ℝ ≠ 0 → ⟪v,w⟫_ℝ ≠ 0 →
    ∃ V : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ n : ℕ, (1/ε)^5 ≤ (n:ℝ) →
    (sampleLaw (tokenLaw E) n).real {p | failsOrder (innerSL ℝ v).toLinearMap
      (sampleStep (gaussianExample v d) (positionGate u) (0.01/(n/d)) p) w ε} ≤
      V * ε^(0.004:ℝ) := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 (reference_eventually.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨D,?_⟩
  intro E _ _ _ _ _ d hd he u v w h hm hy
  obtain ⟨hr,hp⟩ := hD d hd
  exact growing_under_reference u v w d hp
    (reference_reduction h d (hr E u v h he) w hm hy)

end
end GaussianComparison.Attention.Shortcut
