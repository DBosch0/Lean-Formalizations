import GaussianComparison.Attention.ShortcutExpansion

/-! Paper VII, Theorem 2.2. Local ordering for the exact Gaussian loss. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def polyGrad (g v : E) (ρ : ℝ) (w : E) :=
  (ρ-tau teacherLaw/8 + (‖w‖^2+7*⟪g,w⟫_ℝ^2)/32) • w +
  (-tau teacherLaw*⟪g,w⟫_ℝ + 7*‖w‖^2*⟪g,w⟫_ℝ/32 + ⟪g,w⟫_ℝ^3/2) • g -
  ((beta teacherLaw-tau teacherLaw/4)*⟪v,w⟫_ℝ/2) • v

theorem poly_deriv (g v : E) (ρ : ℝ) (w : E) :
    HasFDerivAt (popPolynomial g v ρ) (innerSL ℝ (polyGrad g v ρ w)) w := by
  let t := tau teacherLaw
  let b := beta teacherLaw
  have eq : popPolynomial g v ρ = fun x =>
      (ρ/2-t/16)*‖x‖^2 - (t/2)*⟪g,x⟫_ℝ^2 - ((b-t/4)/4)*⟪v,x⟫_ℝ^2 +
        (1/128)*(‖x‖^2)^2 + (7/64)*(‖x‖^2*⟪g,x⟫_ℝ^2) + (1/8)*⟪g,x⟫_ℝ^4 := by
    funext x
    unfold popPolynomial t b
    ring
  have hq : HasFDerivAt (fun x : E => ‖x‖^2) (innerSL ℝ ((2:ℝ) • w)) w := by
    simpa using ridge_deriv 2 w
  have hg := (innerSL ℝ g).hasFDerivAt (x := w)
  have hv := (innerSL ℝ v).hasFDerivAt (x := w)
  rw [eq]
  apply ((((((hq.const_mul (ρ/2-t/16)).sub ((hg.pow 2).const_mul (t/2))).sub
    ((hv.pow 2).const_mul ((b-t/4)/4))).add ((hq.pow 2).const_mul (1/128))).add
      ((hq.fun_mul (hg.pow 2)).const_mul (7/64))).add ((hg.pow 4).const_mul (1/8))).congr_fderiv
  ext y
  simp [polyGrad,t,b]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pop_gradient (g v : E) (ρ : ℝ) (hv : ‖v‖ = 1) (w : E) :
    gradient (population g v ρ) w = polyGrad g v ρ w + gradient (popError g v) w := by
  have he : population g v ρ = fun x =>
      popPolynomial g v ρ x + popError g v x + population g v ρ 0 := by
    funext x
    exact sub_eq_iff_eq_add.mp (population_expansion g v ρ hv x).1
  have hj := (pop_differentiable g v w).differentiableAt.hasFDerivAt
  have hd := ((poly_deriv g v ρ w).add hj).add_const (population g v ρ 0)
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [he]
  apply hd.congr_fderiv
  rw [map_add]
  simp [gradient]
  rfl


def popStep (u v : E) (ρ : ℝ) (w : E) (b : Bool) :=
  w - (2:ℝ) • gradient (population (if b then u else 0) v ρ) w

def offGain (ρ : ℝ) := 1-2*ρ + tau teacherLaw/4
def teacherGain (ρ : ℝ) := 1-2*ρ + beta teacherLaw

def linPart (g v : E) (ρ : ℝ) (w : E) :=
  offGain ρ • w + (2*tau teacherLaw*⟪g,w⟫_ℝ) • g +
    ((beta teacherLaw - tau teacherLaw/4)*⟪v,w⟫_ℝ) • v

def cubicPart (g w : E) :=
  ((‖w‖^2+7*⟪g,w⟫_ℝ^2)/16) • w + (7*‖w‖^2*⟪g,w⟫_ℝ/16 + ⟪g,w⟫_ℝ^3) • g

theorem pop_step_eq (u v : E) (ρ : ℝ) (hv : ‖v‖ = 1) (w : E) (b : Bool) :
    let g := if b then u else 0
    popStep u v ρ w b =
      linPart g v ρ w - cubicPart g w - (2:ℝ) • gradient (popError g v) w := by
  dsimp only [popStep]
  rw [pop_gradient _ _ _ hv]
  unfold linPart offGain cubicPart polyGrad
  module

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cubic_norm (g w : E) (hg : ‖g‖ ≤ 1) : ‖cubicPart g w‖ ≤ 2*‖w‖^3 := by
  have hm := (abs_real_inner_le_norm g w).trans
    (mul_le_of_le_one_left (norm_nonneg w) hg)
  have hs : ⟪g,w⟫_ℝ^2 ≤ ‖w‖^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hm 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hm 3
  unfold cubicPart
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hg)).trans
  apply (add_le_add le_rfl (abs_add_le _ _)).trans
  rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 7*‖w‖^2),
    abs_of_pos (by norm_num : (0:ℝ) < 16),abs_pow]
  nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg w),
    mul_le_mul_of_nonneg_left hm (sq_nonneg ‖w‖),pow_nonneg (norm_nonneg w) 3]

theorem pop_step_bound (u v : E) (ρ : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (w : E) (hw : ‖w‖ ≤ 1) (b : Bool) :
    let g := if b then u else 0
    ‖popStep u v ρ w b - linPart g v ρ w‖ ≤ (2+4*|popConstant g|)*‖w‖^3 := by
  let g := if b then u else 0
  have hg : ‖g‖ ≤ 1 := by unfold g; split <;> simp [hu]
  have hs : ‖w‖^5 ≤ ‖w‖^3 := pow_le_pow_of_le_one (norm_nonneg _) hw (by decide)
  rw [pop_step_eq _ _ _ hv]
  change ‖linPart g v ρ w - cubicPart g w - (2:ℝ) • gradient (popError g v) w -
    linPart g v ρ w‖ ≤ _
  rw [show ∀ x y z : E, x-y-z-x = -(y+z) by intros; abel,norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have H := (pop_fifth g v w).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2))
      hs (by positivity) (by positivity))
  change _ ≤ (2+4*|popConstant g|)*‖w‖^3
  linarith [cubic_norm g w hg]


section Projection
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def normalPart (u v : E) : E →ₗ[ℝ] E :=
  LinearMap.id - (innerSL ℝ u).toLinearMap.smulRight u - (innerSL ℝ v).toLinearMap.smulRight v

theorem normal_apply (u v w : E) :
    normalPart u v w = w - ⟪u,w⟫_ℝ • u - ⟪v,w⟫_ℝ • v := rfl

theorem normal_decomp (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u,v⟫_ℝ = 0) (w : E) :
    ‖w‖^2 = ⟪u,w⟫_ℝ^2 + ⟪v,w⟫_ℝ^2 + ‖normalPart u v w‖^2 := by
  have hvo : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,ho]
  rw [normal_apply,← real_inner_self_eq_norm_sq (w - _ - _)]
  simp only [inner_sub_right,inner_sub_left,inner_smul_right,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hu,hv,ho,hvo,real_inner_comm w u,real_inner_comm w v]
  ring

theorem normal_bound (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u,v⟫_ℝ = 0) (w : E) : ‖normalPart u v w‖ ≤ ‖w‖ := by
  nlinarith [normal_decomp u v hu hv ho w,sq_nonneg ⟪u,w⟫_ℝ,sq_nonneg ⟪v,w⟫_ℝ,norm_nonneg w]

theorem normal_linear (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u,v⟫_ℝ = 0) (ρ : ℝ) (w : E) (b : Bool) :
    normalPart u v (linPart (if b then u else 0) v ρ w) =
      offGain ρ • normalPart u v w := by
  have hu' : normalPart u v u = 0 := by
    rw [normal_apply,real_inner_comm u v]
    simp [hu,ho]
  have hv' : normalPart u v v = 0 := by
    simp [normal_apply,hv,ho]
  cases b <;> simp [linPart,hu',hv']

theorem normal_change (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u,v⟫_ℝ = 0) (ρ : ℝ) (w y : E) (hw : ‖w‖ ≤ 1)
    (b : Bool) {K : ℝ} (hk : 0 ≤ K)
    (hy : ‖y - linPart (if b then u else 0) v ρ w‖ ≤ K*‖w‖^3) :
    |‖normalPart u v y‖^2 - offGain ρ^2*‖normalPart u v w‖^2| ≤
      K*(K+2*|offGain ρ|)*‖w‖^4 := by
  let p := normalPart u v
  let a := offGain ρ
  have hd : ‖p y - a • p w‖ ≤ K*‖w‖^3 := by
    have hh := (normal_bound u v hu hv ho _).trans hy
    rw [map_sub,normal_linear _ _ hu hv ho] at hh
    exact hh
  have h0 : ‖a • p w‖ ≤ |a| * ‖w‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (normal_bound _ _ hu hv ho w) (abs_nonneg _)
  have h1 : ‖p y‖+‖a • p w‖ ≤ (K+2*|a|)*‖w‖ := by
    have h3 : ‖w‖^3 ≤ ‖w‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg w) hw (show 1 ≤ 3 by decide)
    linarith [norm_le_norm_sub_add (p y) (a • p w),mul_le_mul_of_nonneg_left h3 hk]
  have h2 : offGain ρ^2*‖normalPart u v w‖^2 = ‖a • p w‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [h2,sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖normalPart u v y‖ + ‖a • p w‖)]
  apply (mul_le_mul h1 ((abs_norm_sub_norm_le _ _).trans hd) (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by unfold a; ring)

end Projection


theorem teacher_change (u v : E) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫_ℝ = 0)
    (ρ : ℝ) (w : E) (b : Bool) :
    |⟪v,popStep u v ρ w b⟫_ℝ - teacherGain ρ*⟪v,w⟫_ℝ -
      cubic (if b then 1 else 0) (‖w‖^2) ⟪u,w⟫_ℝ ⟪v,w⟫_ℝ| ≤
      4*|popConstant (if b then u else 0)| *‖w‖^5 := by
  let g := if b then u else 0
  have hvo : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,ho]
  have he : ⟪v,popStep u v ρ w b⟫_ℝ - teacherGain ρ*⟪v,w⟫_ℝ -
      cubic (if b then 1 else 0) (‖w‖^2) ⟪u,w⟫_ℝ ⟪v,w⟫_ℝ =
      -2*⟪v,gradient (popError g v) w⟫_ℝ := by
    rw [pop_step_eq _ _ _ hv]
    cases b <;> simp only [g,linPart,cubicPart,cubic,teacherGain,offGain,inner_sub_right,
      inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,hv,hvo,
      inner_zero_left,inner_zero_right,ite_true,Bool.false_eq_true,ite_false] <;> ring
  rw [he,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := abs_real_inner_le_norm v (gradient (popError g v) w)
  rw [hv,one_mul] at hh
  change _ ≤ 4*|popConstant g| *‖w‖^5
  linarith [pop_fifth g v w,mul_le_mul_of_nonneg_right (le_abs_self (popConstant g))
    (pow_nonneg (norm_nonneg w) 5)]

theorem population_bounds (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u,v⟫_ℝ = 0) (ρ : ℝ) :
    remainderBounds (innerSL ℝ u) (innerSL ℝ v) (fun w => ‖normalPart u v w‖^2)
      (popStep u v ρ) (offGain ρ+2*tau teacherLaw) (offGain ρ) (teacherGain ρ) := by
  let K := 2+4*(|popConstant u|+|popConstant (0:E)|)
  let L := K*(K+2*|offGain ρ|)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨max K L,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖(0:E)‖ < 1 by simp))] with w hw
  intro b
  let g := if b then u else 0
  have hK : 2+4*|popConstant g| ≤ K := by
    unfold K g
    split <;> linarith [abs_nonneg (popConstant u),abs_nonneg (popConstant (0:E))]
  have h : ‖popStep u v ρ w b - linPart g v ρ w‖ ≤ K*‖w‖^3 :=
    (pop_step_bound u v ρ hu hv w (le_of_lt hw) b).trans
      (mul_le_mul_of_nonneg_right hK (by positivity))
  refine ⟨?_,?_,?_⟩
  · have H := abs_real_inner_le_norm u (popStep u v ρ w b - linPart g v ρ w)
    rw [hu,one_mul,inner_sub_right] at H
    have he : ⟪u,linPart g v ρ w⟫_ℝ =
        (if b then offGain ρ + 2*tau teacherLaw else offGain ρ)*⟪u,w⟫_ℝ := by
      cases b <;> simp only [linPart,g,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,
        ho,hu,inner_zero_left,inner_zero_right,ite_true,Bool.false_eq_true,ite_false] <;> ring
    rw [he] at H
    exact (H.trans h).trans (mul_le_mul_of_nonneg_right (le_max_left K L) (by positivity))
  · exact (teacher_change u v hv ho ρ w b).trans (mul_le_mul_of_nonneg_right
      (le_trans (show 4*|popConstant g| ≤ K by linarith) (le_max_left K L)) (by positivity))
  · exact (normal_change u v hu hv ho ρ w _ (le_of_lt hw) b hk h).trans
      (mul_le_mul_of_nonneg_right (le_max_right K L) (by positivity))


/-- Theorem 2.2 for every penalty in the enlarged range. -/
theorem local_order (u v w : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫_ℝ = 0)
    (hm : ⟪u,w⟫_ℝ ≠ 0) (hc : ⟪v,w⟫_ℝ ≠ 0)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (hr : ρ < 27/800) (T : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : List Bool, s.length = T → s ≠ sortedGates s →
      |⟪v,s.foldl (popStep u v ρ) (ε • w)⟫_ℝ| <
      |⟪v,(sortedGates s).foldl (popStep u v ρ) (ε • w)⟫_ℝ| := by
  obtain ⟨ht,hb⟩ := teacher_moments
  refine order_from_bounds (innerSL ℝ u).toLinearMap (innerSL ℝ v).toLinearMap w
    (normal_decomp u v hu hv ho) (population_bounds u v hu hv ho ρ) ?_ ?_ ?_ hm hc T
  · unfold offGain
    linarith
  · unfold offGain
    linarith
  · apply mul_pos
    · unfold teacherGain
      linarith
    · have ha : 1 < offGain ρ + 2*tau teacherLaw := by unfold offGain; linarith
      rcases le_or_gt (offGain ρ) 1 with h|h
      · have hh : 0 < offGain ρ := by unfold offGain; linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr h) hh.le]
      · have hp : 0 < (offGain ρ+2*tau teacherLaw-1-8*(offGain ρ-1))*
            (offGain ρ+2*tau teacherLaw+1) :=
          mul_pos (by unfold offGain; linarith) (by linarith)
        nlinarith [mul_pos (sub_pos.mpr h) (show 0 < tau teacherLaw by linarith)]

theorem local_order_alpha (u v w : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u,v⟫_ℝ = 0) (hm : ⟪u,w⟫_ℝ ≠ 0) (hc : ⟪v,w⟫_ℝ ≠ 0)
    (α : ℝ) (ha : 8/27 < α) (T : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : List Bool, s.length = T → s ≠ sortedGates s →
      |⟪v,s.foldl (popStep u v (0.01/α)) (ε • w)⟫_ℝ| <
      |⟪v,(sortedGates s).foldl (popStep u v (0.01/α)) (ε • w)⟫_ℝ| := by
  have hp : 0 < α := by linarith
  exact local_order u v w hu hv ho hm hc _ (by positivity) ((div_lt_iff₀ hp).mpr (by linarith)) T

theorem linear_tie (u v w : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫_ℝ = 0)
    (ρ : ℝ) (s : List Bool) :
    Tendsto (fun ε : ℝ => ⟪v,s.foldl (popStep u v ρ) (ε • w)⟫_ℝ / ε) (𝓝[>] 0)
      (𝓝 (teacherGain ρ ^ s.length * ⟪v,w⟫_ℝ)) := by
  have h := schedule_jet (bounds_propagate (normal_decomp u v hu hv ho)
    (population_bounds u v hu hv ho ρ)) (initial_jet (innerSL ℝ u).toLinearMap
      (innerSL ℝ v).toLinearMap w (normal_decomp u v hu hv ho)) s
  have H := h.teacher
  rw [jet_teacher] at H
  exact H

end
end GaussianComparison.Attention.Shortcut
