import GaussianComparison.Attention.ShortcutSelection

/-! Paper VII, Section 5. Recover attraction from scalar transverse tests. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v a z : E} {ρ M N S q : ℝ} {J : E →L[ℝ] E}

theorem attracts_of_deriv {F : E → E} (hf : F z = z) (hd : HasFDerivAt F J z)
    (hp : 0 ≤ q) (hq : q < 1) (hs : ∀ x, ‖J x‖ ≤ q*‖x‖) : attracts F z := by
  obtain ⟨c,hc,hc'⟩ := exists_between hq
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hd
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hd (sub_pos.mpr hc))
  refine ⟨r,c,hr,hp.trans hc.le,hc',fun x hx => ?_⟩
  have he : ‖F x-F z-J (x-z)‖ ≤ (c-q)*‖x-z‖ := hb hx
  rw [hf] at he
  rw [dist_eq_norm,dist_eq_norm]
  exact (norm_le_norm_sub_add _ (J (x-z))).trans
    ((add_le_add he (hs _)).trans (le_of_eq (by ring)))

theorem diagonal_bound (h : Axes u v) {A C : ℝ}
    (hu : J u = A • u) (hv : J v = C • v)
    (hr : ∀ w, ⟪u,w⟫_ℝ = 0 → ⟪v,w⟫_ℝ = 0 →
      ∃ B : ℝ, J w = B • w ∧ |B| ≤ q)
    (ha : |A| ≤ q) (hc : |C| ≤ q) (w : E) : ‖J w‖ ≤ q*‖w‖ := by
  let r := normalPart u v w
  have hvo : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
  have hru : ⟪u,r⟫_ℝ = 0 := by
    simp [r,normal_apply,inner_sub_right,inner_smul_right,h.unitU,h.orth]
  have hrv : ⟪v,r⟫_ℝ = 0 := by
    simp [r,normal_apply,inner_sub_right,inner_smul_right,h.unitV,hvo]
  obtain ⟨B,hb,hB⟩ := hr r hru hrv
  have he : J w = (A*⟪u,w⟫_ℝ) • u + (C*⟪v,w⟫_ℝ) • v + B • r := by
    have eq : w = ⟪u,w⟫_ℝ • u + ⟪v,w⟫_ℝ • v + r := by unfold r; rw [normal_apply]; abel
    calc
      J w = J (⟪u,w⟫_ℝ • u + ⟪v,w⟫_ℝ • v + r) := congrArg J eq
      _ = _ := by rw [map_add,map_add,map_smul,map_smul,hu,hv,hb]; module
  have h1 : ⟪u,J w⟫_ℝ = A*⟪u,w⟫_ℝ := by
    rw [he]; simp [inner_add_right,inner_smul_right,h.unitU,h.orth,hru]
  have h2 : ⟪v,J w⟫_ℝ = C*⟪v,w⟫_ℝ := by
    rw [he]; simp [inner_add_right,inner_smul_right,h.unitV,hvo,hrv]
  have h3 : normalPart u v (J w) = B • r := by
    rw [normal_apply,h1,h2,he]
    abel
  have hp := (abs_nonneg A).trans ha
  apply le_of_sq_le_sq _ (by positivity)
  rw [normal_decomp u v h.unitU h.unitV h.orth (J w),h1,h2,h3,norm_smul,Real.norm_eq_abs,
    mul_pow,mul_pow,mul_pow,mul_pow,normal_decomp u v h.unitU h.unitV h.orth w,
    mul_add,mul_add]
  have bound {x : ℝ} (hx : |x| ≤ q) : x^2 ≤ q^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (bound ha) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (bound hc) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_right (bound hB) (sq_nonneg _))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def jacobian (u v : E) (ρ : ℝ) (b : Bool) (z : E) := popJac (positionGate u b) v ρ z

theorem transverse_eigen (ha : ‖a‖ = 1) (hu : u = a ∨ ⟪a,u⟫_ℝ = 0)
    (hv : v = a ∨ ⟪a,v⟫_ℝ = 0) (hn : ‖v‖ = 1) (hz : ⟪a,z⟫_ℝ = 0)
    (ρ : ℝ) (b : Bool) :
    jacobian u v ρ b z a = ⟪a,jacobian u v ρ b z a⟫_ℝ • a := by
  let F := logisticMap u v ρ b
  let J := jacobian u v ρ b z
  let K := Submodule.span ℝ ({a} : Set E)
  let R := Kᗮ.reflection
  have he (x : E) (hx : x = a ∨ ⟪a,x⟫_ℝ = 0) : R x = x ∨ R x = -x := by
    rcases hx with hx|hx
    · rw [hx]
      exact .inr (Submodule.reflection_orthogonalComplement_singleton_eq_neg _)
    · exact .inl (Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx))
  have hr : R z = z := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz)
  have ht : R a = -a := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have hd : HasFDerivAt F J z := logisticMap_deriv _ _ _ _ _
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hl : HasFDerivAt R L z := L.hasFDerivAt
  have hl' : HasFDerivAt R L (F z) := L.hasFDerivAt
  have hd' : HasFDerivAt F J (R z) := by rwa [hr]
  have hf : F ∘ R = R ∘ F := funext fun w => popStep_rotate R (he u hu) (he v hv) hn ρ w b
  have h1 := hd'.comp z hl
  rw [hf] at h1
  have eq : J (R a) = R (J a) := DFunLike.congr_fun (h1.unique (hl'.comp z hd)) a
  rw [ht,map_neg] at eq
  unfold R K at eq
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,ha] at eq
  simp only [RCLike.ofReal_one,one_pow,div_one,neg_inj,two_smul] at eq
  change J a = ⟪a,J a⟫_ℝ • a
  have e : (2:ℝ) • J a = (2:ℝ) • (⟪a,J a⟫_ℝ • a) := by
    rw [two_smul,two_smul]
    exact (eq_sub_iff_add_eq.mp eq)
  exact smul_right_injective E (by norm_num : (2:ℝ) ≠ 0) e


omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem axial_eigen {B : ℝ → ℝ} {Q s l r t : ℝ}
    (h : AxisSolution B (2*ρ) Q s l r t) {F : E → E} (a : E)
    (hf : ∀ z : ℝ, F (z • a) = axisStep B (2*ρ) z • a)
    (hd : HasFDerivAt F J (t • a)) :
    ∃ A : ℝ, J a = A • a ∧ |A| < 1 := by
  have hm := h.bounds.multiplier h.positive h.within h.root
  have ht := (h.bounds.step_deriv h.within).differentiableAt.hasDerivAt
  have hl : HasDerivAt (fun x : ℝ => x • a) a t := by
    simpa using (hasDerivAt_id' t).smul_const a
  have he := hd.comp_hasDerivAt t hl
  have eq : F ∘ (fun x : ℝ => x • a) = fun x => axisStep B (2*ρ) x • a := funext hf
  rw [eq] at he
  exact ⟨_,he.unique (ht.smul_const a),by rw [abs_of_pos hm.1]; exact hm.2⟩

def transverseChecks (J : E →L[ℝ] E) (u v : E) (q : ℝ) :=
  ∀ a : E, ‖a‖ = 1 → ⟪a,u⟫_ℝ = 0 → ⟪a,v⟫_ℝ = 0 → |⟪a,J a⟫_ℝ| ≤ q

theorem residual_eigen (h : Axes u v) {b : Bool} (hq : 0 ≤ q)
    (hz : ∀ a, ⟪a,u⟫_ℝ = 0 → ⟪a,v⟫_ℝ = 0 → ⟪a,z⟫_ℝ = 0)
    (ht : transverseChecks (jacobian u v ρ b z) u v q) :
    ∀ w, ⟪u,w⟫_ℝ = 0 → ⟪v,w⟫_ℝ = 0 →
      ∃ B : ℝ, jacobian u v ρ b z w = B • w ∧ |B| ≤ q := by
  intro w hu hv
  by_cases hw : w = 0
  · exact ⟨0,by simp [hw],by simpa⟩
  let a := ‖w‖⁻¹ • w
  have hp := norm_ne_zero_iff.mpr hw
  have ha : ‖a‖ = 1 := by simp [a,norm_smul,hp]
  have au : ⟪a,u⟫_ℝ = 0 := by rw [real_inner_comm]; simp [a,inner_smul_right,hu]
  have av : ⟪a,v⟫_ℝ = 0 := by rw [real_inner_comm]; simp [a,inner_smul_right,hv]
  have he := transverse_eigen ha (.inr au) (.inr av) h.unitV (hz a au av) ρ b
  refine ⟨_,?_,ht a ha au av⟩
  calc
    _ = jacobian u v ρ b z (‖w‖ • a) := by unfold a; rw [smul_inv_smul₀ hp]
    _ = ‖w‖ • (⟪a,jacobian u v ρ b z a⟫_ℝ • a) := (map_smul _ _ _).trans (congrArg (fun x => ‖w‖ • x) he)
    _ = _ := by rw [smul_comm]; unfold a; rw [smul_inv_smul₀ hp]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem diagonal_attraction (h : Axes u v) {F : E → E}
    (hf : F z = z) (hd : HasFDerivAt F J z)
    (hu : ∃ A : ℝ, J u = A • u ∧ |A| < 1) (hv : ∃ C : ℝ, J v = C • v ∧ |C| < 1)
    (hq : q < 1)
    (hr : ∀ w, ⟪u,w⟫_ℝ = 0 → ⟪v,w⟫_ℝ = 0 →
      ∃ B : ℝ, J w = B • w ∧ |B| ≤ q) : attracts F z := by
  obtain ⟨A,ha,ha'⟩ := hu
  obtain ⟨C,hc,hc'⟩ := hv
  apply attracts_of_deriv hf hd (le_trans (abs_nonneg A) (le_max_left _ _))
    (max_lt ha' (max_lt hc' hq))
  apply diagonal_bound h ha hc _ (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  intro w h1 h2
  obtain ⟨B,he,hb⟩ := hr w h1 h2
  exact ⟨B,he,(hb.trans (le_max_right _ _)).trans (le_max_right _ _)⟩


structure Transverse (u v : E) (ρ M S : ℝ) : Prop where
  position : |⟪v,jacobian u v ρ true (M • u) v⟫_ℝ| < 1
  semantic : ∀ b : Bool, |⟪u,jacobian u v ρ b (S • v) u⟫_ℝ| < 1
  residualM : ∃ q, 0 ≤ q ∧ q < 1 ∧ transverseChecks (jacobian u v ρ true (M • u)) u v q
  residualS : ∀ b : Bool, ∃ q, 0 ≤ q ∧ q < 1 ∧ transverseChecks (jacobian u v ρ b (S • v)) u v q

theorem Transverse.basins (ht : Transverse u v ρ M S) (h : Axes u v)
    (ho : GainOrder ρ) (hs : LogisticAxes (2*ρ) M N S) : BasinData u v ρ M N S := by
  have hv : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
  have H (b : Bool) (w : E) :
      HasFDerivAt (logisticMap u v ρ b) (jacobian u v ρ b w) w :=
    logisticMap_deriv _ _ _ _ _
  obtain ⟨pos,_,sem⟩ := hs.limits h
  have attrS (b : Bool) : attracts (logisticMap u v ρ b) (S • v) := by
    obtain ⟨q,hq,hq',hc⟩ := ht.residualS b
    refine diagonal_attraction h (sem b).1 (H b _) ⟨_,?_,ht.semantic b⟩
      (axial_eigen hs.sem v (fun z => popStep_semantic h ρ z b) (H b _)) hq'
      (residual_eigen h hq ?_ hc)
    · exact transverse_eigen h.unitU (.inl rfl) (.inr h.orth) h.unitV
        (by simp [inner_smul_right,h.orth]) ρ b
    · intro a _ ha
      simp [inner_smul_right,ha]
  refine ⟨h,ho,hs,?_,attrS true,attrS false⟩
  obtain ⟨q,hq,hq',hc⟩ := ht.residualM
  refine diagonal_attraction h pos.1 (H true _)
    (axial_eigen hs.pos u (fun z => popStep_position h ρ z true) (H true _))
    ⟨_,?_,ht.position⟩ hq' (residual_eigen h hq ?_ hc)
  · exact transverse_eigen h.unitV (.inr hv) (.inl rfl) h.unitV
      (by simp [inner_smul_right,hv]) ρ true
  · intro a ha _
    simp [inner_smul_right,ha]


/-- The axial enclosures suffice for the ordering, without the fine
quadrature intervals for tau and beta in Appendix A. -/
theorem LogisticChecks.gains (h : LogisticChecks) (hρ : 2*ρ ∈ Set.Icc (0.005:ℝ) 0.01) :
    GainOrder ρ := by
  obtain ⟨m,n,t,hx⟩ := h.roots hρ
  have ho := hx.off.bounds.secant (x := 0) (y := 0.119890)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  have hs := hx.sem.bounds.secant (x := 0) (y := 0.575786)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  have hn := h.N.left
  have ht := h.S.left
  unfold offAxisGain at ho
  unfold semGain at hs
  rw [shiftedAxis_origin] at ho
  rw [semanticAxis_origin] at hs
  obtain ⟨hl,hu⟩ := hρ
  obtain ⟨tu,bu⟩ := teacher_upper
  have tl := teacher_moments.1
  constructor <;> simp only [positionGain,offGain,teacherGain,ite_true] <;>
    linarith only [ho,hs,hn,ht,hl,hu,tu,bu,tl]

theorem logistic_reduction (h : Axes u v) {α : ℝ} (ha : α ∈ Set.Icc (2:ℝ) 4)
    (hc : LogisticChecks)
    (ht : ∀ m s : ℝ, 0 < m → 0 < s →
      m^2 ∈ Set.Ioo (0.077687:ℝ) 0.080550 → s^2 ∈ Set.Ioo (0.575786:ℝ) 0.693856 →
      posGain (m^2) = 2*(0.01/α) → semGain (s^2) = 2*(0.01/α) →
      Transverse u v (0.01/α) m s) :
    ∃ M N S : ℝ, BasinData u v (0.01/α) M N S := by
  have hp : 0 < α := by linarith [ha.1]
  have hd : 2*(0.01/α) ∈ Set.Icc (0.005:ℝ) 0.01 := by
    rw [← mul_div_assoc]
    exact ⟨(le_div_iff₀ hp).mpr (by linarith [ha.2]),(div_le_iff₀ hp).mpr (by linarith [ha.1])⟩
  obtain ⟨M,N,S,hx⟩ := hc.roots hd
  exact ⟨M,N,S,(ht M S hx.pos.positive hx.sem.positive hx.pos.bracket hx.sem.bracket
    hx.pos.root hx.sem.root).basins h (hc.gains hd) hx⟩


def transverseIntegrand (g v w a : E) (p : E × E) :=
  let X := shiftedToken g p
  let Y := shiftedDiff g p
  let l := logit X Y w
  let T := 1/2+targetField v p
  let W := (⟪X,w⟫_ℝ * ⟪Y,a⟫_ℝ + ⟪Y,w⟫_ℝ * ⟪X,a⟫_ℝ)^2
  let Z := 2 * ⟪X,a⟫_ℝ * ⟪Y,a⟫_ℝ
  logisticSlope T l * W + logisticFactor T l * Z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem transverse_row (g v w a : E) (p : E × E) :
    ⟪a,tokenHess g v w p a⟫_ℝ = 2 * transverseIntegrand g v w a p := by
  simp only [tokenHess,rowHessian,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    sym_apply,innerSL_apply_apply,inner_add_right,inner_smul_right,
    real_inner_comm a,scoreD,score,residual,
    transverseIntegrand,logisticFactor]
  ring

open MeasureTheory in
theorem transverse_integral (u v w a : E) (ha : ‖a‖ = 1) (ρ : ℝ) (b : Bool) :
    let g := positionGate u b
    Integrable (transverseIntegrand g v w a) (tokenLaw E) ∧
    ⟪a,jacobian u v ρ b w a⟫_ℝ =
      1-2*ρ - 2*(∫ p, transverseIntegrand g v w a p ∂tokenLaw E) := by
  intro g
  let L := (innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ E a)
  have hi := tokenHess_int g v w
  have he : (fun p => L (tokenHess g v w p)) =
      fun p => 2 * transverseIntegrand g v w a p := funext (transverse_row g v w a)
  have hj : Integrable (fun p => L (tokenHess g v w p)) (tokenLaw E) := L.integrable_comp hi
  rw [he] at hj
  have hx := L.integral_comp_comm hi
  rw [he,integral_const_mul] at hx
  refine ⟨?_,?_⟩
  · simpa using hj.div_const 2
  · change ⟪a,popJac g v ρ w a⟫_ℝ = _
    simp only [popJac,sub_apply,smul_apply,ContinuousLinearMap.id_apply,inner_sub_right,
      inner_smul_right,real_inner_self_eq_norm_sq,ha,one_pow,mul_one]
    exact congrArg (fun t : ℝ => 1-2*ρ-t) hx.symm

end
end GaussianComparison.Attention.Shortcut
