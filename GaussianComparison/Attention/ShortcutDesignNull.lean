import GaussianComparison.Attention.ShortcutAnalyticNull
import GaussianComparison.Attention.ShortcutIntegrability

/-! Paper VII. Analytic tests for products of Gaussian token pairs. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace
noncomputable section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace V] [MeasurableSpace W]

def OriginTest (μ : Measure V) : Prop :=
  ∀ f : V → ℝ, ContDiff ℝ ⊤ f → f 0 ≠ 0 → ∀ᵐ x ∂μ, f x ≠ 0

theorem origin_map {μ : Measure V} {ν : Measure W} [BorelSpace W]
    (h : OriginTest μ) {F : V → W} (hm : MeasurePreserving F μ ν)
    (hf : ContDiff ℝ ⊤ F) (hz : F 0 = 0) : OriginTest ν := by
  intro g hg h0
  rw [← hm.map_eq,ae_map_iff hm.measurable.aemeasurable
    (isOpen_ne_fun hg.continuous continuous_const).measurableSet]
  exact h _ (hg.comp hf) (by simpa [hz] using h0)

theorem origin_prod [BorelSpace V] [BorelSpace W] [SecondCountableTopology V]
    [SecondCountableTopology W] {μ : Measure V} {ν : Measure W} [SFinite ν]
    (h : OriginTest μ) (k : OriginTest ν) : OriginTest (μ.prod ν) := by
  intro f hf h0
  apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun hf.continuous continuous_const).measurableSet).mpr
  filter_upwards [h (fun x => f (x,0)) (hf.comp (contDiff_id.prodMk contDiff_const)) h0] with x hx
  exact k _ (hf.comp (contDiff_const.prodMk contDiff_id)) hx

theorem origin_pi [BorelSpace V] [SecondCountableTopology V]
    {μ : Measure V} [IsProbabilityMeasure μ] (h : OriginTest μ) (n : ℕ) :
    OriginTest (Measure.pi (fun _ : Fin n => μ)) := by
  induction n with
  | zero =>
    intro f _ hf
    exact ae_of_all _ fun x => by rwa [Subsingleton.elim x 0]
  | succ n ih =>
    have hm := MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0)
    apply origin_map (origin_prod h ih) hm
    · rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      apply contDiff_pi.mpr
      intro i
      refine Fin.succAboveCases 0 ?_ ?_ i
      · simp [Fin.insertNthEquiv,contDiff_fst]
      · intro j
        simp [Fin.insertNthEquiv]
        fun_prop
    · rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      ext i
      refine Fin.succAboveCases 0 ?_ ?_ i <;> simp [Fin.insertNthEquiv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem origin_standard : OriginTest (stdGaussian E) := by
  have h : OriginTest (gaussianReal 0 1) := fun f hf h0 =>
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (analytic_line_null hf.analyticOnNhd h0)
  unfold stdGaussian
  apply origin_map (origin_pi h _) (MeasurePreserving.mk (by fun_prop) rfl)
  · fun_prop
  · simp

theorem origin_sample (n : ℕ) : OriginTest (sampleLaw (tokenLaw E) n) :=
  origin_pi (origin_prod origin_standard origin_standard) n

variable {n : ℕ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[local fun_prop] private theorem analytic_inner {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : F → E} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun z => ⟪f z,g z⟫_ℝ) := ContDiff.inner ℝ hf hg

def sampleDesign (v : E) (d : ℝ) (X : Fin n → E × E) := fun i => gaussianExample v d (X i)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem analytic_design_grad (v u : E) (d ρ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (fun X : Fin n → E × E =>
      empGrad (sampleDesign v d X) ρ u)) := by
  unfold Function.uncurry empGrad Example.grad rowGrad score residual logit Example.p
    sampleDesign gaussianExample targetField teacherField teacherLogit deviationAt
  simp only [← real_inner_self_eq_norm_sq,Real.sigmoid_def,sym_apply,Prod.swap]
  fun_prop (disch := intros; positivity)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem analytic_design_hessian (v u : E) (d ρ : ℝ) :
    ContDiff ℝ ⊤ (fun X : Fin n → E × E =>
      empHess (sampleDesign v d X) ρ u) := by
  have he := (analytic_design_grad (n := n) v u d ρ).fderiv
    (show ContDiff ℝ ⊤ (fun _ : Fin n → E × E => (0:E)) from contDiff_const) le_top
  simp only [(empirical_hessian _ _ _).fderiv] at he
  exact he

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem design_hessian_zero (v u : E) (d ρ : ℝ) :
    empHess (sampleDesign v d (0 : Fin n → E × E)) ρ u = ρ • ContinuousLinearMap.id ℝ E := by
  simp [empHess,sampleDesign,Example.hess,gaussianExample]

theorem origin_affine_det (v u : E) (d ρ a b : ℝ) (h : a+b*ρ ≠ 0) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n,
      (a • ContinuousLinearMap.id ℝ E + b • empHess (sampleDesign v d X) ρ u).det ≠ 0 := by
  apply origin_sample n
  · apply analytic_det
    have ha := analytic_design_hessian (n := n) v u d ρ
    fun_prop
  · rw [design_hessian_zero,smul_smul,← add_smul]
    change LinearMap.det ((a+b*ρ) • (LinearMap.id : E →ₗ[ℝ] E)) ≠ 0
    simp [LinearMap.det_smul,h]

theorem origin_jacobian (v u : E) (d ρ : ℝ) (h : 1-2*ρ ≠ 0) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n,
      (fderiv ℝ (update (sampleDesign v d X) ρ u) 0).det ≠ 0 := by
  filter_upwards [origin_affine_det (n := n) v u d ρ 1 (-2) (by intro ha; apply h; linarith)] with X hx
  rw [(update_deriv _ _ _).fderiv]
  simpa [linearStep,sub_eq_add_neg] using hx

omit [MeasurableSpace E] [BorelSpace E] in
theorem no_kernel_det (A : E →L[ℝ] E) (h : A.det ≠ 0) {v : E} (hv : A v = 0) :
    v = 0 := by
  let e := A.toContinuousLinearEquivOfDetNeZero h
  apply e.injective
  rw [map_zero]
  exact hv

theorem origin_hessian (v u : E) (d ρ : ℝ) (h₀ : ρ ≠ 0) (h₁ : ρ ≠ 1) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, ∀ y,
      (fderiv ℝ (empGrad (sampleDesign v d X) ρ u) 0 y = 0 ∨
       fderiv ℝ (empGrad (sampleDesign v d X) ρ u) 0 y = y) → y = 0 := by
  filter_upwards [origin_affine_det (n := n) v u d ρ 0 1 (by simpa using h₀),
    origin_affine_det (n := n) v u d ρ (-1) 1 (by intro hh; apply h₁; linarith)] with X hx hy
  rw [(empirical_hessian _ _ _).fderiv]
  intro y h
  rcases h with h|h
  · exact no_kernel_det _ hx (by simp [h])
  · exact no_kernel_det _ hy (by simp [h])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem design_teacher (v : E) {d : ℝ} (hd : 0 ≤ d) (X : Fin n → E × E) (i : Fin n) :
    teacherPair (sampleDesign v d X i) := by
  refine ⟨?_,field v (X i).1,field v (X i).2,rfl,rfl⟩
  unfold sampleDesign gaussianExample
  dsimp
  positivity

def AwayRegular {ι : Type*} [Fintype ι] (X : ι → Example E) (ρ : ℝ) (u : E) : Prop :=
  ∀ w, w ≠ 0 → update X ρ u w = w → ∀ y,
    (fderiv ℝ (empGrad X ρ u) w y = 0 ∨ fderiv ℝ (empGrad X ρ u) w y = y) → y = 0

theorem origin_reduction (v : E) (u : Bool → E) (d ρ : ℝ)
    (h₀ : ρ ≠ 0) (h₁ : ρ ≠ 1) (hj : 1-2*ρ ≠ 0) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, ∀ b,
      (fderiv ℝ (update (sampleDesign v d X) ρ (u b)) 0).det ≠ 0 ∧
      (AwayRegular (sampleDesign v d X) ρ (u b) → RegularGate (sampleDesign v d X) ρ (u b)) := by
  apply ae_all_iff.mpr
  intro b
  filter_upwards [origin_hessian (n := n) v (u b) d ρ h₀ h₁,
    origin_jacobian (n := n) v (u b) d ρ hj] with X hh he
  refine ⟨he,fun ha w hw => ?_⟩
  by_cases hz : w = 0
  · exact hz.symm ▸ hh
  · exact ha w hz hw

def GateConclusions {ι : Type*} [Fintype ι] (μ : Measure E)
    (X : ι → Example E) (ρ : ℝ) (u : Bool → E) : Prop :=
  (∀ b, let D := update X ρ (u b)
        Set.Finite {w | D w = w} ∧
        (∀ w, D w = w → ∀ y, (fderiv ℝ D w y = y ∨ fderiv ℝ D w y = -y) → y = 0) ∧
        (∀ w : ℕ → E, (∀ n, w (n+1) = D (w n)) →
          (entersTrap D w ↔ ∃ z, GateStable D z ∧ Filter.Tendsto w Filter.atTop (nhds z)) ∧
          (entersTrap D w ↔ (⨅ n, captureScore D (w n)) = 0))) ∧
  ∀ᵐ x ∂μ, ∀ (l : List Bool) (b : Bool),
    let y := gatePrefix (fun a => update X ρ (u a)) l x
    let w := fun n : ℕ => (update X ρ (u b))^[n] y
    entersTrap (update X ρ (u b)) w ↔ VanishingSteps w

theorem gaussian_gate_reduction (μ : Measure E) [μ.IsAddHaarMeasure] [μ.InnerRegular]
    (v : E) (u : Bool → E) {d ρ : ℝ} (hd : 0 ≤ d) (hr : 0 < ρ)
    (h₁ : ρ ≠ 1) (hj : 1-2*ρ ≠ 0) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n,
      (∀ b, AwayRegular (sampleDesign v d X) ρ (u b)) →
      GateConclusions μ (sampleDesign v d X) ρ u := by
  filter_upwards [origin_reduction (n := n) v u d ρ hr.ne' h₁ hj] with X hx
  intro ha
  have hh (b : Bool) := (hx b).2 (ha b)
  have ht := design_teacher v hd X
  refine ⟨?_,simultaneous_gate_capture μ ht hr hh (fun b => (hx b).1)⟩
  intro b
  refine ⟨regular_gate_finite ht hr (hh b),?_,fun w hw =>
    ⟨regular_gate_capture (hh b) hw, regular_gate_score ht hr (hh b) hw⟩⟩
  intro w hw y hy
  exact hy.elim (gate_no_plus (hh b) w hw y) (gate_no_minus (hh b) w hw y)

end
end GaussianComparison.Attention.Shortcut
