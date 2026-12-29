import GaussianComparison.Attention.ShortcutRotation

/-! Paper VII, Theorem 6.4. Orthogonal invariance of the exact off-gate derivative. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ}

abbrev TrainingPairs (E : Type*) (n : ℕ) := Fin n → E × E

def offData (v : E) (d : ℝ) (X : TrainingPairs E n) := gaussianExample v d ∘ X

def offOperator (v : E) (d ρ : ℝ) (X : TrainingPairs E n) :=
  (linearStep (offData v d X) ρ 0).toLinearMap

def offRow (v : E) (d : ℝ) (x : E × E) (w : E) :=
  let a := gaussianExample v d x
  a.k • (⟪a.p,w⟫_ℝ • a.weighted + ⟪a.weighted,w⟫_ℝ • a.p)

theorem off_apply (v : E) (d ρ : ℝ) (X : TrainingPairs E n) (w : E) :
    offOperator v d ρ X w =
      w - (2:ℝ) • (ρ • w - (1/4:ℝ) • ((n:ℝ)⁻¹ • ∑ i, offRow v d (X i) w)) := by
  simp [offOperator,linearStep,hess_zero,offData,
    sym_apply,offRow]

theorem off_symmetric (v : E) (d ρ : ℝ) (X : TrainingPairs E n) :
    (offOperator v d ρ X).IsSymmetric := by
  intro x y
  have he (z : E × E) : ⟪offRow v d z x,y⟫_ℝ = ⟪x,offRow v d z y⟫_ℝ := by
    simp only [offRow,real_inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
      real_inner_comm x]
    ring
  simp only [off_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    inner_smul_right,sum_inner,inner_sum,he]

theorem off_derivative (v : E) (d ρ : ℝ) (X : TrainingPairs E n) :
    (fderiv ℝ (update (offData v d X) ρ 0) 0).toLinearMap = offOperator v d ρ X := by
  rw [(update_deriv _ _ _).fderiv]
  rfl

theorem off_rotate (R : E ≃ₗᵢ[ℝ] E) (v : E) (d ρ : ℝ) (X : TrainingPairs E n) (w : E) :
    offOperator (R v) d ρ (fun i => Prod.map R R (X i)) (R w) =
      R (offOperator v d ρ X w) := by
  have he (z : E × E) : offRow (R v) d (Prod.map R R z) (R w) = R (offRow v d z w) := by
    simp only [offRow,Example.p,Example.weighted,gaussianExample,targetField,field,
      innerSL_apply_apply,Prod.map_fst,Prod.map_snd,Prod.fst_swap,Prod.snd_swap,
      ← R.map_smul,← R.map_sub,← R.map_add,R.norm_map,R.inner_map_map]
  simp only [off_apply,map_sub,map_smul,map_sum,he]


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem off_measurable (v : E) (d ρ : ℝ) (w : E) :
    Measurable (fun X : TrainingPairs E n => offOperator v d ρ X w) := by
  apply Continuous.measurable
  simp only [off_apply,offRow,Example.p,Example.weighted,gaussianExample,targetField,
    teacherField,deviationAt,teacherLogit]
  fun_prop

theorem training_rotate (R : E ≃ₗᵢ[ℝ] E) (n : ℕ) :
    MeasurePreserving (fun (X : TrainingPairs E n) i => Prod.map R R (X i))
      (sampleLaw (tokenLaw E) n) (sampleLaw (tokenLaw E) n) := by
  have h : MeasurePreserving R (stdGaussian E) (stdGaussian E) :=
    ⟨R.continuous.measurable,stdGaussian_map R⟩
  have hp : MeasurePreserving (Prod.map R R) (tokenLaw E) (tokenLaw E) := h.prod h
  refine ⟨by fun_prop,?_⟩
  rw [sampleLaw,Measure.pi_map_pi (f := fun _ => Prod.map R R)
    (fun _ => hp.measurable.aemeasurable)]
  simp only [hp.map_eq]

theorem off_law (v : E) (d ρ : ℝ) (n : ℕ) :
    OperatorLaw (sampleLaw (tokenLaw E) n) v (offOperator v d ρ) := by
  intro R hv
  refine ⟨_,training_rotate R n,fun X w => ?_⟩
  simpa only [hv] using off_rotate R v d ρ X w

def offProjection (v : E) (d ρ s : ℝ) (X : TrainingPairs E n) :=
  highPart (off_symmetric v d ρ X) s

theorem gaussian_overlap (n : ℕ) (d ρ s : ℝ) {v u : E} (hv : ‖v‖ = 1) (hu : ⟪v,u⟫_ℝ = 0) :
    ((finrank ℝ E : ℝ)-1)*(∫ X, ⟪u,offProjection v d ρ s X v⟫_ℝ^2
      ∂sampleLaw (tokenLaw E) n) ≤ ‖u‖^2/4 :=
  high_overlap (off_symmetric v d ρ) (off_measurable v d ρ) (off_law v d ρ n) s hv hu

theorem gaussian_initial_failure (n : ℕ) (d ρ s : ℝ) {v u : E} (hv : ‖v‖ = 1)
    (hu : ⟪v,u⟫_ℝ = 0) {c a ε : ℝ} (hc : 0 < c) (ha : 0 < a) (he : 0 ≤ ε)
    (hd : 1 < (finrank ℝ E : ℝ)) :
    (sampleLaw (tokenLaw E) n).real {X | a ≤ ‖offProjection v d ρ s X v‖ ∧
      ‖offProjection v d ρ s X (ε • (c • v + u))‖ < (c*a^2/2)*ε} ≤
      ‖u‖^2 / (((finrank ℝ E:ℝ)-1)*c^2*a^4) :=
  initial_failure (off_symmetric v d ρ) (off_measurable v d ρ) (off_law v d ρ n)
    s hv hu hc ha he hd

end
end GaussianComparison.Attention.Shortcut
