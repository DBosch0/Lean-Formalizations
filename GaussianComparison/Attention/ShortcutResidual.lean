import GaussianComparison.Attention.ShortcutFirstMoment

/-! Paper VII, Section 6. Teacher residual under independent replacement of the teacher fields. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

def pairDot (z w : ℝ × ℝ) := z.1*w.1 + z.2*w.2

def blockMul (z w : ℝ × ℝ) : ℝ × ℝ :=
  let a := teacherField z
  let b := teacherField z.swap
  ((2*a*w.1-(a+b)*w.2)/4,(2*b*w.2-(a+b)*w.1)/4)

def blockForm (z w : ℝ × ℝ) := pairDot (blockMul z w) w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def injectField (v : E) (z : ℝ) (x : E) := transversePart v x + (2*z) • v

def injectPair (v : E) (z : ℝ × ℝ) (x : E × E) :=
  (injectField v z.1 x.1,injectField v z.2 x.2)

def injectDesign (v : E) (z : Fin n → ℝ × ℝ) (X : TrainingPairs E n) :=
  fun i => injectPair v (z i) (X i)

def residualSum (z : Fin n → ℝ × ℝ) (X : TrainingPairs E n) :=
  ((2*(n:ℝ))⁻¹) • ∑ i, ((blockMul (z i) (z i)).1 • (X i).1 +
    (blockMul (z i) (z i)).2 • (X i).2)

theorem read_injected {v : E} (hv : ‖v‖ = 1) (z : ℝ × ℝ) (x : E × E) :
    readPair v (injectPair v z x) = z := by
  simp only [readPair,injectPair,injectField,transversePart,field,innerSL_apply_apply,
    real_inner_smul_left,inner_add_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hv]
  ext <;> simp <;> ring

theorem read_injected_orthogonal {v w : E} (hw : ⟪v,w⟫_ℝ = 0) (z : ℝ × ℝ) (x : E × E) :
    readPair w (injectPair v z x) = readPair w x := by
  have hw' : ⟪w,v⟫_ℝ = 0 := by rw [real_inner_comm,hw]
  simp [readPair,injectPair,injectField,transversePart,field,inner_add_right,inner_sub_right,
    real_inner_smul_right,hw']

theorem half_pairing (v w y : E) (d ρ : ℝ) (X : TrainingPairs E n) :
    ⟪y,halfOperator v d ρ X w⟫_ℝ = (1-2*ρ)*⟪y,w⟫_ℝ + (n:ℝ)⁻¹ *
      ∑ i, pairDot (blockMul (readPair v (X i)) (readPair w (X i))) (readPair y (X i)) := by
  have h (i : Fin n) : ⟪y,(1/2:ℝ) • symOp (offData v d X i).p (offData v d X i).weighted w⟫_ℝ =
      2*pairDot (blockMul (readPair v (X i)) (readPair w (X i))) (readPair y (X i)) := by
    simp only [sym_apply,offData,Function.comp_apply,Example.p,Example.weighted,
      gaussianExample,pairDot,blockMul,readPair,targetField,Prod.swap,field,
      innerSL_apply_apply,real_inner_smul_left,real_inner_smul_right,inner_add_right,
      inner_sub_right,inner_sub_left,real_inner_comm (X i).1 w,real_inner_comm (X i).2 w]
    ring
  rw [halfOperator,gramLinear_apply,inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sum]
  simp only [h,← Finset.mul_sum]
  ring

theorem residual_pairing (w : E) (z : Fin n → ℝ × ℝ) (X : TrainingPairs E n) :
    ⟪w,residualSum z X⟫_ℝ = (n:ℝ)⁻¹ *
      ∑ i, pairDot (blockMul (z i) (z i)) (readPair w (X i)) := by
  simp only [residualSum,real_inner_smul_right,inner_sum,inner_add_right,pairDot,
    readPair,field,innerSL_apply_apply,real_inner_smul_left]
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring


theorem transverse_zero {v : E} (hv : ‖v‖ = 1) (x : E) :
    ⟪v,transversePart v x⟫_ℝ = 0 := by
  rw [transversePart,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
  ring

theorem transverse_move (v w x : E) :
    ⟪w,transversePart v x⟫_ℝ = ⟪transversePart v w,x⟫_ℝ := by
  rw [transversePart,transversePart,inner_sub_right,inner_sub_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_comm w v]
  ring

theorem injected_residual {v : E} (hv : ‖v‖ = 1) (d ρ : ℝ) (z : Fin n → ℝ × ℝ)
    (X : TrainingPairs E n) :
    teacherResidual (halfOperator v d ρ (injectDesign v z X)) v =
      transversePart v (residualSum z X) := by
  apply ext_inner_left ℝ
  intro w
  change ⟪w,transversePart v _⟫_ℝ = _
  rw [transverse_move,transverse_move,half_pairing,residual_pairing,
    real_inner_comm v (transversePart v w),transverse_zero hv,mul_zero,zero_add]
  simp only [injectDesign,read_injected hv,read_injected_orthogonal (transverse_zero hv w)]

def residualStats (v : E) (ρ : ℝ) (z : Fin n → ℝ × ℝ) (X : TrainingPairs E n) :=
  let r := transversePart v (residualSum z X)
  (‖r‖^2,(1-2*ρ)*‖r‖^2+(n:ℝ)⁻¹ * ∑ i, blockForm (z i) (readPair r (X i)))

theorem injected_contractions {v : E} (hv : ‖v‖ = 1) (d ρ : ℝ) (z : Fin n → ℝ × ℝ)
    (X : TrainingPairs E n) :
    contractions (halfOperator v d ρ (injectDesign v z X)) v = residualStats v ρ z X := by
  simp only [contractions,injected_residual hv,half_pairing,real_inner_self_eq_norm_sq,
    injectDesign,read_injected hv,read_injected_orthogonal (transverse_zero hv _),
    residualStats,blockForm]


theorem transverse_norm_sq {v : E} (hv : ‖v‖ = 1) (w : E) :
    ‖transversePart v w‖^2 = ‖w‖^2 - ⟪v,w⟫_ℝ^2 := by
  rw [← real_inner_self_eq_norm_sq,transversePart,inner_sub_left,inner_sub_right,
    real_inner_smul_left,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hv,real_inner_comm v w]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem injectField_law {v : E} (hv : ‖v‖ = 1) :
    MeasurePreserving (fun p : ℝ × E => injectField v p.1 p.2)
      (teacherLaw.prod (stdGaussian E)) (stdGaussian E) := by
  have hm : Measurable (fun p : ℝ × E => injectField v p.1 p.2) := by
    unfold injectField transversePart
    fun_prop
  refine ⟨hm,Measure.ext_of_charFun ?_⟩
  funext w
  rw [charFun_apply,integral_map hm.aemeasurable (by fun_prop),charFun_stdGaussian]
  have he (p : ℝ × E) :
      ⟪injectField v p.1 p.2,w⟫_ℝ =
        ⟪p.1,2*⟪v,w⟫_ℝ⟫_ℝ + ⟪p.2,transversePart v w⟫_ℝ := by
    rw [injectField,inner_add_left,real_inner_smul_left,← transverse_move,Real.inner_apply]
    ring
  simp_rw [he,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (↑⟪x,2*⟪v,w⟫_ℝ⟫_ℝ * Complex.I)) (fun y : E => Complex.exp (↑⟪y,transversePart v w⟫_ℝ * Complex.I)),← charFun_apply,← charFun_apply,charFun_gaussianReal,
    charFun_stdGaussian,← Complex.exp_add]
  congr 1
  have ht := congrArg (fun x : ℝ => (x : ℂ)) (transverse_norm_sq hv w)
  norm_num at ht ⊢
  linear_combination -ht/2

theorem regroup_independent {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving (fun p : (A × B) × C × D => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h1 := measurePreserving_prodAssoc a b (c.prod d)
  have h2 := (MeasurePreserving.id a).prod ((measurePreserving_prodAssoc b c d).symm _)
  have h3 := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d))
  have h4 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h5 := (measurePreserving_prodAssoc a c (b.prod d)).symm _
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

theorem injectPair_law {v : E} (hv : ‖v‖ = 1) :
    MeasurePreserving (fun p : (ℝ × ℝ) × E × E => injectPair v p.1 p.2)
      ((pairLaw (1/4)).prod (tokenLaw E)) (tokenLaw E) :=
  ((injectField_law hv).prod (injectField_law hv)).comp
    (regroup_independent teacherLaw teacherLaw (stdGaussian E) (stdGaussian E))


theorem zip_samples {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (a : Measure A) (b : Measure B) [IsProbabilityMeasure a] [IsProbabilityMeasure b] (m : ℕ) :
    MeasurePreserving (fun p : (Fin m → A) × (Fin m → B) => fun i => (p.1 i,p.2 i))
      ((sampleLaw a m).prod (sampleLaw b m)) (sampleLaw (a.prod b) m) := by
  induction m with
  | zero =>
    refine ⟨by fun_prop,?_⟩
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    have hu : Set.univ.pi s = Set.univ := by ext; simp
    simp [hu]
  | succ m ih =>
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => a) 0).prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => b) 0)
    have h2 := regroup_independent a (sampleLaw a m) b (sampleLaw b m)
    have h3 := (MeasurePreserving.id (a.prod b)).prod ih
    have h4 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => a.prod b) 0).symm _
    convert h4.comp (h3.comp (h2.comp h1)) using 1
    funext p i
    simp only [Function.comp_apply,Prod.map_apply,MeasurableEquiv.piFinSuccAbove_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    cases i using Fin.cases <;> simp [Fin.tail]


abbrev splitLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) :=
  (sampleLaw (pairLaw (1/4)) n).prod (sampleLaw (tokenLaw E) n)

theorem injectDesign_law {v : E} (hv : ‖v‖ = 1) (m : ℕ) :
    MeasurePreserving (fun p => injectDesign v p.1 p.2)
      (splitLaw E m) (sampleLaw (tokenLaw E) m) :=
  (measurePreserving_pi (fun _ : Fin m => (pairLaw (1/4)).prod (tokenLaw E))
    (fun _ => tokenLaw E) (fun _ => injectPair_law hv)).comp
      (zip_samples (pairLaw (1/4)) (tokenLaw E) m)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_contractions (v : E) (d ρ : ℝ) (m : ℕ) :
    Continuous (fun X : TrainingPairs E m => contractions (halfOperator v d ρ X) v) := by
  have hh (w : TrainingPairs E m → E) (hw : Continuous w) :
      Continuous (fun X => halfOperator v d ρ X (w X)) := by
    simp only [halfOperator,gramLinear_apply,sym_apply,offData,Function.comp_apply,
      Example.p,Example.weighted,gaussianExample]
    have ht := target_cont v
    fun_prop
  have hr : Continuous (fun X : TrainingPairs E m => teacherResidual (halfOperator v d ρ X) v) :=
    (hh (fun _ => v) continuous_const).sub (((continuous_const (y := v)).inner (hh (fun _ => v) continuous_const)).smul continuous_const)
  exact (hr.norm.pow 2).prodMk (hr.inner (hh _ hr))

theorem split_probability {v : E} (hv : ‖v‖ = 1) (d ρ : ℝ) (m : ℕ)
    {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) :
    (sampleLaw (tokenLaw E) m).real {X | contractions (halfOperator v d ρ X) v ∈ S} =
    (splitLaw E m).real {p | residualStats v ρ p.1 p.2 ∈ S} := by
  have ht := hs.preimage (continuous_contractions v d ρ m).measurable
  have h := (injectDesign_law hv m).measure_preimage ht.nullMeasurableSet
  simp only [Set.preimage,Set.mem_ofPred_eq,injected_contractions hv] at h
  exact congrArg ENNReal.toReal h.symm

end
end GaussianComparison.Attention.Shortcut
