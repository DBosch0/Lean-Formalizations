import GaussianComparison.Attention.ShortcutResidual

/-! Paper VII, Section 6. Exact finite-sample distribution of the first residual. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

private theorem scalar_characteristic (a : ℝ) (w : E) :
    (∫ x, Complex.exp (↑(a*⟪x,w⟫_ℝ)*Complex.I) ∂stdGaussian E) =
      Complex.exp (↑(-(a^2*‖w‖^2)/2 : ℝ)) := by
  simp_rw [← real_inner_smul_right,← charFun_apply,charFun_stdGaussian]
  rw [norm_smul,← Complex.ofReal_pow,mul_pow,Real.norm_eq_abs,sq_abs]
  push_cast
  ring_nf

private theorem pair_characteristic (z : ℝ × ℝ) (a : ℝ) (w : E) :
    (∫ x, Complex.exp (↑(a*⟪z.1 • x.1 + z.2 • x.2,w⟫_ℝ)*Complex.I) ∂tokenLaw E) =
      Complex.exp (↑((z.1^2+z.2^2)*(-(a^2*‖w‖^2)/2) : ℝ)) := by
  simp_rw [inner_add_left,real_inner_smul_left,mul_add,← mul_assoc,Complex.ofReal_add,
    add_mul,Complex.exp_add]
  rw [integral_prod_mul
      (fun x : E => Complex.exp (↑(a*z.1*⟪x,w⟫_ℝ)*Complex.I))
      (fun x : E => Complex.exp (↑(a*z.2*⟪x,w⟫_ℝ)*Complex.I)),
      scalar_characteristic,scalar_characteristic,← Complex.exp_add,← Complex.ofReal_add]
  congr 2
  ring

def blockEnergy (z : ℝ × ℝ) :=
  (blockMul z z).1^2+(blockMul z z).2^2

def residualScale (z : Fin n → ℝ × ℝ) :=
  (2*(n:ℝ))⁻¹ * √(∑ i, blockEnergy (z i))

def weightedSum (z : Fin n → ℝ × ℝ) (X : TrainingPairs E n) :=
  ((2*(n:ℝ))⁻¹) • ∑ i, ((z i).1 • (X i).1 + (z i).2 • (X i).2)

def weightedScale (z : Fin n → ℝ × ℝ) :=
  (2*(n:ℝ))⁻¹ * √(∑ i, ((z i).1^2+(z i).2^2))

theorem weightedSum_law (z : Fin n → ℝ × ℝ) :
    MeasurePreserving (weightedSum z) (sampleLaw (tokenLaw E) n)
      ((stdGaussian E).map (fun y => weightedScale z • y)) := by
  have hm : Measurable (weightedSum (E := E) z) := by unfold weightedSum; fun_prop
  refine ⟨hm,Measure.ext_of_charFun ?_⟩
  funext w
  rw [charFun_apply,integral_map hm.aemeasurable (by fun_prop),charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  let a := (2*(n:ℝ))⁻¹
  let f := fun i (x : E × E) => Complex.exp
    (↑(a*⟪(z i).1 • x.1 + (z i).2 • x.2,w⟫_ℝ)*Complex.I)
  have hf (X : TrainingPairs E n) :
      Complex.exp (↑⟪weightedSum z X,w⟫_ℝ *Complex.I) = ∏ i, f i (X i) := by
    rw [weightedSum,real_inner_smul_left,sum_inner,Finset.mul_sum,Complex.ofReal_sum,
      Finset.sum_mul,Complex.exp_sum]
  simp_rw [hf,real_inner_smul_left]
  rw [integral_fintype_prod_eq_prod f,scalar_characteristic]
  unfold f
  simp_rw [pair_characteristic]
  rw [← Complex.exp_sum,← Complex.ofReal_sum,← Finset.sum_mul]
  have h : 0 ≤ ∑ i, ((z i).1^2+(z i).2^2) := Finset.sum_nonneg fun _ _ => by
    positivity
  rw [weightedScale,mul_pow,sq_sqrt h]
  change Complex.exp (↑((∑ i, ((z i).1^2+(z i).2^2))*(-(a^2*‖w‖^2)/2) : ℝ)) = _
  unfold a
  congr 2
  ring


theorem residualSum_law (z : Fin n → ℝ × ℝ) :
    MeasurePreserving (residualSum z) (sampleLaw (tokenLaw E) n)
      ((stdGaussian E).map (fun y => residualScale z • y)) := by
  exact weightedSum_law (fun i => blockMul (z i) (z i))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem transverse_scale (v x : E) (a : ℝ) :
    transversePart v (a • x) = a • transversePart v x := by
  rw [transversePart,transversePart,real_inner_smul_right,smul_sub,mul_smul]

theorem residualScale_sq (z : Fin n → ℝ × ℝ) :
    residualScale z^2 = average blockEnergy z / (4*n) := by
  have h : 0 ≤ ∑ i, blockEnergy (z i) := Finset.sum_nonneg fun _ _ => by
    unfold blockEnergy; positivity
  rw [residualScale,mul_pow,sq_sqrt h,average]
  ring

theorem residual_norm_probability (v : E) (m : ℕ) {S : Set ℝ} (hs : MeasurableSet S) :
    (splitLaw E m).real {p | ‖transversePart v (residualSum p.1 p.2)‖^2 ∈ S} =
    ((sampleLaw (pairLaw (1/4)) m).prod (stdGaussian E)).real
      {p | average blockEnergy p.1 / (4*m) * ‖transversePart v p.2‖^2 ∈ S} := by
  have hc : Continuous (fun x : E => ‖transversePart v x‖^2) := by
    unfold transversePart; fun_prop
  have hl : Continuous (fun p : (Fin m → ℝ × ℝ) × TrainingPairs E m =>
      residualSum p.1 p.2) := by
    unfold residualSum blockMul teacherField teacherLogit deviationAt
    fun_prop
  have hr : Continuous (fun p : (Fin m → ℝ × ℝ) × E =>
      average blockEnergy p.1 / (4*m) * ‖transversePart v p.2‖^2) := by
    unfold average blockEnergy blockMul teacherField teacherLogit deviationAt transversePart
    fun_prop
  unfold Measure.real splitLaw
  erw [Measure.prod_apply (hs.preimage (hc.comp hl).measurable),
    Measure.prod_apply (hs.preimage hr.measurable)]
  congr 1
  apply lintegral_congr
  intro z
  have hh := (residualSum_law (E := E) z).measure_preimage
    (hs.preimage hc.measurable).nullMeasurableSet
  rw [Measure.map_apply (by fun_prop) (hs.preimage hc.measurable)] at hh
  simp only [Set.preimage,Set.mem_ofPred_eq,transverse_scale,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,residualScale_sq] at hh
  exact hh

end
end GaussianComparison.Attention.Shortcut
