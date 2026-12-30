import GaussianComparison.Quant.Spherical
import GaussianComparison.Quant.RadialRound
import GaussianComparison.Quant.ScalarClip

/-! A Gaussian coupling for the fresh spherical direction. -/
namespace GaussianComparison.Quant.DirectionLaw
open MeasureTheory ProbabilityTheory Real Finset GaussianComparison.Gauss
open scoped RealInnerProductSpace NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

def direction (x : E) := ‖x‖⁻¹ • x

theorem norm_law (e : OrthonormalBasis (Fin m) ℝ E) :
    IdentDistrib (fun x : E => ‖x‖^2) Chi.stat (stdGaussian E) (gaussPi m) := by
  refine ⟨by fun_prop,(show Measurable (@Chi.stat m) by unfold Chi.stat; fun_prop).aemeasurable,?_⟩
  rw [stdGaussian_eq_map_pi_orthonormalBasis e,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  change ‖∑ i, x i • e i‖^2 = ∑ i, x i^2
  rw [← real_inner_self_eq_norm_sq,inner_sum]
  simp [sum_inner,real_inner_smul_right,real_inner_smul_left,orthonormal_iff_ite.mp e.orthonormal,
    pow_two]

theorem linear (e : OrthonormalBasis (Fin m) ℝ E) (v : E) :
    IdentDistrib (fun x => ⟪v,x⟫) (fun t : ℝ => ‖v‖ * t) (stdGaussian E) (gaussianReal 0 1) := by
  let y := fun i => ⟪v,e i⟫
  have he : Chi.stat y = ‖v‖^2 := by
    simpa [Chi.stat,y,real_inner_comm v] using e.sum_sq_norm_inner_right v
  have h := ScalarClip.scalar y
  rw [he,sqrt_sq (norm_nonneg _)] at h
  refine ⟨by fun_prop,by fun_prop,?_⟩
  rw [stdGaussian_eq_map_pi_orthonormalBasis e,Measure.map_map (by fun_prop) (by fun_prop),
    ← h.map_eq]
  congr 1
  ext x
  simp [inner_sum,real_inner_smul_right,dotProduct,y]

theorem uniform (e : OrthonormalBasis (Fin m) ℝ E) (hm : 0 < m) :
    Spherical.Uniform ((stdGaussian E).map direction) := by
  have hd : Measurable (direction (E:=E)) := by unfold direction; fun_prop
  constructor
  · rw [ae_map_iff hd.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    have hp := (norm_law e).symm.ae_snd (p:=fun x => 0 < x) measurableSet_Ioi (Pivots.positive hm)
    filter_upwards [hp] with x hx
    unfold direction
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀]
    exact fun h => by simp [h] at hx
  · intro R
    calc
      _ = ((stdGaussian E).map R).map direction := by
        rw [Measure.map_map (by fun_prop) hd,Measure.map_map hd (by fun_prop)]
        congr 1
        ext x
        simp [direction]
      _ = _ := by rw [stdGaussian_map]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem radial {μ : Measure E} [IsProbabilityMeasure μ]
    (hl : IdentDistrib (fun x : E => ‖x‖^2) Chi.stat μ (gaussPi m)) (hm : 0 < m)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    μ.real {x | ‖x‖/√(m:ℝ) ∉ Set.Icc (1-u) (1+u)} ≤
      2*exp (-(m*u^2/8)) := by
  have hp : (0:ℝ) < m := by positivity
  have hs : MeasurableSet {x : ℝ | m*u < |x-m|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hm1 := congrArg ENNReal.toReal (hl.measure_mem_eq hs)
  have hh1 : μ.real {x | (m:ℝ)*u < |‖x‖^2-m|} = (gaussPi m).real {z | (m:ℝ)*u < |Chi.stat z-m|} := hm1
  refine le_trans ?_ (hh1.le.trans (Chi.tail hm hu hu'))
  refine measureReal_mono ?_
  intro x hx
  change ‖x‖/√(m:ℝ) ∉ Set.Icc (1-u) (1+u) at hx
  change (m:ℝ)*u < |‖x‖^2-m|
  by_contra h
  have hh : |‖x‖^2-m| ≤ m*u := le_of_not_gt h
  apply hx
  rw [Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,sq_sqrt hp.le]
    nlinarith [(abs_le.mp hh).1,mul_nonneg hp.le (mul_nonneg hu.le (sub_nonneg.mpr hu'.le))]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hp.le]
    nlinarith [(abs_le.mp hh).2,mul_nonneg hp.le (sq_nonneg u),mul_pos hp hu]
theorem decision (e : OrthonormalBasis (Fin m) ℝ E) (hm : 0 < m)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) (v : E)
    {f : ℝ → ℝ} (hf : Monotone f) (grid : Finset ℝ) (hg : ∀ x, f x ∈ grid) :
    (stdGaussian E).real {x | f ⟪v,direction x⟫ ≠ f (⟪v,x⟫/√(m:ℝ))} ≤
      2*exp (-(m*u^2/8)) + grid.card*(1-(1-u)/(1+u)) := by
  let s := ‖v‖/√(m:ℝ)
  let V := NNReal.mk (s^2) (sq_nonneg _)
  have hl := (linear e v).comp (show Measurable fun x : ℝ => x/√(m:ℝ) by fun_prop)
  have he : (fun t : ℝ => t/√(m:ℝ)) ∘ (fun t => ‖v‖*t) = fun t => s*t := by
    ext t; unfold s; simp; ring
  have h : IdentDistrib (fun x => ⟪v,x⟫/√(m:ℝ)) id (stdGaussian E) (gaussianReal 0 V) := by
    refine ⟨by fun_prop,by fun_prop,?_⟩
    have hh := hl.map_eq
    rw [he,gaussianReal_map_const_mul,mul_zero,mul_one] at hh
    rw [Measure.map_id]
    exact hh
  have hs := RadialRound.disagreement hf grid hg h (fun x => ‖x‖/√(m:ℝ))
    (sub_pos.mpr hu') (by linarith) (by linarith : 1 ≤ 1+u)
  have H (x : E) : ⟪v,x⟫/√(m:ℝ)/(‖x‖/√(m:ℝ)) = ⟪v,direction x⟫ := by
    rw [div_div_div_cancel_right₀ (by positivity),direction,real_inner_smul_right,div_eq_inv_mul]
  simp only [H] at hs
  exact hs.trans (add_le_add_left (radial (norm_law e) hm hu hu') _)
end
end GaussianComparison.Quant.DirectionLaw
