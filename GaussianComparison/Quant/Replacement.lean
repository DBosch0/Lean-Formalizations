import GaussianComparison.Quant.FreeTrace

/-! Coefficient replacement for correlated increments. -/
namespace GaussianComparison.Quant.Replacement
open MeasureTheory Real Filter
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {a b B C v w : ℝ}

structure Control (μ : Measure Ω) (X : Ω → ℝ) (a B v : ℝ) : Prop where
  meas : AEStronglyMeasurable X μ
  bounded : ∀ᵐ ω ∂μ, |X ω| ≤ B
  target : |a| ≤ B
  error : (∫ ω, (X ω - a)^2 ∂μ) ≤ v

theorem Control.lp (h : Control μ X a B v) : MemLp X 2 μ :=
  MemLp.of_bound h.meas B (by simpa only [Real.norm_eq_abs] using h.bounded)

theorem Control.sub (h : Control μ X a B v) : MemLp (fun ω => X ω-a) 2 μ :=
  h.lp.sub (memLp_const _)

theorem Control.mul (h : Control μ X a B v) (k : Control μ Y b C w) :
    Control μ (fun ω => X ω*Y ω) (a*b) (B*C) (2*(C^2*v+B^2*w)) := by
  have hb := (abs_nonneg _).trans h.target
  have hc := (abs_nonneg _).trans k.target
  have ht : |a*b| ≤ B*C := by
    rw [abs_mul]
    exact mul_le_mul h.target k.target (abs_nonneg _) hb
  have hu : ∀ᵐ ω ∂μ, |X ω*Y ω| ≤ B*C := by
    filter_upwards [h.bounded,k.bounded] with ω hx hy
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hb
  have hi : MemLp (fun ω => X ω*Y ω) 2 μ :=
    MemLp.of_bound (h.meas.mul k.meas) (B*C) (by simpa only [Real.norm_eq_abs] using hu)
  have hj : MemLp (fun ω => X ω*Y ω-a*b) 2 μ := hi.sub (memLp_const _)
  refine ⟨h.meas.mul k.meas,hu,ht,?_⟩
  have hx := h.sub.integrable_sq.const_mul (C^2)
  have hy := k.sub.integrable_sq.const_mul (B^2)
  have hh : Integrable (fun ω => C^2*(X ω-a)^2+B^2*(Y ω-b)^2) μ := hx.add hy
  refine (integral_mono_ae hj.integrable_sq (hh.const_mul 2) ?_).trans ?_
  · filter_upwards [k.bounded] with ω hy'
    have h1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hy' 2) (sq_nonneg (X ω-a))
    have h2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) h.target 2) (sq_nonneg (Y ω-b))
    rw [sq_abs] at h1 h2
    linarith [sq_nonneg (Y ω*(X ω-a)-a*(Y ω-b))]
  rw [integral_const_mul,integral_add hx hy,integral_const_mul,integral_const_mul]
  gcongr
  · exact h.error
  exact k.error

theorem inverse (hm : AEStronglyMeasurable X μ) (hx0 : MemLp X 2 μ)
    (ha : (∫ ω, X ω ∂μ) = a) (hb : 0 < B) (hl : ∀ᵐ ω ∂μ, 1 ≤ B*X ω)
    (hv : (∫ ω, (X ω-a)^2 ∂μ) ≤ v) :
    Control μ (fun ω => (X ω)⁻¹) a⁻¹ B (B^4*v) := by
  have he : 1 ≤ B*a := by
    have h := integral_mono_ae (integrable_const (1:ℝ)) ((hx0.integrable (by norm_num)).const_mul B) hl
    simpa [integral_const_mul,ha] using h
  have aux (x : ℝ) (hx : 1 ≤ B*x) : 0 < x ∧ |x⁻¹| ≤ B := by
    have hp : 0 < x := pos_of_mul_pos_right (zero_lt_one.trans_le hx) hb.le
    exact ⟨hp,by rw [abs_of_pos (inv_pos.mpr hp),inv_le_iff_one_le_mul₀ hp]; linarith⟩
  have hu : ∀ᵐ ω ∂μ, |(X ω)⁻¹| ≤ B := hl.mono fun ω hx => (aux _ hx).2
  have hm' := hm.aemeasurable.inv.aestronglyMeasurable
  have hx : MemLp (fun ω => (X ω)⁻¹) 2 μ :=
    MemLp.of_bound hm' B (by simpa only [Real.norm_eq_abs] using hu)
  have hj : MemLp (fun ω => (X ω)⁻¹-a⁻¹) 2 μ := hx.sub (memLp_const _)
  refine ⟨hm',hu,(aux _ he).2,?_⟩
  have h1 : ∀ᵐ ω ∂μ, ((X ω)⁻¹-a⁻¹)^2 ≤ B^4*(X ω-a)^2 := by
    filter_upwards [hl] with ω hω
    obtain ⟨hp,hb'⟩ := aux _ hω
    obtain ⟨ha',hc⟩ := aux _ he
    have hr : ((X ω)⁻¹-a⁻¹)^2 = |(X ω)⁻¹*a⁻¹|^2*(X ω-a)^2 := by
      rw [sq_abs]
      field_simp
      ring
    rw [hr,abs_mul,show B^4 = (B*B)^2 by ring]
    gcongr
  have hx1 : MemLp (fun ω => X ω-a) 2 μ := hx0.sub (memLp_const _)
  have hv' := hx1.integrable_sq
  · refine (integral_mono_ae hj.integrable_sq (hv'.const_mul _) h1).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem Control.replace (h : Control μ X a B v) (hy : MemLp Y 2 μ)
    (hw : (∫ ω, Y ω ^ 2 ∂μ) ≤ w) :
    |(∫ ω, X ω*Y ω ∂μ) - a*(∫ ω, Y ω ∂μ)| ≤ √v*√w := by
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (Eventually.of_forall fun ω => abs_nonneg (X ω-a))
    (Eventually.of_forall fun ω => abs_nonneg (Y ω))
    (by rw [show ENNReal.ofReal 2 = 2 by simp]; exact h.sub.abs)
    (by rw [show ENNReal.ofReal 2 = 2 by simp]; exact hy.abs)
  simp only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] at hh
  rw [← integral_const_mul,← integral_sub (show Integrable (fun ω => X ω*Y ω) μ from h.lp.integrable_mul hy)
    ((hy.integrable (by norm_num)).const_mul _)]
  apply abs_integral_le_integral_abs.trans
  simp_rw [← sub_mul,abs_mul]
  exact hh.trans (mul_le_mul (sqrt_le_sqrt h.error) (sqrt_le_sqrt hw)
    (sqrt_nonneg _) (sqrt_nonneg _))

omit [IsProbabilityMeasure μ] in
theorem Control.second (h : Control μ X a B v) (hy : MemLp Y 2 μ)
    (hw : (∫ ω, Y ω ^ 2 ∂μ) ≤ w) :
    (∫ ω, (X ω*Y ω)^2 ∂μ) ≤ B^2*w := by
  have hh : ∀ᵐ ω ∂μ, (X ω*Y ω)^2 ≤ B^2*Y ω^2 := by
    filter_upwards [h.bounded] with ω hx
    rw [mul_pow,← sq_abs (X ω)]
    gcongr
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
    (hy.integrable_sq.const_mul _) hh).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

end
end GaussianComparison.Quant.Replacement
