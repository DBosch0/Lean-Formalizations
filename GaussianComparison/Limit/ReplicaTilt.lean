/- The optimal inner mark in root coordinates. -/
import GaussianComparison.Limit.ReplicaInner
import GaussianComparison.Limit.HierCodeLim
import GaussianComparison.Limit.HierSupInf
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
open scoped ENNReal
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode
variable {n : ℕ}

def axial (B t : ℝ) := √B / (1 + 2*t*(1-B))
def radialVar (B t : ℝ) := (1-B) / (1 + 2*t*(1-B))
def minimizer (B t : ℝ) : ℝ × ℝ :=
  ((axial B t - √B)/√(1-B),√(radialVar B t)/√(1-B))

theorem optimal_inner {B t κ : ℝ} (hb0 : 0 ≤ B) (hb : B < 1) (ht : 0 < t)
    (hk : κ = 2*t*√((axial B t)^2+radialVar B t)) :
    0 < (minimizer B t).2 ∧
    ∀ w : ℝ × ℝ, 0 < w.2 → innerRate κ B (minimizer B t) ≤ innerRate κ B w := by
  have hv := sub_pos.mpr hb
  have hw : 0 < radialVar B t := by unfold radialVar; positivity
  have h0 : 0 < (minimizer B t).2 := by unfold minimizer; dsimp; positivity
  refine ⟨h0,?_⟩
  intro w h
  have h1 : √B + √(1-B)*(minimizer B t).1 = axial B t := by
    unfold minimizer; dsimp; field_simp; ring
  have h2 : (√(1-B)*(minimizer B t).2)^2 = radialVar B t := by
    unfold minimizer; dsimp; rw [mul_div_cancel₀ _ (by positivity),sq_sqrt hw.le]
  rw [inner_rate_eq hb _ h0,inner_rate_eq hb _ h,h1,h2]
  unfold hyp
  rw [h2,hk]
  let c := √B+√(1-B)*w.1
  let v := (√(1-B)*w.2)^2
  have hv' : 0 < v := by unfold v; positivity
  have ha : Rin B (axial B t) (radialVar B t) -
      2*t*(axial B t*c + √(radialVar B t)*√v - (axial B t)^2 - radialVar B t) ≤ Rin B c v :=
    Rin_tangent hb0 hb ht.le hv'
  have hc := cs_plane (a1 := axial B t) (b1 := c) hw.le hv'.le
  have hs := sq_sqrt (by positivity : 0 ≤ (axial B t)^2+radialVar B t)
  unfold c v at *
  linarith [mul_le_mul_of_nonneg_left hc ht.le,congrArg (fun x => t*x) hs]

def innerLaw (hn : 0 < n) (κ B r : ℝ) :=
  (ENNReal.ofReal (Zin κ B (rootVec hn r)))⁻¹ • (gaussPi n).withDensity
    (fun y => ENNReal.ofReal (innerWeight hn κ B r y))

theorem inner_prob (hn : 0 < n) {κ : ℝ} (hk : 0 < κ) (B r : ℝ) :
    IsProbabilityMeasure (innerLaw hn κ B r) := by
  constructor
  unfold innerLaw
  have hi : Integrable (innerWeight hn κ B r) (gaussPi n) := Zin_integrable hk _
  rw [smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (exp_pos _).le)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Zin_pos B hk _)).ne' ENNReal.ofReal_ne_top

theorem inner_int (hn : 0 < n) {κ : ℝ} (hk : 0 < κ) (B r : ℝ)
    {f : (Fin n → ℝ) → ℝ} (_hf : Measurable f) :
    (∫ y, f y ∂innerLaw hn κ B r) =
    (∫ y, innerWeight hn κ B r y * f y ∂gaussPi n) / Zin κ B (rootVec hn r) := by
  have hm : Measurable (fun y => ENNReal.ofReal (innerWeight hn κ B r y)) := by
    have := measurable_hsq B (rootVec hn r)
    unfold innerWeight; fun_prop
  rw [innerLaw,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal
    (Zin_pos B hk _).le,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _,smul_eq_mul,div_eq_inv_mul]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal ((show ∀ y, 0 ≤ innerWeight hn κ B r y from
    fun _ => (exp_pos _).le) _)]

theorem inner_concentration {κ B t δ : ℝ} (hb0 : 0 ≤ B) (hb : B < 1)
    (ht : 0 < t) (hk : 0 < κ) (he : κ = 2*t*√((axial B t)^2+radialVar B t))
    (hδ : 0 < δ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      (innerLaw hn κ B (r n)).real (outside hn (minimizer B t) δ) ≤ exp (-(n*(δ/2))) := by
  obtain ⟨hz,hmin⟩ := optimal_inner hb0 hb ht he
  have h : Tendsto (fun n => κ*√B*|r n-1|) atTop (𝓝 0) := by
    simpa using (hr.sub_const 1).abs.const_mul (κ*√B)
  filter_upwards [inner_tail hb0 hb hk hz hmin hδ,
    h.eventually (gt_mem_nhds (by positivity : 0 < δ/8))] with n hh h' hn
  let E := outside hn (minimizer B t) δ
  have hm : MeasurableSet E := by
    have := measurable_stR hn
    unfold E outside delta2
    apply measurableSet_le <;> fun_prop
  rw [← show (∫ y, E.indicator (fun _ => (1:ℝ)) y ∂innerLaw hn κ B (r n)) =
      (innerLaw hn κ B (r n)).real E by rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one],
    inner_int hn hk _ _ (measurable_const.indicator hm)]
  have heq (y : Fin n → ℝ) : innerWeight hn κ B (r n) y * E.indicator (fun _ => (1:ℝ)) y = E.indicator (innerWeight hn κ B (r n)) y := by
    by_cases h : y ∈ E <;> simp [h]
  simp_rw [heq]
  rw [integral_indicator hm]
  exact hh hn (r n) h'.le
end GaussianComparison.Limit.Replica
