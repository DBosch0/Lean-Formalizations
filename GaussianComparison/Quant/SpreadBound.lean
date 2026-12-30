import GaussianComparison.Quant.Barrier
import GaussianComparison.Quant.CompressedMetric

namespace GaussianComparison.Quant.SpreadBound
open MeasureTheory Set Variational LinearMap CompressedMetric DriftFields DiagonalDrift
noncomputable section
variable {a H : ℝ} {d : ℕ}

theorem empirical (ha : 0 < a) (hh : 0 < H) (hd : 0 < d)
    {c : Fin d → ℝ} (hc : ∀ i, c i ∈ Icc a H) :
    let R := (∑ i, (c i)⁻¹)/(d:ℝ)
    1/H ≤ R ∧
    ((∑ i, (c i)^2)/d - ((∑ i, c i)/d)^2)/H^2 ≤ R⁻¹^2*((∑ i, ((c i)⁻¹)^2)/d)-1 := by
  intro R
  have h1 : 1/H ≤ R := by
    unfold R
    refine (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr ?_
    have hl (i) : 1/H ≤ (c i)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le (ha.trans_le (hc i).1) (hc i).2
    simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) fun i _ => hl i
  have h2 := (one_div_pos.mpr hh).trans_le h1
  let μ : Measure (Fin d) := (d:ENNReal)⁻¹ • Measure.count
  have : IsProbabilityMeasure μ := by
    constructor
    simp [μ,Measure.count_univ,ENat.card_eq_coe_fintype_card,ENNReal.inv_mul_cancel,
      hd.ne']
  have he (f : Fin d → ℝ) : (∫ i, f i ∂μ) = (∑ i, f i)/d := by
    unfold μ
    rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,integral_count,
      smul_eq_mul,div_eq_inv_mul]
  refine ⟨h1,?_⟩
  have h := Barrier.spectral (μ:=μ) ha hh (measurable_of_finite c) hc (D:=R⁻¹)
    (by rw [he]; exact inv_mul_cancel₀ h2.ne')
  simp only [he] at h
  exact h

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (U : G →ₗᵢ[ℝ] E) (m : MetricData E)

def spread (F : G →ₗ[ℝ] G) (d : ℕ) := trace ℝ G (F^2)/d - (trace ℝ G F/d)^2

theorem finite (hu : LinearMap.range U.toLinearMap = m.S) (hd : Module.finrank ℝ G = d)
    (hp : 0 < d) (hh : 0 < H) (hb : ∀ x, ‖x‖ = 1 → m.H x x ≤ H)
    {X : State} (hx : ∀ z ≥ (0:ℝ), X.R z = ((TraceStep.total m LinearMap.id z/d:ℝ):ℂ))
    (hr : DifferentiableAt ℂ X.R 0) :
    1/H ≤ (X.R 0).re ∧ spread (op U m) d/H^2 ≤ (deriv (D X) 0).re-1 := by
  obtain ⟨c,hc,h1,h2,h3⟩ := traces U m hu hd hb
  let R := (∑ i, (c i)⁻¹)/(d:ℝ)
  have he := empirical m.pos hh hp hc
  have h4 : X.R 0 = (R:ℂ) := by
    simpa [R,TraceStep.total,(h3 0 le_rfl).1] using hx 0 le_rfl
  have h5 := RealRestriction.derivative (z:=0) le_rfl (by simpa using hr) hx
    ((TraceStep.total_deriv m LinearMap.id le_rfl).div_const (d:ℝ))
  simp only [Complex.ofReal_zero,id_comp,(h3 0 le_rfl).2,add_zero] at h5
  have hr0 : X.R 0 ≠ 0 := h4.trans_ne
    (Complex.ofReal_ne_zero.mpr ((one_div_pos.mpr hh).trans_le he.1).ne')
  have hd' : deriv (D X) 0 = -deriv X.R 0 / X.R 0 ^ 2 :=
    (hr.hasDerivAt.inv hr0).deriv
  rw [hd',h5,h4,Complex.ofReal_re,spread,h1,h2]
  refine ⟨he.1,he.2.trans_eq ?_⟩
  change R⁻¹^2*_ - 1 = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_div,Complex.ofReal_re]
  ring

open Filter Topology Metric FieldPass in
theorem pass {I : Type*} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
    {P : I → State} {X : State} {V M W : ℝ} {w : I → ℝ}
    (h : Converges P l X V M) (hh : 0 < H) (hw : Tendsto w l (𝓝 W))
    (h1 : ∀ᶠ i in l, 1/H ≤ ((P i).R 0).re)
    (h2 : ∀ᶠ i in l, w i/H^2 ≤ (deriv (D (P i)) 0).re-1) :
    1/H ≤ (X.R 0).re ∧ X.R 0 ≠ 0 ∧ W/H^2 ≤ (deriv (D X) 0).re-1 := by
  have h0 : (0:ℂ) ∈ ball 0 V := mem_ball_self h.pos
  have ht : Tendsto (fun i => (P i).R 0) l (𝓝 (X.R 0)) := (first h .R h0).value _ h0
  have h3 := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) h1
  have hn : X.R 0 ≠ 0 := fun he => ((one_div_pos.mpr hh).trans_le h3).ne (by simp [he])
  exact ⟨h3,hn,le_of_tendsto_of_tendsto (hw.div_const _) (((Complex.continuous_re.tendsto _).comp
    (PassSlope.inverse h hn)).sub_const 1) h2⟩
end
end GaussianComparison.Quant.SpreadBound
