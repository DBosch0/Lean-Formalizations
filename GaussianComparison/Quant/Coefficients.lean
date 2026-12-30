import GaussianComparison.Quant.Replacement

/-! Finite spherical error budgets for the random coefficients of the drift. -/
namespace GaussianComparison.Quant.Coefficients
open Variational Replacement LinearMap MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
    {U : G →ₗᵢ[ℝ] E} {m : MetricData E} {d : ℕ} {H : ℝ}

structure Setup (μ : Measure G) (U : G →ₗᵢ[ℝ] E) (m : MetricData E) (d : ℕ) (H : ℝ) : Prop where
  sphere : Spherical.Uniform μ
  dim : Module.finrank ℝ G = d
  pos : 0 < d
  onto : range U.toLinearMap = m.S
  hpos : 0 < H
  upper : ∀ u, ‖u‖ = 1 → m.H u u ≤ H

def pivot (U : G →ₗᵢ[ℝ] E) (m : MetricData E) (z : ℝ) (x : G) :=
  ⟪U x,M m z (U x)⟫⁻¹

def D (m : MetricData E) (d : ℕ) (z : ℝ) := (trace ℝ E (M m z)/d)⁻¹

variable (s : Setup μ U m d H) {z t : ℝ}
include s

theorem reciprocal (hz : 0 ≤ z) :
    Control μ (pivot U m z) (D m d z) (H+z) ((H+z)^4*(2*(1/m.a)^2/(d+2))) := by
  have hc : Continuous (fun x => ⟪U x,M m z (U x)⟫) :=
    U.continuous.inner ((M m z).continuous_of_finiteDimensional.comp U.continuous)
  have hl : MemLp (fun x => ⟪U x,M m z (U x)⟫) 2 μ := by
    refine MemLp.of_bound hc.aestronglyMeasurable (1/m.a) ?_
    filter_upwards [s.sphere.unit] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [U.norm_map,hx,one_mul]
    simpa [hx] using norm_bound m hz (U x)
  obtain ⟨ha,hv⟩ := FreeTrace.pivot U m s.sphere s.dim s.pos s.onto hz
  refine Replacement.inverse hc.aestronglyMeasurable hl ha (add_pos_of_pos_of_nonneg s.hpos hz)
    ?_ hv
  filter_upwards [s.sphere.unit] with x hx
  have hn := (U.norm_map x).trans hx
  exact TraceStep.denominator m hz (s.onto ▸ show U x ∈ range U.toLinearMap from ⟨x,rfl⟩)
    hn (s.upper _ hn)

theorem tested (hz : 0 ≤ z) (ht : 0 ≤ t)
    (T : E →ₗ[ℝ] E) {B : ℝ} (hb : ∀ x, ‖T x‖ ≤ B*‖x‖) (hh : 0 ≤ B) :
    Control μ (fun x => ⟪M m z (U x),T (M m t (U x))⟫)
      (-PathGram.dd (TraceStep.total m T) t z / d) (B/m.a^2) (2*(B/m.a^2)^2/(d+2)) := by
  let q := fun x => ⟪M m z (U x),T (M m t (U x))⟫
  have hc : Continuous q :=
    ((M m z).continuous_of_finiteDimensional.comp U.continuous).inner
      (T.continuous_of_finiteDimensional.comp ((M m t).continuous_of_finiteDimensional.comp
        U.continuous))
  obtain ⟨ha,hv⟩ := FreeTrace.tested U m s.sphere s.dim s.pos s.onto hz ht T hb hh
  have hu : ∀ᵐ x ∂μ, |q x| ≤ B/m.a^2 := by
    filter_upwards [s.sphere.unit] with x hx
    have h1 := norm_bound m hz (U x)
    have h2 := norm_bound m ht (U x)
    rw [U.norm_map,hx] at h1 h2
    unfold q
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul h1 ((hb _).trans (mul_le_mul_of_nonneg_left h2 hh))
      (norm_nonneg _) ((norm_nonneg _).trans h1)).trans_eq ?_
    ring
  have hl : MemLp q 2 μ := MemLp.of_bound hc.aestronglyMeasurable _ (by
    simpa only [Real.norm_eq_abs] using hu)
  refine ⟨hc.aestronglyMeasurable,hu,?_,hv⟩
  rw [← ha]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae (hl.integrable (by norm_num)).abs (integrable_const _) hu).trans_eq (by simp))

theorem mixed (hz : 0 ≤ z) (ht : 0 ≤ t)
    (T : E →ₗ[ℝ] E) {B : ℝ} (hb : ∀ x, ‖T x‖ ≤ B*‖x‖) (hh : 0 ≤ B) :
    Control μ (fun x => pivot U m z x * pivot U m t x * ⟪M m z (U x),T (M m t (U x))⟫)
      (D m d z * D m d t * (-PathGram.dd (TraceStep.total m T) t z / d))
      ((H+z)*(H+t)*(B/m.a^2))
      (2*((B/m.a^2)^2*(2*((H+t)^2*((H+z)^4*(2*(1/m.a)^2/(d+2))) +
        (H+z)^2*((H+t)^4*(2*(1/m.a)^2/(d+2))))) +
        ((H+z)*(H+t))^2*(2*(B/m.a^2)^2/(d+2)))) :=
  ((reciprocal s hz).mul (reciprocal s ht)).mul (tested s hz ht T hb hh)
end
end GaussianComparison.Quant.Coefficients
