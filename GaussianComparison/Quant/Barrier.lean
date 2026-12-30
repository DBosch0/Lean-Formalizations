import Mathlib

/-! Lower bounds for the variance drift at the cutoff. -/
namespace GaussianComparison.Quant.Barrier
open MeasureTheory Real Filter Set Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem spectral {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    {X : Ω → ℝ} (hm : Measurable X) (hx : ∀ ω, X ω ∈ Icc a h)
    {D : ℝ} (hd : D*(∫ ω, (X ω)⁻¹ ∂μ) = 1) :
    ((∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ)^2)/h^2 ≤
      D^2*(∫ ω, ((X ω)⁻¹)^2 ∂μ) - 1 := by
  have hX : MemLp X 2 μ := MemLp.of_bound hm.aestronglyMeasurable h
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_pos (ha.trans_le (hx ω).1)]
                                      exact (hx ω).2)
  let Y := fun ω => (X ω)⁻¹
  have hY : MemLp Y 2 μ := MemLp.of_bound hm.inv.aestronglyMeasurable a⁻¹
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ha.trans_le (hx ω).1))]
      simpa only [one_div] using one_div_le_one_div_of_le ha (hx ω).1)
  have hi := hX.integrable (by norm_num)
  have hj := hY.integrable (by norm_num)
  have h1 : Integrable (fun ω => X ω ^ 2 - (2*D)*X ω) μ :=
    hX.integrable_sq.sub (hi.const_mul _)
  have h2 : Integrable (fun ω => D^2*Y ω^2 - (2*D)*Y ω) μ :=
    (hY.integrable_sq.const_mul _).sub (hj.const_mul _)
  have h3 : Integrable (fun ω => X ω ^ 2 - 2*D*X ω + D^2) μ :=
    h1.add (integrable_const _)
  have h4 : Integrable (fun ω => D^2*Y ω^2 - 2*D*Y ω + 1) μ :=
    h2.add (integrable_const _)
  have hs := integral_mono h3 (h4.const_mul (h^2)) (fun ω => by
    have hp := ha.trans_le (hx ω).1
    have he : X ω ^ 2 - 2*D*X ω + D^2 = X ω^2*(D*Y ω-1)^2 := by
      unfold Y; field_simp; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (hx ω).2 2)
      (sq_nonneg _)).trans_eq (by ring))
  rw [integral_const_mul,integral_add h1 (integrable_const _),
    integral_add h2 (integrable_const _),integral_sub hX.integrable_sq (hi.const_mul _),
    integral_sub (hY.integrable_sq.const_mul _) (hj.const_mul _)] at hs
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul,Y] at hs
  rw [div_le_iff₀ (by positivity)]
  linarith [sq_nonneg ((∫ ω, X ω ∂μ)-D),congrArg (fun x => h^2*x) hd]

theorem drift {c G M K : ℝ} (hc : 0 < c) (hG : 0 < G)
    (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ η > 0, ∀ v ∈ Icc (0:ℝ) η, ∀ b A d w : ℝ,
      |b| * v ≤ M*√v → c ≤ A → G ≤ d → |w| ≤ K*v →
      0 < (2-2*b)*w + d*(A+(1-2*b)*v) := by
  let f := fun v : ℝ => G*(c-2*M*√v)-2*K*(v+M*√v)
  have hf : Continuous f := by unfold f; fun_prop
  have hp : 0 < f 0 := by simpa [f] using mul_pos hG hc
  obtain ⟨η,hη,h⟩ := Metric.isOpen_iff.mp (isOpen_lt (continuous_const (y:=(0:ℝ))) hf) 0 hp
  refine ⟨η/2,half_pos hη,fun v hv b A d w hb hA hd hw => ?_⟩
  have he : 0 < f v := h (show v ∈ Metric.ball 0 η by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hv.1]; linarith [hv.2])
  unfold f at he
  have hv' := hv.1
  have h1 : c-2*M*√v ≤ A+(1-2*b)*v := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self b) hv']
  have h2 : 0 ≤ c-2*M*√v := nonneg_of_mul_nonneg_right
    (by linarith [show 0 ≤ 2*K*(v+M*√v) by positivity] : 0 ≤ G*(c-2*M*√v)) hG
  have h3 : |(2-2*b)*w| ≤ 2*K*(v+M*√v) := by
    rw [abs_mul]
    have ha : |2-2*b| ≤ 2+2*|b| := by
      simpa [abs_mul] using abs_sub (2:ℝ) (2*b)
    refine (mul_le_mul ha hw (abs_nonneg _) (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hb hK]
  linarith [mul_le_mul hd h1 h2 (hG.le.trans hd),(abs_le.mp h3).1]

theorem no_hit {v : ℝ → ℝ} {t κ d : ℝ} (ht : 0 < t) (hv : v t = κ)
    (h : ∀ x ∈ Ico (0:ℝ) t, κ ≤ v x)
    (hd : HasDerivWithinAt v d (Icc 0 t) t) : d ≤ 0 := by
  by_contra! hh
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds hh)
  have he : Icc (0:ℝ) t \ {t} = Ico 0 t := by
    ext x; simp [lt_iff_le_and_ne]
  rw [he] at hs
  have : NeBot (𝓝[Ico (0:ℝ) t] t) := by
    rw [nhdsWithin_Ico_eq_nhdsLT ht]
    infer_instance
  obtain ⟨x,hp,hx⟩ := (hs.and (show ∀ᶠ x in 𝓝[Ico (0:ℝ) t] t, x ∈ Ico 0 t from self_mem_nhdsWithin)).exists
  rw [slope_def_field,hv] at hp
  exact hp.not_ge (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h x hx))
    (sub_nonpos.mpr hx.2.le))

end
end GaussianComparison.Quant.Barrier
