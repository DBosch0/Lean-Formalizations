import GaussianComparison.Quant.FreeTrace
import GaussianComparison.Quant.PassSlope

namespace GaussianComparison.Quant.CompressedMetric
open Variational LinearMap Set InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (U : G →ₗᵢ[ℝ] E) (m : MetricData E)

def op : G →ₗ[ℝ] G :=
  letI := FiniteDimensional.completeSpace ℝ G
  { toFun := fun x => (toDual ℝ G).symm ((m.H (U x)).comp U.toLinearMap).toContinuousLinearMap
    map_add' := by
      intro x y
      apply ext_inner_right ℝ
      intro z
      simp [inner_add_left,toDual_symm_apply]
    map_smul' := by
      intro c x
      apply ext_inner_right ℝ
      intro z
      simp [real_inner_smul_left,toDual_symm_apply] }

omit [FiniteDimensional ℝ E] in
theorem form (x y : G) : ⟪op U m x,y⟫ = m.H (U x) (U y) := by
  let := FiniteDimensional.completeSpace ℝ G
  exact toDual_symm_apply

omit [FiniteDimensional ℝ E] in
theorem symmetric : (op U m).IsSymmetric := by
  intro x y
  rw [form,real_inner_comm,form,m.sym]

variable {d : ℕ} {H : ℝ}

omit [FiniteDimensional ℝ E] in
theorem spectral (hd : Module.finrank ℝ G = d)
    (hh : ∀ x, ‖x‖ = 1 → m.H x x ≤ H) :
    ∃ (b : OrthonormalBasis (Fin d) ℝ G) (c : Fin d → ℝ),
    (∀ i, c i ∈ Icc m.a H) ∧ ∀ i, op U m (b i) = c i • b i := by
  let h := symmetric U m
  let b := h.eigenvectorBasis hd
  let c := h.eigenvalues hd
  have he (i) : op U m (b i) = c i • b i := h.apply_eigenvectorBasis hd i
  refine ⟨b,c,fun i => ?_,he⟩
  have hn : ‖U (b i)‖ = 1 := (U.norm_map _).trans (b.orthonormal.1 _)
  have h1 : m.H (U (b i)) (U (b i)) = c i := by
    rw [← form,he,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1,one_pow,mul_one]
  rw [← h1]
  exact ⟨by simpa [hn] using m.lower (U (b i)),hh _ hn⟩

variable (hu : LinearMap.range U.toLinearMap = m.S)
include hu

theorem eigen {x : G} {c : ℝ} (hc : 0 < c) (hx : op U m x = c • x)
    {z : ℝ} (hz : 0 ≤ z) :
    M m z (U x) = (c+z)⁻¹ • U x := by
  let w := M m z (U x) - (c+z)⁻¹ • U x
  have h0 : U x ∈ m.S := hu ▸ show U x ∈ LinearMap.range U.toLinearMap from ⟨x,rfl⟩
  have hw : w ∈ m.S := m.S.sub_mem (spec m hz _).1 (m.S.smul_mem _ h0)
  apply sub_eq_zero.mp
  apply rigid m hz
  suffices ∀ y ∈ m.S, Variational.form m z w y = 0 from this w hw
  intro y hy
  obtain ⟨u,rfl⟩ := (show y ∈ LinearMap.range U.toLinearMap by rw [hu]; exact hy)
  unfold w
  rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  have h1 : Variational.form m z (M m z (U x)) (U u) = ⟪U x,U u⟫ :=
    (spec m hz (innerₗ E (U x))).2 _ hy
  change Variational.form m z (M m z (U x)) (U u) - (c+z)⁻¹*Variational.form m z (U x) (U u) = 0
  rw [h1]
  change ⟪U x,U u⟫ - (c+z)⁻¹ * (m.H (U x) (U u)+z*⟪U x,U u⟫) = 0
  rw [← form,hx,real_inner_smul_left,U.inner_map_map]
  field_simp
  ring

theorem traces (hd : Module.finrank ℝ G = d)
    (hh : ∀ x, ‖x‖ = 1 → m.H x x ≤ H) :
    ∃ c : Fin d → ℝ, (∀ i, c i ∈ Icc m.a H) ∧
      trace ℝ G (op U m) = ∑ i, c i ∧
      trace ℝ G (op U m ^ 2) = ∑ i, (c i)^2 ∧
      ∀ z ≥ (0:ℝ), trace ℝ E (M m z) = ∑ i, (c i+z)⁻¹ ∧
        trace ℝ E ((M m z).comp (M m z)) = ∑ i, ((c i+z)⁻¹)^2 := by
  obtain ⟨b,c,hc,he⟩ := spectral U m hd hh
  refine ⟨c,hc,?_,?_,fun z hz => ?_⟩
  · rw [TraceStep.trace_sum b]
    simp [he,real_inner_smul_right,b.orthonormal.1]
  · rw [TraceStep.trace_sum b,sq]
    simp [mul_apply_eq_comp,he,real_inner_smul_right,b.orthonormal.1,pow_two]
  have h (i) := eigen U m hu (m.pos.trans_le (hc i).1) (he i) hz
  have ha (x) : M m z x ∈ LinearMap.range U.toLinearMap := by
    rw [hu]; exact (spec m hz _).1
  rw [← FreeTrace.lift_trace U _ ha,← FreeTrace.lift_trace U _ (fun x => ha (M m z x)),
    TraceStep.trace_sum b,TraceStep.trace_sum b]
  constructor
  · simp [FreeTrace.form,h,real_inner_smul_right,b.orthonormal.1]
  simp [FreeTrace.form,h,real_inner_smul_right,b.orthonormal.1,pow_two]
end
end GaussianComparison.Quant.CompressedMetric
