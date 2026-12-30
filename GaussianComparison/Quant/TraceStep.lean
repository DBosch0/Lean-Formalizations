import GaussianComparison.Quant.PathGram

/-! Trace updates for both the identity and the test metric. -/
namespace GaussianComparison.Quant.TraceStep
open Variational Filter Set Topology LinearMap
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m : MetricData E) (T : E →ₗ[ℝ] E)

theorem adjoint {z : ℝ} (hz : 0 ≤ z) (x y : E) :
    ⟪x,M m z y⟫ = ⟪M m z x,y⟫ := by
  rw [real_inner_comm y]
  exact ((spec m hz (innerₗ E x)).2 _ (spec m hz (innerₗ E y)).1).symm.trans
    ((symmetric m z _ _).trans ((spec m hz _).2 _ (spec m hz _).1))

def total (z : ℝ) := trace ℝ E (T.comp (M m z))

theorem update {z : ℝ} (hz : 0 ≤ z) {u : E} (hu : u ∈ m.S) (hn : u ≠ 0) (x : E) :
    total (pin m u x) T z = total m T z - ⟪M m z u,T (M m z u)⟫/⟪u,M m z u⟫ := by
  have he : T.comp (M (pin m u x) z) = T.comp (M m z) -
      (innerₗ E (M m z u)).smulRight (⟪u,M m z u⟫⁻¹ • T (M m z u)) := by
    ext y
    rw [comp_apply,Variational.eliminate m hz hu hn x y,map_sub,map_smul,LinearMap.sub_apply,
      comp_apply,smulRight_apply,smul_smul,div_eq_mul_inv,adjoint m hz u y]
    rfl
  unfold total
  rw [he,map_sub,trace_smulRight]
  change _ - ⟪_,_ • _⟫ = _
  rw [real_inner_smul_right,div_eq_inv_mul]

theorem resolvent {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (v : E) :
    M m z v - M m t v = (t-z) • M m z (M m t v) := by
  let x := M m z v - M m t v - (t-z) • M m z (M m t v)
  have h : x ∈ m.S := m.S.sub_mem (m.S.sub_mem (spec m hz _).1 (spec m ht _).1)
    (m.S.smul_mem _ (spec m hz _).1)
  apply sub_eq_zero.mp
  apply rigid m hz
  change form m z x x = 0
  suffices ∀ y ∈ m.S, form m z x y = 0 from this x h
  intro y hy
  unfold x M
  simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,comp_apply]
  rw [(spec m hz _).2 y hy,(spec m hz _).2 y hy]
  have hh := (spec m ht (innerₗ E v)).2 y hy
  simp only [form,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hh ⊢
  linear_combination -hh

theorem continuous (v : E) : ContinuousOn (fun z => M m z v) (Ici 0) := by
  intro z hz
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun t => |z-t| *(‖M m z v‖/m.a)) (𝓝[Ici 0] z) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x:=z)).sub
      (continuousWithinAt_id (s:=Ici (0:ℝ)) (x:=z)).tendsto).abs.mul_const
        (‖M m z v‖/m.a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [dist_eq_norm,resolvent m ht hz,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_bound m ht _) (abs_nonneg _)

theorem derivative (v : E) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivWithinAt (fun z => M m z v) (-(M m z (M m z v))) (Ici 0) z := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ht := (((M m z).continuous_of_finiteDimensional.tendsto _).comp
    (continuous m v z hz)).neg
  refine (ht.mono_left (nhdsWithin_mono z Set.sdiff_subset)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t-z ≠ 0 := sub_ne_zero.mpr ht.2
  change -(M m z (M m t v)) = _
  rw [slope_def_module,← neg_sub (M m z v),resolvent m hz ht.1,smul_neg,inv_smul_smul₀ hn]

omit [FiniteDimensional ℝ E] in
theorem trace_sum {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (A : E →ₗ[ℝ] E) :
    trace ℝ E A = ∑ i, ⟪b i,A (b i)⟫ := by
  rw [trace_eq_matrix_trace ℝ b.toBasis]
  simp [Matrix.trace,LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply]

theorem total_deriv {z : ℝ} (hz : 0 ≤ z) :
    HasDerivWithinAt (total m T) (-trace ℝ E (T.comp ((M m z).comp (M m z)))) (Ici 0) z := by
  let b := stdOrthonormalBasis ℝ E
  unfold total
  simp_rw [trace_sum b,← Finset.sum_neg_distrib,comp_apply]
  apply HasDerivWithinAt.fun_sum
  intro i _
  let L := ((innerₗ E (b i)).comp T).toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivWithinAt z (derivative m (b i) hz)
  rw [map_neg] at h
  exact h

theorem quotient {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    PathGram.dd (total m T) z t = -trace ℝ E (T.comp ((M m z).comp (M m t))) := by
  unfold PathGram.dd
  split
  · subst t
    exact (total_deriv m T hz).derivWithin (uniqueDiffOn_Ici 0 z hz)
  rename_i hn
  have hh : T.comp (M m z) - T.comp (M m t) =
      (t-z) • T.comp ((M m z).comp (M m t)) := by
    ext x
    rw [LinearMap.sub_apply,comp_apply,comp_apply,← map_sub,resolvent m hz ht,
      map_smul,LinearMap.smul_apply,comp_apply,comp_apply]
  unfold total
  rw [← map_sub,hh,map_smul,smul_eq_mul,← neg_sub z t,neg_mul,neg_div,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]

theorem denominator {z H : ℝ} (hz : 0 ≤ z) {u : E} (hu : u ∈ m.S) (hn : ‖u‖ = 1)
    (hb : m.H u u ≤ H) : 1 ≤ (H+z)*⟪u,M m z u⟫ := by
  let x := M m z u
  have hx : form m z x u = 1 := by
    rw [show form m z x u = ⟪u,u⟫ from (spec m hz _).2 u hu,
      real_inner_self_eq_norm_sq,hn,one_pow]
  have he : form m z x x = ⟪u,x⟫ := (spec m hz _).2 x (spec m hz _).1
  have hp : 0 ≤ form m z (u - (H+z) • x) (u - (H+z) • x) :=
    (mul_nonneg m.pos.le (sq_nonneg _)).trans (coercive m hz _)
  have hb' : form m z u u ≤ H+z := by
    change m.H u u + z*⟪u,u⟫ ≤ _
    rw [real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
    exact add_le_add_left hb _
  have hh : 0 < H+z := by
    have hl := m.lower u
    rw [hn,one_pow,mul_one] at hl
    exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le m.pos (hl.trans hb)) hz
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    symmetric m z u x,hx,he] at hp
  apply le_of_mul_le_mul_left _ hh
  change _ ≤ (H+z)*((H+z)*⟪u,x⟫)
  linarith
end
end GaussianComparison.Quant.TraceStep
