import GaussianComparison.Quant.Gap

namespace GaussianComparison.Quant.GapMoment
open Rotation Gap HaarSpace HaarPath HaarMaximal Trajectory MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
variable {b : Params} {A : Input b} {μ : Measure (Mat A)} {i : ℕ}
abbrev V (A : Input b) := dirs A.e

theorem conditional (hi : i < A.n) {O : Mat A}
    (ho : O ∈ Matrix.orthogonalGroup (Fin A.n) ℝ) :
    (∫ x, (proj A (reveal (V A O) i (freshCol A.e hi O x)) i)^2
      ∂stdGaussian (space A.e hi.le)) = rad A (V A O) i ^ 2 := by
  let U := FreeTrace.embed A.e hi.le ho
  let m := constraints A.m b.f (V A O) i
  let q := StepGeometry.target U m 0
  have hr : LinearMap.range U.toLinearMap = m.S :=
    FreeTrace.embed_range A.m A.e ho b.f A.data.top hi.le
  have hf := frame A.e A.m ho A.data.top A.data.init hi.le
  have hc := current A.m b.f _ hf
  have he : U q = target A (V A O) i-pinned A (V A O) i := by
    unfold target pinned V
    rw [(hc.2 0 le_rfl).1,hc.1]
    exact StepIdentity.target_image hr (fixed ⟨A,O,ho⟩ hi.le) le_rfl
  have hh (x : space A.e hi.le) :
      proj A (reveal (V A O) i (freshCol A.e hi O x)) i = ⟪q,DirectionLaw.direction x⟫ := by
    rw [proj,target,history_eq _ _ _ i (v:=V A O) (fun j hj => by simp [reveal,hj]),
      show reveal (V A O) i _ i = freshCol A.e hi O x by simp [reveal],
      show freshCol A.e hi O x = U (DirectionLaw.direction x) from
        (FreeTrace.embed_apply A.e hi.le ho _).symm,StepGeometry.dot]
    exact congrArg (fun v => ⟪U (DirectionLaw.direction x),v⟫) (hc.2 0 le_rfl).1
  have hp := Nat.sub_pos_of_lt hi
  have hd : Measurable (DirectionLaw.direction (E:=space A.e hi.le)) := by
    unfold DirectionLaw.direction; fun_prop
  have : IsProbabilityMeasure ((stdGaussian _).map (DirectionLaw.direction (E:=space A.e hi.le))) :=
    (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr inferInstance
  have hs := Spherical.second (DirectionLaw.uniform (basis A.e hi.le) hp) (basis A.e hi.le) q
  rw [integral_map hd.aemeasurable (by fun_prop),← U.norm_map q,he,mul_comm] at hs
  simp only [hh,rad,div_pow,sq_sqrt (Nat.cast_nonneg _)]
  exact (eq_div_iff (by exact_mod_cast hp.ne' : ((A.n-i:ℕ):ℝ) ≠ 0)).mpr hs

theorem measurable (A : Input b) (i : ℕ) :
    Measurable (fun u => proj A u i) :=
  (measurable_pi_apply i).inner ((Trajectory.measurable A.m b.f b.mono.measurable
    id i (fun j _ => measurable_pi_apply j)).2 0).1

variable (h : Limit.IsHaarO A.n μ)
include h

theorem moment (hi : i < A.n) (hp : MemLp (fun O => proj A (V A O) i) 2 μ) :
    (∫ O, rad A (V A O) i ^ 2 ∂μ) = ∫ O, proj A (V A O) i ^ 2 ∂μ := by
  have := h.prob
  have hl := HaarMaximal.law A.e h hi (fun u => proj A u i) (measurable A i) (by
    intro v w hw
    rw [proj,proj,target,target,history_eq _ _ _ i (v:=w) (fun j hj => hw j hj.le),hw i le_rfl])
  have he := (hl.comp (show Measurable fun x : ℝ => x^2 by fun_prop)).integral_eq
  simp only [Function.comp_def] at he
  rw [he,integral_prod _ (hl.memLp_iff.mp hp).integrable_sq]
  exact integral_congr_ae (h.supp.mono fun _ ho => (conditional hi ho).symm)

theorem losses (hi : i ≤ A.n) :
    Integrable (fun O => fit A (V A O) i) μ ∧ Integrable (fun O => test A (V A O) i) μ := by
  have := h.prob
  have hm (j) := (PrefixValues.measurable A.m A.T A.n (A.n-i) b.f b.mono.measurable i j 0 0).1.comp
    (measurable_pi_iff.mpr (measurable_dirs A.e))
  have hf : Measurable (fun O => fit A (V A O) i) := by
    simpa [Function.comp_def,PrefixValues.value,Variational.obj,fit,err,target,V] using hm .L
  constructor
  · refine Integrable.of_bound hf.aestronglyMeasurable (bound b) ?_
    filter_upwards [h.supp] with O ho
    exact (basic (frame A.e A.m ho A.data.top A.data.init hi) hi).1
  refine Integrable.of_bound (hm .K).aestronglyMeasurable (b.H*(C b)^2) ?_
  filter_upwards [h.supp] with O ho
  exact (basic (frame A.e A.m ho A.data.top A.data.init hi) hi).2.2

theorem lp (hi : i < A.n) :
    MemLp (fun O => length A (V A O) i) 2 μ ∧ MemLp (fun O => rad A (V A O) i) 2 μ ∧
    MemLp (fun O => proj A (V A O) i) 2 μ ∧ MemLp (fun O => residual A (V A O) i) 2 μ := by
  have := h.prob
  have hm (k) := Trajectory.measurable A.m b.f b.mono.measurable (V A) k
    (fun j _ => measurable_dirs A.e j)
  have ht (k) (hk : k ≤ A.n) : MemLp (fun O => target A (V A O) k) 2 μ := by
    refine MemLp.of_bound ((hm k).2 0).1.aestronglyMeasurable
      (C b * √(A.n:ℝ)+‖A.m.w‖) ?_
    filter_upwards [h.supp] with O ho
    exact (norm_le_norm_sub_add _ A.m.w).trans
      (add_le_add_left (basic (frame A.e A.m ho A.data.top A.data.init hk) hk).2.1 _)
  have hp : MemLp (fun O => pinned A (V A O) i) 2 μ := by
    refine MemLp.of_bound (hm i).1.aestronglyMeasurable (√(max b.W (b.B^2)*A.n)) ?_
    filter_upwards [h.supp] with O ho
    have he := (current _ b.f _ (frame A.e A.m ho A.data.top A.data.init hi.le)).1
    rw [pinned,V,he]
    exact Real.le_sqrt_of_sq_le (budget ⟨A,O,ho⟩ hi.le).fixed
  have hv := (measurable A i).comp (measurable_pi_iff.mpr (measurable_dirs A.e))
  have hl : MemLp (fun O => proj A (V A O) i) 2 μ := by
    refine MemLp.of_bound hv.aestronglyMeasurable (C b * √(A.n:ℝ)+‖A.m.w‖) ?_
    filter_upwards [h.supp] with O ho
    have hf := frame A.e A.m ho A.data.top A.data.init le_rfl
    rw [Real.norm_eq_abs,proj]
    apply (abs_real_inner_le_norm _ _).trans
    rw [V,(hf i hi).2.2.1,one_mul]
    exact (norm_le_norm_sub_add _ A.m.w).trans (add_le_add_left
      (basic (frame A.e A.m ho A.data.top A.data.init hi.le) hi.le).2.1 _)
  simp only [length,rad,div_eq_mul_inv]
  refine ⟨((ht _ le_rfl).sub (ht i hi.le)).norm.mul_const _,
    ((ht i hi.le).sub hp).norm.mul_const _,hl,?_⟩
  exact (MemLp.of_bound (b.mono.measurable.comp hv).aestronglyMeasurable b.B
    (Filter.Eventually.of_forall fun O => b.bound _)).sub hl
end
end GaussianComparison.Quant.GapMoment
