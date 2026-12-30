import GaussianComparison.Quant.DirectionLaw
import GaussianComparison.Limit.Haar

/-! Revealing a Haar frame. A fresh direction may be resampled in the
unrevealed space while retaining every measurable function of the past. -/
namespace GaussianComparison.Quant.FreshDirection
open MeasureTheory ProbabilityTheory DirectionLaw
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Type*} {Z : Type*} [MeasurableSpace Z]

def history (A : Ω → E → E) (b : I → E) (ω : Ω) (i : I) := A ω (b i)

def right (μ : Measure Ω) (A : Ω → E → E) :=
  ∀ R : E ≃ₗᵢ[ℝ] E, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ ω v, A (T ω) v = A ω (R v)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem fixed {A : Ω → E → E} (hr : right μ A) (b : I → E)
    {u v : E} (he : ‖u‖ = ‖v‖) (hu : ∀ i, ⟪b i,u⟫ = 0) (hv : ∀ i, ⟪b i,v⟫ = 0)
    (F : (I → E) → E → Z)
    (hm : Measurable (fun ω => F (history A b ω) (A ω u))) :
    μ.map (fun ω => F (history A b ω) (A ω u)) =
      μ.map (fun ω => F (history A b ω) (A ω v)) := by
  let R := (Submodule.span ℝ ({u-v} : Set E))ᗮ.reflection
  have he' : R u = v := Submodule.reflection_sub he
  have hb (i) : R (b i) = b i := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner_comm,inner_sub_right,
      hu,hv,sub_zero]
  obtain ⟨T,hT,ht⟩ := hr R
  have hh (ω) : history A b (T ω) = history A b ω := by
    ext i; simp only [history,ht,hb]
  conv_lhs => rw [← hT.map_eq,Measure.map_map hm hT.measurable]
  simp only [Function.comp_def,hh,ht,he']

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem resample {A : Ω → E → E} (hr : right μ A) (b : I → E)
    {u : E} (he : ‖u‖ = 1) (hu : ∀ i, ⟪b i,u⟫ = 0)
    {V : Type*} [MeasurableSpace V] {ν : Measure V} [IsProbabilityMeasure ν]
    (v : V → E) (hv : ∀ᵐ z ∂ν, ‖v z‖ = 1 ∧ ∀ i, ⟪b i,v z⟫ = 0)
    (F : (I → E) → E → Z)
    (hm : Measurable (fun ω => F (history A b ω) (A ω u)))
    (hf : Measurable (fun t : Ω × V => F (history A b t.1) (A t.1 (v t.2)))) :
    IdentDistrib (fun ω => F (history A b ω) (A ω u))
      (fun t : Ω × V => F (history A b t.1) (A t.1 (v t.2))) μ (μ.prod ν) := by
  refine ⟨hm.aemeasurable,hf.aemeasurable,?_⟩
  ext s hs
  rw [Measure.map_apply hf hs,Measure.prod_apply_symm (hf hs)]
  symm
  refine (lintegral_congr_ae (g:=fun _ => (μ.map
    (fun ω => F (history A b ω) (A ω u))) s) ?_).trans (by simp)
  filter_upwards [hv] with z hz
  rw [fixed hr b (he.trans hz.1.symm) hu hz.2 F hm,
    Measure.map_apply (show Measurable (fun ω => F (history A b ω) (A ω (v z))) from
      hf.comp (measurable_id.prodMk (measurable_const (a:=z)))) hs]
  rfl

theorem fresh {A : Ω → E → E} (hr : right μ A) (b : I → E)
    {u : E} (he : ‖u‖ = 1) (hu : ∀ i, ⟪b i,u⟫ = 0)
    (S : Submodule ℝ E) (hS : ∀ v ∈ S, ∀ i, ⟪b i,v⟫ = 0)
    {m : ℕ} (e : OrthonormalBasis (Fin m) ℝ S) (hm : 0 < m)
    (F : (I → E) → E → Z) (hf : Measurable (Function.uncurry F))
    (ha : Measurable (Function.uncurry A)) :
    IdentDistrib (fun ω => F (history A b ω) (A ω u))
      (fun t : Ω × S => F (history A b t.1) (A t.1 ↑(direction t.2)))
      μ (μ.prod (stdGaussian S)) := by
  have hd : Measurable (direction (E:=S)) := by unfold direction; fun_prop
  have h := (uniform e hm).unit
  rw [ae_map_iff hd.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)] at h
  have hb : Measurable (history A b) := measurable_pi_iff.mpr fun i =>
    ha.comp (measurable_id.prodMk (measurable_const (a:=b i)))
  exact resample hr b he hu (fun z : S => ↑(direction z))
    (h.mono fun z hz => ⟨hz,hS _ (direction z).property⟩) F
    (hf.comp (hb.prodMk (ha.comp (measurable_id.prodMk (measurable_const (a:=u))))))
    (hf.comp ((hb.comp measurable_fst).prodMk (ha.comp (measurable_fst.prodMk
      (measurable_subtypeVal.comp (hd.comp measurable_snd))))))
variable {n : ℕ}
def act (e : OrthonormalBasis (Fin n) ℝ E) (O : Matrix (Fin n) (Fin n) ℝ) (x : E) :=
  (LinearMap.toMatrix e.toBasis e.toBasis).symm O x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem haar (e : OrthonormalBasis (Fin n) ℝ E)
    {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (h : Limit.IsHaarO n η) :
    right η (act e) := by
  intro R
  let Q := LinearMap.toMatrix e.toBasis e.toBasis R.toLinearEquiv.toLinearMap
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    have he : Q = e.toBasis.toMatrix (e.map R) := by
      ext i j
      simp [Q,LinearMap.toMatrix_apply,Module.Basis.toMatrix_apply]
    rw [he]
    exact e.toMatrix_orthonormalBasis_mem_orthogonal (e.map R)
  refine ⟨fun O => O*Q,⟨Limit.measurable_mul_right_mat _,h.right hQ⟩,fun O x => ?_⟩
  let L := LinearMap.toMatrix e.toBasis e.toBasis
  have he : (L.symm (O*Q)) = (L.symm O).comp R.toLinearEquiv.toLinearMap := by
    apply L.injective
    rw [LinearEquiv.apply_symm_apply]
    unfold L
    rw [LinearMap.toMatrix_comp _ e.toBasis,LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun he x

theorem act_meas (e : OrthonormalBasis (Fin n) ℝ E) :
    Measurable (Function.uncurry (act e)) := by
  let L := (LinearMap.toMatrix e.toBasis e.toBasis).symm.toLinearMap
  let K : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := fun O => (L O).toContinuousLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hK := K.continuous_of_finiteDimensional
  have H : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × E => K p.1 p.2) :=
    (hK.comp continuous_fst).clm_apply continuous_snd
  exact H.measurable
end
end GaussianComparison.Quant.FreshDirection
