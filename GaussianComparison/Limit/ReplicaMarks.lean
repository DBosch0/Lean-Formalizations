/- Paper III, Proposition 10.16. Reweighting the Poisson leaves at an
arbitrary level ζ in (0,1). Finite-dimensional distributions of marked sums. -/
import GaussianComparison.Cascade.Poisson

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Set
open scoped ENNReal BoundedContinuousFunction Pointwise

noncomputable section
namespace GaussianComparison.Limit.Replica
open GaussianComparison.Cascade.Poisson

variable {I : Type} [Fintype I]

private theorem lap_add (x y : ℝ≥0∞) : gL 1 (x+y) = gL 1 x * gL 1 y := by
  by_cases hx : x = ⊤
  · simp [hx,gL]
  by_cases hy : y = ⊤
  · simp [hy,gL]
  simp [gL, hx,hy, ENNReal.toReal_add hx hy,exp_add, mul_comm]

private def lap (a : I → ℕ) : (I → ℝ≥0∞) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => gL 1 (∑ i, (a i:ℝ≥0∞) * x i),
      (gL_cont zero_lt_one).comp (continuous_finsetSum _ fun i _ =>
        (ENNReal.continuous_const_mul (a := (a i:ℝ≥0∞)) (by simp)).comp (continuous_apply i))⟩
    1 fun x y => by
      simp only [ContinuousMap.coe_mk,Real.dist_eq]
      have h := gL_mem zero_le_one (∑ i, (a i:ℝ≥0∞) * x i)
      have h' := gL_mem zero_le_one (∑ i, (a i:ℝ≥0∞) * y i)
      rw [abs_le]; constructor <;> linarith

private def lapMon (I : Type) [Fintype I] : Submonoid ((I → ℝ≥0∞) →ᵇ ℝ) where
  carrier := Set.range lap
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨a+b,?_⟩
    ext x
    change gL 1 (∑ i, ((a+b) i:ℝ≥0∞) * x i) =
      gL 1 (∑ i, (a i:ℝ≥0∞) * x i) * gL 1 (∑ i, (b i:ℝ≥0∞) * x i)
    simp only [Pi.add_apply, Nat.cast_add,add_mul,sum_add_distrib,lap_add]
  one_mem' := by
    refine ⟨0,?_⟩
    ext x
    change gL 1 (∑ i : I, ((0 : I → ℕ) i:ℝ≥0∞) * x i) = 1
    simp [gL]

private theorem ext_lap {P Q : Measure (I → ℝ≥0∞)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ a : I → ℕ, ∫ x, lap a x ∂P = ∫ x, lap a x ∂Q) : P = Q := by
  classical
  let G := Set.range (lap (I := I))
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := StarAlgebra.adjoin ℝ G) ?_ ?_
  · intro x y hxy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    let a : I → ℕ := fun j => if i = j then 1 else 0
    refine ⟨_, ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ (lap a),
      ⟨lap a, StarAlgebra.subset_adjoin ℝ G ⟨a,rfl⟩, rfl⟩, rfl⟩, ?_⟩
    have e (z : I → ℝ≥0∞) : lap a z = gL 1 (z i) := by
      change gL 1 (∑ j, (a j:ℝ≥0∞) * z j) = _
      simp [a,ite_mul]
    simp only [BoundedContinuousFunction.toContinuousMapStarₐ_apply_apply,e]
    intro he
    by_cases hx : x i = ⊤ <;> by_cases hy : y i = ⊤
    · exact hi (hx.trans hy.symm)
    · simp [gL,hx,hy] at he; exact (exp_pos _).ne' he.symm
    · simp [gL,hx,hy] at he
    · simp [gL,hx,hy] at he
      exact hi ((ENNReal.toReal_eq_toReal_iff' hx hy).mp he)
  · intro g hg
    have hs : star G = G := by
      ext f
      simp only [Set.mem_star]
      rw [show star f = f by ext x; simp]
    have hg' : g ∈ Submodule.span ℝ (Submonoid.closure (G ∪ star G) : Set ((I → ℝ≥0∞) →ᵇ ℝ)) := by
      rw [← StarAlgebra.adjoin_eq_span]; exact hg
    rw [hs,Set.union_self] at hg'
    have hcl : (Submonoid.closure G : Set ((I → ℝ≥0∞) →ᵇ ℝ)) ⊆ G := fun _ hx =>
      (Submonoid.closure_le (S := lapMon I)).2 (fun _ hy => hy) hx
    refine Submodule.span_induction (p := fun g _ => ∫ x, g x ∂P = ∫ x, g x ∂Q) ?_ ?_ ?_ ?_
      (Submodule.span_mono hcl hg')
    · rintro _ ⟨a,rfl⟩; exact h a
    · simp
    · intro f g _ _ hf hg
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [integral_add (f.integrable P) (g.integrable P), integral_add (f.integrable Q) (g.integrable Q), hf, hg]
    · intro c f _ hf
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hf]

variable {Ω : Type} [MeasurableSpace Ω] {ζ : ℝ} {ρ ν : Measure Ω}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]

def sums (ζ : ℝ) (Z : Ω → ℝ≥0∞) (F : I → Ω → ℝ≥0∞) (x : (ℕ → ℝ) × (ℕ → Ω)) :=
  fun i => SZe (fun ω => Z ω * F i ω) ζ x

omit [Fintype I] in
theorem sums_meas {Z : Ω → ℝ≥0∞} (hz : Measurable Z)
    {F : I → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (F i)) :
    Measurable (sums ζ Z F) :=
  measurable_pi_iff.mpr fun i => measurable_SZe (hz.mul (hf i))

omit [MeasurableSpace Ω] in
private theorem sums_lin (a : I → ℕ) (Z : Ω → ℝ≥0∞) (F : I → Ω → ℝ≥0∞)
    (x : (ℕ → ℝ) × (ℕ → Ω)) :
    ∑ i, (a i:ℝ≥0∞) * sums ζ Z F x i =
    SZe (fun ω => Z ω * ∑ i, (a i:ℝ≥0∞) * F i ω) ζ x := by
  simp only [sums,SZe,Finset.mul_sum]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← tsum_fintype (L := SummationFilter.unconditional I), tsum_comm]
  refine tsum_congr fun j => ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Poisson marking at arbitrary ζ. After reweighting by Z the whole
vector of marked sums has the law for a constant scale and fresh i.i.d.
marks of law ν. The hypothesis on ν is exactly the normalised tilt. -/
theorem poisson_marking (hζ : ζ ∈ Ioo (0:ℝ) 1) {Z : Ω → ℝ≥0∞} (hz : Measurable Z)
    {c : ℝ≥0∞} (ht : ρ.withDensity (fun ω => Z ω ^ ζ) = (c ^ ζ) • ν)
    {F : I → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (F i)) :
    (muS ρ).map (sums ζ Z F) = (muS ν).map (sums ζ (fun _ => c) F) := by
  have hm := sums_meas (ζ := ζ) hz hf
  have hn := sums_meas (ζ := ζ) (measurable_const (a := c)) hf
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable (μ := muS ρ)).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hn.aemeasurable (μ := muS ν)).mpr inferInstance
  apply ext_lap
  intro a
  let G := fun ω => ∑ i, (a i:ℝ≥0∞) * F i ω
  have hg : Measurable G := Finset.measurable_sum _ fun i _ => measurable_const.mul (hf i)
  have he : (∫⁻ ω, (Z ω * G ω)^ζ ∂ρ) = ∫⁻ ω, (c * G ω)^ζ ∂ν := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hζ.1.le]
    have h := lintegral_withDensity_eq_lintegral_mul ρ (hz.pow_const ζ) (hg.pow_const ζ)
    simp only [Pi.mul_apply] at h
    rw [← h,
      ht,lintegral_smul_measure,lintegral_const_mul _ (hg.pow_const _)]
    rfl
  have hzg : Measurable (fun ω => Z ω * G ω) := hz.mul hg
  have hcg : Measurable (fun ω => c * G ω) := measurable_const.mul hg
  have hmap : (muS ρ).map (SZe (fun ω => Z ω * G ω) ζ) =
      (muS ν).map (SZe (fun ω => c * G ω) ζ) := by
    rw [law_SZe hζ hzg,law_SZe hζ hcg,he]
  have hgl := (gL_cont zero_lt_one).measurable
  rw [integral_map hm.aemeasurable (lap a).continuous.measurable.aestronglyMeasurable,
    integral_map hn.aemeasurable (lap a).continuous.measurable.aestronglyMeasurable]
  change (∫ x, gL 1 (∑ i, (a i:ℝ≥0∞) * sums ζ Z F x i) ∂muS ρ) =
    ∫ x, gL 1 (∑ i, (a i:ℝ≥0∞) * sums ζ (fun _ => c) F x i) ∂muS ν
  simp_rw [sums_lin]
  rw [← integral_map (measurable_SZe hzg).aemeasurable hgl.aestronglyMeasurable,
    hmap,integral_map (measurable_SZe hcg).aemeasurable hgl.aestronglyMeasurable]

abbrev Forest (Ω : Type) := (ℕ → ℝ) × (ℕ → Ω)

def leafW (ζ : ℝ) (Z : Ω → ℝ≥0∞) (x : Forest Ω) (i : ℕ) :=
  ENNReal.ofReal (wS ζ x.1 i) * Z (x.2 i) / SZe Z ζ x

private theorem leaf_meas {Z : Ω → ℝ≥0∞} (hz : Measurable Z) (i : ℕ) :
    Measurable (fun x : Forest Ω => leafW ζ Z x i) :=
  (((measurable_wS i).comp measurable_fst).ennreal_ofReal.mul
    (hz.comp ((measurable_pi_apply i).comp measurable_snd))).div (measurable_SZe hz)

omit [IsProbabilityMeasure ρ] in
private theorem leaf_mass {Z : Ω → ℝ≥0∞}
    (ht : ∀ᵐ x ∂muS ρ, SZe Z ζ x ≠ 0 ∧ SZe Z ζ x ≠ ⊤) :
    ∀ᵐ x ∂muS ρ, ∑' i, leafW ζ Z x i = 1 := by
  filter_upwards [ht] with x hx
  simp only [leafW,div_eq_mul_inv,ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel hx.1 hx.2

def pairLaw (ρ : Measure Ω) (ζ : ℝ) (Z : Ω → ℝ≥0∞) : Measure (Ω × Ω) :=
  Measure.sum fun i : ℕ => Measure.sum fun j : ℕ =>
    ((muS ρ).withDensity (fun x => leafW ζ Z x i * leafW ζ Z x j)).map
      (fun x => (x.2 i, x.2 j))

omit [IsProbabilityMeasure ρ] in
private theorem pair_apply {Z : Ω → ℝ≥0∞} (hz : Measurable Z)
    {A : Set (Ω × Ω)} (ha : MeasurableSet A) :
    pairLaw ρ ζ Z A = ∫⁻ x, ∑' i, ∑' j, leafW ζ Z x i * leafW ζ Z x j *
      A.indicator (fun _ => (1:ℝ≥0∞)) (x.2 i,x.2 j) ∂muS ρ := by
  have hm (i j : ℕ) : Measurable (fun x : Forest Ω => (x.2 i,x.2 j)) := by fun_prop
  have hf (i j : ℕ) : Measurable (fun x : Forest Ω => leafW ζ Z x i * leafW ζ Z x j *
      A.indicator (fun _ => (1:ℝ≥0∞)) (x.2 i,x.2 j)) :=
    ((leaf_meas hz i).mul (leaf_meas hz j)).mul ((measurable_const.indicator ha).comp (hm i j))
  rw [pairLaw,Measure.sum_apply _ ha,lintegral_tsum (fun i => (Measurable.tsum (hf i)).aemeasurable)]
  refine tsum_congr fun i => ?_
  rw [Measure.sum_apply _ ha,lintegral_tsum (fun j => (hf i j).aemeasurable)]
  refine tsum_congr fun j => ?_
  rw [Measure.map_apply (hm i j) ha,withDensity_apply _ ((hm i j) ha),
    ← lintegral_indicator ((hm i j) ha)]
  refine lintegral_congr fun x => ?_
  by_cases h : (x.2 i,x.2 j) ∈ A <;> simp [h]
omit [IsProbabilityMeasure ρ] in

private theorem pair_rect {Z : Ω → ℝ≥0∞} (hz : Measurable Z)
    {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    pairLaw ρ ζ Z (A ×ˢ B) = ∫⁻ x,
      (SZe (fun ω => Z ω * A.indicator (fun _ => 1) ω) ζ x / SZe Z ζ x) *
      (SZe (fun ω => Z ω * B.indicator (fun _ => 1) ω) ζ x / SZe Z ζ x) ∂muS ρ := by
  rw [pair_apply hz (ha.prod hb)]
  refine lintegral_congr fun x => ?_
  simp only [SZe,div_eq_mul_inv, ← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun i => tsum_congr fun j => ?_
  by_cases h : x.2 j ∈ A <;> by_cases k : x.2 i ∈ B <;>
    simp [h,k,leafW,SZe,div_eq_mul_inv]

private theorem base_prob (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hζ : ζ ∈ Ioo (0:ℝ) 1) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) :
    IsProbabilityMeasure (pairLaw ν ζ (fun _ => c)) := by
  have ht : ∀ᵐ x ∂muS ν, SZe (fun _ => c) ζ x ≠ 0 ∧ SZe (fun _ => c) ζ x ≠ ⊤ := by
    filter_upwards [muS_ae_arr (S1_pos (ζ := ζ)) (ρ := ν),muS_ae_arr (S1_lt_top hζ)] with x hp hf
    simp only [SZe, ENNReal.tsum_mul_right]
    exact ⟨mul_ne_zero hp.ne' hc,ENNReal.mul_ne_top hf.ne hc'⟩
  constructor
  rw [pair_apply measurable_const MeasurableSet.univ]
  convert (lintegral_one (μ := muS ν)).trans (measure_univ (μ := muS ν)) using 1
  apply lintegral_congr_ae
  filter_upwards [leaf_mass ht] with x hx
  simp [ENNReal.tsum_mul_left,hx]

/-- Joint law of two sampled marks after the Poisson tilt, including repeats. -/
theorem marked_pair (hζ : ζ ∈ Ioo (0:ℝ) 1) {Z : Ω → ℝ≥0∞} (hz : Measurable Z)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (ht : ρ.withDensity (fun ω => Z ω ^ ζ) = (c ^ ζ) • ν) :
    pairLaw ρ ζ Z = pairLaw ν ζ (fun _ => c) := by
  have := base_prob ν hζ hc hc'
  symm
  apply Measure.ext_prod
  intro A B ha hb
  rw [pair_rect measurable_const ha hb,pair_rect hz ha hb]
  let F : Fin 3 → Ω → ℝ≥0∞ := ![fun _ => 1,A.indicator (fun _ => 1),B.indicator (fun _ => 1)]
  have hf : ∀ i, Measurable (F i) := by
    intro i
    fin_cases i
    · exact measurable_const
    · exact measurable_const.indicator ha
    · exact measurable_const.indicator hb
  let G := fun v : Fin 3 → ℝ≥0∞ => (v 1 / v 0) * (v 2 / v 0)
  have hg : Measurable G := by unfold G; fun_prop
  have eq := congrArg (fun μ => ∫⁻ v, G v ∂μ) (poisson_marking hζ hz ht hf)
  rw [lintegral_map hg (sums_meas hz hf),lintegral_map hg (sums_meas measurable_const hf)] at eq
  simpa [G,F,sums] using eq.symm

private theorem diag_null [MeasurableEq Ω] [NullSingletonClass ν] :
    ν.prod ν (Set.diagonal Ω) = 0 := by
  rw [Measure.prod_apply measurableSet_diagonal]
  have h (x : Ω) : Prod.mk x ⁻¹' Set.diagonal Ω = {x} := by
    ext y; exact eq_comm
  simp [h,measure_singleton]

private theorem no_ties [MeasurableEq Ω] [NullSingletonClass ν] :
    ∀ᵐ x ∂muS ν, Function.Injective x.2 := by
  have h : ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ => ν), Function.Injective y := by
    have hh : ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ => ν), ∀ i j, y i = y j → i = j := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
      by_cases hij : i = j
      · exact ae_of_all _ fun _ _ => hij
      have hm : Measurable (fun y : ℕ → Ω => (y i,y j)) := by fun_prop
      have he := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => ν) hij
      have hz := diag_null (ν := ν)
      rw [← he,Measure.map_apply hm measurableSet_diagonal] at hz
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with y hy
      exact fun heq => (hy heq).elim
    exact hh.mono fun y hy _ _ => hy _ _
  exact Measure.quasiMeasurePreserving_snd.ae h

def distinct (ρ : Measure Ω) (ζ : ℝ) (Z : Ω → ℝ≥0∞) (A : Set (Ω × Ω)) :=
  ∫⁻ x, ∑' i : ℕ, ∑' j : ℕ, if i = j then 0 else
    leafW ζ Z x i * leafW ζ Z x j * A.indicator (fun _ => (1:ℝ≥0∞)) (x.2 i,x.2 j) ∂muS ρ

theorem distinct_eq [MeasurableEq Ω] [NullSingletonClass ρ] {Z : Ω → ℝ≥0∞} (hz : Measurable Z)
    {A : Set (Ω × Ω)} (ha : MeasurableSet A) :
    distinct ρ ζ Z A = pairLaw ρ ζ Z (A \ Set.diagonal Ω) := by
  rw [pair_apply hz (ha.diff measurableSet_diagonal)]
  apply lintegral_congr_ae
  filter_upwards [no_ties (ν := ρ)] with x hx
  refine tsum_congr fun i => tsum_congr fun j => ?_
  by_cases h : i = j
  · simp [h]
  · have hh : x.2 i ≠ x.2 j := fun e => h (hx e)
    by_cases hA : (x.2 i,x.2 j) ∈ A <;> simp [h,hh,hA]

def separation (ζ : ℝ) :=
  ∫⁻ e, ∑' i : ℕ, ∑' j : ℕ, if i = j then 0 else
    (ENNReal.ofReal (wS ζ e i) / S1 ζ e) * (ENNReal.ofReal (wS ζ e j) / S1 ζ e) ∂nuE

private theorem distinct_const {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    {A : Set (Ω × Ω)} (ha : MeasurableSet A) :
    distinct ν ζ (fun _ => c) A = separation ζ * ν.prod ν A := by
  let W := fun (e : ℕ → ℝ) i => ENNReal.ofReal (wS ζ e i) / S1 ζ e
  have hw (x : Forest Ω) (i : ℕ) : leafW ζ (fun _ => c) x i = W x.1 i := by
    unfold leafW SZe
    rw [ENNReal.tsum_mul_right, ENNReal.mul_div_mul_right _ _ hc hc']
    rfl
  have hm (i : ℕ) : Measurable (fun x : Forest Ω => W x.1 i) :=
    ((measurable_wS i).comp measurable_fst).ennreal_ofReal.div (measurable_S1.comp measurable_fst)
  let f := fun (i j : ℕ) (x : Forest Ω) => if i = j then 0 else W x.1 i * W x.1 j *
      A.indicator (fun _ => (1:ℝ≥0∞)) (x.2 i,x.2 j)
  have hme (i j : ℕ) : Measurable (f i j) := by
    unfold f
    by_cases h : i = j
    · simp [h]
    · simp only [h,↓reduceIte]
      exact ((hm i).mul (hm j)).mul ((measurable_const.indicator ha).comp (by fun_prop))
  unfold distinct
  simp_rw [hw]
  have hsum : Measurable (fun x => ∑' i, ∑' j, f i j x) := Measurable.tsum fun i => Measurable.tsum (hme i)
  change (∫⁻ x, ∑' i, ∑' j, f i j x ∂muS ν) = _
  rw [muS,lintegral_prod _ hsum.aemeasurable,separation, ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  refine lintegral_congr fun e => ?_
  have hfm (i j : ℕ) : Measurable (fun y => f i j (e,y)) :=
    (hme i j).comp measurable_prodMk_left
  rw [lintegral_tsum (fun i => (Measurable.tsum (hfm i)).aemeasurable), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [lintegral_tsum (fun j => (hfm i j).aemeasurable), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun j => ?_
  by_cases h : i = j
  · simp [f,h]
  · have hmj : Measurable (fun y : ℕ → Ω => (y i,y j)) := by fun_prop
    have hg : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator ha
    simp only [f,h,↓reduceIte]
    rw [lintegral_const_mul _ (show Measurable (fun y : ℕ → Ω => A.indicator (fun _ => (1:ℝ≥0∞)) (y i,y j)) from hg.comp hmj), ← lintegral_map hg hmj,
      Measure.infinitePi_map_eval_prod h, lintegral_indicator ha, setLIntegral_one]

/-- Distinct leaves have two independent tilted marks. The scalar in front of
the product law depends only on ζ, so selection does not bias the roots. -/
theorem distinct_marks [MeasurableEq Ω] [NullSingletonClass ρ] [NullSingletonClass ν]
    (hζ : ζ ∈ Ioo (0:ℝ) 1) {Z : Ω → ℝ≥0∞} (hz : Measurable Z)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (ht : ρ.withDensity (fun ω => Z ω ^ ζ) = (c ^ ζ) • ν)
    {A : Set (Ω × Ω)} (ha : MeasurableSet A) :
    distinct ρ ζ Z A = separation ζ * ν.prod ν A := by
  rw [distinct_eq hz ha, marked_pair hζ hz hc hc' ht, ← distinct_eq measurable_const ha,
    distinct_const hc hc' ha]


theorem separation_pos (hζ : ζ ∈ Ioo (0:ℝ) 1) : 0 < separation ζ := by
  by_contra! h
  let W := fun (e : ℕ → ℝ) i => ENNReal.ofReal (wS ζ e i) / S1 ζ e
  have hm (i : ℕ) : Measurable (fun e => W e i) :=
    (measurable_wS i).ennreal_ofReal.div measurable_S1
  have he : (∫⁻ e, W e 0 * W e 1 ∂nuE) = 0 := by
    refine le_antisymm (le_trans (lintegral_mono ?_) h) bot_le
    intro e
    refine le_trans ?_ (le_tsum _ 0)
    refine le_trans ?_ (le_tsum _ 1)
    simp [W]
  have hz := (lintegral_eq_zero_iff ((hm 0).mul (hm 1))).mp he
  obtain ⟨e,he,hf,h0⟩ := (nuE_pos.and ((S1_lt_top hζ).and hz)).exists
  have hp (i : ℕ) : 0 < W e i := ENNReal.div_pos
    (ENNReal.ofReal_pos.mpr (wS_pos he i)).ne' hf.ne
  exact (mul_ne_zero (hp 0).ne' (hp 1).ne') h0

end GaussianComparison.Limit.Replica
