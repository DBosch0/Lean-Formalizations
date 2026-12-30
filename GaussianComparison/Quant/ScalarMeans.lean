import GaussianComparison.Quant.FreshDirection
import GaussianComparison.Quant.SphereRegression
import GaussianComparison.MSR.OrderAnn

/-! A common comparison for the two spherical expectations in the drift. -/
namespace GaussianComparison.Quant.ScalarMeans
open MeasureTheory ProbabilityTheory Real Set DirectionLaw
open scoped RealInnerProductSpace
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : ℝ → ℝ} {M : ℝ}

theorem compare {X Y : Ω → ℝ} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M)
    {A : Set Ω} (ha : MeasurableSet A) {δ : ℝ} (hd : 0 ≤ δ)
    (he : ∀ ω ∉ A, f (X ω) = f (Y ω) ∧ |X ω-Y ω| ≤ δ*|Y ω|)
    {v : ℝ} (h1 : (∫ ω, X ω^2 ∂μ) = v) (h2 : (∫ ω, Y ω^2 ∂μ) = v) :
    |(∫ ω, f (X ω)^2 ∂μ) - (∫ ω, f (Y ω)^2 ∂μ)| ≤ M^2*μ.real A ∧
    |(∫ ω, X ω*f (X ω) ∂μ) - (∫ ω, Y ω*f (Y ω) ∂μ)| ≤
      M*√v*(δ+2*√(μ.real A)) := by
  have hm := (abs_nonneg _).trans (hb 0)
  have hp (Z : Ω → ℝ) (hz : MemLp Z 2 μ) :
      Integrable (fun ω => f (Z ω)^2) μ ∧ Integrable (fun ω => Z ω*f (Z ω)) μ := by
    have h : MemLp (fun ω => f (Z ω)) 2 μ := MemLp.of_bound
      ((hf.comp_aemeasurable hz.aemeasurable).aestronglyMeasurable) M
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
    exact ⟨h.integrable_sq,hz.integrable_mul h⟩
  obtain ⟨hi,hj⟩ := hp _ hx
  obtain ⟨hk,hl⟩ := hp _ hy
  constructor
  · rw [← integral_sub hi hk]
    have H : ∀ ω, |f (X ω)^2-f (Y ω)^2| ≤ A.indicator (fun _ => M^2) ω := by
      intro ω
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h,abs_le]
        have hh (t) : f t^2 ≤ M^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb t) _
        constructor <;> nlinarith [hh (X ω),hh (Y ω)]
      rw [indicator_of_notMem h,(he ω h).1,sub_self,abs_zero]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hi.sub hk).abs
      ((integrable_const _).indicator ha) H).trans_eq ?_)
    rw [integral_indicator ha,setIntegral_const,smul_eq_mul,mul_comm]
  rw [← integral_sub hj hl]
  let U := fun ω => |X ω|
  let V := fun ω => |Y ω|
  have hU : MemLp U 2 μ := hx.abs
  have hV : MemLp V 2 μ := hy.abs
  have hv := hV.integrable (by norm_num)
  have hu := (hU.integrable (by norm_num)).indicator ha
  have ht := hv.indicator ha
  have hw : Integrable (fun ω => A.indicator U ω + A.indicator V ω) μ := hu.add ht
  have H : ∀ ω, |X ω*f (X ω)-Y ω*f (Y ω)| ≤
      M*(δ*V ω+(A.indicator U ω+A.indicator V ω)) := by
    intro ω
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h,indicator_of_mem h]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul]
      unfold U V
      nlinarith [mul_le_mul_of_nonneg_left (hb (X ω)) (abs_nonneg (X ω)),
        mul_le_mul_of_nonneg_left (hb (Y ω)) (abs_nonneg (Y ω)),
        show 0 ≤ M*δ*|Y ω| by positivity]
    rw [indicator_of_notMem h,indicator_of_notMem h,add_zero,add_zero,(he ω h).1,
      ← sub_mul,abs_mul,mul_comm M]
    exact mul_le_mul (he ω h).2 (hb _) (abs_nonneg _) (by unfold V; positivity)
  have hh : Integrable (fun ω => δ*V ω+(A.indicator U ω+A.indicator V ω)) μ :=
    (hv.const_mul _).add hw
  refine abs_integral_le_integral_abs.trans ((integral_mono (hj.sub hl).abs
    (hh.const_mul M) H).trans ?_)
  rw [integral_const_mul,integral_add (hv.const_mul _) hw,integral_const_mul,
    integral_add hu ht]
  have h3 := MSR.integral_indicator_le_sqrt μ ha (fun _ => abs_nonneg _) hU
  have h4 := MSR.integral_indicator_le_sqrt μ ha (fun _ => abs_nonneg _) hV
  have h5 := MSR.integral_indicator_le_sqrt μ MeasurableSet.univ (fun _ => abs_nonneg _) hV
  simp only [U,V,sq_abs,h1,h2,indicator_univ,probReal_univ,sqrt_one,one_mul] at h3 h4 h5 ⊢
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h5 hd)
    (add_le_add h3 h4)) hm).trans_eq ?_
  ring
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

def allowance (m N : ℕ) (u : ℝ) :=
  4*exp (-(m*u^2/8))+N*(1-(1-u)/(1+u))

theorem spherical (e : OrthonormalBasis (Fin m) ℝ E) (hm : 0 < m)
    (hf : Monotone f) (grid : Finset ℝ) (hg : ∀ x, f x ∈ grid) (hb : ∀ x, |f x| ≤ M)
    (q : E) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    let X := fun x => ⟪q,x⟫/√(m:ℝ)
    let Y := fun x => ⟪q,direction x⟫
    let ν := stdGaussian E
    |(∫ x, f (X x)^2 ∂ν) - (∫ x, f (Y x)^2 ∂ν)| ≤ M^2*allowance m grid.card u ∧
    |(∫ x, X x*f (X x) ∂ν) - (∫ x, Y x*f (Y x) ∂ν)| ≤
      M*√(‖q‖^2/m)*(u+2*√(allowance m grid.card u)) := by
  intro X Y ν
  have hm' : 0 < (m:ℝ) := by positivity
  let c := fun x : E => ‖x‖/√(m:ℝ)
  let A := {x | c x ∉ Icc (1-u) (1+u)} ∪ {x | f (Y x) ≠ f (X x)}
  have md : Measurable (direction (E:=E)) := by unfold direction; fun_prop
  have mx : Measurable X := by unfold X; fun_prop
  have my : Measurable Y := by unfold Y; fun_prop
  have ha : MeasurableSet A := (measurableSet_Icc.preimage
    (show Measurable c by unfold c; fun_prop)).compl.union
      (measurableSet_eq_fun (hf.measurable.comp my) (hf.measurable.comp mx)).compl
  have hd : ν.real A ≤ allowance m grid.card u := by
    refine (measureReal_union_le _ _).trans ((add_le_add
      (radial (norm_law e) hm hu hu') (decision e hm hu hu' q hf grid hg)).trans_eq ?_)
    unfold allowance; ring
  have he (x) (hx : x ∉ A) : f (X x) = f (Y x) ∧ |X x-Y x| ≤ u*|Y x| := by
    have hc : c x ∈ Icc (1-u) (1+u) := by_contra fun hn => hx (Or.inl hn)
    have h0 : ‖x‖ ≠ 0 := by
      intro hz
      have hh := hc.1
      unfold c at hh
      rw [hz,zero_div] at hh
      linarith
    have ht : X x-Y x = (c x-1)*Y x := by
      unfold X Y c direction
      rw [real_inner_smul_right]
      field_simp
    refine ⟨(not_ne_iff.mp (fun hh => hx (Or.inr hh))).symm,?_⟩
    rw [ht,abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith [hc.1,hc.2]))
      (abs_nonneg _)
  have hd' : IsProbabilityMeasure (ν.map direction) :=
    (Measure.isProbabilityMeasure_map_iff md.aemeasurable).mpr inferInstance
  have hs := DirectionLaw.uniform e hm
  have hy : MemLp Y 2 ν := by
    have ht : ∀ᵐ x ∂ν, ‖direction x‖ = 1 :=
      (ae_map_iff md.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)).mp hs.unit
    refine MemLp.of_bound my.aestronglyMeasurable ‖q‖ ?_
    filter_upwards [ht] with x hx
    rw [Real.norm_eq_abs]
    simpa [hx,Y] using abs_real_inner_le_norm q (direction x)
  have h2 : (∫ x, Y x ^ 2 ∂ν) = ‖q‖^2/m := by
    have hh := Spherical.second hs e q
    rw [integral_map md.aemeasurable (by fun_prop),mul_comm] at hh
    exact (eq_div_iff hm'.ne').mpr hh
  have hl := (DirectionLaw.linear e q).comp
    (show Measurable fun x : ℝ => x/√(m:ℝ) by fun_prop)
  have hg' : MemLp id 2 (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 2
  have hx : MemLp X 2 ν := by
    apply hl.symm.memLp_snd
    simp only [Function.comp_def,div_eq_mul_inv]
    exact (hg'.const_mul ‖q‖).mul_const _
  have h1 : (∫ x, X x ^ 2 ∂ν) = ‖q‖^2/m := by
    have hh := (hl.comp (show Measurable fun x : ℝ => x^2 by fun_prop)).integral_eq
    have H := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at H
    simp only [integral_id_gaussianReal,sub_zero,NNReal.coe_one] at H
    simp only [Function.comp_def,div_pow,mul_pow,sq_sqrt hm'.le,integral_div,
      integral_const_mul,H,mul_one] at hh
    simpa only [X,ν,div_pow,sq_sqrt hm'.le,integral_div] using hh
  have ht := compare hx hy hf.measurable hb ha hu.le he h1 h2
  have hM := (abs_nonneg _).trans (hb 0)
  exact ⟨ht.1.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _)),
    ht.2.trans (by gcongr)⟩
open Filter Topology
theorem small (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ u ∈ Ioo (0:ℝ) 1, u < ε ∧ ∀ᶠ m in atTop, allowance m N u < ε := by
  let g := fun t : ℝ => (N:ℝ)*(1-(1-t)/(1+t))
  have hg : ContinuousAt g 0 := by unfold g; fun_prop (disch:=norm_num)
  have h0 : g 0 < ε := by simpa [g] using he
  have ht : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  have ht1 : ∀ᶠ u in 𝓝[>] (0:ℝ), u < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have ht2 : ∀ᶠ u in 𝓝[>] (0:ℝ), u < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)
  obtain ⟨u,hu,h1,h2,h3⟩ := (ht.and (((hg.continuousWithinAt (s:=Ioi 0)).eventually
    (gt_mem_nhds h0)).and (ht1.and ht2))).exists
  refine ⟨u,⟨hu,h2⟩,h3,?_⟩
  have ht : Tendsto (fun m : ℕ => (m:ℝ)*u^2/8) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < u^2)).atTop_div_const
      (by norm_num)
  have h := ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul 4).add_const (g u)
  rw [mul_zero,zero_add] at h
  exact h.eventually (gt_mem_nhds h1)

end
end GaussianComparison.Quant.ScalarMeans
