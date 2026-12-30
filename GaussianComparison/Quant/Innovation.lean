import GaussianComparison.Quant.Crossing
import GaussianComparison.Quant.ClipODE

/-! Predictable, bounded coefficients in the scalar recursion. -/
namespace GaussianComparison.Quant.Innovation
open MeasureTheory ProbabilityTheory Real ClipMoments Crossing
noncomputable section
abbrev Pair := ℝ × ℝ
abbrev Past := (ℕ → ℝ) × (ℕ → Pair)

def before (j : ℕ) (x : Past) : Past :=
  (x.1,fun i => if i < j then x.2 i else 0)

theorem before_meas (j : ℕ) : Measurable (before j) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i => ?_)
  by_cases h : i < j <;> simp [h]; fun_prop

/-- Each pair is a fresh standard Gaussian pair given all diagonals and earlier pairs. -/
def fresh (μ : Measure Past) (p : ℕ) :=
  ∀ j < p, μ.map (fun x => (before j x,x.2 j)) = (μ.map (before j)).prod law

def noise (rd : ℝ → ℝ) (v t c : ℝ) := centre (loss rd v t c)

theorem noise_meas {rd : ℝ → ℝ} (hr : Measurable rd) :
    Measurable (fun z : (ℝ × ℝ × ℝ) × Pair => noise rd z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let f := fun z : (ℝ × ℝ × ℝ) × Pair => loss rd z.1.1 z.1.2.1 z.1.2.2 z.2
  have h : Measurable f := by unfold f loss; fun_prop
  exact h.sub ((h.stronglyMeasurable.integral_prod_right' (ν:=law)).measurable.comp measurable_fst)

theorem envelope_bound {rd : ℝ → ℝ} (hr : Measurable rd) {B V C t c : ℝ}
    (hb : ∀ y, |rd y| ≤ B) (ht : t^2 ≤ V) (hc : |c| ≤ C) (v : ℝ) (z : Pair) :
    |noise rd v t c z| ≤ envelope B V C z + ∫ x, envelope B V C x ∂law := by
  have hi := (moments hr hb ht hc v).1
  refine (abs_sub _ _).trans (add_le_add (dominate hb ht hc v z)
    (abs_integral_le_integral_abs.trans ?_))
  exact integral_mono hi.abs ((square B V C).integrable (by norm_num)) (dominate hb ht hc v)

variable {μ : Measure Past} [IsProbabilityMeasure μ] {p : ℕ} {rd : ℝ → ℝ}
    {B V C : ℝ}


private theorem product {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B)
    (v t c b : X → ℝ) (hv : Measurable v) (ht : Measurable t)
    (hc : Measurable c) (hm : Measurable b)
    (ht' : ∀ x, t x ^ 2 ≤ V) (hc' : ∀ x, |c x| ≤ C)
    {a : ℝ} (ha : ∀ x, |b x| ≤ a) :
    let ξ := fun x => noise rd (v x) (t x) (c x)
    let f := fun z : X × Pair => 2*b z.1*ξ z.1 z.2 + ξ z.1 z.2 ^ 2
    Measurable f ∧ Integrable f (ν.prod law) := by
  intro ξ f
  have hm' : Measurable (fun z : X × Pair => ξ z.1 z.2) := by
    have h := (noise_meas hr).comp (show Measurable (fun z : X × Pair =>
      ((v z.1,t z.1,c z.1),z.2)) by fun_prop)
    exact h
  have hf : Measurable f := ((measurable_const.mul (hm.comp measurable_fst)).mul hm').add
    (hm'.pow_const 2)
  let g := fun z => envelope B V C z + ∫ x, envelope B V C x ∂law
  have hg : MemLp g 2 law := (square B V C).add (memLp_const _)
  refine ⟨hf,?_⟩
  have hh : Integrable (fun z => 2*a*g z + g z^2) law :=
    ((hg.integrable (by norm_num)).const_mul _).add hg.integrable_sq
  have hi2 : Integrable (fun z : X × Pair => 2*a*g z.2 + g z.2^2) (ν.prod law) :=
    (measurePreserving_snd (μ:=ν)).integrable_comp_of_integrable hh
  refine hi2.mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have hn : |ξ z.1 z.2| ≤ g z.2 := envelope_bound hr hb (ht' _) (hc' _) _ _
  simp only [Real.norm_eq_abs,f]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ha _) (by norm_num)) hn
      (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans (ha z.1)))
  · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hn _

theorem bound (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B)
    (hμ : fresh μ p) {j : ℕ} (hj : j < p)
    (v t c b : Past → ℝ) (hv : Measurable v) (ht : Measurable t)
    (hc : Measurable c) (hm : Measurable b)
    (ht' : ∀ x, t x ^ 2 ≤ V) (hc' : ∀ x, |c x| ≤ C)
    {a : ℝ} (ha : ∀ x, |b x| ≤ a) :
    let Y := fun x : Past =>
      let u := before j x
      let ξ := noise rd (v u) (t u) (c u) (x.2 j)
      2*b u*ξ + ξ^2
    Integrable Y μ ∧ (∫ x, Y x ∂μ) ≤ ∫ z, envelope B V C z ^ 2 ∂law := by
  intro Y
  let ν := μ.map (before j)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (before_meas j).aemeasurable).mpr inferInstance
  let ξ := fun x => noise rd (v x) (t x) (c x)
  let f := fun z : Past × Pair => 2*b z.1*ξ z.1 z.2 + ξ z.1 z.2 ^ 2
  obtain ⟨hf,hi'⟩ := product (ν:=ν) hr hb v t c b hv ht hc hm ht' hc' ha
  have hl : IdentDistrib Y f μ (ν.prod law) := by
    have hx : Measurable (fun x : Past => (before j x,x.2 j)) :=
      (before_meas j).prodMk (by fun_prop)
    exact ⟨(hf.comp hx).aemeasurable,hf.aemeasurable,by
      rw [show ν.prod law = _ from (hμ j hj).symm,Measure.map_map hf hx]; rfl⟩
  have hi := hl.integrable_iff.mpr hi'
  have h := fun x => moments hr hb (ht' x) (hc' x) (v x)
  exact ⟨hi,increment (ν:=ν) (ρ:=law) b ξ (fun x => (h x).2.2.1) (fun x => (h x).2.1)
    (fun x => (h x).2.2.2.1) (fun x => (h x).2.2.2.2) hi hl⟩

theorem maximal (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B)
    (hμ : fresh μ p) (v t c : ℕ → Past → ℝ)
    (hv : ∀ j, Measurable (v j)) (ht : ∀ j, Measurable (t j))
    (hc : ∀ j, Measurable (c j))
    (ht' : ∀ j x, t j x ^ 2 ≤ V) (hc' : ∀ j x, |c j x| ≤ C)
    (S : ℕ → Past → ℝ) (hs : ∀ j, Measurable (S j))
    (had : ∀ j i, i ≤ j → ∀ x, S i (before j x) = S i x)
    (h0 : ∀ x, S 0 x = 0)
    (hstep : ∀ j < p, ∀ x, S (j+1) x = S j x +
      noise rd (v j (before j x)) (t j (before j x)) (c j (before j x)) (x.2 j))
    {a : ℝ} (ha : 0 < a) :
    μ.real {x | ∃ j ≤ p, a < |S j x|} ≤
      p*(∫ z, envelope B V C z ^ 2 ∂law)/a^2 := by
  classical
  have h (j : ℕ) (hj : j < p) : Integrable (change S a j) μ ∧
      (∫ x, change S a j x ∂μ) ≤ ∫ z, envelope B V C z ^ 2 ∂law := by
    let E := alive S a j
    have he : MeasurableSet E := Crossing.measurable S hs a j
    have hC : 0 ≤ C := (abs_nonneg _).trans (hc' j 0)
    have h1 (x : Past) : |E.indicator (c j) x| ≤ C := by
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]; exact hc' j x
      rw [Set.indicator_of_notMem hx,abs_zero]; exact hC
    have h2 (x : Past) : |E.indicator (S j) x| ≤ a := by
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]; exact hx j le_rfl
      rw [Set.indicator_of_notMem hx,abs_zero]; exact ha.le
    have hh := bound hr hb hμ hj (v j) (t j) _ _ (hv j) (ht j)
      ((hc j).indicator he) ((hs j).indicator he) (ht' j) h1 h2
    let Y := fun x : Past =>
      let u := before j x
      let ξ := noise rd (v j u) (t j u) (E.indicator (c j) u) (x.2 j)
      2*E.indicator (S j) u*ξ + ξ^2
    have heq : change S a j = Y := by
      funext x
      have hx : before j x ∈ E ↔ x ∈ E := by
        constructor <;> intro h i hi
        · rw [← had j i hi]; exact h i hi
        · rw [had j i hi]; exact h i hi
      unfold change Y
      by_cases h : x ∈ E
      · rw [Set.indicator_of_mem h]
        simp only [Set.indicator_of_mem (hx.mpr h),had j j le_rfl,hstep j hj]
        ring
      · rw [Set.indicator_of_notMem h]
        simp [Set.indicator_of_notMem (mt hx.mp h),noise,centre,loss]
    rw [heq]
    exact hh
  exact Crossing.maximal S hs h0 ha (fun j hj => (h j hj).1) (fun j hj => (h j hj).2)
end
end GaussianComparison.Quant.Innovation
