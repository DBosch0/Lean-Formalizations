import GaussianComparison.Quant.VarianceDrift

/-! Uniform rounding stability under positive radial perturbations.
The two endpoint scales can be compared without any lower variance bound. -/
namespace GaussianComparison.Quant.RadialRound
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
noncomputable section

def band (f : ℝ → ℝ) (q : ℝ) := if f 0 < q then {x | q ≤ f x} else {x | f x < q}

theorem nested {f : ℝ → ℝ} (hf : Monotone f) (q x : ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h : x/b ∈ band f q) :
    x/a ∈ band f q := by
  have hb := ha.trans_le hab
  unfold band at *
  split at h
  · next hq =>
    rw [ite_eq_left hq]
    have hx : 0 < x := by
      by_contra! hn
      exact hq.not_ge (le_trans h (hf (div_nonpos_of_nonpos_of_nonneg hn hb.le)))
    exact le_trans h (hf (div_le_div_of_nonneg_left hx.le ha hab))
  · next hq =>
    rw [ite_eq_right hq]
    have hx : x < 0 := by
      by_contra! hn
      exact (not_lt.mp hq).not_gt ((hf (div_nonneg hn hb.le)).trans_lt h)
    exact (hf (by rw [div_le_div_iff₀ ha hb]; exact mul_le_mul_of_nonpos_left hab hx.le)).trans_lt h

theorem ordered_set (s : Set ℝ) (hs : MeasurableSet s)
    {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) :
    (gaussianReal 0 a).real s - (gaussianReal 0 b).real s ≤ 1-√(a:ℝ)/√(b:ℝ) := by
  have h := VarianceDrift.ordered ha hab (s.indicator fun _ => (1:ℝ))
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    ((integrable_const _).indicator hs) ((integrable_const _).indicator hs)
  rw [integral_indicator hs,integral_indicator hs,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  have hb : 0 < (b:ℝ) := ha.trans_le hab
  have he : √(a:ℝ)/√(b:ℝ) * (gaussianReal 0 a).real s ≤ (gaussianReal 0 b).real s := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (√(b:ℝ))]
    exact h
  have hh : √(a:ℝ)/√(b:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (sqrt_le_sqrt hab)
  have h1 : (gaussianReal 0 a).real s ≤ 1 := (measureReal_mono (subset_univ s)).trans_eq probReal_univ
  linarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h1)]

def shell (f : ℝ → ℝ) (q a b : ℝ) :=
  {x | x/a ∈ band f q} \ {x | x/b ∈ band f q}

theorem mass {f : ℝ → ℝ} (hf : Monotone f) (q : ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (v : ℝ≥0) :
    (gaussianReal 0 v).real (shell f q a b) ≤ 1-a/b := by
  have hs : MeasurableSet (band f q) := by
    unfold band
    split
    · exact measurableSet_le measurable_const hf.measurable
    exact measurableSet_lt hf.measurable measurable_const
  have hb := ha.trans_le hab
  let V := fun c : ℝ => NNReal.mk ((c⁻¹)^2) (sq_nonneg _)*v
  have hmap (c : ℝ) :
      (gaussianReal 0 v).real {x | x/c ∈ band f q} = (gaussianReal 0 (V c)).real (band f q) := by
    have h := gaussianReal_map_const_mul (μ:=0) (v:=v) c⁻¹
    rw [mul_zero] at h
    unfold V
    rw [measureReal_def,measureReal_def,← h,Measure.map_apply (by fun_prop) hs]
    simp only [div_eq_inv_mul]
    rfl
  have hsub : {x | x/b ∈ band f q} ⊆ {x | x/a ∈ band f q} := fun x => nested hf q x ha hab
  rw [shell,measureReal_sdiff hsub (hs.preimage (show Measurable fun x : ℝ => x/b by fun_prop)),
    hmap,hmap]
  by_cases hz : v = 0
  · simp only [hz,V,mul_zero,sub_self]
    exact sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have hv : 0 < (v:ℝ) := by exact_mod_cast (pos_of_ne_zero hz)
  have hp : 0 < V b := by change 0 < (b⁻¹)^2*(v:ℝ); positivity
  have ht : V b ≤ V a := by
    change (b⁻¹)^2*(v:ℝ) ≤ (a⁻¹)^2*(v:ℝ)
    gcongr
  have he := ordered_set _ hs.compl hp ht
  rw [probReal_compl_eq_one_sub hs,probReal_compl_eq_one_sub hs] at he
  have hh : √(V b:ℝ)/√(V a:ℝ) = a/b := by
    change √((b⁻¹)^2*(v:ℝ))/√((a⁻¹)^2*(v:ℝ)) = a/b
    rw [sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_sq (by positivity),
      sqrt_sq (by positivity)]
    field_simp
  rw [hh] at he
  linarith
theorem change {f : ℝ → ℝ} (hf : Monotone f) (grid : Finset ℝ) (hg : ∀ x, f x ∈ grid)
    {a b c x : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (h2 : 1 ≤ b)
    (hc : c ∈ Icc a b) (h : f (x/c) ≠ f x) :
    ∃ q : grid, x ∈ shell f q a b := by
  have H (q : ℝ) (hne : (x/c ∈ band f q) ≠ (x ∈ band f q)) :
      x ∈ shell f q a b := by
    have h3 := nested hf q x ha hc.1
    have h4 := nested hf q x ha h1
    have h5 := nested hf q x (ha.trans_le hc.1) hc.2
    have h6 := nested hf q x zero_lt_one h2
    rw [div_one] at h4 h6
    constructor
    · by_contra hh
      exact hne (propext (iff_of_false (mt h3 hh) (mt h4 hh)))
    · exact fun hh => hne (propext (iff_of_true (h5 hh) (h6 hh)))
  rcases lt_or_gt_of_ne h with hx|hx
  · refine ⟨⟨f x,hg _⟩,H _ ?_⟩
    unfold band
    split <;> simp [hx,hx.not_ge]
  · refine ⟨⟨f (x/c),hg _⟩,H _ ?_⟩
    unfold band
    split <;> simp [hx,hx.not_ge]

theorem disagreement {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : Monotone f)
    (grid : Finset ℝ) (hg : ∀ x, f x ∈ grid)
    {v : ℝ≥0} {X : Ω → ℝ} (hx : IdentDistrib X id μ (gaussianReal 0 v))
    (c : Ω → ℝ) {a b : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (h2 : 1 ≤ b) :
    μ.real {ω | f (X ω/c ω) ≠ f (X ω)} ≤
      μ.real {ω | c ω ∉ Icc a b} + grid.card*(1-a/b) := by
  let E := fun q : grid => {ω | X ω ∈ shell f q a b}
  have he (q : grid) : μ.real (E q) ≤ 1-a/b := by
    have hs : MeasurableSet (band f q) := by
      unfold band
      split
      · exact measurableSet_le measurable_const hf.measurable
      exact measurableSet_lt hf.measurable measurable_const
    have hm : MeasurableSet (shell f q a b) := (hs.preimage
      (show Measurable fun x : ℝ => x/a by fun_prop)).diff (hs.preimage
      (show Measurable fun x : ℝ => x/b by fun_prop))
    exact (congrArg ENNReal.toReal (hx.measure_mem_eq hm)).le.trans (mass hf _ ha (h1.trans h2) v)
  have hu : μ.real (⋃ q, E q) ≤ grid.card*(1-a/b) := by
    refine (measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum
      (fun q _ => he q)).trans_eq ?_)
    simp; ring
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add_right hu _))
  intro ω hw
  by_cases hc : c ω ∈ Icc a b
  · exact Or.inr (mem_iUnion.mpr (change hf grid hg ha h1 h2 hc hw))
  exact Or.inl hc
end
end GaussianComparison.Quant.RadialRound
