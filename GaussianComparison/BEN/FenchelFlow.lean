import GaussianComparison.BEN.PrincipleDomain

/-! Paper I, the dual BEN principle. Work with the graph of the conjugate on
its finite domain. The gradient of the loss need not be injective. -/
open MeasureTheory Set
open scoped NNReal
namespace GaussianComparison.BENP

/-- Real-valued representation of the Fenchel conjugate on its effective domain. -/
structure ConjugateGraph (f ψ : ℝ → ℝ) (D : Set ℝ) : Prop where
  dom : ∀ v, v ∈ D ↔ BddAbove (range fun x => v * x - f x)
  value : ∀ v ∈ D, IsLUB (range fun x => v * x - f x) (ψ v)

private lemma contact {f g ψ : ℝ → ℝ} {D : Set ℝ} (hf : SC f g 0)
    (hc : ConjugateGraph f ψ D) (x : ℝ) :
    g x ∈ D ∧ ψ (g x) = g x * x - f x := by
  have hub : g x * x - f x ∈ upperBounds (range fun u => g x * u - f u) := by
    rintro _ ⟨u, rfl⟩
    dsimp
    nlinarith [hf.low x u]
  have hm := (hc.dom _).2 ⟨_, hub⟩
  exact ⟨hm, le_antisymm ((hc.value _ hm).2 hub) ((hc.value _ hm).1 (mem_range_self x))⟩

private lemma support {f g ψ : ℝ → ℝ} {D : Set ℝ} (hf : SC f g 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hc : ConjugateGraph f ψ D) (x : ℝ) :
    StrictConvOnDom {g x} D ψ (fun _ => x) := by
  have he := (contact hf hc x).2
  refine ⟨⟨?_⟩, ?_⟩
  · rintro _ rfl v hv
    have hvx : v * x - f x ≤ ψ v := (hc.value _ hv).1 (mem_range_self x)
    unfold breg
    nlinarith
  · rintro _ rfl v hv hb
    unfold breg at hb
    have hmin : IsLocalMin (fun u => f u - v * u) x := by
      refine Filter.Eventually.of_forall fun u => ?_
      have hvu : v * u - f u ≤ ψ v := (hc.value _ hv).1 (mem_range_self u)
      change f x - v * x ≤ f u - v * u
      nlinarith
    have h := hmin.hasDerivAt_eq_zero ((hd x).sub ((hasDerivAt_id' x).const_mul v))
    simpa using sub_eq_zero.mp h

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {T : ℝ} {A L : ℝ≥0} {g : ι → ℝ → ℝ} {b : ℝ → ℝ}
  {l : ι → ℝ → ℝ} {r : ℝ → ℝ} {ψ : ι → ℝ → ℝ} {D : ι → Set ℝ}

private lemma compL2 {u f : ℝ → ℝ} (h : LipschitzWith A f) (hu : MemLp u 2 (μT T)) :
    MemLp (fun t => f (u t)) 2 (μT T) := by
  refine ((memLp_const (‖f 0‖ : ℝ)).add (hu.norm.const_mul (A : ℝ))).mono'
    (h.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable) ?_
  filter_upwards with t
  have hp := h.norm_sub_le (u t) 0
  rw [sub_zero] at hp
  change ‖f (u t)‖ ≤ ‖f 0‖ + (A : ℝ) * ‖u t‖
  linarith [norm_sub_norm_le (f (u t)) (f 0)]

variable (X : ι → κ → ℝ) (h : ι → ℝ → ℝ) (k : κ → ℝ → ℝ)

private noncomputable def arg (t : ℝ) (w : κ → ℝ) (i : ι) :=
  (∑ j, X i j * w j) + h i t

noncomputable def fenchelField (g : ι → ℝ → ℝ) (b : ℝ → ℝ) (t : ℝ) (w : κ → ℝ) (j : κ) :=
  -(∑ i, X i j * g i (arg X h t w i)) - b (w j) - k j t

private lemma rhsLip (hg : ∀ i, LipschitzWith A (g i)) (hb : LipschitzWith L b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x y, ‖fenchelField X h k g b t x - fenchelField X h k g b t y‖ ≤ C * ‖x - y‖ := by
  let R := fun i => ∑ j, ‖X i j‖
  have hR : ∀ i, 0 ≤ R i := fun i => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(∑ i, R i * ((A : ℝ) * R i)) + L,
    add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hR i) (mul_nonneg A.coe_nonneg (hR i))) L.coe_nonneg, ?_⟩
  intro t x y
  have hx : ∀ i, ‖arg X h t x i - arg X h t y i‖ ≤ R i * ‖x - y‖ := by
    intro i
    unfold arg R
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (hR i) (mul_nonneg A.coe_nonneg (hR i)))
    L.coe_nonneg) (norm_nonneg _))).2
  intro j
  simp only [Pi.sub_apply, fenchelField]
  rw [sub_sub_sub_cancel_right, sub_sub_sub_comm, neg_sub_neg]
  rw [add_mul, Finset.sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((hb.norm_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) L.coe_nonneg)))
  rw [norm_sub_rev, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul (Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)) (((hg i).norm_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left (hx i) A.coe_nonneg)) (norm_nonneg _) (hR i)

/-- The dual BEN principle with row-dependent losses and paired L² sources.
The conjunction includes existence and uniqueness of the integral flow, the
saddle inequalities, the zero value and uniqueness under strict convexity of r. -/
theorem ben_fenchel_flow (hl : ∀ i, SC (l i) (g i) 0) (hd : ∀ i x, HasDerivAt (l i) (g i x) x)
    (hc : ∀ i, ConjugateGraph (l i) (ψ i) (D i)) (hr : SC r b 0)
    (hg : ∀ i, LipschitzWith A (g i)) (hb : LipschitzWith L b)
    (hh : ∀ i, MemLp (h i) 2 (μT T)) (hk : ∀ j, MemLp (k j) 2 (μT T)) (hT : 0 < T) :
    ∃ z : Path ι κ,
      (∀ i t, z.v2 i t = g i ((∑ j, X i j * z.w j t) + h i t)) ∧
      z.v1 = z.v2 ∧ (∀ j t, z.ρ j t = -z.w j t) ∧
      (∀ t ∈ Ioc 0 T, ∀ j, z.a j t = -(∑ i, X i j * z.v2 i t) - b (z.w j t) - k j t) ∧
      (∀ w : ℝ → κ → ℝ, ContinuousOn w (Icc 0 T) →
        (∀ t ∈ Icc 0 T, w t = ∫ u in (0 : ℝ)..t, fenchelField X h k g b u (w u)) →
        ∀ t ∈ Icc 0 T, ∀ j, w t j = z.w j t) ∧
      IsSaddleDom X D univ ψ r h k T z ∧ actSrc X ψ r h k T z = 0 ∧
      (StrictConv r b → ∀ y, IsSaddleDom X D univ ψ r h k T y →
        (∀ j, y.w j =ᵐ[μT T] z.w j) ∧ (∀ i, y.v2 i =ᵐ[μT T] z.v2 i) ∧
        (∀ i, y.v1 i =ᵐ[μT T] z.v1 i) ∧ ∀ j, y.ρ j =ᵐ[μT T] z.ρ j) := by
  obtain ⟨C, hC, lip⟩ := rhsLip X h k hg hb
  have ha : ∀ (w : ℝ → κ → ℝ), Continuous w →
      ∀ j, MemLp (fun t => fenchelField X h k g b t (w t) j) 2 (μT T) := by
    intro w hw j
    have hw' := fun j => memLp_cont hT ((continuous_apply j).comp hw).continuousOn
    refine (((memLp_finsetSum Finset.univ fun i _ => (compL2 (hg i) ?_).const_mul
      (X i j)).neg).sub (compL2 hb (hw' j))).sub (hk j)
    exact (memLp_finsetSum Finset.univ fun m _ => (hw' m).const_mul (X i m)).add (hh i)
  have hint : ∀ w, Continuous w →
      IntervalIntegrable (fun t => fenchelField X h k g b t (w t)) volume 0 T := fun w hw =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      (integrable_pi_iff.2 fun j => (ha w hw j).integrable one_le_two)
  obtain ⟨w, hw, he, hu⟩ := BENRow.caratheodory_existsUnique hT.le hC 0
    (fenchelField X h k g b) (fun t _ => lip t) hint
  simp only [zero_add] at he hu
  let a := fun j t => fenchelField X h k g b t (w t) j
  have e : ∀ t ∈ Icc 0 T, ∀ j, prim (a j) t = w t j := by
    intro t ht j
    have hi := (hint w hw).mono_set (show uIcc 0 t ⊆ uIcc 0 T by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
    exact ((ContinuousLinearMap.proj j : (κ → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hi).trans
      (congrArg (fun v => v j) (he t ht).symm)
  let u := fun i t => (∑ j, X i j * prim (a j) t) + h i t
  let v := fun i t => g i (u i t)
  let z : Path ι κ := ⟨a, v, v, fun j t => -prim (a j) t⟩
  have ha' : ∀ j, MemLp (a j) 2 (μT T) := ha w hw
  have hw' := fun j => memLp_prim hT (ha' j)
  have hi : ∀ i, MemLp (u i) 2 (μT T) := fun i =>
    (memLp_finsetSum Finset.univ fun j _ => (hw' j).const_mul (X i j)).add (hh i)
  have hv : ∀ i, MemLp (v i) 2 (μT T) := fun i => compL2 (hg i) (hi i)
  have hv' : ∀ i, Integrable (fun t => ψ i (v i t)) (μT T) := by
    intro i
    exact (((hv i).integrable_mul (hi i)).sub ((hl i).int (hi i))).congr
      (Filter.Eventually.of_forall fun t => (contact (hl i) (hc i) (u i t)).2.symm)
  have hm : ∀ i, ∀ᵐ t ∂(μT T), v i t ∈ D i := fun i =>
    Filter.Eventually.of_forall fun t => (contact (hl i) (hc i) (u i t)).1
  have hz : z.AdmDom D univ ψ r T := by
    refine ⟨⟨ha', hv, hv, fun j => (hw' j).neg⟩, hv', hv', fun j => hr.int (hw' j),
      fun j => hr.int ((hw' j).neg.neg), hm, hm, fun _ => Filter.Eventually.of_forall fun _ =>
        mem_univ _, fun _ => Filter.Eventually.of_forall fun _ => mem_univ _⟩
  have hf : SupportFlow X (fun t i _ => u i t) b h k T z := by
    refine ⟨hz.adm, fun _ _ _ => rfl, ?_, rfl, fun _ _ => rfl⟩
    intro t ht j
    simp only [z, Path.w, v, u, e t (Ioc_subset_Icc_self ht)]
    rfl
  have hs := fun t i => support (hl i) (hd i) (hc i) (u i t)
  have hbase : ∀ i, ∀ᵐ t ∂(μT T), z.v2 i t ∈ ({g i (u i t)} : Set ℝ) :=
    fun _ => Filter.Eventually.of_forall fun _ => rfl
  obtain ⟨hsad, hval⟩ := ben_saddle_dom_src_support (base := fun t i => {g i (u i t)})
    (fun t i => (hs t i).toConvexOnDom) hr.convexOnDom hh hk hT hf hz hbase hz.mem_w
  refine ⟨z, fun _ _ => rfl, rfl, fun _ _ => rfl, hf.grad, ?_, hsad, hval, ?_⟩
  · intro y hy hy' t ht j
    rw [hu y hy hy' ht]
    exact (e t ht j).symm
  · intro hs' y hy
    exact ben_unique_dom_src_support (base := fun t i => {g i (u i t)}) hs
      hs'.strictConvOnDom hh hk hT hf hz hbase hz.mem_w hy

/-- The effective domain and the conjugate in the manuscript supply the graph. -/
theorem conjugateGraph_sup (f : ℝ → ℝ) :
    ConjugateGraph f (fun v => sSup (range fun x => v * x - f x))
      {v | BddAbove (range fun x => v * x - f x)} :=
  ⟨fun _ => Iff.rfl, fun _ hv => isLUB_csSup (range_nonempty _) hv⟩

/-- No growth or support assumption is needed in addition to the paper's
convexity, smoothness and second derivative bound. -/
theorem fenchel_hyp_of_C2 {f : ℝ → ℝ} (hc : ContDiff ℝ 2 f)
    (hf : ConvexOn ℝ univ f) (hb : ∀ x, |deriv (deriv f) x| ≤ (A : ℝ)) :
    SC f (deriv f) 0 ∧ (∀ x, HasDerivAt f (deriv f x) x) ∧ LipschitzWith A (deriv f) ∧
      (StrictConvexOn ℝ univ f → StrictConv f (deriv f)) := by
  have hd := hc.differentiable (by norm_num)
  have hg : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).1 hc).2.2
  have hl : LipschitzWith A (deriv f) := by
    refine lipschitzWith_of_nnNorm_deriv_le (hg.differentiable (by norm_num)) fun u => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact hb u
  have hs : ∀ x y, f x + deriv f x * (y - x) ≤ f y := by
    intro x y
    rcases lt_trichotomy x y with h|rfl|h
    · have ht := hf.deriv_le_slope (mem_univ _) (mem_univ _) h (hd x)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at ht
      linarith
    · simp
    · have ht := hf.slope_le_deriv (mem_univ _) (mem_univ _) h (hd x)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at ht
      linarith
  have hsc : SC f (deriv f) 0 := by
    refine ⟨hc.continuous, fun x y => by simpa using hs x y,
      |f 0| + |deriv f 0| + A, fun u => ?_⟩
    have he := hl.dist_le_mul u 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at he
    have h1 : |deriv f u| ≤ |deriv f 0| + A * |u| := by
      linarith [abs_sub_abs_le_abs_sub (deriv f u) (deriv f 0)]
    have h2 : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (deriv f 0))
    have h4 := mul_le_mul_of_nonneg_right h1 (abs_nonneg u)
    rw [add_mul, mul_assoc, ← sq, sq_abs] at h4
    have h5 : deriv f u * u ≤ |deriv f u| * |u| := by rw [← abs_mul]; exact le_abs_self _
    have h6 : -(deriv f 0 * u) ≤ |deriv f 0| * |u| := by rw [← abs_mul]; exact neg_le_abs _
    have h7 := mul_nonneg (abs_nonneg (f 0)) (sq_nonneg u)
    apply abs_le.mpr
    constructor
    · nlinarith [hs 0 u, neg_le_abs (f 0), A.coe_nonneg, mul_nonneg A.coe_nonneg (sq_nonneg u)]
    · nlinarith [hs u 0, le_abs_self (f 0), A.coe_nonneg]
  refine ⟨hsc, fun x => (hd x).hasDerivAt, hl, fun h => ⟨hsc, ?_⟩⟩
  intro x y e
  rcases lt_trichotomy x y with hxy|he|hyx
  · have ht := h.deriv_lt_slope (mem_univ _) (mem_univ _) hxy (hd x)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hxy)] at ht
    linarith
  · exact he
  · have ht := h.slope_lt_deriv (mem_univ _) (mem_univ _) hyx (hd x)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hyx)] at ht
    linarith

end GaussianComparison.BENP
