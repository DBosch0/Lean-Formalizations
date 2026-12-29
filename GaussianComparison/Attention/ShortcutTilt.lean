import GaussianComparison.Attention.ShortcutReference

/-! Paper VII, growing horizons. Exact Gram correction for two retained axes. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Module
open scoped InnerProductSpace NNReal
noncomputable section

abbrev fourLaw := (pairLaw (1/4)).prod (pairLaw (1/4))
def sqDiff (z : ℝ × ℝ) := (z.1-z.2)^2

theorem transferReal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (h : MeasurePreserving f μ ν)
    {g : Y → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← h.map_eq] at hg ⊢
  exact (integral_map h.measurable.aemeasurable hg).symm

private theorem regroup (μ : Measure (ℝ × ℝ)) (ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℝ =>
      ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have h1 := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have h2 := (MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc ν μ ν).symm _)
  have h3 := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ν))
  have h4 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ ν ν)
  have h5 := (measurePreserving_prodAssoc μ μ (ν.prod ν)).symm _
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def readPair (v : E) (p : E × E) := (field v p.1,field v p.2)
def twoFields (u v : E) (p : E × E) := (readPair u p,readPair v p)
def gramWeight (d : ℝ) (p : E × E) := ‖(1/2:ℝ) • p.1 - (1/2:ℝ) • p.2‖^2/d

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u v w : E}

private theorem axisLaw (h : Axes u v) :
    MeasurePreserving (fun x => (field u x,field v x)) (stdGaussian E) (pairLaw (1/4)) := by
  have he : fieldVar v = 1/4 := by
    apply NNReal.eq
    simp [fieldVar_coe,h.unitV]
  have hf := field_split u v h.unitU h.orth
  rw [he] at hf
  exact hf

theorem twoFields_law (h : Axes u v) :
    MeasurePreserving (twoFields u v) (tokenLaw E) fourLaw :=
  (group_pairs teacherLaw teacherLaw).comp ((axisLaw h).prod (axisLaw h))

theorem third_law (h : Axes u v) (hw : ‖w‖ = 1)
    (hu : ⟪u,w⟫_ℝ = 0) (hv : ⟪v,w⟫_ℝ = 0) :
    MeasurePreserving (fun p => (twoFields u v p,readPair w p))
      (tokenLaw E) (fourLaw.prod (pairLaw (1/4))) := by
  have hg : HasGaussianLaw (fun x => ((field u x, field v x),field w x)) (stdGaussian E) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map
      (((field u).prod (field v)).prod (field w))
  have hi : IndepFun (fun x => (field u x,field v x)) (field w) (stdGaussian E) := by
    apply hg.indepFun_of_covariance_strongDual
    intro L M
    have hL : ⇑L ∘ (fun x => (field u x,field v x)) =
        ⇑(field (L (1,0) • u + L (0,1) • v)) := by
      funext x
      have e (a b : ℝ) : L (a,b) = a * L (1,0) + b * L (0,1) := by
        conv => lhs; rw [show (a,b) = a • ((1,0):ℝ × ℝ) + b • ((0,1):ℝ × ℝ) by ext <;> simp]
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rw [Function.comp_apply,e]
      simp only [field,innerSL_apply_apply,real_inner_smul_left,inner_add_left]
      ring
    have hM : ⇑M ∘ ⇑(field w) = ⇑(field (M 1 • w)) := by
      funext x
      have e (a : ℝ) : M a = a * M 1 := by simpa using M.map_smul a (1:ℝ)
      rw [Function.comp_apply,e]
      simp only [field,innerSL_apply_apply,real_inner_smul_left]
      ring
    rw [hL,hM,field_cov,inner_smul_right,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,hu,hv]
    ring
  have he : fieldVar w = 1/4 := by
    apply NNReal.eq
    simp [fieldVar_coe,hw]
  have hf : MeasurePreserving (fun x => ((field u x,field v x),field w x))
      (stdGaussian E) ((pairLaw (1/4)).prod teacherLaw) := by
    refine ⟨by fun_prop,?_⟩
    rw [hi.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
      (axisLaw h).map_eq,(field_law w).map_eq,he]
  exact ((group_pairs teacherLaw teacherLaw).prod (MeasurePreserving.id (pairLaw (1/4)))).comp
    ((regroup _ _).comp (hf.prod hf))


theorem mean_sqDiff : (∫ z, sqDiff z ∂pairLaw (1/4)) = 1/2 := by
  have hl := logit_integrable (gaussian_powers 0 (1/4) 2)
  have hs := Measure.measurePreserving_swap (μ := teacherLaw) (ν := teacherLaw)
  have he : sqDiff = fun z => teacherLogit z + teacherLogit z.swap := by
    ext z
    unfold sqDiff teacherLogit
    simp only [Prod.fst_swap,Prod.snd_swap]
    ring
  have hm : (∫ z, teacherLogit z ∂pairLaw (1/4)) = 1/4 := by
    simpa using shifted_logit 0 0 (1/4)
  rw [he]
  erw [integral_add hl (hs.integrable_comp_of_integrable hl),transferReal hs hl.aestronglyMeasurable]
  change (∫ z, teacherLogit z ∂pairLaw (1/4)) + (∫ z, teacherLogit z ∂pairLaw (1/4)) = _
  rw [hm]
  norm_num

abbrev Response := (ℝ × ℝ) × ℝ × ℝ → ℝ
structure Admissible (F : Response) : Prop where
  base : Integrable F fourLaw
  first : Integrable (fun z => sqDiff z.1 * F z) fourLaw
  second : Integrable (fun z => sqDiff z.2 * F z) fourLaw

theorem orthogonal_contribution (h : Axes u v) (hw : ‖w‖ = 1)
    (hu : ⟪u,w⟫_ℝ = 0) (hv : ⟪v,w⟫_ℝ = 0)
    {F : Response} (hf : Integrable F fourLaw) :
    Integrable (fun p => sqDiff (readPair w p) * F (twoFields u v p)) (tokenLaw E) ∧
    (∫ p, sqDiff (readPair w p) * F (twoFields u v p) ∂tokenLaw E) =
      (∫ z, F z ∂fourLaw)/2 := by
  have hi : Integrable sqDiff (pairLaw (1/4)) :=
    .of_integral_ne_zero (by rw [mean_sqDiff]; norm_num)
  have ht := third_law h hw hu hv
  have hm := hf.mul_prod hi
  simp_rw [mul_comm (sqDiff _)]
  refine ⟨ht.integrable_comp_of_integrable hm,?_⟩
  exact (transferReal ht hm.aestronglyMeasurable).trans
    ((integral_prod_mul F sqDiff).trans (by rw [mean_sqDiff]; ring))


omit [MeasurableSpace E] [BorelSpace E] in
theorem extend_axes (h : Axes u v) :
    ∃ (s : Finset E) (b : OrthonormalBasis s ℝ E) (i j : s), b i = u ∧ b j = v ∧ i ≠ j := by
  have ho : Orthonormal ℝ (Subtype.val : ↥({u,v} : Set E) → E) := by
    constructor
    · rintro ⟨x,hx⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact h.unitU
      · exact h.unitV
    · rintro ⟨x,hx⟩ ⟨y,hy⟩ hn
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
      change ⟪x,y⟫_ℝ = 0
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact (hn rfl).elim
      · exact h.orth
      · rw [real_inner_comm,h.orth]
      · exact (hn rfl).elim
  obtain ⟨s,b,hs,hb⟩ := ho.exists_orthonormalBasis_extension
  refine ⟨s,b,⟨u,hs (by simp)⟩,⟨v,hs (by simp)⟩,by rw [hb],by rw [hb],?_⟩
  intro he
  have e : u = v := congrArg Subtype.val he
  have hu := h.orth
  simp [e,h.unitV] at hu

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gram_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (p : E × E) : ∑ i, sqDiff (readPair (b i) p) =
      ‖(1/2:ℝ) • p.1 - (1/2:ℝ) • p.2‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (b i) _]
  simp only [sqDiff,readPair,field,innerSL_apply_apply,real_inner_smul_left,
    inner_sub_right,inner_smul_right,sq]


def gramCorrection (F : Response) :=
    (∫ z, sqDiff z.1 * F z ∂fourLaw) + (∫ z, sqDiff z.2 * F z ∂fourLaw) -
    (∫ z, F z ∂fourLaw)

theorem weighted_projection (h : Axes u v) {F : Response} (hf : Admissible F)
    {d : ℝ} (hd : d = finrank ℝ E) (hp : 0 < d) :
    Integrable (fun p => gramWeight d p * F (twoFields u v p)) (tokenLaw E) ∧
    (∫ p, gramWeight d p * F (twoFields u v p) ∂tokenLaw E) =
      (∫ z, F z ∂fourLaw)/2 + gramCorrection F / d := by
  classical
  obtain ⟨s,b,i,j,hi,hj,hij⟩ := extend_axes h
  let X := fun (k : s) (p : E × E) => sqDiff (readPair (b k) p) * F (twoFields u v p)
  let m := (∫ z, F z ∂fourLaw)/2
  let a := (∫ z, sqDiff z.1 * F z ∂fourLaw) - m
  let c := (∫ z, sqDiff z.2 * F z ∂fourLaw) - m
  have ht := twoFields_law h
  have he (k : s) : Integrable (X k) (tokenLaw E) ∧
      (∫ p, X k p ∂tokenLaw E) = m + (if k = i then a else 0) + (if k = j then c else 0) := by
    unfold X
    by_cases hki : k = i
    · subst k
      rw [hi,ite_eq_left rfl,ite_eq_right hij]
      exact ⟨ht.integrable_comp_of_integrable hf.first,
        (transferReal ht hf.first.aestronglyMeasurable).trans (by dsimp [a]; ring)⟩
    by_cases hkj : k = j
    · subst k
      rw [hj,ite_eq_right hki,ite_eq_left rfl]
      exact ⟨ht.integrable_comp_of_integrable hf.second,
        (transferReal ht hf.second.aestronglyMeasurable).trans (by dsimp [c]; ring)⟩
    rw [ite_eq_right hki,ite_eq_right hkj,add_zero,add_zero]
    exact orthogonal_contribution h (b.orthonormal.1 k)
      (by rw [← hi]; exact b.orthonormal.2 (Ne.symm hki))
      (by rw [← hj]; exact b.orthonormal.2 (Ne.symm hkj)) hf.base
  have hx : (fun p => gramWeight d p * F (twoFields u v p)) =
      fun p => (∑ k, X k p) / d := by
    funext p
    unfold X gramWeight
    rw [← Finset.sum_mul,gram_sum,div_mul_eq_mul_div]
  rw [hx]
  refine ⟨(integrable_finsetSum _ (fun k _ => (he k).1)).div_const d,?_⟩
  rw [integral_div,integral_finsetSum _ (fun k _ => (he k).1)]
  simp_rw [fun k => (he k).2]
  have hc : (Fintype.card s : ℝ) = d := by rw [hd,finrank_eq_card_basis b.toBasis]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,hc]
  unfold a c m gramCorrection
  field_simp
  ring


open Filter Topology in
theorem weighted_projection_limit (F : Response) :
    Tendsto (fun d : ℝ => (∫ z, F z ∂fourLaw)/2 + gramCorrection F / d)
      atTop (𝓝 ((∫ z, F z ∂fourLaw)/2)) := by
  simpa using (tendsto_const_nhds (x := (∫ z, F z ∂fourLaw)/2)).add
    (tendsto_const_nhds (x := gramCorrection F) |>.div_atTop (show Tendsto (fun d : ℝ => d) atTop atTop from tendsto_id))

end
end GaussianComparison.Attention.Shortcut
