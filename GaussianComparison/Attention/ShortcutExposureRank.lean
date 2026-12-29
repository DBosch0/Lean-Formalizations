import GaussianComparison.Attention.ShortcutExposure

/-! Paper VII, Proposition C.1. Dimension of the unseen space and the innovation radius. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology GaussianComparison.Gauss
open scoped InnerProductSpace NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {w : E}

def unseenRank (P : E →L[ℝ] E) := finrank ℝ (LinearMap.range P.toLinearMap)

theorem unseenRank_drop (hP : WeightProj P) (hw : P w = w) (hu : ‖w‖ = 1) :
    unseenRank (dropWeight P w) + 1 = unseenRank P := by
  let A := LinearMap.range (dropWeight P w).toLinearMap
  let B := Submodule.span ℝ ({w} : Set E)
  have h₀ : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hB : finrank ℝ B = 1 := finrank_span_singleton h₀
  have ha : A ⊔ B = LinearMap.range P.toLinearMap := by
    apply le_antisymm
    · refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x,rfl⟩
        exact ⟨dropWeight P w x,by
          change P (dropWeight P w x) = dropWeight P w x
          rw [dropWeight_apply,map_sub,map_smul,hP.1,hw]⟩
      · intro z hz
        rw [Set.mem_singleton_iff] at hz
        exact ⟨w,hw.trans hz.symm⟩
    · rintro _ ⟨x,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,B.smul_mem ⟪w,x⟫_ℝ
        (Submodule.subset_span (Set.mem_singleton w)),by
          change dropWeight P w x + _ = P x
          rw [dropWeight_apply,sub_add_cancel]⟩
  have hb : A ⊓ B = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨y,hy⟩ := hx.1
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hx.2
    have ht : dropWeight P w x = x := by
      rw [← hy]
      exact (weight_drop hP hw hu).1.1 _
    rw [← hr,map_smul,(weight_drop hP hw hu).2,smul_zero] at ht
    exact hr.symm.trans ht.symm
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [ha,hb,finrank_bot,add_zero,hB] at h
  exact h.symm

def halfChi (k : ℕ) :=
  (gaussPi k).map (fun z => (√(∑ i, z i^2))/2)

variable [MeasurableSpace E] [BorelSpace E]

theorem range_gaussian (hP : WeightProj P) :
    MeasurePreserving P.rangeRestrict (stdGaussian E)
      (stdGaussian (LinearMap.range P.toLinearMap)) := by
  refine ⟨P.rangeRestrict.continuous.measurable,Measure.ext_of_charFun ?_⟩
  funext w
  have he (x : E) : ⟪P.rangeRestrict x,w⟫_ℝ = ⟪x,(w:E)⟫_ℝ := by
    obtain ⟨y,hy⟩ := w.property
    change ⟪P x,(w:E)⟫_ℝ = _
    rw [← hP.2,← hy]
    change ⟪x,P (P y)⟫_ℝ = ⟪x,P y⟫_ℝ
    rw [hP.1]
  rw [charFun_apply,integral_map P.rangeRestrict.continuous.measurable.aemeasurable (by fun_prop)]
  simp_rw [he]
  rw [← charFun_apply,charFun_stdGaussian,charFun_stdGaussian]
  rfl

theorem norm_halfChi :
    MeasurePreserving (fun z : E => ‖z‖/2) (stdGaussian E) (halfChi (finrank ℝ E)) := by
  let b := stdOrthonormalBasis ℝ E
  have hp : MeasurePreserving (fun x : Fin (finrank ℝ E) → ℝ => ∑ i, x i • b i)
      (gaussPi (finrank ℝ E)) (stdGaussian E) :=
    ⟨by fun_prop,(stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  have hn (x : Fin (finrank ℝ E) → ℝ) : ‖∑ j, x j • b j‖^2 = ∑ j, x j^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    simp [inner_sum,real_inner_smul_left,real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal,sq]
  refine ⟨by fun_prop,?_⟩
  rw [← hp.map_eq,Measure.map_map (by fun_prop) hp.measurable,halfChi]
  congr 1
  funext x
  rw [Function.comp_apply,← hn,sqrt_sq (norm_nonneg _)]

theorem innovation_radius_law (hP : WeightProj P) :
    MeasurePreserving (fun y : E => ‖P y‖/2) (stdGaussian E) (halfChi (unseenRank P)) :=
  norm_halfChi.comp (range_gaussian hP)

theorem projected_ne_zero (hP : WeightProj P) (hp : P ≠ 0) :
    ∀ᵐ y ∂stdGaussian E, P y ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x, P x ≠ 0 := by
    by_contra! h
    exact hp (ContinuousLinearMap.ext h)
  obtain ⟨hw,hu,_⟩ := weightDir_props hP hx
  have hl := field_law (weightDir P x)
  have he : fieldVar (weightDir P x) = 1/4 := by
    ext
    rw [fieldVar_coe,hu]
    norm_num
  rw [he] at hl
  have h : ∀ᵐ y ∂gaussianReal 0 (1/4), y ≠ 0 :=
    (gaussianReal_absolutelyContinuous 0 (by norm_num : (1/4:ℝ≥0) ≠ 0)).ae_le
      (show ∀ᵐ y : ℝ ∂volume, y ≠ 0 by rw [ae_iff]; simp)
  filter_upwards [hl.quasiMeasurePreserving.ae h] with y hy
  intro hz
  apply hy
  rw [field,innerSL_apply_apply,real_inner_smul_left,← hw,← hP.2,hz,inner_zero_right,mul_zero]


variable {n : ℕ}

abbrev innovationLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) :=
  (stdGaussian E).prod (sampleLaw (pairLaw (1/4)) n)

theorem radius_column_law (hP : WeightProj P) (m : ℕ) :
    MeasurePreserving (fun x => (‖P x.1‖/2,x.2))
      (innovationLaw E m) ((halfChi (unseenRank P)).prod (sampleLaw (pairLaw (1/4)) m)) :=
  (innovation_radius_law hP).prod (MeasurePreserving.id _)

def reconstruct (P : E →L[ℝ] E) (q : ExposureRows n) (y : E)
    (b : ExposureRows n) (X : TrainingPairs E n) :=
  refreshRows q y (injectDesign (weightDir P y) b X)

theorem reconstruct_law (hP : WeightProj P) (hp : P ≠ 0)
    {q : ExposureRows n} (hq : rowMass q = 1) :
    MeasurePreserving (fun x => reconstruct P q x.1.1 x.1.2 x.2)
      ((innovationLaw E n).prod (sampleLaw (tokenLaw E) n)) (sampleLaw (tokenLaw E) n) := by
  have hi : MeasurePreserving (fun x => (x.1,injectDesign (weightDir P x.1) x.2.1 x.2.2))
      ((stdGaussian E).prod (splitLaw E n)) ((stdGaussian E).prod (sampleLaw (tokenLaw E) n)) := by
    refine (MeasurePreserving.id _).skew_product (g := fun y (X : ExposureRows n × TrainingPairs E n) =>
      injectDesign (weightDir P y) X.1 X.2) ?_ ?_
    · unfold Function.uncurry injectDesign injectPair injectField transversePart weightDir
      fun_prop
    · filter_upwards [projected_ne_zero hP hp] with y hy
      exact (injectDesign_law (weightDir_props hP hy).2.1 n).map_eq
  exact (refresh_law hq).comp (hi.comp (measurePreserving_prodAssoc _ _ _))

theorem innovation_ae (hP : WeightProj P) (hp : P ≠ 0) (m : ℕ) :
    ∀ᵐ x ∂innovationLaw E m, P x.1 ≠ 0 :=
  measurePreserving_fst.quasiMeasurePreserving.ae (projected_ne_zero hP hp)

end
end GaussianComparison.Attention.Shortcut
