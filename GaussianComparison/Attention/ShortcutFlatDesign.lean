import GaussianComparison.Attention.ShortcutDesignVariation
import GaussianComparison.Gaussian.Conc

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module GaussianComparison.Gauss
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d : ℕ}

abbrev DesignIndex (n d : ℕ) := (Fin n ⊕ Fin n) × Fin d

def decodeVector (b : OrthonormalBasis (Fin d) ℝ E) (x : Fin d → ℝ) :=
  ∑ j, x j • b j

def decodeDesign (b : OrthonormalBasis (Fin d) ℝ E) (x : EuclideanSpace ℝ (DesignIndex n d)) :
    TrainingPairs E n :=
  fun i => (decodeVector b (fun j => x (.inl i,j)),decodeVector b (fun j => x (.inr i,j)))

theorem decode_vector_sq (b : OrthonormalBasis (Fin d) ℝ E) (x y : Fin d → ℝ) :
    ‖decodeVector b x-decodeVector b y‖^2 = ∑ j, (x j-y j)^2 := by
  have hi (z : Fin d → ℝ) : b.repr (decodeVector b z) = WithLp.toLp 2 z := by
    apply b.repr.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact b.sum_repr_symm (WithLp.toLp 2 z)
  rw [← b.repr.norm_map, map_sub,hi,hi,EuclideanSpace.norm_eq,sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs]

theorem flat_isometry (b : OrthonormalBasis (Fin d) ℝ E) (x y : EuclideanSpace ℝ (DesignIndex n d)) :
    designDist (decodeDesign b x) (decodeDesign b y) = ‖x-y‖ := by
  rw [designDist,EuclideanSpace.norm_eq,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [rowDistance,decodeDesign,
    decode_vector_sq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  simp only [sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)),Finset.sum_add_distrib]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem flat_law (b : OrthonormalBasis (Fin d) ℝ E) (n : ℕ) :
    MeasurePreserving (decodeDesign b) (stdGaussian (EuclideanSpace ℝ (DesignIndex n d)))
      (sampleLaw (tokenLaw E) n) := by
  let I := Fin n ⊕ Fin n
  let μ := gaussianReal 0 1
  have h1 : MeasurePreserving (fun x : EuclideanSpace ℝ (DesignIndex n d) => WithLp.ofLp x)
      (stdGaussian _) (Measure.pi fun _ => μ) := by
    refine ⟨by fun_prop,?_⟩
    rw [show stdGaussian (EuclideanSpace ℝ (DesignIndex n d)) =
      (Measure.pi fun _ => μ).map (WithLp.toLp 2) by exact map_pi_eq_stdGaussian.symm,
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have h2 : MeasurePreserving (MeasurableEquiv.curry I (Fin d) ℝ).symm
      (Measure.pi fun _ => gaussPi d) (Measure.pi fun _ : I × Fin d => μ) := by
    have hi := iIndepFun_uncurry_infinitePi' (X := fun _ _ => id)
      (fun (_ : I) (_ : Fin d) => μ) (fun _ _ => measurable_id)
    simp only [Measure.infinitePi_eq_pi] at hi
    have he := (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
      ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1)).aemeasurable)).mp hi
    refine ⟨MeasurableEquiv.measurable _,he.trans ?_⟩
    congr 1
    funext i
    exact ((measurePreserving_eval (fun _ => μ) i.2).comp
      (measurePreserving_eval (fun _ => gaussPi d) i.1)).map_eq
  have h3 : MeasurePreserving (decodeVector b) (gaussPi d) (stdGaussian E) :=
    ⟨by unfold decodeVector; fun_prop,(stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  have h4 := measurePreserving_pi (fun _ : I => gaussPi d) (fun _ => stdGaussian E) (fun _ => h3)
  have h5 := measurePreserving_sumPiEquivProdPi (fun _ : I => stdGaussian E)
  exact (zip_samples _ _ n).comp (h5.comp (h4.comp ((h2.symm _).comp h1)))


theorem design_concentration (b : OrthonormalBasis (Fin d) ℝ E)
    {f : TrainingPairs E n → ℝ} (hf : Measurable f)
    (S : Set (TrainingPairs E n)) {K : ℝ} (hk : 0 < K)
    (hl : ∀ x ∈ S, ∀ y ∈ S, |f x-f y| ≤ K * designDist x y) :
    ∃ c : ℝ, ∀ z : ℝ, 0 ≤ z →
      (sampleLaw (tokenLaw E) n).real {x | z*K ≤ |f x-c|} ≤
        (sampleLaw (tokenLaw E) n).real Sᶜ + 2*exp (-z^2/2) := by
  let g := @decodeDesign E _ _ n d b
  let μ := sampleLaw (tokenLaw E) n
  let ν := stdGaussian (EuclideanSpace ℝ (DesignIndex n d))
  have hp : MeasurePreserving g ν μ := flat_law b n
  have hh : LipschitzOnWith K.toNNReal (f ∘ g) (g ⁻¹' S) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ hk.le,← flat_isometry b]
    exact hl _ hx _ hy
  obtain ⟨φ,hφ,he⟩ := hh.extend_real
  have hL : GaussianComparison.Bridge.IsLip φ K := by
    intro x y
    simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs,Real.coe_toNNReal _ hk.le] using hφ.dist_le_mul x y
  let c := ∫ x, φ x ∂ν
  refine ⟨c,fun z hz => ?_⟩
  obtain ⟨ha,hb⟩ := gaussian_conc_tail_std hk.le hL (mul_nonneg hz hk.le)
  rw [show -(z*K)^2/(2*K^2) = -z^2/2 by field_simp] at ha hb
  let D := g ⁻¹' toMeasurable μ Sᶜ
  have hd : ν.real D = μ.real Sᶜ := by
    rw [Measure.real, hp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      measure_toMeasurable]
    rfl
  have hm : MeasurableSet {x | z*K ≤ |f x-c|} :=
    measurableSet_le measurable_const (hf.sub measurable_const).abs
  rw [← hp.measureReal_preimage hm.nullMeasurableSet,← hd,two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add ha hb))))
  intro x hx
  by_cases h : g x ∈ S
  · right
    change z*K ≤ |(f ∘ g) x-c| at hx
    rw [he (show x ∈ g ⁻¹' S from h)] at hx
    exact (le_abs.mp hx).imp_right fun t => le_neg.mp t
  · exact Or.inl (subset_toMeasurable μ Sᶜ h)

end
end GaussianComparison.Attention.Shortcut
