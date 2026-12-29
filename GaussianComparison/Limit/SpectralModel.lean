import GaussianComparison.Limit.SpectralChoice
import GaussianComparison.Limit.HierId
import GaussianComparison.Limit.SpectralI
import GaussianComparison.Limit.SpectralIII
import GaussianComparison.Cascade.RotMat

/-! The Gaussian matrix law with independent Haar frames. -/
noncomputable section
open Real MeasureTheory Matrix ProbabilityTheory
open GaussianComparison.Static GaussianComparison.Cascade
namespace GaussianComparison.Limit
variable {n p : ℕ}

lemma Xlaw_left {O : Mat n n} (hO : O * Oᵀ = 1) :
    (Xlaw n p).map (fun X : Mat n p => O * X) = Xlaw n p := by
  have ht : Measurable fun x : Fin n × Fin p → ℝ => lmulT O *ᵥ x :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hm : Measurable fun x : Fin n × Fin p → ℝ => (√(p : ℝ))⁻¹ • Xof x := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
    exact measurable_const.mul (measurable_pi_apply _)
  have ho : Measurable (fun X : Mat n p => O * X) :=
    (continuous_const.matrix_mul continuous_id).measurable
  unfold Xlaw
  rw [Measure.map_map ho hm]
  conv_rhs => rw [← gaussV_map_lin _ (lmulT_orth hO), Measure.map_map hm ht]
  congr 1
  funext x
  simp only [Function.comp, Xof_lmulT, Matrix.mul_smul]

private lemma biLaw {U : Mat n n} {V : Mat p p}
    (hu : U ∈ orthogonalGroup (Fin n) ℝ) (hv : V ∈ orthogonalGroup (Fin p) ℝ) :
    (Xlaw n p).map (fun X : Mat n p => U * X * Vᵀ) = Xlaw n p := by
  change (Xlaw n p).map ((fun X : Mat n p => X * Vᵀ) ∘ fun X : Mat n p => U * X) = _
  have a : Measurable fun X : Mat n p => X * Vᵀ := (continuous_id.matrix_mul continuous_const).measurable
  have b : Measurable fun X : Mat n p => U * X := (continuous_const.matrix_mul continuous_id).measurable
  rw [← Measure.map_map a b, Xlaw_left ((mem_orthogonalGroup_iff _ _).1 hu)]
  exact Xlaw_map_mul_orth (by rw [transpose_transpose]; exact (mem_orthogonalGroup_iff _ _).1 hv)

private abbrev PairO (n p : ℕ) := Mat n n × Mat p p

/-- Left and right rotations of a fixed middle factor leave the orbit law unchanged. -/
private lemma orbit (X D : Mat n p) (U : Mat n n) (V : Mat p p)
    (hu : U ∈ orthogonalGroup (Fin n) ℝ) (hv : V ∈ orthogonalGroup (Fin p) ℝ)
    (he : X = U * D * Vᵀ) :
    ((haarO n).prod (haarO p)).map (fun q : PairO n p => q.1 * X * q.2ᵀ) =
      ((haarO n).prod (haarO p)).map (fun q : PairO n p => q.1 * D * q.2ᵀ) := by
  have hn := isHaarO_haarO n
  have hp := isHaarO_haarO p
  have := hp.prob
  have e := Measure.map_prod_map (haarO n) (haarO p)
    (measurable_mul_right_mat U) (measurable_mul_right_mat V)
  rw [hn.right hu,hp.right hv] at e
  conv_rhs => rw [e, Measure.map_map (measurable_svdX measurable_fst measurable_const measurable_snd)
    ((measurable_mul_right_mat U).prodMap (measurable_mul_right_mat V))]
  congr 1
  funext q
  simp [Function.comp, he, Matrix.mul_assoc]

private lemma rotatedLaw (n p : ℕ) :
    (((haarO n).prod (haarO p)).prod (Xlaw n p)).map
      (fun z : PairO n p × Mat n p => z.1.1 * z.2 * z.1.2ᵀ) = Xlaw n p := by
  have hn := isHaarO_haarO n
  have hp := isHaarO_haarO p
  have := hn.prob
  have := hp.prob
  ext s hs
  rw [Measure.map_apply (measurable_svdX measurable_fst.fst measurable_snd measurable_fst.snd) hs,
    Measure.prod_apply (hs.preimage (measurable_svdX measurable_fst.fst measurable_snd measurable_fst.snd))]
  have hf : ∀ᵐ q ∂(haarO n).prod (haarO p),
      (Xlaw n p) ((fun X : Mat n p => q.1 * X * q.2ᵀ) ⁻¹' s) = (Xlaw n p) s := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hn.supp,
      measurePreserving_snd.quasiMeasurePreserving.ae hp.supp] with q h1 h2
    have hq : Measurable fun X : Mat n p => q.1 * X * q.2ᵀ :=
      measurable_svdX measurable_const measurable_id measurable_const
    rw [← Measure.map_apply hq hs, biLaw h1 h2]
  exact (lintegral_congr_ae hf).trans (by simp)

private lemma diagLaw (D : Mat n p → Mat n p) (hd : Measurable D)
    (he : ∀ X, ∃ U V, U ∈ orthogonalGroup (Fin n) ℝ ∧ V ∈ orthogonalGroup (Fin p) ℝ ∧
      X = U * D X * Vᵀ) :
    (((haarO n).prod (haarO p)).prod (Xlaw n p)).map
      (fun z : PairO n p × Mat n p => z.1.1 * D z.2 * z.1.2ᵀ) = Xlaw n p := by
  have := (isHaarO_haarO n).prob
  have := (isHaarO_haarO p).prob
  have m1 : Measurable (fun z : PairO n p × Mat n p => z.1.1 * D z.2 * z.1.2ᵀ) :=
    measurable_svdX measurable_fst.fst (hd.comp measurable_snd) measurable_fst.snd
  have m2 : Measurable (fun z : PairO n p × Mat n p => z.1.1 * z.2 * z.1.2ᵀ) :=
    measurable_svdX measurable_fst.fst measurable_snd measurable_fst.snd
  refine Eq.trans ?_ (rotatedLaw n p)
  ext s hs
  rw [Measure.map_apply m1 hs,Measure.map_apply m2 hs,Measure.prod_apply_symm (hs.preimage m1),
    Measure.prod_apply_symm (hs.preimage m2)]
  apply lintegral_congr_ae
  filter_upwards with X
  obtain ⟨U,V,hu,hv,he⟩ := he X
  have h := congrArg (fun μ : Measure (Mat n p) => μ s) (orbit X (D X) U V hu hv he)
  have m (Y : Mat n p) : Measurable (fun q : PairO n p => q.1 * Y * q.2ᵀ) :=
    measurable_svdX measurable_fst measurable_const measurable_snd
  rw [Measure.map_apply (m X) hs, Measure.map_apply (m (D X)) hs] at h
  exact h.symm

private lemma makeModel (D : Mat n p → Mat n p) (hd : Measurable D)
    (he : ∀ X, ∃ U V, U ∈ orthogonalGroup (Fin n) ℝ ∧ V ∈ orthogonalGroup (Fin p) ℝ ∧
      X = U * D X * Vᵀ) :
    SVDModel n p (((haarO n).prod (haarO p)).prod (Xlaw n p))
      (fun z => z.1.1) (fun z => D z.2) (fun z => z.1.2) := by
  have hn := isHaarO_haarO n
  have hp := isHaarO_haarO p
  have := hn.prob
  have := hp.prob
  let μ := ((haarO n).prod (haarO p)).prod (Xlaw n p)
  have hu : MeasurePreserving (fun z => z.1.1) μ (haarO n) :=
    measurePreserving_fst.comp measurePreserving_fst
  have hv : MeasurePreserving (fun z => z.1.2) μ (haarO p) :=
    measurePreserving_snd.comp measurePreserving_fst
  refine ⟨inferInstance,diagLaw D hd he,hu.map_eq.symm ▸ hn,hv.map_eq.symm ▸ hp,
    indepFun_prod measurable_id hd,?_,hu.measurable,hd.comp measurable_snd,hv.measurable⟩
  have hm := measurePreserving_prodAssoc (haarO n) (haarO p) (Xlaw n p)
  have h2 : MeasurePreserving (fun z => (z.1.2,z.2)) μ ((haarO p).prod (Xlaw n p)) :=
    measurePreserving_snd.comp hm
  have hi : IndepFun (fun z => z.1.1) (fun z => (z.1.2,z.2)) μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hu.measurable.aemeasurable h2.measurable.aemeasurable,
      hu.map_eq, h2.map_eq]
    exact hm.map_eq
  exact hi.comp measurable_id (measurable_fst.prodMk (hd.comp measurable_snd))

/-- A concrete independent-Haar model with nonnegative rectangular diagonal
middle factor and exactly the Gaussian matrix law. -/
theorem gaussian_svd (n p : ℕ) :
    ∃ D : Mat n p → Mat n p, (∀ X, SingularDiagonal (D X)) ∧
      SVDModel n p (((haarO n).prod (haarO p)).prod (Xlaw n p))
        (fun z => z.1.1) (fun z => D z.2) (fun z => z.1.2) := by
  obtain ⟨U,D,V,_,hd,_,h⟩ := measurable_svd n p
  refine ⟨D,fun X => (h X).2.2.1,makeModel D hd ?_⟩
  exact fun X => ⟨U X,V X,(h X).1,(h X).2.1,(h X).2.2.2⟩

end GaussianComparison.Limit
