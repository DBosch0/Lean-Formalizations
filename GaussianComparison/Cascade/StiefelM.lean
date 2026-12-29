/-
Paper V, `thm:highT` (b): the Stiefel outer set.

**Status: proved** (no `sorry`).

* `exists_orth_of_gram`: `AᵀA = BᵀB` gives an orthogonal `O` with `OA = B` (Mathlib's extension of linear isometries).
* `gauss_LI`, `ae_gram_posDef`: at most `p` standard Gaussian columns in `ℝ^p` are linearly independent almost surely
  (Fubini over the last column; a proper subspace is Gaussian-null).
* `stiefSet p Q = {√p U Q^{1/2} : UᵀU = I}`, the support of `stiefM p Q`: compact, on the shell of `Q`, preserved by
  every orthogonal `O`, on which `O(p)` acts transitively; `stiefM` is a probability, invariant under `O(p)`.
* `stief_good`, `stief_symSet`: the hypotheses of `thm:conc_k` and `thm:upper_brouwer` for `k ≤ p`.
-/
import GaussianComparison.Cascade.HJSliceB
import GaussianComparison.Cascade.RotMat

open Matrix MeasureTheory ProbabilityTheory Finset Real
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k : ℕ}

/-! ### Orthogonal maps with prescribed values -/

/-- The map `v ↦ A v` on Euclidean spaces. -/
def eLin (A : Matrix (Fin p) (Fin k) ℝ) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun v := WithLp.toLp 2 (A *ᵥ v.ofLp)
  map_add' v w := by ext i; simp [Matrix.mulVec_add]
  map_smul' c v := by ext i; simp [Matrix.mulVec_smul]

lemma eLin_norm_sq (A : Matrix (Fin p) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    ‖eLin A v‖ ^ 2 = v.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ v.ofLp) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [eLin, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, _root_.sq]

theorem exists_orth_of_gram {A B : Matrix (Fin p) (Fin k) ℝ} (h : Aᵀ * A = Bᵀ * B) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin p) ℝ, O * A = B := by
  have hn : ∀ v, ‖eLin B v‖ = ‖eLin A v‖ := fun v => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), eLin_norm_sq, eLin_norm_sq, h]
  have hker : LinearMap.ker (eLin A) ≤ LinearMap.ker (eLin B) := fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← norm_eq_zero, hn, hv, norm_zero]
  set S := LinearMap.range (eLin A)
  set L₀ : S →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    ((LinearMap.ker (eLin A)).liftQ (eLin B) hker).comp (eLin A).quotKerEquivRange.symm.toLinearMap
  have hL₀ : ∀ v, L₀ ⟨eLin A v, LinearMap.mem_range_self _ v⟩ = eLin B v := fun v => by
    simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have : (eLin A).quotKerEquivRange.symm ⟨eLin A v, LinearMap.mem_range_self _ v⟩ =
        Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [this, Submodule.liftQ_apply]
  set L : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
    { toLinearMap := L₀
      norm_map' := by
        rintro ⟨_, v, rfl⟩
        rw [hL₀ v, hn v]; rfl }
  set E := L.extend
  set O : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => (E (EuclideanSpace.single j 1)) i
  have hO : ∀ x : EuclideanSpace ℝ (Fin p), O *ᵥ x.ofLp = (E x).ofLp := fun x => by
    have hx : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    conv_rhs => rw [hx]
    ext i
    simp [O, Matrix.mulVec, dotProduct, map_sum, map_smul, mul_comm]
  have hOO : Oᵀ * O = 1 := by
    ext i j
    have := E.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at this
    simp only [Matrix.mul_apply, transpose_apply, O, of_apply, Matrix.one_apply]
    simp only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real] at this
    simp only [mul_comm ((E (EuclideanSpace.single j 1)).ofLp _)] at this
    rw [this]
    simp [Pi.single_apply, eq_comm]
  refine ⟨O, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    exact mul_eq_one_comm.1 hOO
  · ext i j
    have h1 := hO (eLin A (EuclideanSpace.single j 1))
    have h2 : E (eLin A (EuclideanSpace.single j 1)) = eLin B (EuclideanSpace.single j 1) := by
      have := L.extend_apply ⟨eLin A (EuclideanSpace.single j 1), LinearMap.mem_range_self _ _⟩
      rw [show (L ⟨eLin A (EuclideanSpace.single j 1), LinearMap.mem_range_self _ _⟩ : _) = L₀ _ from rfl,
        hL₀] at this
      exact this
    rw [h2] at h1
    have h3 := congrFun h1 i
    simpa [eLin, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using h3


/-! ### Gaussian columns are independent -/

lemma gauss_submodule_null {S : Submodule ℝ (Fin p → ℝ)} (hS : S ≠ ⊤) : gaussV (E := Fin p) 1 S = 0 := by
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.2 hS)
  set a : Fin p → ℝ := fun i => φ (Pi.single i 1)
  have hφa : ∀ x, φ x = a ⬝ᵥ x := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ φ x]
    simp only [dotProduct, a, smul_eq_mul, mul_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; funext j; simp [Pi.single_apply, eq_comm]
  have ha : a ≠ 0 := fun h => hφ0 (LinearMap.ext fun x => by rw [hφa, h, zero_dotProduct]; rfl)
  have haa : 0 < a ⬝ᵥ a := by
    rcases lt_or_eq_of_le (dotProduct_self_star_nonneg a) with h | h
    · simpa using h
    · exact absurd (dotProduct_self_eq_zero.1 (by simpa using h.symm)) ha
  set u := (√(a ⬝ᵥ a))⁻¹ • a
  have hu : u ⬝ᵥ u = 1 := by
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt haa.le, inv_mul_cancel₀ haa.ne']
  have hsub : (S : Set (Fin p → ℝ)) ⊆ (fun z => fun _ : Fin 1 => u ⬝ᵥ z) ⁻¹' {0} := fun x hx => by
    have h0 : φ x = 0 := hφ hx
    rw [hφa] at h0
    simp only [Set.mem_preimage, Set.mem_singleton_iff, u, smul_dotProduct, h0, smul_zero]
    rfl
  have hm : Measurable fun z : Fin p → ℝ => fun _ : Fin 1 => u ⬝ᵥ z :=
    measurable_pi_iff.2 fun _ => (continuous_const.dotProduct continuous_id).measurable
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply hm (measurableSet_singleton _), gauss_map_unit hu]
  have h0 : gaussianReal 0 (1 : NNReal) {0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
  have e : ({0} : Set (Fin 1 → ℝ)) = Set.univ.pi fun _ => {0} := by
    ext x; simp [funext_iff]
  rw [e, Measure.pi_pi]
  simp [h0]

/-- `{c | c linearly independent}` is measurable: it is `{det(gram) ≠ 0}`. -/
lemma measurableSet_notLI (k p : ℕ) : MeasurableSet {c : Fin k → Fin p → ℝ | ¬ LinearIndependent ℝ c} := by
  set G : (Fin k → Fin p → ℝ) → Matrix (Fin k) (Fin k) ℝ := fun c => Matrix.of fun i j => ∑ l, c i l * c j l
  have hG : Continuous G := continuous_pi fun i => continuous_pi fun j => by
    simp only [G, of_apply]; fun_prop
  have e : {c : Fin k → Fin p → ℝ | ¬ LinearIndependent ℝ c} = (fun c => (G c).det) ⁻¹' {0} := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    have h1 : LinearIndependent ℝ c ↔ LinearIndependent ℝ (fun i => WithLp.toLp 2 (c i)) := by
      have := (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap.linearIndependent_iff (v := c)
        (LinearEquiv.ker _)
      exact this.symm
    have h2 : G c = gram ℝ (fun i => WithLp.toLp 2 (c i) : Fin k → EuclideanSpace ℝ (Fin p)) := by
      ext i j
      simp [G, gram, PiLp.inner_apply, mul_comm]
    rw [h1, ← det_gram_ne_zero_iff_linearIndependent, ← h2, not_not]
  rw [e]
  exact (hG.matrix_det.measurable) (measurableSet_singleton 0)

/-- Gaussian columns are linearly independent almost surely, if there are at most as many as rows. -/
lemma gauss_LI : ∀ k p : ℕ, k ≤ p →
    (Measure.pi fun _ : Fin k => gaussV (E := Fin p) 1) {c | ¬ LinearIndependent ℝ c} = 0
  | 0, p, _ => by
    have : {c : Fin 0 → Fin p → ℝ | ¬ LinearIndependent ℝ c} = ∅ := by
      ext c; simp
    rw [this, measure_empty]
  | k + 1, p, hkp => by
    have ih := gauss_LI k p (by omega)
    set μ := gaussV (E := Fin p) 1
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0
    set W : Set ((Fin p → ℝ) × (Fin k → Fin p → ℝ)) := {xt | ¬ LinearIndependent ℝ (Fin.cons xt.1 xt.2 :
      Fin (k + 1) → Fin p → ℝ)}
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin p → ℝ) 0
    have hcons : ∀ xt : (Fin p → ℝ) × (Fin k → Fin p → ℝ), (Fin.cons xt.1 xt.2 : Fin (k + 1) → Fin p → ℝ) =
        e.symm xt := fun xt => by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hpre : {c : Fin (k + 1) → Fin p → ℝ | ¬ LinearIndependent ℝ c} = e ⁻¹' W := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_preimage, W, hcons, MeasurableEquiv.symm_apply_apply]
    have hWm : MeasurableSet W := by
      have := (measurableSet_notLI (k + 1) p).preimage
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin p → ℝ) 0).symm.measurable
      convert this using 1
      ext xt
      simp only [W, Set.mem_setOf_eq, Set.mem_preimage, hcons]; rfl
    rw [hpre, hmp.measure_preimage hWm.nullMeasurableSet]
    rw [Measure.prod_apply_symm hWm]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    refine (measure_eq_zero_iff_ae_notMem.1 ih).mono fun t ht => ?_
    simp only [Set.mem_setOf_eq, not_not] at ht
    have hsub : (fun x => (x, t)) ⁻¹' W ⊆ (Submodule.span ℝ (Set.range t) : Set (Fin p → ℝ)) := fun x hx => by
      simp only [Set.mem_preimage, W, Set.mem_setOf_eq, linearIndependent_finCons, not_and, not_not] at hx
      exact hx ht
    have hne : Submodule.span ℝ (Set.range t) ≠ ⊤ := fun h => by
      have h1 := finrank_span_le_card (R := ℝ) (Set.range t)
      rw [h, finrank_top, Module.finrank_fin_fun] at h1
      have h2 : (Set.range t).toFinset.card ≤ k := by
        rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
      omega
    exact measure_mono_null hsub (gauss_submodule_null hne)


section Transp

variable {A B : Type} [Fintype A] [Fintype B]

lemma mp_uncurry' : MeasurePreserving (fun (f : A → B → ℝ) (x : A × B) => f x.1 x.2)
    (Measure.pi fun _ : A => gaussV (E := B) 1) (gaussV (E := A × B) 1) := by
  have hm : Measurable (fun (f : A → B → ℝ) (x : A × B) => f x.1 x.2) :=
    measurable_pi_iff.2 fun x => (measurable_pi_apply x.2).comp (measurable_pi_apply x.1)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun (f : A → B → ℝ) (x : A × B) => f x.1 x.2) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun a => Set.univ.pi fun b => s (a, b) := by
    ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Prod.forall]
  rw [h1, Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun a _ => Measure.pi_pi _ _

lemma mp_curry' : MeasurePreserving (fun (f : A × B → ℝ) (a : A) (b : B) => f (a, b)) (gaussV (E := A × B) 1)
    (Measure.pi fun _ : A => gaussV (E := B) 1) :=
  (mp_uncurry' (A := A) (B := B)).symm (MeasurableEquiv.curry A B ℝ).symm

lemma mp_relabel' (e : B ≃ A) :
    MeasurePreserving (fun (f : A → ℝ) (b : B) => f (e b)) (gaussV (E := A) 1) (gaussV (E := B) 1) := by
  have h := measurePreserving_piCongrLeft (fun _ : B => gaussianReal 0 1) e.symm
  convert h using 1
  funext f b
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

end Transp

/-- The columns of a Gaussian `p × k` array are independent standard Gaussian vectors. -/
lemma mp_cols : MeasurePreserving (fun (x : Fin p × Fin k → ℝ) (j : Fin k) (i : Fin p) => x (i, j))
    (gaussV (E := Fin p × Fin k) 1) (Measure.pi fun _ : Fin k => gaussV (E := Fin p) 1) :=
  (mp_curry' (A := Fin k) (B := Fin p)).comp (mp_relabel' (Equiv.prodComm (Fin k) (Fin p)))

/-- `XᵀX` is the Gram matrix of the columns. -/
lemma gram_cols (x : Fin p × Fin k → ℝ) :
    (Xof x)ᵀ * Xof x = Matrix.of fun i j => ∑ l, (fun (j : Fin k) (i : Fin p) => x (i, j)) i l *
      (fun (j : Fin k) (i : Fin p) => x (i, j)) j l := by
  ext i j; simp [Matrix.mul_apply, Xof]

/-- `XᵀX ≻ 0` almost surely, for `k ≤ p` standard Gaussian columns. -/
lemma ae_gram_posDef (hkp : k ≤ p) : ∀ᵐ x ∂gaussV (E := Fin p × Fin k) 1, ((Xof x)ᵀ * Xof x).PosDef := by
  have h0 := mp_cols.quasiMeasurePreserving.preimage_null (gauss_LI k p hkp)
  refine measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun x hx => ?_
  simp only [Set.mem_preimage, Set.mem_setOf_eq, not_not] at hx
  have hpsd : ((Xof x)ᵀ * Xof x).PosSemidef := posSemidef_conjTranspose_mul_self (Xof x)
  refine hpsd.posDef_iff_det_ne_zero.2 ?_
  have h1 : LinearIndependent ℝ (fun j => WithLp.toLp 2 ((fun (j : Fin k) (i : Fin p) => x (i, j)) j) :
      Fin k → EuclideanSpace ℝ (Fin p)) :=
    ((WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap.linearIndependent_iff (LinearEquiv.ker _)).2 hx
  rw [← det_gram_ne_zero_iff_linearIndependent] at h1
  convert h1 using 2
  ext i j
  simp [gram, PiLp.inner_apply, Matrix.mul_apply, Xof, mul_comm]

/-! ### The Stiefel set and its uniform law -/

lemma msq_psd (A : KM k) : (msq A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)

lemma msq_one' : msq (1 : KM k) = 1 := CFC.sqrt_one

lemma msq_inv {M : KM k} (hM : M.PosDef) : msq M⁻¹ = (msq M)⁻¹ := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [← Matrix.mul_inv_rev, msq_mul_self hM.posSemidef]
  · exact Matrix.nonneg_iff_posSemidef.2 (msq_psd M).inv

/-- `U = X(XᵀX)^{−1/2}`. -/
def stU (x : Fin p × Fin k → ℝ) : Mat p k := Xof x * msq ((Xof x)ᵀ * Xof x)⁻¹

lemma stU_orth {x : Fin p × Fin k → ℝ} (hx : ((Xof x)ᵀ * Xof x).PosDef) : (stU x)ᵀ * stU x = 1 := by
  have hu := msq_isUnit hx
  rw [stU, transpose_mul, msq_inv hx, transpose_nonsing_inv, msq_symm]
  calc ((msq ((Xof x)ᵀ * Xof x))⁻¹ * (Xof x)ᵀ) * (Xof x * (msq ((Xof x)ᵀ * Xof x))⁻¹) =
        (msq ((Xof x)ᵀ * Xof x))⁻¹ * (msq ((Xof x)ᵀ * Xof x) * msq ((Xof x)ᵀ * Xof x)) *
          (msq ((Xof x)ᵀ * Xof x))⁻¹ := by
        rw [msq_mul_self hx.posSemidef]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu]

/-- The Stiefel set `{√p U Q^{1/2} : UᵀU = I}`. -/
def stiefSet (p : ℕ) (Q : KM k) : Set (Mat p k) := {R | ∃ U : Mat p k, Uᵀ * U = 1 ∧ R = √(p : ℝ) • (U * msq Q)}

lemma stiefM_eq (p : ℕ) (Q : KM k) :
    stiefM p Q = (gaussV (E := Fin p × Fin k) 1).map fun x => √(p : ℝ) • (stU x * msq Q) := rfl

lemma measurable_stU : Measurable (stU (p := p) (k := k)) := by
  classical
  have hX : Continuous (Xof : (Fin p × Fin k → ℝ) → Mat p k) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
  have hpw : Measurable ({A : KM k | A.PosSemidef}.piecewise (fun A => msq A) fun _ => 0) :=
    (Bridge.cont_sqrt_psd (K := Fin k)).measurable_piecewise continuousOn_const isClosed_setOfPred_posSemidef.measurableSet
  have hinv : Measurable fun x : Fin p × Fin k → ℝ => ((Xof x)ᵀ * Xof x)⁻¹ := by
    have hG : Continuous fun x : Fin p × Fin k → ℝ => (Xof x)ᵀ * Xof x := hX.matrix_transpose.matrix_mul hX
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    have h : (fun x : Fin p × Fin k → ℝ => ((Xof x)ᵀ * Xof x)⁻¹ i j) =
        fun x => (((Xof x)ᵀ * Xof x).det)⁻¹ * ((Xof x)ᵀ * Xof x).adjugate i j := by
      funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    rw [h]
    exact (hG.matrix_det.measurable.inv).mul ((hG.matrix_adjugate.matrix_elem i j).measurable)
  have e : (fun x : Fin p × Fin k → ℝ => msq ((Xof x)ᵀ * Xof x)⁻¹) =
      ({A : KM k | A.PosSemidef}.piecewise (fun A => msq A) fun _ => 0) ∘ fun x => ((Xof x)ᵀ * Xof x)⁻¹ := by
    funext x
    simp only [Function.comp_apply, Set.piecewise, Set.mem_setOf_eq]
    exact (if_pos (posSemidef_conjTranspose_mul_self (Xof x)).inv).symm
  have h2 : Measurable fun x : Fin p × Fin k → ℝ => msq ((Xof x)ᵀ * Xof x)⁻¹ := e ▸ hpw.comp hinv
  exact (continuous_fst.matrix_mul continuous_snd).measurable.comp (hX.measurable.prodMk h2)

lemma measurable_stiefMap (Q : KM k) : Measurable fun x : Fin p × Fin k → ℝ => √(p : ℝ) • (stU x * msq Q) := by
  have hc : Continuous fun U : Mat p k => √(p : ℝ) • (U * msq Q) := by fun_prop
  exact hc.measurable.comp measurable_stU

instance stiefM_prob (p : ℕ) (Q : KM k) : IsProbabilityMeasure (stiefM p Q) := by
  rw [stiefM_eq]; exact (Measure.isProbabilityMeasure_map_iff (measurable_stiefMap Q).aemeasurable).2 inferInstance

lemma stiefSet_shell {Q : KM k} (hQ : Q.PosSemidef) {R : Mat p k} (hR : R ∈ stiefSet p Q) :
    OnShell (p : ℝ) Q R := by
  obtain ⟨U, hU, rfl⟩ := hR
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  simp only [OnShell, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, transpose_mul, msq_symm]
  rw [Real.mul_self_sqrt hp, show msq Q * Uᵀ * (U * msq Q) = msq Q * (Uᵀ * U) * msq Q by
    simp only [Matrix.mul_assoc], hU, Matrix.mul_one, msq_mul_self hQ]

lemma stiefSet_compact (Q : KM k) : IsCompact (stiefSet p Q) := by
  have hU : IsCompact {U : Mat p k | Uᵀ * U = 1} := by
    have hc : IsClosed {U : Mat p k | Uᵀ * U = 1} :=
      isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
    have hb : {U : Mat p k | Uᵀ * U = 1} ⊆ Set.univ.pi fun _ : Fin p => Set.univ.pi fun _ : Fin k => Set.Icc (-1) 1 := by
      intro U hU i _ j _
      have h1 := congrFun (congrFun hU j) j
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] at h1
      have h2 : U i j * U i j ≤ 1 := h1 ▸ Finset.single_le_sum (f := fun l => U l j * U l j)
        (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
      exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 h2)
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hc hb
  have e : stiefSet p Q = (fun U : Mat p k => √(p : ℝ) • (U * msq Q)) '' {U | Uᵀ * U = 1} := by
    ext R; simp only [stiefSet, Set.mem_image, Set.mem_setOf_eq]
    exact ⟨fun ⟨U, hU, h⟩ => ⟨U, hU, h.symm⟩, fun ⟨U, hU, h⟩ => ⟨U, hU, h.symm⟩⟩
  rw [e]
  have hc : Continuous fun U : Mat p k => √(p : ℝ) • (U * msq Q) := by fun_prop
  exact hU.image hc

lemma stiefSet_closed (Q : KM k) : IsClosed (stiefSet p Q) := (stiefSet_compact Q).isClosed

lemma stiefSet_mem {x : Fin p × Fin k → ℝ} (hx : ((Xof x)ᵀ * Xof x).PosDef) (Q : KM k) :
    √(p : ℝ) • (stU x * msq Q) ∈ stiefSet p Q := ⟨_, stU_orth hx, rfl⟩

lemma stiefM_compl (hkp : k ≤ p) (Q : KM k) : stiefM p Q (stiefSet p Q)ᶜ = 0 := by
  rw [stiefM_eq, Measure.map_apply (measurable_stiefMap Q)]
  · refine measure_eq_zero_iff_ae_notMem.2 ((ae_gram_posDef hkp).mono fun x hx => ?_)
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not]
    exact stiefSet_mem hx Q
  · exact (stiefSet_closed Q).measurableSet.compl

lemma stU_lmulT {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (x : Fin p × Fin k → ℝ) :
    stU (lmulT O *ᵥ x) = O * stU x := by
  have e : (O * Xof x)ᵀ * (O * Xof x) = (Xof x)ᵀ * Xof x := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul]
  rw [stU, stU, Xof_lmulT, e, Matrix.mul_assoc]

/-- `stiefM p Q` is invariant under every orthogonal `O`. -/
lemma stiefM_map_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ) (Q : KM k) :
    (stiefM p Q).map (fun R => O * R) = stiefM p Q := by
  have hO1 : O * Oᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff _ _).1 hO
  have hO2 : Oᵀ * O = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff' _ _).1 hO
  have hT : Measurable fun x : Fin p × Fin k → ℝ => lmulT O *ᵥ x := (Continuous.matrix_mulVec continuous_const
    continuous_id).measurable
  rw [stiefM_eq, Measure.map_map (measurable_lmul O) (measurable_stiefMap Q)]
  have e : Measure.map ((fun R : Mat p k => O * R) ∘ (fun x => √(p : ℝ) • (stU x * msq Q)))
      (gaussV (E := Fin p × Fin k) 1) = Measure.map ((fun x => √(p : ℝ) • (stU x * msq Q)) ∘
        fun x => lmulT O *ᵥ x) (gaussV (E := Fin p × Fin k) 1) := by
    congr 1
    funext x
    simp only [Function.comp_apply]
    rw [stU_lmulT hO2, Matrix.mul_smul, Matrix.mul_assoc]
  rw [e, ← Measure.map_map (measurable_stiefMap Q) hT, gaussV_map_lin _ (lmulT_orth hO1)]

lemma stiefSet_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ) {Q : KM k}
    {R : Mat p k} (hR : R ∈ stiefSet p Q) : O * R ∈ stiefSet p Q := by
  have hO2 : Oᵀ * O = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff' _ _).1 hO
  obtain ⟨U, hU, rfl⟩ := hR
  refine ⟨O * U, ?_, by simp only [Matrix.mul_smul, Matrix.mul_assoc]⟩
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO2, Matrix.one_mul, hU]

lemma stiefSet_trans {Q : KM k} {R R' : Mat p k} (hR : R ∈ stiefSet p Q) (hR' : R' ∈ stiefSet p Q) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin p) ℝ, O * R = R' := by
  obtain ⟨U, hU, rfl⟩ := hR
  obtain ⟨U', hU', rfl⟩ := hR'
  obtain ⟨O, hO, hOU⟩ := exists_orth_of_gram (hU.trans hU'.symm)
  exact ⟨O, hO, by rw [Matrix.mul_smul, ← Matrix.mul_assoc, hOU]⟩

lemma stiefSet_nonempty (hkp : k ≤ p) (Q : KM k) : (stiefSet p Q).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have := stiefM_compl hkp Q
  rw [h, Set.compl_empty, measure_univ] at this
  exact one_ne_zero this

/-- The Stiefel system satisfies the standing assumptions, for `k ≤ p`. -/
lemma stief_good (hn : 0 < n) (hp : 0 < p) (hkp : k ≤ p) {lam K : ℝ} (hlam : 0 < lam) {QL QR : KM k}
    (hQL : QL.PosSemidef) (hQR : QR.PosSemidef) {Φ : Mat n k → ℝ} (hΦ : HighPhi QL K Φ) :
    (Sys.mk lam (stiefM p QR) fun _ => Φ).Good QL QR (stiefSet p QR) :=
  ⟨hn, hp, hlam, hQL, hQR, ⟨stiefSet_compact QR, stiefSet_nonempty hkp QR, fun R hR => stiefSet_shell hQR hR,
    inferInstance, IsProbabilityMeasure.ne_zero _, stiefM_compl hkp QR⟩, inferInstance, hΦ.landscape _⟩

/-- The orthogonal group acts transitively on the Stiefel set and preserves `stiefM`. -/
lemma stief_symSet (Q : KM k) :
    SymSet (stiefSet p Q) (stiefM p Q) (symGrp (stiefSet p Q) (stiefM p Q)) := by
  refine symSet_symGrp fun R hR R' hR' => ?_
  obtain ⟨O, hO, hOR⟩ := stiefSet_trans hR hR'
  refine ⟨⟨O, hO⟩, ⟨?_, stiefM_map_orth hO Q⟩, hOR⟩
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun R hR => stiefSet_orth hO hR) fun R hR => ?_
  have hOt : Oᵀ ∈ Matrix.orthogonalGroup (Fin p) ℝ := transpose_mem_orthogonalGroup hO
  have hO2 : O * Oᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff _ _).1 hO
  exact ⟨Oᵀ * R, stiefSet_orth hOt hR, by simp only [← Matrix.mul_assoc, hO2, Matrix.one_mul]⟩

end GaussianComparison.Cascade
