/-
Paper V, `thm:lowerall_k`, Step 5: from smooth landscapes to `RoughLand`.

* `dir_lip`: a locally Lipschitz function on `ℝ^ι` whose derivative in the direction `D` is a.e. at most `c` satisfies
  `|f(x+D) − f(x)| ≤ c` (Rademacher, Fubini and the fundamental theorem of calculus on lines).
* `RoughLand.dir`: hence `|Φ_R(Y + wvᵀ) − Φ_R(Y)| ≤ |w| (n vᵀQ_Lv)^{1/2}` for all `Y`, `w`, `v`. This form of `eq:H1_k` has no
  derivative, and it is preserved by averages.
* `RoughLand.mollify`: for every `σ > 0` there is a `Landscape` with the same `Q_L` within `σ` of `Φ`, uniformly.

Everything here is proved.
-/
import GaussianComparison.Cascade.Lower
import GaussianComparison.W2.Mollify
import GaussianComparison.Cascade.Euler

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k : ℕ}

/-! ### Lebesgue measure and the Gaussian measure -/

section AC

open ProbabilityTheory

lemma ac_gaussV_fin : ∀ m : ℕ, (volume : Measure (Fin m → ℝ)) ≪ gaussV (E := Fin m) 1
  | 0 => by
      rw [show gaussV (E := Fin 0) 1 = Measure.pi fun _ => gaussianReal 0 1 from rfl, MeasureTheory.volume_pi,
        Measure.pi_of_empty, Measure.pi_of_empty]
  | m + 1 => by
      have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal (0 : ℝ) 1) 0).symm
      have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      have h3 : (volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)) ≪
          (gaussianReal (0 : ℝ) 1).prod (Measure.pi fun _ : Fin m => gaussianReal 0 1) :=
        (gaussianReal_absolutelyContinuous' 0 one_ne_zero).prod (ac_gaussV_fin m)
      have h4 := h3.map h2.measurable
      have h5 : (volume : Measure (Fin (m + 1) → ℝ)) = _ := h2.map_eq.symm
      rw [h5]
      refine h4.trans ?_
      have h6 := h1.map_eq
      exact (h6 ▸ Measure.AbsolutelyContinuous.rfl)

lemma ac_gaussV {ι : Type*} [Fintype ι] : (volume : Measure (ι → ℝ)) ≪ gaussV (E := ι) 1 := by
  set e := (Fintype.equivFin ι).symm
  have h1 := measurePreserving_piCongrLeft (fun _ : ι => gaussianReal (0 : ℝ) 1) e
  have h2 := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e
  have h3 := (ac_gaussV_fin (Fintype.card ι)).map h2.measurable
  rw [h2.map_eq] at h3
  refine h3.trans ?_
  have h4 : (gaussV (E := Fin (Fintype.card ι)) 1).map (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) = gaussV (E := ι) 1 :=
    h1.map_eq
  rw [h4]

end AC

/-! ### Directional increments -/

section Dir

variable {ι : Type*} [Fintype ι]

lemma locLip_ae_diff {f : (ι → ℝ) → ℝ} (hf : LocallyLipschitz f) : ∀ᵐ x, DifferentiableAt ℝ f x := by
  refine measure_null_of_locally_null _ fun x _ => ?_
  obtain ⟨K, t, ht, hL⟩ := hf x
  refine ⟨{y | ¬ DifferentiableAt ℝ f y} ∩ interior t,
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 ht)), ?_⟩
  have h1 := (hL.mono interior_subset).ae_differentiableWithinAt_of_mem_of_real (μ := volume)
  refine measure_mono_null ?_ h1
  rintro y ⟨hy, hyt⟩ h2
  exact hy ((h2 hyt).differentiableAt (isOpen_interior.mem_nhds hyt))

theorem dir_lip {f : (ι → ℝ) → ℝ} (hf : LocallyLipschitz f) (D : ι → ℝ) {c : ℝ} (hD : ∀ᵐ x, |fderiv ℝ f x D| ≤ c) (x : ι → ℝ) :
    |f (x + D) - f x| ≤ c := by
  set N := toMeasurable (volume : Measure (ι → ℝ)) {x | ¬ (DifferentiableAt ℝ f x ∧ |fderiv ℝ f x D| ≤ c)}
  have hN0 : volume N = 0 := by
    rw [measure_toMeasurable]; exact (locLip_ae_diff hf).and hD
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNc : ∀ {y}, y ∉ N → DifferentiableAt ℝ f y ∧ |fderiv ℝ f y D| ≤ c := fun {y} hy => by
    by_contra hcon; exact hy (subset_toMeasurable _ _ hcon)
  have h1 : ∀ᵐ t : ℝ, ∀ᵐ x : ι → ℝ, x + t • D ∉ N := Eventually.of_forall fun t =>
    (measurePreserving_add_right volume (t • D)).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 hN0)
  have hm : MeasurableSet {q : ℝ × (ι → ℝ) | q.2 + q.1 • D ∉ N} := by
    have hc : Continuous fun q : ℝ × (ι → ℝ) => q.2 + q.1 • D := by fun_prop
    exact hc.measurable hNm.compl
  have h2 := (Measure.ae_ae_comm hm).1 h1
  have hdense := Measure.dense_of_ae h2
  have hcf := hf.continuous
  have hcl : IsClosed {x | |f (x + D) - f x| ≤ c} :=
    isClosed_le ((hcf.comp (by fun_prop)).sub hcf).abs continuous_const
  refine hcl.closure_subset_iff.2 (fun x hx => ?_) (hdense x)
  -- along one line
  set g : ℝ → ℝ := fun t => f (x + t • D)
  have hg : LocallyLipschitz g := hf.comp (f := f) (g := fun t : ℝ => x + t • D)
    (((LipschitzWith.const x).add (ContinuousLinearMap.toSpanSingleton ℝ D).lipschitz).locallyLipschitz)
  obtain ⟨K, hK⟩ := (hg.locallyLipschitzOn (s := Set.uIcc 0 1)).exists_lipschitzOnWith_of_compact isCompact_uIcc
  have hi := hK.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have e : f (x + D) - f x = ∫ t in (0 : ℝ)..1, deriv g t := by rw [hi]; simp [g]
  show |f (x + D) - f x| ≤ c
  rw [e]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const_ae (f := deriv g) (a := 0) (b := 1) (C := c) (by
    filter_upwards [hx] with t ht _
    obtain ⟨d1, d2⟩ := hNc ht
    have h4 : HasDerivAt (fun t : ℝ => x + t • D) D t := by simpa using ((hasDerivAt_id t).smul_const D).const_add x
    have h5 : HasDerivAt g (fderiv ℝ f (x + t • D) D) t := d1.hasFDerivAt.comp_hasDerivAt t h4
    rw [h5.deriv, Real.norm_eq_abs]; exact d2)
  simpa using h3

end Dir

/-! ### Rough landscapes -/

/-- `Xof` as a continuous linear equivalence. -/
def XofL (n k : ℕ) : (Fin n × Fin k → ℝ) ≃L[ℝ] Mat n k :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := Xof
      invFun := fun M q => M q.1 q.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma fderiv_apply_gradM (φ : Mat n k → ℝ) (Y W : Mat n k) : fderiv ℝ φ Y W = frob (gradM φ Y) W := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single W]
  simp only [map_sum, frob, gradM, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  have : Matrix.single i a (W i a) = W i a • Matrix.single i a (1 : ℝ) := by rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

lemma frob_vecMulVec_dot (G : Mat n k) (w : Fin n → ℝ) (v : Fin k → ℝ) : frob G (Matrix.vecMulVec w v) = w ⬝ᵥ (G *ᵥ v) := by
  simp only [frob, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma dot_abs_le {m : ℕ} (u v : Fin m → ℝ) : |u ⬝ᵥ v| ≤ √(u ⬝ᵥ u) * √(v ⬝ᵥ v) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ u v
  have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← Real.sqrt_mul hu]
  refine Real.abs_le_sqrt ?_
  simpa only [dotProduct, pow_two] using h

/-- `eq:H1_k` in directional form. -/
lemma grad_dir {QL : KM k} {G : Mat n k} (h : ((n : ℝ) • QL - Gᵀ * G).PosSemidef) (v : Fin k → ℝ) :
    (G *ᵥ v) ⬝ᵥ (G *ᵥ v) ≤ n * dvQ QL v := by
  have h1 := h.dotProduct_mulVec_nonneg v
  have e : (Gᵀ * G) *ᵥ v = Gᵀ *ᵥ (G *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, e,
    Matrix.dotProduct_mulVec v Gᵀ, Matrix.vecMul_transpose] at h1
  unfold dvQ; linarith

lemma grad_of_dir {QL : KM k} (hQL : QL.PosSemidef) {G : Mat n k}
    (h : ∀ (w : Fin n → ℝ) (v : Fin k → ℝ), |w ⬝ᵥ (G *ᵥ v)| ≤ √(w ⬝ᵥ w) * √(n * dvQ QL v)) :
    ((n : ℝ) • QL - Gᵀ * G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine (hQL.1.smul (by simp [IsSelfAdjoint])).sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
  have e : (Gᵀ * G) *ᵥ v = Gᵀ *ᵥ (G *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, e,
    Matrix.dotProduct_mulVec v Gᵀ, Matrix.vecMul_transpose]
  have hq : 0 ≤ dvQ QL v := by simpa [dvQ] using hQL.dotProduct_mulVec_nonneg v
  set u := G *ᵥ v
  have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h1 := h u v
  rw [abs_of_nonneg hu] at h1
  have hb : 0 ≤ (n : ℝ) * dvQ QL v := by positivity
  have h2 : √(u ⬝ᵥ u) * √(u ⬝ᵥ u) = u ⬝ᵥ u := Real.mul_self_sqrt hu
  have h3 : √(u ⬝ᵥ u) ≤ √(n * dvQ QL v) := by
    rcases (Real.sqrt_nonneg (u ⬝ᵥ u)).lt_or_eq with h0 | h0
    · nlinarith
    · rw [← h0]; exact Real.sqrt_nonneg _
  have h4 := (Real.sqrt_le_sqrt_iff hb).1 h3
  show 0 ≤ (n : ℝ) * dvQ QL v - u ⬝ᵥ u
  linarith

/-- `|φ(Y + wvᵀ) − φ(Y)| ≤ |w| (n vᵀQ_Lv)^{1/2}`. -/
def DirLip (QL : KM k) (φ : Mat n k → ℝ) : Prop := ∀ (Y : Mat n k) (w : Fin n → ℝ) (v : Fin k → ℝ),
  |φ (Y + Matrix.vecMulVec w v) - φ Y| ≤ √(w ⬝ᵥ w) * √(n * dvQ QL v)

theorem RoughLand.dir {QL : KM k} {SR : Set (Mat p k)} {Φ : Mat p k → Mat n k → ℝ} (h : RoughLand QL SR Φ) {R : Mat p k}
    (hR : R ∈ SR) : DirLip QL (Φ R) := fun Y w v => by
  set f : (Fin n × Fin k → ℝ) → ℝ := Φ R ∘ XofL n k
  have hX : LipschitzWith 1 (Xof (ι := Fin n) (κ := Fin k)) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact (Matrix.norm_le_iff (norm_nonneg _)).2 fun i a => norm_le_pi_norm (x - y) (i, a)
  have hf : LocallyLipschitz f := (h.lip R hR).comp hX.locallyLipschitz
  have key := dir_lip hf ((XofL n k).symm (Matrix.vecMulVec w v)) (c := √(w ⬝ᵥ w) * √(n * dvQ QL v)) (by
    filter_upwards [ac_gaussV.ae_le (h.grad R hR)] with x hx
    have e : fderiv ℝ f x = (fderiv ℝ (Φ R) (XofL n k x)).comp (XofL n k : (Fin n × Fin k → ℝ) →L[ℝ] Mat n k) :=
      (XofL n k).comp_right_fderiv
    rw [e]
    show |fderiv ℝ (Φ R) (XofL n k x) (XofL n k ((XofL n k).symm (Matrix.vecMulVec w v)))| ≤ _
    rw [ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_gradM, frob_vecMulVec_dot]
    exact (dot_abs_le _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (grad_dir hx v)) (Real.sqrt_nonneg _)))
    ((XofL n k).symm Y)
  have e2 : f ((XofL n k).symm Y + (XofL n k).symm (Matrix.vecMulVec w v)) = Φ R (Y + Matrix.vecMulVec w v) := by
    show Φ R (XofL n k _) = _
    rw [← map_add, ContinuousLinearEquiv.apply_symm_apply]
  have e3 : f ((XofL n k).symm Y) = Φ R Y := by
    show Φ R (XofL n k _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rwa [e2, e3] at key

/-! ### Mollification -/

section Moll

open GaussianComparison.Bridge

/-- `Mat n k` as a Euclidean space. -/
def TE (n k : ℕ) : Mat n k ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin k) :=
  (XofL n k).symm.trans (EuclideanSpace.equiv (Fin n × Fin k) ℝ).symm

lemma TE_apply (Y : Mat n k) (q : Fin n × Fin k) : TE n k Y q = Y q.1 q.2 := rfl

lemma TE_norm_sq (Y : Mat n k) : ‖TE n k Y‖ ^ 2 = ∑ i, ∑ a, Y i a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [TE_apply]

lemma TE_norm_le (Y : Mat n k) : ‖TE n k Y‖ ≤ √((n : ℝ) * k) * ‖Y‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [TE_norm_sq, mul_pow, Real.sq_sqrt (by positivity)]
  calc ∑ i, ∑ a, Y i a ^ 2 ≤ ∑ _i : Fin n, ∑ _a : Fin k, ‖Y‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => by
          have := Matrix.norm_entry_le_entrywise_sup_norm Y (i := i) (j := a)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    _ = _ := by simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The Lipschitz constant. -/
def LL0 (n : ℕ) (QL : KM k) : ℝ := ∑ a, √(n * dvQ QL (Pi.single a 1))

lemma LL0_nonneg (n : ℕ) (QL : KM k) : 0 ≤ LL0 n QL := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma DirLip.isLip {QL : KM k} {φ : Mat n k → ℝ} (h : DirLip QL φ) (Y Y' : Mat n k) :
    |φ Y - φ Y'| ≤ LL0 n QL * ‖TE n k Y - TE n k Y'‖ := by
  classical
  set D := Y - Y'
  have key : ∀ s : Finset (Fin k), |φ (Y' + ∑ a ∈ s, Matrix.vecMulVec (fun i => D i a) (Pi.single a 1)) - φ Y'| ≤
      ∑ a ∈ s, √(n * dvQ QL (Pi.single a 1)) * ‖TE n k D‖ := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc, add_right_comm]
      have h1 := h (Y' + ∑ a ∈ s, Matrix.vecMulVec (fun i => D i a) (Pi.single a 1)) (fun i => D i a) (Pi.single a 1)
      have h2 : √((fun i => D i a) ⬝ᵥ fun i => D i a) ≤ ‖TE n k D‖ := by
        refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
        rw [TE_norm_sq]
        simp only [dotProduct]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← pow_two]
        exact Finset.single_le_sum (f := fun a => D i a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (n * dvQ QL (Pi.single a 1)))
      have h4 := abs_sub_le (φ (Y' + ∑ a ∈ s, Matrix.vecMulVec (fun i => D i a) (Pi.single a 1) +
        Matrix.vecMulVec (fun i => D i a) (Pi.single a 1)))
        (φ (Y' + ∑ a ∈ s, Matrix.vecMulVec (fun i => D i a) (Pi.single a 1))) (φ Y')
      linarith
  have e : Y' + ∑ a, Matrix.vecMulVec (fun i => D i a) (Pi.single a (1 : ℝ)) = Y := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, mem_univ, if_true, D, Matrix.sub_apply]
    ring
  have := key univ
  rwa [e, ← Finset.sum_mul, map_sub] at this

/-- The mollified landscape. -/
def Phm (Φ : Mat p k → Mat n k → ℝ) (δ : ℝ) (R : Mat p k) (Y : Mat n k) : ℝ :=
  molF (fun z => Φ R ((TE n k).symm z)) δ (TE n k Y)

variable {QL : KM k} {SR : Set (Mat p k)} {Φ : Mat p k → Mat n k → ℝ}

lemma lift_isLip {φ : Mat n k → ℝ} (h : DirLip QL φ) : IsLip (fun z => φ ((TE n k).symm z)) (LL0 n QL) := fun a b => by
  have := h.isLip ((TE n k).symm a) ((TE n k).symm b)
  simpa using this

lemma measurable_TE : Measurable (TE n k) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun q =>
    (measurable_pi_apply q.2).comp (measurable_pi_apply q.1) : Measurable fun (Y : Mat n k) (q : Fin n × Fin k) => Y q.1 q.2)

lemma measurable_TE_symm : Measurable (TE n k).symm := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => ?_
  exact (measurable_pi_apply (i, a)).comp (WithLp.measurable_ofLp 2 _)

lemma measurable_Phm (hΦ : Measurable (Function.uncurry Φ)) (δ : ℝ) : Measurable (Function.uncurry (Phm (n := n) Φ δ)) := by
  let E := EuclideanSpace ℝ (Fin n × Fin k)
  have e : Function.uncurry (Phm (n := n) Φ δ) = fun q : Mat p k × Mat n k =>
      ∫ t : E, rhoD δ t * Φ q.1 ((TE n k).symm (TE n k q.2 - t)) := by
    funext q
    show Phm (n := n) Φ δ q.1 q.2 = _
    rw [Phm, molF_eq]
  rw [e]
  have g1 : Measurable fun q : (Mat p k × Mat n k) × E => TE n k q.1.2 := measurable_TE.comp (measurable_snd.comp measurable_fst)
  have g2 : Measurable fun q : (Mat p k × Mat n k) × E => TE n k q.1.2 - q.2 := g1.sub measurable_snd
  have hc : Measurable fun q : (Mat p k × Mat n k) × E => (TE n k).symm (TE n k q.1.2 - q.2) := measurable_TE_symm.comp g2
  have h1 : Measurable fun z : E => rhoD δ z := (contDiff_rhoD (n := 0)).continuous.measurable
  have hr : Measurable (fun q : (Mat p k × Mat n k) × E => rhoD δ q.2) :=
    Measurable.comp (g := fun z : E => rhoD δ z) (f := fun q : (Mat p k × Mat n k) × E => q.2) h1 measurable_snd
  have g3 : Measurable fun q : (Mat p k × Mat n k) × E => (q.1.1, (TE n k).symm (TE n k q.1.2 - q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk hc
  have hP : Measurable fun q : (Mat p k × Mat n k) × E => Φ q.1.1 ((TE n k).symm (TE n k q.1.2 - q.2)) := hΦ.comp g3
  have hm : Measurable fun q : (Mat p k × Mat n k) × E => rhoD δ q.2 * Φ q.1.1 ((TE n k).symm (TE n k q.1.2 - q.2)) :=
    Measurable.mul (f := fun q : (Mat p k × Mat n k) × E => rhoD δ q.2)
      (g := fun q : (Mat p k × Mat n k) × E => Φ q.1.1 ((TE n k).symm (TE n k q.1.2 - q.2))) hr hP
  have hs := hm.stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right (ν := (volume : Measure E))
    (f := fun (q : Mat p k × Mat n k) (t : E) => rhoD δ t * Φ q.1 ((TE n k).symm (TE n k q.2 - t))) hs).measurable

lemma Phm_dir (h : DirLip QL (Φ R)) {δ : ℝ} (hδ : 0 < δ) : DirLip QL (Phm (n := n) Φ δ R) := fun Y w v => by
  have hL := lift_isLip h
  have hL0 := LL0_nonneg n QL
  set c := √(w ⬝ᵥ w) * √(n * dvQ QL v)
  unfold Phm
  rw [molF_eq, molF_eq, ← integral_sub (molF_int hδ hL0 hL _) (molF_int hδ hL0 hL _)]
  have hb : ∀ t, |rhoD δ t * Φ R ((TE n k).symm (TE n k (Y + Matrix.vecMulVec w v) - t)) -
      rhoD δ t * Φ R ((TE n k).symm (TE n k Y - t))| ≤ rhoD δ t * c := fun t => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (rhoD_nonneg hδ t)]
    refine mul_le_mul_of_nonneg_left ?_ (rhoD_nonneg hδ t)
    have e : (TE n k).symm (TE n k (Y + Matrix.vecMulVec w v) - t) = (TE n k).symm (TE n k Y - t) + Matrix.vecMulVec w v := by
      simp only [map_sub, map_add, ContinuousLinearEquiv.symm_apply_apply]; abel
    rw [e]; exact h _ _ _
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((molF_int hδ hL0 hL _).sub (molF_int hδ hL0 hL _)).abs ((rhoD_int hδ).mul_const _) hb).trans
    (le_of_eq ?_)
  rw [integral_mul_const, integral_rhoD hδ, one_mul]

/-- **Smoothing**: a rough landscape is a uniform limit of smooth ones, with the same `Q_L`. -/
theorem RoughLand.mollify (h : RoughLand QL SR Φ) (hQL : QL.PosSemidef) {σ : ℝ} (hσ : 0 < σ) :
    ∃ Φ' : Mat p k → Mat n k → ℝ, Landscape QL SR Φ' ∧ ∀ R ∈ SR, ∀ Y, |Φ' R Y - Φ R Y| ≤ σ := by
  have hL0 := LL0_nonneg n QL
  set L := LL0 n QL
  set δ := σ / (L + 1)
  have hδ : 0 < δ := by positivity
  have hLδ : L * δ ≤ σ := by simp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hcl : ∀ R ∈ SR, ∀ Y, |Phm (n := n) Φ δ R Y - Φ R Y| ≤ σ := fun R hR Y => by
    have := molF_approx hδ hL0 (lift_isLip (h.dir hR)) (TE n k Y)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at this
    exact this.trans hLδ
  set CT := √((n : ℝ) * k)
  have hCT : 0 ≤ CT := Real.sqrt_nonneg _
  have hT := TE_norm_le (n := n) (k := k)
  have hcd : ∀ R ∈ SR, ContDiff ℝ 2 (Phm (n := n) Φ δ R) := fun R hR =>
    (contDiff_molF hδ hL0 (lift_isLip (h.dir hR))).comp (TE n k).contDiff
  have hfd : ∀ R ∈ SR, ∀ Y W, fderiv ℝ (Phm (n := n) Φ δ R) Y W = molD (fun z => Φ R ((TE n k).symm z)) δ (TE n k Y) (TE n k W) :=
    fun R hR Y W => by
      have h1 := ((hasFDerivAt_molF hδ hL0 (lift_isLip (h.dir hR)) (TE n k Y)).comp Y (TE n k).hasFDerivAt).fderiv
      have h2 := congrArg (fun ℓ : Mat n k →L[ℝ] ℝ => ℓ W) h1
      exact h2
  set C1 := L * CT
  set C2 := cK (Fin n × Fin k) * L / δ * CT * CT
  have hcK := cK_nonneg (K := Fin n × Fin k)
  refine ⟨Phm Φ δ, ⟨measurable_Phm h.meas δ, hcd, ⟨max C1 C2, fun R hR Y => ⟨?_, ?_⟩⟩, ?_, fun R hR Y => ?_⟩, hcl⟩
  · rw [norm_iteratedFDeriv_one]
    refine (norm_fderiv_le_of_lip' ℝ (C := C1) (by positivity) (Eventually.of_forall fun Z => ?_)).trans (le_max_left _ _)
    have h1 := molF_lip hδ hL0 (lift_isLip (h.dir hR)) (TE n k Z) (TE n k Y)
    rw [← map_sub] at h1
    refine h1.trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hT _) hL0
  · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    refine (norm_fderiv_le_of_lip' ℝ (C := C2) (by positivity) (Eventually.of_forall fun Z => ?_)).trans (le_max_right _ _)
    have h1 := molD_lip hδ hL0 (lift_isLip (h.dir hR)) (TE n k Z) (TE n k Y)
    rw [← map_sub] at h1
    have h3 : 0 ≤ cK (Fin n × Fin k) * L / δ := by positivity
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hT (Z - Y)) h3)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W => ?_
    have e : (fderiv ℝ (Phm (n := n) Φ δ R) Z - fderiv ℝ (Phm (n := n) Φ δ R) Y) W =
        (molD (fun z => Φ R ((TE n k).symm z)) δ (TE n k Z) - molD (fun z => Φ R ((TE n k).symm z)) δ (TE n k Y)) (TE n k W) := by
      show fderiv ℝ (Phm (n := n) Φ δ R) Z W - fderiv ℝ (Phm (n := n) Φ δ R) Y W = _
      rw [hfd R hR, hfd R hR]; rfl
    refine (le_of_eq (congrArg norm e)).trans ?_
    calc _ ≤ ‖molD (fun z => Φ R ((TE n k).symm z)) δ (TE n k Z) - molD (fun z => Φ R ((TE n k).symm z)) δ (TE n k Y)‖ *
          ‖TE n k W‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (cK (Fin n × Fin k) * L / δ * (CT * ‖Z - Y‖)) * (CT * ‖W‖) :=
          mul_le_mul h2 (hT W) (norm_nonneg _) (by positivity)
      _ = _ := by simp only [C2]; ring
  · obtain ⟨C, hC⟩ := h.bdd0
    refine ⟨C + σ, fun R hR => ?_⟩
    have := abs_sub_abs_le_abs_sub (Phm (n := n) Φ δ R 0) (Φ R 0)
    linarith [hcl R hR 0, hC R hR]
  · refine grad_of_dir hQL fun w v => ?_
    rw [← frob_vecMulVec_dot, ← fderiv_apply_gradM]
    have hd := (((hcd R hR).differentiable (by norm_num)) Y).hasFDerivAt
    have h4 : HasDerivAt (fun t : ℝ => Y + t • Matrix.vecMulVec w v) (Matrix.vecMulVec w v) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.vecMulVec w v)).const_add Y).congr_deriv (one_smul _ _)
    have h5 : HasDerivAt (fun t : ℝ => Phm (n := n) Φ δ R (Y + t • Matrix.vecMulVec w v))
        (fderiv ℝ (Phm (n := n) Φ δ R) Y (Matrix.vecMulVec w v)) 0 :=
      hd.comp_hasDerivAt_of_eq (0 : ℝ) h4 (by simp)
    have h6 := HasDerivAt.le_of_lip' h5 (C := √(w ⬝ᵥ w) * √(n * dvQ QL v)) (by positivity) (Eventually.of_forall fun t => by
      have h7 := Phm_dir (h.dir hR) hδ Y (t • w) v
      have e1 : Matrix.vecMulVec (t • w) v = t • Matrix.vecMulVec w v := Matrix.smul_vecMulVec _ _ _
      have e2 : √((t • w) ⬝ᵥ (t • w)) = |t| * √(w ⬝ᵥ w) := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg t),
          Real.sqrt_mul_self_eq_abs]
      rw [e1, e2] at h7
      simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs]
      linarith)
    simpa using h6

end Moll

end GaussianComparison.Cascade
