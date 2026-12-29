/-
Paper III, `sec:spectral`: Haar measure on `O(n)` and `SO(n)`.

**Status: proved** (no `sorry`).

* `IsHaarO.transpose`, `IsHaarO.right` (and the `SO` versions): a probability on matrices that is supported on the
  group and invariant under left multiplication by it is also invariant under `V ↦ Vᵀ` and under right
  multiplication. The proof is the classical Fubini argument: with `ν` the image of `η` under transposition,
  `∫∫ 1_A(xy) dν(x) dη(y)` equals `η(A)` (integrate `y` first, left invariance) and `ν(A)` (integrate `x` first;
  `ν` is right invariant).
* `exists_isHaarO`, `exists_isHaarSO`: existence, from Mathlib's `haarMeasure` on the compact group `O(n)`
  (compact: closed, entries in `[−1,1]`); the `SO(n)` measure is the `O(n)` one conditioned on `det = 1`.
-/
import GaussianComparison.Limit.PairAngle

open MeasureTheory Matrix Set
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianComparison.Limit

variable {n : ℕ}

lemma measurable_mul_left_mat (O : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun V : Matrix (Fin n) (Fin n) ℝ => O * V :=
  (continuous_const.matrix_mul continuous_id).measurable

lemma measurable_mul_right_mat (O : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun V : Matrix (Fin n) (Fin n) ℝ => V * O :=
  (continuous_id.matrix_mul continuous_const).measurable

lemma measurable_transpose_mat : Measurable fun V : Matrix (Fin n) (Fin n) ℝ => Vᵀ :=
  continuous_id.matrix_transpose.measurable

/-- **Left invariance implies transpose invariance.** -/
lemma map_transpose_of_leftInv {η : Measure (Matrix (Fin n) (Fin n) ℝ)} [IsProbabilityMeasure η]
    (S : Set (Matrix (Fin n) (Fin n) ℝ)) (hSm : MeasurableSet S) (hSt : ∀ O ∈ S, Oᵀ ∈ S)
    (hsupp : ∀ᵐ O ∂η, O ∈ S) (hinv : ∀ O ∈ S, η.map (fun V => O * V) = η) :
    η.map (fun V => Vᵀ) = η := by
  set ν := η.map (fun V : Matrix (Fin n) (Fin n) ℝ => Vᵀ)
  have hν : IsProbabilityMeasure ν := inferInstance
  have hνsupp : ∀ᵐ O ∂ν, O ∈ S := by
    refine (ae_map_iff measurable_transpose_mat.aemeasurable hSm).2 ?_
    filter_upwards [hsupp] with O hO using hSt O hO
  -- `ν` is right invariant
  have hνr : ∀ Q ∈ S, ν.map (fun V => V * Q) = ν := by
    intro Q hQ
    simp only [ν]
    rw [Measure.map_map (measurable_mul_right_mat Q) measurable_transpose_mat]
    have : (fun V : Matrix (Fin n) (Fin n) ℝ => V * Q) ∘ (fun V => Vᵀ) = (fun V => Vᵀ) ∘ (fun V => Qᵀ * V) := by
      funext V; simp [Matrix.transpose_mul]
    rw [this, ← Measure.map_map measurable_transpose_mat (measurable_mul_left_mat _), hinv _ (hSt Q hQ)]
  symm
  ext A hA
  set T : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) := {z | z.1 * z.2 ∈ A}
  have hT : MeasurableSet T :=
    hA.preimage (continuous_fst.matrix_mul continuous_snd).measurable
  have h1 : (ν.prod η) T = η A := by
    rw [Measure.prod_apply hT]
    calc ∫⁻ x, η (Prod.mk x ⁻¹' T) ∂ν = ∫⁻ _, η A ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hνsupp] with x hx
          calc η (Prod.mk x ⁻¹' T) = (η.map (fun V => x * V)) A := by
                rw [Measure.map_apply (measurable_mul_left_mat x) hA]; rfl
            _ = η A := by rw [hinv x hx]
      _ = η A := by rw [lintegral_const, measure_univ, mul_one]
  have h2 : (ν.prod η) T = ν A := by
    rw [Measure.prod_apply_symm hT]
    calc ∫⁻ y, ν ((fun x => (x, y)) ⁻¹' T) ∂η = ∫⁻ _, ν A ∂η := by
          refine lintegral_congr_ae ?_
          filter_upwards [hsupp] with y hy
          calc ν ((fun x => (x, y)) ⁻¹' T) = (ν.map (fun V => V * y)) A := by
                rw [Measure.map_apply (measurable_mul_right_mat y) hA]; rfl
            _ = ν A := by rw [hνr y hy]
      _ = ν A := by rw [lintegral_const, measure_univ, mul_one]
  rw [← h1, h2]

/-- **Left invariance implies right invariance.** -/
lemma map_right_of_leftInv {η : Measure (Matrix (Fin n) (Fin n) ℝ)} [IsProbabilityMeasure η]
    (S : Set (Matrix (Fin n) (Fin n) ℝ)) (hSm : MeasurableSet S) (hSt : ∀ O ∈ S, Oᵀ ∈ S)
    (hsupp : ∀ᵐ O ∂η, O ∈ S) (hinv : ∀ O ∈ S, η.map (fun V => O * V) = η) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ S) : η.map (fun V => V * Q) = η := by
  have ht := map_transpose_of_leftInv S hSm hSt hsupp hinv
  conv_lhs => rw [← ht]
  rw [Measure.map_map (measurable_mul_right_mat Q) measurable_transpose_mat]
  have : (fun V : Matrix (Fin n) (Fin n) ℝ => V * Q) ∘ (fun V => Vᵀ) = (fun V => Vᵀ) ∘ (fun V => Qᵀ * V) := by
    funext V; simp [Matrix.transpose_mul]
  rw [this, ← Measure.map_map measurable_transpose_mat (measurable_mul_left_mat _), hinv _ (hSt Q hQ), ht]

lemma isClosed_orthogonalGroup : IsClosed (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have : (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) = {A | A * Aᵀ = 1} := by
    ext A; exact mem_orthogonalGroup_iff _ _
  rw [this]
  exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const

lemma isClosed_specialOrthogonalGroup :
    IsClosed (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have : (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) ∩ {A | A.det = 1} := by
    ext A; exact mem_specialOrthogonalGroup_iff
  rw [this]
  exact isClosed_orthogonalGroup.inter (isClosed_eq (continuous_id.matrix_det) continuous_const)

lemma transpose_mem_orthogonalGroup {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ orthogonalGroup (Fin n) ℝ) :
    Oᵀ ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff] at hO ⊢
  rw [transpose_transpose]
  exact mul_eq_one_comm.1 hO

lemma transpose_mem_specialOrthogonalGroup {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ specialOrthogonalGroup (Fin n) ℝ) : Oᵀ ∈ specialOrthogonalGroup (Fin n) ℝ := by
  rw [mem_specialOrthogonalGroup_iff] at hO ⊢
  exact ⟨transpose_mem_orthogonalGroup hO.1, by rw [det_transpose]; exact hO.2⟩

namespace IsHaarO

variable {η : Measure (Matrix (Fin n) (Fin n) ℝ)}

lemma transpose (h : IsHaarO n η) : η.map (fun V => Vᵀ) = η :=
  haveI := h.prob
  map_transpose_of_leftInv _ isClosed_orthogonalGroup.measurableSet (fun _ => transpose_mem_orthogonalGroup)
    h.supp h.inv

lemma right (h : IsHaarO n η) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) :
    η.map (fun V => V * Q) = η :=
  haveI := h.prob
  map_right_of_leftInv _ isClosed_orthogonalGroup.measurableSet (fun _ => transpose_mem_orthogonalGroup)
    h.supp h.inv hQ

end IsHaarO

namespace IsHaarSO

variable {η : Measure (Matrix (Fin n) (Fin n) ℝ)}

lemma transpose (h : IsHaarSO n η) : η.map (fun V => Vᵀ) = η :=
  haveI := h.prob
  map_transpose_of_leftInv _ isClosed_specialOrthogonalGroup.measurableSet
    (fun _ => transpose_mem_specialOrthogonalGroup) h.supp h.inv

lemma right (h : IsHaarSO n η) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ) :
    η.map (fun V => V * Q) = η :=
  haveI := h.prob
  map_right_of_leftInv _ isClosed_specialOrthogonalGroup.measurableSet
    (fun _ => transpose_mem_specialOrthogonalGroup) h.supp h.inv hQ

end IsHaarSO

/-! ### Existence -/

lemma abs_entry_le_one {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    |O i j| ≤ 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).1 hO) i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  have hle : O i j * O i j ≤ ∑ k, O i k * O i k :=
    Finset.single_le_sum (f := fun k => O i k * O i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [h] at hle
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

lemma isCompact_orthogonalGroup : IsCompact (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have hK : IsCompact (Set.pi univ fun _ : Fin n => Set.pi univ fun _ : Fin n => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset isClosed_orthogonalGroup fun O hO => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  exact fun i j => abs_le.1 (abs_entry_le_one hO i j)

instance compactSpace_orthogonalGroup : CompactSpace (orthogonalGroup (Fin n) ℝ) :=
  isCompact_iff_compactSpace.1 isCompact_orthogonalGroup

/-- The whole group, as a positive compact set. -/
def univPC : TopologicalSpace.PositiveCompacts (orthogonalGroup (Fin n) ℝ) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- The Haar probability on `O(n)`, as a measure on matrices. -/
def haarO (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (Measure.haarMeasure (univPC (n := n))).map Subtype.val

theorem isHaarO_haarO (n : ℕ) : IsHaarO n (haarO n) := by
  set μ := Measure.haarMeasure (univPC (n := n))
  have hμ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := univPC (n := n))⟩
  have hval : Measurable (Subtype.val : orthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    measurable_subtype_coe
  refine ⟨by unfold haarO; infer_instance, ?_, ?_⟩
  · exact (ae_map_iff hval.aemeasurable isClosed_orthogonalGroup.measurableSet).2
      (Filter.Eventually.of_forall fun x => x.2)
  · intro O hO
    unfold haarO
    rw [Measure.map_map (measurable_mul_left_mat O) hval]
    have : (fun V : Matrix (Fin n) (Fin n) ℝ => O * V) ∘ Subtype.val =
        Subtype.val ∘ (fun x : orthogonalGroup (Fin n) ℝ => (⟨O, hO⟩ : orthogonalGroup (Fin n) ℝ) * x) := by
      funext x; rfl
    rw [this, ← Measure.map_map hval (show Measurable fun x : orthogonalGroup (Fin n) ℝ =>
      (⟨O, hO⟩ : orthogonalGroup (Fin n) ℝ) * x from (continuous_const.mul continuous_id).measurable),
      map_mul_left_eq_self μ]

lemma exists_isHaarO (n : ℕ) : ∃ η, IsHaarO n η := ⟨_, isHaarO_haarO n⟩

/-- The Haar probability on `SO(n)`: the `O(n)` one conditioned on `det = 1`. -/
def haarSO (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (haarO n {A | A.det = 1})⁻¹ • (haarO n).restrict {A | A.det = 1}

lemma measurableSet_det_eq (c : ℝ) : MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | A.det = c} :=
  (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet

lemma haarO_det_one_ne_zero (n : ℕ) : haarO n {A | A.det = 1} ≠ 0 := by
  have hH := isHaarO_haarO n
  have := hH.prob
  intro h0
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : {A : Matrix (Fin 0) (Fin 0) ℝ | A.det = 1} = univ := by ext A; simp
    rw [this, measure_univ] at h0; exact one_ne_zero h0
  · set R := refl (⟨0, hn⟩ : Fin n)
    have hR : R ∈ orthogonalGroup (Fin n) ℝ := by
      rw [mem_orthogonalGroup_iff]; exact mul_eq_one_comm.1 (refl_orth _)
    have hm1 : haarO n {A | A.det = -1} = 0 := by
      rw [← hH.inv R hR, Measure.map_apply (measurable_mul_left_mat R) (measurableSet_det_eq _)]
      refine le_antisymm (le_trans (measure_mono fun A hA => ?_) h0.le) bot_le
      have hRd : R.det = -1 := det_refl _
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, det_mul] at hA ⊢
      rw [hRd] at hA; linarith
    have hall : ∀ᵐ A ∂haarO n, A.det = 1 ∨ A.det = -1 := by
      filter_upwards [hH.supp] with A hA
      exact det_orth_sq (mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hA) |> fun h => by
        rw [mem_orthogonalGroup_iff] at hA; exact mul_eq_one_comm.1 hA)
    have : haarO n univ = 0 := by
      refine le_antisymm ?_ bot_le
      calc haarO n univ = haarO n {A | A.det = 1 ∨ A.det = -1} :=
            (measure_congr (by filter_upwards [hall] with A hA; simp [hA])).symm
        _ ≤ haarO n {A | A.det = 1} + haarO n {A | A.det = -1} := by
            rw [Set.setOf_or]; exact measure_union_le _ _
        _ = 0 := by rw [h0, hm1, add_zero]
    rw [measure_univ] at this; exact one_ne_zero this

theorem isHaarSO_haarSO (n : ℕ) : IsHaarSO n (haarSO n) := by
  have hH := isHaarO_haarO n
  have := hH.prob
  set E := {A : Matrix (Fin n) (Fin n) ℝ | A.det = 1}
  have hE : MeasurableSet E := measurableSet_det_eq 1
  have hne := haarO_det_one_ne_zero n
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [haarSO, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel hne (measure_ne_top _ _)
  · have hac : haarSO n ≪ haarO n := by
      unfold haarSO; exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
    have h1 : ∀ᵐ A ∂haarSO n, A ∈ E := by
      unfold haarSO
      exact (ae_restrict_mem hE).filter_mono (Measure.ae_smul_measure_le _)
    filter_upwards [hac.ae_le hH.supp, h1] with A hA hA1
    exact mem_specialOrthogonalGroup_iff.2 ⟨hA, hA1⟩
  · intro O hO
    have hOo := (mem_specialOrthogonalGroup_iff.1 hO)
    have hpre : (fun V => O * V) ⁻¹' E = E := by
      ext A; simp [E, det_mul, hOo.2]
    have key : Measure.map (fun V => O * V) ((haarO n).restrict E) = (haarO n).restrict E := by
      conv_lhs => rw [← hpre]
      rw [← Measure.restrict_map (measurable_mul_left_mat O) hE, hH.inv O hOo.1]
    unfold haarSO
    rw [Measure.map_smul _ (measurable_mul_left_mat O).aemeasurable]
    exact congrArg _ key

lemma exists_isHaarSO (n : ℕ) : ∃ η, IsHaarSO n η := ⟨_, isHaarSO_haarSO n⟩

end GaussianComparison.Limit
