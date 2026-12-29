/-
Paper III, `sec:qradial`: spectral infrastructure for `lem:qradial`.

* Eigenvalue counting through subspaces (a light Courant–Fischer): `finrank_le_cnt`, `exists_sub_cnt`.
-/
import GaussianComparison.Ridge.MPAS
import GaussianComparison.Limit.Spectral
import GaussianComparison.Gaussian.OpNorm
import GaussianComparison.Limit.Radial
import GaussianComparison.Limit.HierId

open Matrix Finset Module MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### Counting eigenvalues through subspaces -/

section Count

variable {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)

/-- The eigenvectors of `A`, as plain vectors. -/
def evec (j : Fin p) : Fin p → ℝ := ⇑(hA.eigenvectorBasis j)

lemma mulVec_evec (j : Fin p) : A *ᵥ evec hA j = hA.eigenvalues j • evec hA j := by
  have := hA.mulVec_eigenvectorBasis j
  simpa [evec] using this

lemma evec_dot (i j : Fin p) : evec hA i ⬝ᵥ evec hA j = if i = j then 1 else 0 := by
  have := (hA.eigenvectorBasis).orthonormal
  rw [orthonormal_iff_ite] at this
  have h := this i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [evec, dotProduct_comm] using h

lemma evec_expand (x : Fin p → ℝ) : x = ∑ j, (evec hA j ⬝ᵥ x) • evec hA j := by
  have h := (hA.eigenvectorBasis).sum_repr' (WithLp.toLp 2 x)
  have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin p) => (y : Fin p → ℝ)) h
  simp only [EuclideanSpace.inner_eq_star_dotProduct] at h2
  conv_lhs => rw [← h2]
  funext i
  simp [evec, dotProduct_comm, Finset.sum_apply]

lemma sq_evec (x : Fin p → ℝ) : x ⬝ᵥ x = ∑ j, (evec hA j ⬝ᵥ x) ^ 2 := by
  conv_lhs => rw [evec_expand hA x]
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, ← evec_expand hA x, pow_two]

lemma quad_evec (x : Fin p → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ j, hA.eigenvalues j * (evec hA j ⬝ᵥ x) ^ 2 := by
  conv_lhs => rw [evec_expand hA x]
  rw [mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, mulVec_evec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm, ← evec_expand hA x]
  ring

lemma linearIndependent_evec (P : Fin p → Prop) [DecidablePred P] :
    LinearIndependent ℝ (fun k : {k // P k} => evec hA k.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h := congrArg (fun y => evec hA k.1 ⬝ᵥ y) hg
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero, evec_dot] at h
  rw [Finset.sum_eq_single k (fun k' _ hk' => by
      rw [if_neg (fun h => hk' (Subtype.ext h).symm), mul_zero]) (by simp)] at h
  simpa using h

lemma dot_of_mem_span {P : Fin p → Prop} {x : Fin p → ℝ}
    (hx : x ∈ Submodule.span ℝ (Set.range fun k : {k // P k} => evec hA k.1)) {j : Fin p} (hj : ¬ P j) :
    evec hA j ⬝ᵥ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [evec_dot, if_neg]; rintro rfl; exact hj k.2
  | zero => simp
  | add y z _ _ hy hz => rw [dotProduct_add, hy, hz, add_zero]
  | smul c y _ hy => rw [dotProduct_smul, hy, smul_zero]

/-- The number of eigenvalues `≤ λ`. -/
def cntE (lam : ℝ) : ℕ := #(univ.filter fun j => hA.eigenvalues j ≤ lam)

/-- A subspace on which `xᵀAx ≤ λ|x|²` has dimension at most the number of eigenvalues `≤ λ`. -/
theorem finrank_le_cnt {lam : ℝ} (F : Submodule ℝ (Fin p → ℝ))
    (hF : ∀ x ∈ F, x ⬝ᵥ (A *ᵥ x) ≤ lam * (x ⬝ᵥ x)) : finrank ℝ F ≤ cntE hA lam := by
  set P : Submodule ℝ (Fin p → ℝ) :=
    Submodule.span ℝ (Set.range fun k : {k // ¬ hA.eigenvalues k ≤ lam} => evec hA k.1)
  have hP : finrank ℝ P = Fintype.card {k // ¬ hA.eigenvalues k ≤ lam} :=
    finrank_span_eq_card (linearIndependent_evec hA _)
  have hinf : F ⊓ P = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxF, hxP⟩
    have hc : ∀ j, hA.eigenvalues j ≤ lam → evec hA j ⬝ᵥ x = 0 := fun j hj =>
      dot_of_mem_span hA hxP (not_not.2 hj)
    have h1 := hF x hxF
    rw [quad_evec hA, sq_evec hA, Finset.mul_sum, ← sub_nonpos, ← Finset.sum_sub_distrib] at h1
    have hterm : ∀ j, 0 ≤ hA.eigenvalues j * (evec hA j ⬝ᵥ x) ^ 2 - lam * (evec hA j ⬝ᵥ x) ^ 2 := by
      intro j
      by_cases hj : hA.eigenvalues j ≤ lam
      · rw [hc j hj]; simp
      · rw [← sub_mul]; exact mul_nonneg (by linarith [not_le.1 hj]) (sq_nonneg _)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1
      (le_antisymm h1 (Finset.sum_nonneg fun j _ => hterm j))
    have hall : ∀ j, evec hA j ⬝ᵥ x = 0 := fun j => by
      by_cases hj : hA.eigenvalues j ≤ lam
      · exact hc j hj
      · have := hz j (Finset.mem_univ _)
        rw [← sub_mul] at this
        rcases mul_eq_zero.1 this with h | h
        · linarith [not_le.1 hj]
        · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    rw [Submodule.mem_bot, evec_expand hA x]
    simp [hall]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq F P
  rw [hinf, finrank_bot, add_zero, hP] at hsum
  have hle : finrank ℝ ↥(F ⊔ P) ≤ p := by
    simpa using Submodule.finrank_le (F ⊔ P)
  have hcard : Fintype.card {k // ¬ hA.eigenvalues k ≤ lam} + cntE hA lam = p := by
    rw [cntE, Fintype.card_subtype, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    have := Finset.card_le_univ (univ.filter fun j => hA.eigenvalues j ≤ lam)
    simp only [Finset.card_univ, Fintype.card_fin] at this ⊢
    omega
  omega

/-- The span of the eigenvectors with eigenvalue `≤ λ`: dimension `cntE`, and `xᵀAx ≤ λ|x|²` on it. -/
theorem exists_sub_cnt (lam : ℝ) : ∃ E : Submodule ℝ (Fin p → ℝ), finrank ℝ E = cntE hA lam ∧
    ∀ x ∈ E, x ⬝ᵥ (A *ᵥ x) ≤ lam * (x ⬝ᵥ x) := by
  refine ⟨Submodule.span ℝ (Set.range fun k : {k // hA.eigenvalues k ≤ lam} => evec hA k.1), ?_, ?_⟩
  · rw [finrank_span_eq_card (linearIndependent_evec hA _), cntE, Fintype.card_subtype]
  · intro x hx
    have hc : ∀ j, ¬ hA.eigenvalues j ≤ lam → evec hA j ⬝ᵥ x = 0 := fun j hj => dot_of_mem_span hA hx hj
    rw [quad_evec hA, sq_evec hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : hA.eigenvalues j ≤ lam
    · exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    · rw [hc j hj]; simp

end Count

/-! ### Gram matrices: deleting rows and columns -/

section Gram

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {p p' : ℕ}

/-- The number of eigenvalues `≤ λ` of `XᵀX`. -/
def cntX (X : Matrix ι (Fin p) ℝ) (lam : ℝ) : ℕ := cntE (isHermitian_conjTranspose_mul_self X) lam

lemma gram_quad (X : Matrix ι (Fin p) ℝ) (x : Fin p → ℝ) :
    x ⬝ᵥ ((Xᴴ * X) *ᵥ x) = (X *ᵥ x) ⬝ᵥ (X *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose]

lemma finrank_le_cntX (X : Matrix ι (Fin p) ℝ) {lam : ℝ} (F : Submodule ℝ (Fin p → ℝ))
    (hF : ∀ x ∈ F, (X *ᵥ x) ⬝ᵥ (X *ᵥ x) ≤ lam * (x ⬝ᵥ x)) : finrank ℝ F ≤ cntX X lam :=
  finrank_le_cnt _ F fun x hx => by rw [gram_quad]; exact hF x hx

lemma exists_sub_cntX (X : Matrix ι (Fin p) ℝ) (lam : ℝ) : ∃ E : Submodule ℝ (Fin p → ℝ),
    finrank ℝ E = cntX X lam ∧ ∀ x ∈ E, (X *ᵥ x) ⬝ᵥ (X *ᵥ x) ≤ lam * (x ⬝ᵥ x) := by
  obtain ⟨E, hE, h⟩ := exists_sub_cnt (isHermitian_conjTranspose_mul_self X) lam
  exact ⟨E, hE, fun x hx => by rw [← gram_quad]; exact h x hx⟩

lemma cntX_eq (X : Matrix ι (Fin p) ℝ) (t : ℝ) :
    cntX X t = #(univ.filter fun j => Ridge.eig X j ≤ t) := rfl

/-- `finrank (E ⊓ K) ≥ finrank E + finrank K − p`. -/
lemma finrank_inf_ge (E K : Submodule ℝ (Fin p → ℝ)) :
    finrank ℝ E + finrank ℝ K ≤ finrank ℝ ↥(E ⊓ K) + p := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq E K
  have hle : finrank ℝ ↥(E ⊔ K) ≤ p := by simpa using Submodule.finrank_le (E ⊔ K)
  omega

lemma sum_split_emb {e : ι' → ι} (he : Function.Injective e) (f : ι → ℝ) :
    ∑ i, f i = ∑ i', f (e i') + ∑ i ∈ univ.filter (fun i => i ∉ Set.range e), f i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ Set.range e)]
  congr 1
  rw [← Finset.sum_image (f := f) (fun a _ b _ h => he h)]
  congr 1
  ext i; simp

/-- Deleting rows: fewer rows give at least as many small eigenvalues. -/
lemma cntX_le_rows {e : ι' → ι} (he : Function.Injective e) (X : Matrix ι (Fin p) ℝ) (lam : ℝ) :
    cntX X lam ≤ cntX (X.submatrix e id) lam := by
  obtain ⟨E, hE, h⟩ := exists_sub_cntX X lam
  rw [← hE]
  refine finrank_le_cntX _ E fun x hx => le_trans ?_ (h x hx)
  have hsub : (X.submatrix e id) *ᵥ x = fun i' => (X *ᵥ x) (e i') := by
    funext i'; simp [mulVec, dotProduct, submatrix]
  rw [hsub, dotProduct, dotProduct, sum_split_emb he (fun i => (X *ᵥ x) i * (X *ᵥ x) i)]
  simp only [le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Deleting rows: at most as many new small eigenvalues as deleted rows. -/
lemma cntX_rows_le {e : ι' → ι} (he : Function.Injective e) (X : Matrix ι (Fin p) ℝ) (lam : ℝ) :
    cntX (X.submatrix e id) lam ≤ cntX X lam + (Fintype.card ι - Fintype.card ι') := by
  classical
  obtain ⟨E, hE, h⟩ := exists_sub_cntX (X.submatrix e id) lam
  set C := {i // i ∉ Set.range e}
  let T : (Fin p → ℝ) →ₗ[ℝ] (C → ℝ) :=
    { toFun := fun x i => (X *ᵥ x) i.1
      map_add' := fun x y => by funext i; simp [mulVec_add]
      map_smul' := fun c x => by funext i; simp [mulVec_smul] }
  have hK : p ≤ finrank ℝ (LinearMap.ker T) + Fintype.card C := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 : finrank ℝ (LinearMap.range T) ≤ Fintype.card C := by
      simpa using Submodule.finrank_le (LinearMap.range T)
    simp only [finrank_fin_fun] at h1
    omega
  have hC : Fintype.card C = Fintype.card ι - Fintype.card ι' := by
    have h1 : Fintype.card C = Fintype.card ι - Fintype.card (Set.range e) := by
      simp only [C, Fintype.card_subtype_compl]
    rw [h1, Set.card_range_of_injective he]
  have hinf := finrank_inf_ge E (LinearMap.ker T)
  have hmain : finrank ℝ ↥(E ⊓ LinearMap.ker T) ≤ cntX X lam := by
    refine finrank_le_cntX X _ fun x ⟨hxE, hxK⟩ => le_trans (le_of_eq ?_) (h x hxE)
    have hz : ∀ i : C, (X *ᵥ x) i.1 = 0 := fun i => congrFun (LinearMap.mem_ker.1 hxK) i
    have hsub : (X.submatrix e id) *ᵥ x = fun i' => (X *ᵥ x) (e i') := by
      funext i'; simp [mulVec, dotProduct, submatrix]
    rw [hsub, dotProduct, dotProduct, sum_split_emb he (fun i => (X *ᵥ x) i * (X *ᵥ x) i)]
    rw [Finset.sum_eq_zero (s := univ.filter _) fun i hi => by
      rw [hz ⟨i, (Finset.mem_filter.1 hi).2⟩, mul_zero], add_zero]
  omega

/-- Extension by zero along an injective map of columns. -/
def extL {e : Fin p' → Fin p} (he : Function.Injective e) : (Fin p' → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun y j := ∑ k, if e k = j then y k else 0
  map_add' y z := by funext j; simp [← Finset.sum_add_distrib, ite_add_ite]
  map_smul' c y := by funext j; simp [Finset.mul_sum, mul_ite]

lemma extL_apply {e : Fin p' → Fin p} (he : Function.Injective e) (y : Fin p' → ℝ) (k : Fin p') :
    extL he y (e k) = y k := by
  simp only [extL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [if_neg (fun h => hk' (he h))]) (by simp)]
  simp

lemma extL_apply_not {e : Fin p' → Fin p} (he : Function.Injective e) (y : Fin p' → ℝ) {j : Fin p}
    (hj : j ∉ Set.range e) : extL he y j = 0 := by
  simp only [extL, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_eq_zero fun k _ => by rw [if_neg (fun h => hj ⟨k, h⟩)]

lemma mulVec_extL {e : Fin p' → Fin p} (he : Function.Injective e) (X : Matrix ι (Fin p) ℝ) (y : Fin p' → ℝ) :
    X *ᵥ extL he y = (X.submatrix id e) *ᵥ y := by
  classical
  funext i
  simp only [mulVec, dotProduct, submatrix, id]
  rw [sum_split_emb he (fun j => X i j * extL he y j)]
  rw [Finset.sum_eq_zero (s := univ.filter _) fun j hj => by
    rw [extL_apply_not he y (Finset.mem_filter.1 hj).2, mul_zero], add_zero]
  simp [extL_apply he]

lemma dot_extL {e : Fin p' → Fin p} (he : Function.Injective e) (y : Fin p' → ℝ) :
    extL he y ⬝ᵥ extL he y = y ⬝ᵥ y := by
  classical
  rw [dotProduct, sum_split_emb he (fun j => extL he y j * extL he y j)]
  rw [Finset.sum_eq_zero (s := univ.filter _) fun j hj => by
    rw [extL_apply_not he y (Finset.mem_filter.1 hj).2, mul_zero], add_zero]
  simp [extL_apply he, dotProduct]

lemma extL_injective {e : Fin p' → Fin p} (he : Function.Injective e) : Function.Injective (extL he) := by
  intro y z h
  funext k
  rw [← extL_apply he y k, ← extL_apply he z k, h]

/-- Deleting columns: the small eigenvalues of the submatrix are small eigenvalues of `X`. -/
lemma cntX_cols_le {e : Fin p' → Fin p} (he : Function.Injective e) (X : Matrix ι (Fin p) ℝ) (lam : ℝ) :
    cntX (X.submatrix id e) lam ≤ cntX X lam := by
  obtain ⟨E, hE, h⟩ := exists_sub_cntX (X.submatrix id e) lam
  have heq := Submodule.equivMapOfInjective (extL he) (extL_injective he) E
  rw [← hE, heq.finrank_eq]
  refine finrank_le_cntX X _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  rw [mulVec_extL, dot_extL]
  exact h y hy

/-- Deleting columns: at most as many lost small eigenvalues as deleted columns. -/
lemma cntX_le_cols {e : Fin p' → Fin p} (he : Function.Injective e) (X : Matrix ι (Fin p) ℝ) (lam : ℝ) :
    cntX X lam ≤ cntX (X.submatrix id e) lam + (p - p') := by
  obtain ⟨E, hE, h⟩ := exists_sub_cntX X lam
  set F := E.comap (extL he)
  have hmap : F.map (extL he) = LinearMap.range (extL he) ⊓ E := Submodule.map_comap_eq _ _
  have heq := Submodule.equivMapOfInjective (extL he) (extL_injective he) F
  have hF : finrank ℝ F = finrank ℝ ↥(E ⊓ LinearMap.range (extL he)) := by
    rw [heq.finrank_eq, hmap, inf_comm]
  have hrange : finrank ℝ (LinearMap.range (extL he)) = p' := by
    rw [LinearMap.finrank_range_of_inj (extL_injective he)]; simp
  have hinf := finrank_inf_ge E (LinearMap.range (extL he))
  have hmain : finrank ℝ F ≤ cntX (X.submatrix id e) lam := by
    refine finrank_le_cntX _ F fun y hy => ?_
    have := h _ (Submodule.mem_comap.1 hy)
    rwa [mulVec_extL, dot_extL] at this
  omega

end Gram

/-! ### Counting functions from the Marchenko–Pastur theorem of Paper I (exact ratio) -/

section MPcnt

/-- A continuous cut-off: `1` on `x ≤ t`, `0` on `x ≥ t + δ`, linear in between. -/
def cutF (t δ : ℝ) (x : ℝ≥0) : ℝ := max 0 (min 1 ((t + δ - x) / δ))

lemma continuous_cutF (t δ : ℝ) : Continuous (cutF t δ) := by
  unfold cutF; fun_prop

lemma cutF_nonneg (t δ : ℝ) (x : ℝ≥0) : 0 ≤ cutF t δ x := le_max_left _ _

lemma cutF_le_one (t δ : ℝ) (x : ℝ≥0) : cutF t δ x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cutF_eq_one {t δ : ℝ} (hδ : 0 < δ) {x : ℝ≥0} (hx : (x : ℝ) ≤ t) : cutF t δ x = 1 := by
  unfold cutF
  rw [min_eq_left ((le_div_iff₀ hδ).2 (by linarith)), max_eq_right zero_le_one]

lemma cutF_eq_zero {t δ : ℝ} (hδ : 0 < δ) {x : ℝ≥0} (hx : t + δ ≤ x) : cutF t δ x = 0 := by
  unfold cutF
  have : (t + δ - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  exact max_eq_left (le_trans (min_le_right _ _) this)

/-- The cut-off as a bounded continuous function. -/
def cutB (t δ : ℝ) : ℝ≥0 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (cutF t δ) (continuous_cutF t δ) 1 fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cutF_nonneg t δ x)]; exact cutF_le_one t δ x

/-- The real distribution function of a measure on `ℝ≥0`. -/
def Fr (ν : Measure ℝ≥0) (s : ℝ) : ℝ := ν.real {x : ℝ≥0 | (x : ℝ) ≤ s}

lemma measurableSet_le_nn (s : ℝ) : MeasurableSet {x : ℝ≥0 | (x : ℝ) ≤ s} :=
  measurableSet_le measurable_coe_nnreal_real measurable_const

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty κ]

lemma integral_esd_cutF (X : Matrix ι κ ℝ) (t δ : ℝ) :
    ∫ l, cutB t δ l ∂(Ridge.esd X : Measure ℝ≥0) =
      (Fintype.card κ : ℝ)⁻¹ * ∑ j, cutF t δ (Real.toNNReal (Ridge.eig X j)) :=
  Ridge.integral_esd X _

lemma cnt_le_esd_cut (X : Matrix ι κ ℝ) {t δ : ℝ} (hδ : 0 < δ) :
    (#(univ.filter fun j => Ridge.eig X j ≤ t) : ℝ) / Fintype.card κ ≤
      ∫ l, cutB t δ l ∂(Ridge.esd X : Measure ℝ≥0) := by
  rw [integral_esd_cutF, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · rw [cutF_eq_one hδ (by rw [Real.coe_toNNReal _ (Ridge.eig_nonneg X j)]; exact h)]; simp
  · simp only [Nat.cast_zero]; exact cutF_nonneg _ _ _

lemma esd_cut_le_cnt (X : Matrix ι κ ℝ) {t δ : ℝ} (hδ : 0 < δ) :
    ∫ l, cutB (t - δ) δ l ∂(Ridge.esd X : Measure ℝ≥0) ≤
      (#(univ.filter fun j => Ridge.eig X j ≤ t) : ℝ) / Fintype.card κ := by
  rw [integral_esd_cutF, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · simp only [Nat.cast_one]; exact cutF_le_one _ _ _
  · rw [cutF_eq_zero hδ (by rw [Real.coe_toNNReal _ (Ridge.eig_nonneg X j)]; linarith [not_le.1 h])]; simp

lemma integral_cut_le_Fr (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {t δ : ℝ} (hδ : 0 < δ) :
    ∫ l, cutB t δ l ∂ν ≤ Fr ν (t + δ) := by
  rw [Fr, ← integral_indicator_one (measurableSet_le_nn _)]
  refine integral_mono ((cutB t δ).integrable ν) ((integrable_const 1).indicator (measurableSet_le_nn _))
    fun x => ?_
  by_cases hx : (x : ℝ) ≤ t + δ
  · rw [Set.indicator_of_mem (show x ∈ {x : ℝ≥0 | (x : ℝ) ≤ t + δ} from hx)]; exact cutF_le_one _ _ _
  · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ≥0 | (x : ℝ) ≤ t + δ} from hx)]
    exact le_of_eq (cutF_eq_zero hδ (not_le.1 hx).le)

lemma Fr_le_integral_cut (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {t δ : ℝ} (hδ : 0 < δ) :
    Fr ν (t - δ) ≤ ∫ l, cutB (t - δ) δ l ∂ν := by
  rw [Fr, ← integral_indicator_one (measurableSet_le_nn _)]
  refine integral_mono ((integrable_const 1).indicator (measurableSet_le_nn _)) ((cutB _ δ).integrable ν)
    fun x => ?_
  by_cases hx : (x : ℝ) ≤ t - δ
  · rw [Set.indicator_of_mem (show x ∈ {x : ℝ≥0 | (x : ℝ) ≤ t - δ} from hx)]
    exact le_of_eq (cutF_eq_one hδ hx).symm
  · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ≥0 | (x : ℝ) ≤ t - δ} from hx)]; exact cutF_nonneg _ _ _

end MPcnt

section MPseq

variable {a : ℝ} {N M : ℕ → ℕ}

lemma M_pos_of (hN : ∀ k, 1 ≤ N k) (hNM : ∀ k, (N k : ℝ) = a * M k) (k : ℕ) : 0 < M k := by
  by_contra h
  have h0 : M k = 0 := Nat.eq_zero_of_not_pos h
  have := hNM k
  rw [h0, Nat.cast_zero, mul_zero] at this
  exact (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hN k))).ne' this

/-- Exact ratio, upper bound on the counting function. -/
theorem mp_cnt_upper (ha : 0 < a) (hN : ∀ k, 1 ≤ N k) (hNM : ∀ k, (N k : ℝ) = a * M k)
    (hlim : Tendsto N atTop atTop) (t : ℝ) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    Tendsto (fun k => (Ridge.Pg (Fin (N k)) (Fin (M k)))
      {G | Fr (Ridge.mpMeasure a) (t + δ) + τ ≤ (cntX (Ridge.Xc G) t : ℝ) / M k}) atTop (𝓝 0) := by
  have hR := Ridge.marchenko_pastur_all ha hN hNM hlim (cutB t δ) hτ
  have : IsProbabilityMeasure (Ridge.mpMeasure a) := Ridge.mpMeasure_isProbability ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun k => bot_le) fun k => ?_
  have : Nonempty (Fin (M k)) := ⟨⟨0, M_pos_of hN hNM k⟩⟩
  refine measure_mono fun G hG => ?_
  simp only [Set.mem_setOf_eq] at hG ⊢
  have h1 := cnt_le_esd_cut (Ridge.Xc G) (t := t) hδ
  have h2 := integral_cut_le_Fr (Ridge.mpMeasure a) (t := t) hδ
  rw [Fintype.card_fin] at h1
  rw [cntX_eq] at hG
  exact le_trans (by linarith) (le_abs_self _)

/-- Exact ratio, lower bound on the counting function. -/
theorem mp_cnt_lower (ha : 0 < a) (hN : ∀ k, 1 ≤ N k) (hNM : ∀ k, (N k : ℝ) = a * M k)
    (hlim : Tendsto N atTop atTop) (t : ℝ) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    Tendsto (fun k => (Ridge.Pg (Fin (N k)) (Fin (M k)))
      {G | (cntX (Ridge.Xc G) t : ℝ) / M k + τ ≤ Fr (Ridge.mpMeasure a) (t - δ)}) atTop (𝓝 0) := by
  have hR := Ridge.marchenko_pastur_all ha hN hNM hlim (cutB (t - δ) δ) hτ
  have : IsProbabilityMeasure (Ridge.mpMeasure a) := Ridge.mpMeasure_isProbability ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun k => bot_le) fun k => ?_
  have : Nonempty (Fin (M k)) := ⟨⟨0, M_pos_of hN hNM k⟩⟩
  refine measure_mono fun G hG => ?_
  simp only [Set.mem_setOf_eq] at hG ⊢
  have h1 := esd_cut_le_cnt (Ridge.Xc G) (t := t) hδ
  have h2 := Fr_le_integral_cut (Ridge.mpMeasure a) (t := t) hδ
  rw [Fintype.card_fin] at h1
  rw [cntX_eq] at hG
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

end MPseq

/-! ### The limiting distribution function and its continuity in `α` -/

section MPcont

open Real Set

/-- `Φ(a, x) = μ'_a((−∞, x])`. -/
def PhiM (a x : ℝ) : ℝ := (mpLaw' a).real (Iic x)

lemma PhiM_eq_integral {a : ℝ} (ha : 0 < a) (x : ℝ) : PhiM a x = ∫ w, (Iic x).indicator (mpDens a) w := by
  have hnn : ∀ w, 0 ≤ (Iic x).indicator (mpDens a) w := fun w =>
    Set.indicator_nonneg (fun w _ => mpDens_nonneg ha w) w
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
    ((measurable_mpDens ha).indicator measurableSet_Iic).aestronglyMeasurable, PhiM, measureReal_def,
    mpLaw', withDensity_apply _ measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
  congr 1
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ Iic x
  · simp [Set.indicator_of_mem hw]
  · simp [Set.indicator_of_notMem hw]

lemma rpow_neg_half_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b ^ (-(1 / 2 : ℝ)) ≤ a ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)

lemma rpow_neg_half_lt_one {a : ℝ} (ha : 1 < a) : a ^ (-(1 / 2 : ℝ)) < 1 := by
  rw [rpow_neg_half (by linarith)]
  exact inv_lt_one_of_one_lt₀ (by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one ha)

lemma wm_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : wm a ≤ wm b := by
  have h1 := rpow_neg_half_anti (by linarith) hab
  have h2 := rpow_neg_half_lt_one ha
  have h3 : 0 ≤ b ^ (-(1 / 2 : ℝ)) := rpow_nonneg (by linarith) _
  unfold wm; nlinarith

lemma wp_anti {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : wp b ≤ wp a := by
  have h1 := rpow_neg_half_anti (by linarith) hab
  have h3 : 0 ≤ b ^ (-(1 / 2 : ℝ)) := rpow_nonneg (by linarith) _
  unfold wp; nlinarith

lemma continuousAt_wm {a : ℝ} (ha : 0 < a) : ContinuousAt wm a := by
  unfold wm
  exact ((continuousAt_const.sub (Real.continuousAt_rpow_const a _ (Or.inl ha.ne'))).pow 2)

lemma continuousAt_wp {a : ℝ} (ha : 0 < a) : ContinuousAt wp a := by
  unfold wp
  exact ((continuousAt_const.add (Real.continuousAt_rpow_const a _ (Or.inl ha.ne'))).pow 2)

lemma tendsto_mpDens {α w : ℝ} (hα : 1 < α) (h1 : w ≠ wm α) (h2 : w ≠ wp α) :
    Tendsto (fun a => mpDens a w) (𝓝 α) (𝓝 (mpDens α w)) := by
  have hα0 : 0 < α := by linarith
  have cwm := continuousAt_wm hα0
  have cwp := continuousAt_wp hα0
  by_cases hin : wm α < w ∧ w < wp α
  · have hev : ∀ᶠ a in 𝓝 α, wm a < w ∧ w < wp a :=
      (cwm.eventually (gt_mem_nhds hin.1)).and (cwp.eventually (lt_mem_nhds hin.2))
    have hw0 : w ≠ 0 := by linarith [wm_pos hα, hin.1]
    have heq : ∀ᶠ a in 𝓝 α, mpDens a w = a * √((wp a - w) * (w - wm a)) / (2 * π * w) :=
      hev.mono fun a ha => by simp [mpDens, ha]
    rw [show mpDens α w = α * √((wp α - w) * (w - wm α)) / (2 * π * w) by simp [mpDens, hin]]
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have : ContinuousAt (fun a => a * √((wp a - w) * (w - wm a)) / (2 * π * w)) α := by
      refine ((continuousAt_id.mul (Real.continuous_sqrt.continuousAt.comp
        ((cwp.sub continuousAt_const).mul (continuousAt_const.sub cwm)))).div_const _)
    exact this
  · have hout : w < wm α ∨ wp α < w := by
      by_contra hc; push_neg at hc
      exact hin ⟨lt_of_le_of_ne hc.1 (Ne.symm h1), lt_of_le_of_ne hc.2 h2⟩
    have hev : ∀ᶠ a in 𝓝 α, ¬ (wm a < w ∧ w < wp a) := by
      rcases hout with h | h
      · exact (cwm.eventually (lt_mem_nhds h)).mono fun a ha hc => by linarith [hc.1]
      · exact (cwp.eventually (gt_mem_nhds h)).mono fun a ha hc => by linarith [hc.2]
    rw [show mpDens α w = 0 by simp [mpDens, hin]]
    exact tendsto_const_nhds.congr' (hev.mono fun a ha => by simp [mpDens, ha])

/-- Joint continuity of `Φ(a, x)` at `(α, λ)`, `α > 1`. -/
theorem tendsto_PhiM {α lam : ℝ} (hα : 1 < α) :
    Tendsto (fun q : ℝ × ℝ => PhiM q.1 q.2) (𝓝 (α, lam)) (𝓝 (PhiM α lam)) := by
  have hα0 : 0 < α := by linarith
  set α₀ := (1 + α) / 2
  have hα₀ : 1 < α₀ := by simp only [α₀]; linarith
  have hα₀α : α₀ < α := by simp only [α₀]; linarith
  set c := wm α₀
  set C := wp α₀
  have hc : 0 < c := wm_pos hα₀
  have hC : 0 < C := by linarith [one_lt_wp hα₀]
  set K := 2 * α * C / (2 * π * c)
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (α, lam), α₀ ≤ q.1 ∧ q.1 ≤ 2 * α :=
    (continuous_fst.continuousAt.eventually (Icc_mem_nhds hα₀α (by linarith)))
  have hPhi : ∀ᶠ q : ℝ × ℝ in 𝓝 (α, lam), PhiM q.1 q.2 = ∫ w, (Iic q.2).indicator (mpDens q.1) w :=
    hnear.mono fun q hq => PhiM_eq_integral (by linarith [hq.1]) q.2
  rw [PhiM_eq_integral hα0]
  refine Tendsto.congr' (EventuallyEq.symm hPhi) ?_
  refine tendsto_integral_filter_of_dominated_convergence ((Icc c C).indicator fun _ => K) ?_ ?_ ?_ ?_
  · exact hnear.mono fun q hq =>
      ((measurable_mpDens (by linarith [hq.1])).indicator measurableSet_Iic).aestronglyMeasurable
  · refine hnear.mono fun q hq => Eventually.of_forall fun w => ?_
    have ha0 : 0 < q.1 := by linarith [hq.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun w _ => mpDens_nonneg ha0 w) w)]
    by_cases hw : w ∈ Iic q.2
    · rw [Set.indicator_of_mem hw]
      by_cases hin : wm q.1 < w ∧ w < wp q.1
      · have hcw : c ≤ wm q.1 := wm_mono hα₀ hq.1
        have hCw : wp q.1 ≤ C := wp_anti hα₀ hq.1
        have hwmem : w ∈ Icc c C := ⟨by linarith [hin.1], by linarith [hin.2]⟩
        rw [Set.indicator_of_mem hwmem]
        simp only [mpDens, hin, and_self, if_true]
        have hw0 : 0 < w := by linarith [hin.1]
        have hsq : √((wp q.1 - w) * (w - wm q.1)) ≤ C := by
          rw [sqrt_le_left (by linarith)]
          have : 0 ≤ wm q.1 := by linarith [wm_pos hα₀]
          nlinarith [hin.1, hin.2]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : q.1 * √((wp q.1 - w) * (w - wm q.1)) ≤ 2 * α * C :=
          mul_le_mul hq.2 hsq (sqrt_nonneg _) (by linarith)
        have h2 : 2 * π * c ≤ 2 * π * w := by nlinarith [pi_pos, hcw, hin.1]
        calc q.1 * √((wp q.1 - w) * (w - wm q.1)) * (2 * π * c) ≤ 2 * α * C * (2 * π * c) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ 2 * α * C * (2 * π * w) := mul_le_mul_of_nonneg_left h2 (by positivity)
      · simp only [mpDens, hin, if_false]
        exact Set.indicator_nonneg (fun _ _ => by positivity) w
    · rw [Set.indicator_of_notMem hw]
      exact Set.indicator_nonneg (fun _ _ => by positivity) w
  · exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  · have h1 : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ wm α := by rw [ae_iff]; simp
    have h2 : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ wp α := by rw [ae_iff]; simp
    have h3 : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ lam := by rw [ae_iff]; simp
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    rcases lt_or_gt_of_ne hw3 with hlt | hgt
    · rw [Set.indicator_of_mem (show w ∈ Iic lam from hlt.le)]
      have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (α, lam), w ∈ Iic q.2 :=
        continuous_snd.continuousAt.eventually (Ioi_mem_nhds hlt) |>.mono fun q hq => le_of_lt hq
      refine Tendsto.congr' (hev.mono fun q hq => (Set.indicator_of_mem hq _).symm) ?_
      exact (tendsto_mpDens hα hw1 hw2).comp continuous_fst.continuousAt
    · rw [Set.indicator_of_notMem (show w ∉ Iic lam from not_le.2 hgt)]
      have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (α, lam), w ∉ Iic q.2 :=
        continuous_snd.continuousAt.eventually (Iio_mem_nhds hgt) |>.mono fun q hq => not_le.2 hq
      exact tendsto_const_nhds.congr' (hev.mono fun q hq => (Set.indicator_of_notMem hq _).symm)

/-- The distribution function of `mpMeasure a` at `a x` is `Φ(a, x)`. -/
lemma Fr_mpMeasure {a x : ℝ} (ha : 1 < a) (hx : 0 ≤ x) : Fr (Ridge.mpMeasure a) (a * x) = PhiM a x := by
  have ha0 : 0 < a := by linarith
  have hS := measurableSet_le_nn (a * x)
  have hpre : Real.toNNReal ⁻¹' {y : ℝ≥0 | (y : ℝ) ≤ a * x} = Iic (a * x) := by
    ext w; simp only [Set.mem_preimage, Set.mem_setOf_eq, Real.coe_toNNReal', Set.mem_Iic]
    constructor
    · intro h; exact le_trans (le_max_left _ _) h
    · intro h; exact max_le h (by positivity)
  have hmul : Measurable (fun w : ℝ => a * w) := measurable_const.mul measurable_id
  have hpre2 : (fun w : ℝ => a * w) ⁻¹' Iic (a * x) = Iic x := by
    ext w; simp only [Set.mem_preimage, Set.mem_Iic]; exact mul_le_mul_iff_of_pos_left ha0
  rw [Fr, PhiM, Ridge.mpMeasure, measureReal_def, measureReal_def, Measure.add_apply,
    Measure.smul_apply, max_eq_left (by linarith : 1 - a ≤ 0), ENNReal.ofReal_zero, zero_smul, zero_add,
    Measure.map_apply measurable_real_toNNReal hS, hpre, ← mpLaw_eq_mpBulkReal ha0, mpLaw,
    Measure.map_apply hmul measurableSet_Iic, hpre2]

end MPcont

/-! ### `Xlaw` as the law of `Xc G` -/

section XlawG

lemma measurable_Xc (n p : ℕ) : Measurable (fun G : Fin n × Fin p → ℝ => Ridge.Xc G) := by
  unfold Ridge.Xc
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_const.mul (measurable_pi_apply _)

noncomputable def XcEquiv (n p : ℕ) (hp : 0 < p) : (Fin n × Fin p → ℝ) ≃ᵐ Matrix (Fin n) (Fin p) ℝ where
  toFun G := Ridge.Xc G
  invFun X ij := √(p : ℝ) * X ij.1 ij.2
  left_inv G := by
    funext ij; simp only [Ridge.Xc, Fintype.card_fin]
    have : (0:ℝ) < √(p:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
    field_simp
  right_inv X := by
    funext i j; simp only [Ridge.Xc, Fintype.card_fin]
    have : (0:ℝ) < √(p:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
    field_simp
  measurable_toFun := measurable_Xc n p
  measurable_invFun := by
    show Measurable (fun (X : Matrix (Fin n) (Fin p) ℝ) (ij : Fin n × Fin p) => √(p : ℝ) * X ij.1 ij.2)
    exact Measurable.of_eval fun ij => measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply _))

lemma XcEquiv_apply (n p : ℕ) (hp : 0 < p) (G : Fin n × Fin p → ℝ) : XcEquiv n p hp G = Ridge.Xc G := rfl

lemma Xlaw_eq_map (n p : ℕ) (hp : 0 < p) : Xlaw n p = (Ridge.Pg (Fin n) (Fin p)).map (XcEquiv n p hp) := by
  rw [Xlaw]
  congr 1
  funext G
  rw [XcEquiv_apply]
  ext i j
  simp [Ridge.Xc, GaussianComparison.Static.Xof]

lemma Xlaw_apply (n p : ℕ) (hp : 0 < p) (E : Set (Matrix (Fin n) (Fin p) ℝ)) :
    Xlaw n p E = Ridge.Pg (Fin n) (Fin p) {G | Ridge.Xc G ∈ E} := by
  rw [Xlaw_eq_map n p hp, MeasurableEquiv.map_apply]; rfl

end XlawG

/-! ### Scaling, monotonicity, restriction -/

section Aux

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

lemma cntX_mono (X : Matrix ι (Fin p) ℝ) {s t : ℝ} (hst : s ≤ t) : cntX X s ≤ cntX X t := by
  rw [cntX_eq, cntX_eq]
  exact Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, le_trans hj.2 hst⟩

lemma cntX_le_card (X : Matrix ι (Fin p) ℝ) (t : ℝ) : cntX X t ≤ p := by
  rw [cntX_eq]
  simpa using Finset.card_filter_le (univ : Finset (Fin p)) (fun j => Ridge.eig X j ≤ t)

lemma cntX_smul (Y : Matrix ι (Fin p) ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    cntX (c • Y) t = cntX Y (t / c ^ 2) := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hq : ∀ x, ((c • Y) *ᵥ x) ⬝ᵥ ((c • Y) *ᵥ x) = c ^ 2 * ((Y *ᵥ x) ⬝ᵥ (Y *ᵥ x)) := fun x => by
    rw [smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  apply le_antisymm
  · obtain ⟨E, hE, h⟩ := exists_sub_cntX (c • Y) t
    rw [← hE]
    refine finrank_le_cntX Y E fun x hx => ?_
    have := h x hx
    rw [hq] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hc2]; linarith
  · obtain ⟨E, hE, h⟩ := exists_sub_cntX Y (t / c ^ 2)
    rw [← hE]
    refine finrank_le_cntX (c • Y) E fun x hx => ?_
    have := h x hx
    rw [hq]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc2] at this; linarith

end Aux

section Restrict

variable {n p N M : ℕ}

/-- Restriction of a Gaussian array to the first `N` rows and `M` columns. -/
def restr (hN : N ≤ n) (hM : M ≤ p) (G : Fin n × Fin p → ℝ) : Fin N × Fin M → ℝ :=
  fun ij => G (Fin.castLE hN ij.1, Fin.castLE hM ij.2)

lemma mp_restr (hN : N ≤ n) (hM : M ≤ p) :
    MeasurePreserving (restr hN hM) (Ridge.Pg (Fin n) (Fin p)) (Ridge.Pg (Fin N) (Fin M)) := by
  set e : Fin N × Fin M → Fin n × Fin p := fun ij => (Fin.castLE hN ij.1, Fin.castLE hM ij.2)
  have he : Function.Injective e := fun a b h => by
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (Fin.castLE_injective hN h.1) (Fin.castLE_injective hM h.2)
  refine ⟨measurable_pi_iff.2 fun t => measurable_pi_apply (e t), ?_⟩
  have h0 : ProbabilityTheory.iIndepFun (fun (c : Fin n × Fin p) (g : Fin n × Fin p → ℝ) => g c)
      (Ridge.Pg (Fin n) (Fin p)) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n × Fin p => ProbabilityTheory.gaussianReal 0 1)
      (X := fun _ x => x) fun _ => aemeasurable_id
  have h1 := h0.precomp he
  have h2 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun t => (measurable_pi_apply (e t)).aemeasurable).1 h1
  change (Ridge.Pg (Fin n) (Fin p)).map (fun g t => g (e t)) = _
  rw [h2]
  congr 1
  funext t
  exact (measurePreserving_eval (fun _ : Fin n × Fin p => ProbabilityTheory.gaussianReal 0 1) (e t)).map_eq

lemma submatrix_Xc (hN : N ≤ n) (hM : M ≤ p) (hM0 : 0 < M) (G : Fin n × Fin p → ℝ) :
    (Ridge.Xc G).submatrix (Fin.castLE hN) (Fin.castLE hM) =
      (√(M : ℝ) / √(p : ℝ)) • Ridge.Xc (restr hN hM G) := by
  have hM' : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM0)
  ext i j
  simp only [submatrix_apply, Ridge.Xc, restr, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul]
  field_simp

end Restrict

/-! ### Rational approximation of the aspect ratio -/

section RatSeq

/-- `m_j = max(1, ⌊p_j/b⌋)`. -/
def mseq (b : ℕ) (p : ℕ → ℕ) (j : ℕ) : ℕ := max 1 (p j / b)

lemma rat_of_gt_one (r : ℚ) (h : 1 < (r : ℝ)) : ∃ a b : ℕ, 0 < b ∧ (r : ℝ) = (a : ℝ) / b := by
  refine ⟨r.num.toNat, r.den, r.pos, ?_⟩
  have hr : (0:ℚ) < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  have hnum : 0 ≤ r.num := (Rat.num_pos.2 hr).le
  rw [Rat.cast_def]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hnum).symm

lemma rat_seq {α q : ℝ} {a b : ℕ} (hb : 0 < b) (hq : q = a / b) (hq1 : 1 < q) (hqα : q < α)
    {n p : ℕ → ℕ} (hs : Sizes α n p) :
    (∀ j, 1 ≤ a * mseq b p j) ∧ (∀ j, ((a * mseq b p j : ℕ) : ℝ) = q * (b * mseq b p j : ℕ)) ∧
    Tendsto (fun j => a * mseq b p j) atTop atTop ∧
    (∀ᶠ j in atTop, b * mseq b p j ≤ p j ∧ (p j : ℝ) < (b * mseq b p j : ℕ) + b ∧ a * mseq b p j ≤ n j) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha : 1 ≤ a := by
    by_contra h
    have : a = 0 := by omega
    rw [hq, this] at hq1; simp at hq1; linarith
  have hm1 : ∀ j, 1 ≤ mseq b p j := fun j => le_max_left _ _
  refine ⟨fun j => Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := hm1 j; omega)),
    fun j => ?_, ?_, ?_⟩
  · push_cast; rw [hq]; field_simp
  · have : Tendsto (fun j => p j / b) atTop atTop := (Nat.tendsto_div_const_atTop hb.ne').comp hs.tend
    refine tendsto_atTop_mono (fun j => ?_) this
    calc p j / b ≤ mseq b p j := le_max_right _ _
      _ ≤ a * mseq b p j := Nat.le_mul_of_pos_left _ (by omega)
  · have hev1 : ∀ᶠ j in atTop, b ≤ p j := hs.tend.eventually_ge_atTop b
    have hev2 : ∀ᶠ j in atTop, q < (n j : ℝ) / p j := hs.ratio.eventually (lt_mem_nhds hqα)
    filter_upwards [hev1, hev2] with j h1 h2
    have hm : mseq b p j = p j / b := by
      unfold mseq; exact max_eq_right ((Nat.one_le_div_iff hb).2 h1)
    have hpj : (0 : ℝ) < p j := by exact_mod_cast (lt_of_lt_of_le hb h1)
    have hle : b * (p j / b) ≤ p j := Nat.mul_div_le (p j) b
    have hlt : p j < b * (p j / b) + b := by
      have := Nat.lt_div_mul_add (a := p j) hb; linarith [Nat.mul_comm (p j / b) b]
    refine ⟨hm ▸ hle, ?_, ?_⟩
    · rw [hm]; exact_mod_cast hlt
    · rw [hm]
      have h3 : ((a * (p j / b) : ℕ) : ℝ) ≤ q * p j := by
        have : ((b * (p j / b) : ℕ) : ℝ) ≤ p j := by exact_mod_cast hle
        push_cast at this ⊢
        rw [hq, div_mul_eq_mul_div, le_div_iff₀ hb']
        nlinarith [show (0:ℝ) ≤ a by positivity]
      have h4 : q * p j < n j := by rwa [lt_div_iff₀ hpj] at h2
      exact_mod_cast (show ((a * (p j / b) : ℕ) : ℝ) ≤ n j by linarith)

end RatSeq

/-! ### The counting function of `W'` under `n/p → α` -/

section CntConv

open Real Set

/-- The two deletions: rows `N ≤ n`, columns `M ≤ p`; the count of `X` is at most the count of the
rescaled restriction, plus `p − M`. -/
lemma cnt_upper_step {n p N M : ℕ} (hN : N ≤ n) (hM : M ≤ p) (hM0 : 0 < M) (G : Fin n × Fin p → ℝ) (t : ℝ) :
    (cntX (Ridge.Xc G) t : ℝ) ≤ cntX (Ridge.Xc (restr hN hM G)) (t * p / M) + (p - M) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le hM0 hM)
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have h1 := cntX_le_rows (Fin.castLE_injective hN) (Ridge.Xc G) t
  have h2 := cntX_le_cols (Fin.castLE_injective hM) ((Ridge.Xc G).submatrix (Fin.castLE hN) id) t
  rw [submatrix_submatrix] at h2
  have h3 : ((Ridge.Xc G).submatrix (Fin.castLE hN ∘ id) (id ∘ Fin.castLE hM)) =
      (√(M : ℝ) / √(p : ℝ)) • Ridge.Xc (restr hN hM G) := submatrix_Xc hN hM hM0 G
  rw [h3, cntX_smul _ (by positivity)] at h2
  have h4 : t / (√(M : ℝ) / √(p : ℝ)) ^ 2 = t * p / M := by
    rw [div_pow, sq_sqrt hM0'.le, sq_sqrt hp0.le]; field_simp
  rw [h4] at h2
  have h5 : ((p - M : ℕ) : ℝ) = p - M := by push_cast [hM]; ring
  rw [← h5]
  exact_mod_cast le_trans h1 h2

lemma cnt_lower_step {n p N M : ℕ} (hN : N ≤ n) (hM : M ≤ p) (hM0 : 0 < M) (G : Fin n × Fin p → ℝ) (t : ℝ) :
    (cntX (Ridge.Xc (restr hN hM G)) (t * p / M) : ℝ) ≤ cntX (Ridge.Xc G) t + (n - N) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le hM0 hM)
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have h1 := cntX_rows_le (Fin.castLE_injective hN) (Ridge.Xc G) t
  have h2 := cntX_cols_le (Fin.castLE_injective hM) ((Ridge.Xc G).submatrix (Fin.castLE hN) id) t
  rw [submatrix_submatrix] at h2
  have h3 : ((Ridge.Xc G).submatrix (Fin.castLE hN ∘ id) (id ∘ Fin.castLE hM)) =
      (√(M : ℝ) / √(p : ℝ)) • Ridge.Xc (restr hN hM G) := submatrix_Xc hN hM hM0 G
  rw [h3, cntX_smul _ (by positivity)] at h2
  have h4 : t / (√(M : ℝ) / √(p : ℝ)) ^ 2 = t * p / M := by
    rw [div_pow, sq_sqrt hM0'.le, sq_sqrt hp0.le]; field_simp
  rw [h4] at h2
  simp only [Fintype.card_fin] at h1
  have h5 : ((n - N : ℕ) : ℝ) = n - N := by push_cast [hN]; ring
  rw [← h5]
  exact_mod_cast le_trans h2 h1

/-- A neighbourhood of `(α, λ)` on which `Φ` is within `ε` of `Φ(α, λ)`. -/
lemma PhiM_near {α lam ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ a x, |a - α| < ρ → |x - lam| < ρ → |PhiM a x - PhiM α lam| < ε := by
  have h := (tendsto_PhiM (lam := lam) hα)
  rw [Metric.tendsto_nhds] at h
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (h ε hε)
  refine ⟨ρ, hρ, fun a x ha hx => ?_⟩
  have := @hball (a, x) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨ha, hx⟩)
  rwa [Real.dist_eq] at this

/-- Choice of a rational aspect ratio `q = a/b ∈ (max 1 (α − κ), α)`. -/
lemma exists_rat_ratio {α κ : ℝ} (hα : 1 < α) (hκ : 0 < κ) :
    ∃ a b : ℕ, 0 < b ∧ 1 < (a : ℝ) / b ∧ α - κ < (a : ℝ) / b ∧ (a : ℝ) / b < α := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 1 (α - κ) < α from max_lt hα (by linarith))
  obtain ⟨a, b, hb, hab⟩ := rat_of_gt_one r (lt_of_le_of_lt (le_max_left _ _) hr1)
  refine ⟨a, b, hb, ?_, ?_, ?_⟩ <;> rw [← hab]
  · exact lt_of_le_of_lt (le_max_left _ _) hr1
  · exact lt_of_le_of_lt (le_max_right _ _) hr1
  · exact hr2

/-- **Upper bound on the eigenvalue count of `W' = XᵀX/α`**: for `λ ≥ 0` and `η > 0`,
`P(#{eigenvalues of W' ≤ λ}/p ≥ μ'((−∞, λ]) + η) → 0`. -/
theorem cnt_upper {α : ℝ} (hα : 1 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {lam : ℝ} (hlam : 0 ≤ lam)
    {η : ℝ} (hη : 0 < η) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => {X | PhiM α lam + η ≤ (cntX X (α * lam) : ℝ) / p j} := by
  obtain ⟨ρ, hρ, hnear⟩ := PhiM_near (lam := lam) hα (show 0 < η / 4 by linarith)
  set δ := ρ / 4 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨a, b, hb, hq1, hqlo, hqα⟩ := exists_rat_ratio hα (show 0 < min (ρ / 2) (δ / (lam + 1)) by positivity)
  set q : ℝ := (a : ℝ) / b with hqdef
  obtain ⟨hN1, hNM, hNlim, hev⟩ := rat_seq hb hqdef hq1 hqα hs
  set M : ℕ → ℕ := fun j => b * mseq b p j
  set N : ℕ → ℕ := fun j => a * mseq b p j
  have hq0 : 0 < q := by linarith
  have hgap : α * lam < q * (lam + δ) := by
    have h1 : α - q < δ / (lam + 1) := by linarith [min_le_right (ρ / 2) (δ / (lam + 1))]
    have h2 : (α - q) * lam ≤ δ / (lam + 1) * lam := mul_le_mul_of_nonneg_right h1.le hlam
    have h3 : δ / (lam + 1) * lam < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    nlinarith
  -- the limit value at the shifted point
  have hPhi : PhiM q (lam + 2 * δ) < PhiM α lam + η / 4 := by
    have := hnear q (lam + 2 * δ) (by
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith [min_le_left (ρ / 2) (δ / (lam + 1))])
      (by rw [abs_of_pos (by linarith)]; linarith)
    linarith [(abs_lt.1 this).2]
  have hR := mp_cnt_upper hq0 hN1 hNM hNlim (q * (lam + δ)) (δ := q * δ) (τ := η / 2) (by positivity)
    (by linarith)
  have hFr : Fr (Ridge.mpMeasure q) (q * (lam + δ) + q * δ) = PhiM q (lam + 2 * δ) := by
    rw [show q * (lam + δ) + q * δ = q * (lam + 2 * δ) by ring, Fr_mpMeasure hq1 (by linarith)]
  rw [hFr] at hR
  have hR' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hR
  simp only [ENNReal.toReal_zero] at hR'
  have hevp : ∀ᶠ j in atTop, (b : ℝ) / p j ≤ η / 4 ∧
      α * lam * p j ≤ q * (lam + δ) * ((p j : ℝ) - b) := by
    have hK : ∀ᶠ j in atTop, (max (4 * b / η) (q * (lam + δ) * b / (q * (lam + δ) - α * lam)) : ℝ) ≤ p j :=
      (tendsto_natCast_atTop_atTop.comp hs.tend).eventually_ge_atTop _
    filter_upwards [hK, hs.tend.eventually_ge_atTop 1] with j hj hj1
    have hp0 : (0 : ℝ) < p j := by exact_mod_cast hj1
    constructor
    · rw [div_le_iff₀ hp0]
      have := le_trans (le_max_left _ _) hj
      rw [div_le_iff₀ hη] at this; linarith
    · have := le_trans (le_max_right _ _) hj
      rw [div_le_iff₀ (by linarith)] at this; nlinarith
  refine squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) ?_ hR'
  filter_upwards [hev, hevp] with j ⟨hMp, hpM, hNn⟩ ⟨hbp, hgapj⟩
  have hM0 : 0 < M j := M_pos_of hN1 hNM j
  have hp0 : 0 < p j := lt_of_lt_of_le hM0 hMp
  have hpR : (0 : ℝ) < p j := by exact_mod_cast hp0
  have hMR : (0 : ℝ) < M j := by exact_mod_cast hM0
  rw [measureReal_def, Xlaw_apply _ _ hp0]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  refine le_trans (measure_mono fun G hG => ?_) (Ridge.mp_preimage_le (mp_restr hNn hMp) _)
  simp only [Set.mem_setOf_eq, Set.mem_preimage] at hG ⊢
  have hstep := cnt_upper_step hNn hMp hM0 G (α * lam)
  have hmono : cntX (Ridge.Xc (restr hNn hMp G)) (α * lam * p j / M j) ≤
      cntX (Ridge.Xc (restr hNn hMp G)) (q * (lam + δ)) := by
    refine cntX_mono _ ?_
    rw [div_le_iff₀ hMR]
    have hMj : (p j : ℝ) - b ≤ M j := by
      have : (M j : ℝ) = ((b * mseq b p j : ℕ) : ℝ) := rfl
      linarith
    have hql : 0 ≤ q * (lam + δ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hMj hql]
  have hc0 : (0 : ℝ) ≤ cntX (Ridge.Xc (restr hNn hMp G)) (q * (lam + δ)) := by positivity
  have hpm : (p j : ℝ) - M j ≤ b := by
    have : (M j : ℝ) = ((b * mseq b p j : ℕ) : ℝ) := rfl
    linarith
  have h1 : PhiM α lam + η ≤ ((cntX (Ridge.Xc (restr hNn hMp G)) (q * (lam + δ)) : ℝ) + b) / p j := by
    refine le_trans hG (div_le_div_of_nonneg_right ?_ hpR.le)
    have : (cntX (Ridge.Xc (restr hNn hMp G)) (α * lam * p j / M j) : ℝ) ≤
        cntX (Ridge.Xc (restr hNn hMp G)) (q * (lam + δ)) := by exact_mod_cast hmono
    linarith
  rw [add_div] at h1
  have h2 : (cntX (Ridge.Xc (restr hNn hMp G)) (q * (lam + δ)) : ℝ) / p j ≤
      (cntX (Ridge.Xc (restr hNn hMp G)) (q * (lam + δ)) : ℝ) / M j :=
    div_le_div_of_nonneg_left hc0 hMR (by exact_mod_cast hMp)
  linarith

/-- **Lower bound on the eigenvalue count of `W'`**: for `λ > 0` and `η > 0`,
`P(#{eigenvalues of W' ≤ λ}/p ≤ μ'((−∞, λ]) − η) → 0`. -/
theorem cnt_lower {α : ℝ} (hα : 1 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {lam : ℝ} (hlam : 0 < lam)
    {η : ℝ} (hη : 0 < η) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => {X | (cntX X (α * lam) : ℝ) / p j + η ≤ PhiM α lam} := by
  obtain ⟨ρ, hρ, hnear⟩ := PhiM_near (lam := lam) hα (show 0 < η / 8 by linarith)
  set δ := min (ρ / 4) (lam / 4) with hδdef
  have hδ : 0 < δ := by positivity
  have hδρ : δ ≤ ρ / 4 := min_le_left _ _
  have hδl : δ ≤ lam / 4 := min_le_right _ _
  obtain ⟨a, b, hb, hq1, hqlo, hqα⟩ := exists_rat_ratio hα (show 0 < min (ρ / 2) (η / 8) by positivity)
  set q : ℝ := (a : ℝ) / b with hqdef
  obtain ⟨hN1, hNM, hNlim, hev⟩ := rat_seq hb hqdef hq1 hqα hs
  set M : ℕ → ℕ := fun j => b * mseq b p j
  set N : ℕ → ℕ := fun j => a * mseq b p j
  have hq0 : 0 < q := by linarith
  have hαq : α - q < η / 8 := by linarith [min_le_right (ρ / 2) (η / 8)]
  have hPhi : PhiM α lam - η / 8 < PhiM q (lam - 2 * δ) := by
    have := hnear q (lam - 2 * δ) (by
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith [min_le_left (ρ / 2) (η / 8)])
      (by rw [show lam - 2 * δ - lam = -(2 * δ) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    linarith [(abs_lt.1 this).1]
  have hR := mp_cnt_lower hq0 hN1 hNM hNlim (q * (lam - δ)) (δ := q * δ) (τ := η / 2) (by positivity)
    (by linarith)
  have hFr : Fr (Ridge.mpMeasure q) (q * (lam - δ) - q * δ) = PhiM q (lam - 2 * δ) := by
    rw [show q * (lam - δ) - q * δ = q * (lam - 2 * δ) by ring, Fr_mpMeasure hq1 (by linarith)]
  rw [hFr] at hR
  have hR' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hR
  simp only [ENNReal.toReal_zero] at hR'
  -- eventually `(n − N)/p ≤ η/4` and `p/M ≤ 1 + η/8`
  have hevr : ∀ᶠ j in atTop, (n j : ℝ) / p j < q + η / 8 := hs.ratio.eventually (gt_mem_nhds (by linarith))
  have hevp : ∀ᶠ j in atTop, (q + 1) * b ≤ η / 16 * ((p j : ℝ) - b) := by
    have hK : ∀ᶠ j in atTop, (16 * (q + 1) * b / η + b : ℝ) ≤ p j :=
      (tendsto_natCast_atTop_atTop.comp hs.tend).eventually_ge_atTop _
    filter_upwards [hK] with j hj
    have : 16 * (q + 1) * b / η ≤ (p j : ℝ) - b := by linarith
    rw [div_le_iff₀ hη] at this; linarith
  refine squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) ?_ hR'
  filter_upwards [hev, hevr, hevp] with j ⟨hMp, hpM, hNn⟩ hrj hbp
  have hM0 : 0 < M j := M_pos_of hN1 hNM j
  have hp0 : 0 < p j := lt_of_lt_of_le hM0 hMp
  have hpR : (0 : ℝ) < p j := by exact_mod_cast hp0
  have hMR : (0 : ℝ) < M j := by exact_mod_cast hM0
  rw [measureReal_def, Xlaw_apply _ _ hp0]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  refine le_trans (measure_mono fun G hG => ?_) (Ridge.mp_preimage_le (mp_restr hNn hMp) _)
  simp only [Set.mem_setOf_eq, Set.mem_preimage] at hG ⊢
  have hstep := cnt_lower_step hNn hMp hM0 G (α * lam)
  set c' := (cntX (Ridge.Xc (restr hNn hMp G)) (q * (lam - δ)) : ℝ)
  set c := (cntX (Ridge.Xc G) (α * lam) : ℝ)
  have hMj : (M j : ℝ) = ((b * mseq b p j : ℕ) : ℝ) := rfl
  have hMpR : (M j : ℝ) ≤ p j := by exact_mod_cast hMp
  have hpMR : (p j : ℝ) - b ≤ M j := by linarith
  have hmono : c' ≤ cntX (Ridge.Xc (restr hNn hMp G)) (α * lam * p j / M j) := by
    simp only [c']
    refine Nat.cast_le.2 (cntX_mono _ ?_)
    rw [le_div_iff₀ hMR]
    have hlq : q * (lam - δ) ≤ α * lam := by nlinarith
    have hlq0 : 0 ≤ q * (lam - δ) := mul_nonneg hq0.le (by linarith)
    calc q * (lam - δ) * M j ≤ q * (lam - δ) * p j := mul_le_mul_of_nonneg_left hMpR hlq0
      _ ≤ α * lam * p j := mul_le_mul_of_nonneg_right hlq hpR.le
  have hc0 : 0 ≤ c := by positivity
  have hc'0 : 0 ≤ c' := by positivity
  have hNq : (N j : ℝ) = q * M j := hNM j
  have hnN : (n j : ℝ) - N j ≤ (η / 8) * p j + q * b := by
    have h1 : (n j : ℝ) < (q + η / 8) * p j := by rwa [div_lt_iff₀ hpR] at hrj
    have h2 : q * ((p j : ℝ) - b) ≤ q * M j := mul_le_mul_of_nonneg_left hpMR hq0.le
    rw [hNq]; nlinarith
  have hG' : c + η * p j ≤ PhiM α lam * p j := by
    have := hG; rwa [div_add' _ _ _ hpR.ne', div_le_iff₀ hpR] at this
  have hF1 : PhiM α lam ≤ 1 := by
    rw [PhiM]
    haveI := isProbabilityMeasure_mpLaw' hα
    exact measureReal_le_one
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hqb : q * b ≤ η / 16 * p j := by
    have e : η / 16 * ((p j : ℝ) - b) ≤ η / 16 * p j := by linarith [mul_nonneg hη.le hb0]
    linarith
  have hbM : (b : ℝ) ≤ η / 16 * M j := by
    have e1 : η / 16 * ((p j : ℝ) - b) ≤ η / 16 * M j := mul_le_mul_of_nonneg_left hpMR (by positivity)
    have e2 : 0 ≤ q * b := mul_nonneg hq0.le hb0
    linarith
  have h1 : c' ≤ c + (η / 8) * p j + q * b := by linarith
  have h3 : c' ≤ (PhiM α lam - 13 * η / 16) * p j := by
    have : c' ≤ PhiM α lam * p j - η * p j + η / 8 * p j + η / 16 * p j := by linarith
    linarith
  set Gv := PhiM α lam - 13 * η / 16
  have hGv : 0 ≤ Gv := by
    by_contra hneg; push Not at hneg
    have : c' < 0 := lt_of_le_of_lt h3 (mul_neg_of_neg_of_pos hneg hpR)
    linarith
  have hGv1 : Gv ≤ 1 := by simp only [Gv]; linarith
  have h4 : c' ≤ (PhiM α lam - 5 * η / 8) * M j := by
    have e1 : Gv * p j ≤ Gv * M j + Gv * b := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hGv
    have e2 : Gv * b ≤ 1 * b := mul_le_mul_of_nonneg_right hGv1 (by positivity)
    have e3 : (PhiM α lam - 5 * η / 8) * M j = Gv * M j + 3 * η / 16 * M j := by simp only [Gv]; ring
    have e4 : 0 ≤ η * M j := by positivity
    rw [e3]
    linarith
  show c' / M j + η / 2 ≤ PhiM q (lam - 2 * δ)
  rw [div_add' _ _ _ hMR.ne', div_le_iff₀ hMR]
  have e5 : (PhiM α lam - η / 8) * M j ≤ PhiM q (lam - 2 * δ) * M j :=
    mul_le_mul_of_nonneg_right hPhi.le hMR.le
  have e6 : (PhiM α lam - η / 8) * M j = (PhiM α lam - 5 * η / 8) * M j + η / 2 * M j := by ring
  linarith

end CntConv

/-! ### From sequences indexed by `p` to `Sizes` sequences -/

section Transfer

/-- A statement proved for every sequence `n = nseq(p)` with `nseq(p)/p → α` (as in Paper I) holds along any
`Sizes` sequence: for each `p` take the worst `n_j` among the finitely many `j` with `p_j = p`. -/
theorem seq_transfer {α : ℝ} (hα : 0 < α) (f : ℕ → ℕ → ℝ)
    (H : ∀ nseq : ℕ → ℕ, Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α) →
      Tendsto (fun p => f (nseq p) p) atTop (𝓝 0))
    (hf0 : ∀ n p, 0 ≤ f n p) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    Tendsto (fun j => f (n j) (p j)) atTop (𝓝 0) := by
  classical
  have hJ : ∀ P : ℕ, ∃ J1, ∀ j ≥ J1, P < p j := fun P =>
    Filter.eventually_atTop.1 (hs.tend.eventually_gt_atTop P)
  let J1 : ℕ → ℕ := fun P => Classical.choose (hJ P)
  have hJ1 : ∀ P j, J1 P ≤ j → P < p j := fun P => Classical.choose_spec (hJ P)
  let Jf : ℕ → Finset ℕ := fun P => (Finset.range (J1 P)).filter fun j => p j = P
  have hmemJ : ∀ j, j ∈ Jf (p j) := fun j => by
    simp only [Jf, Finset.mem_filter, Finset.mem_range, and_true]
    by_contra h; exact lt_irrefl _ (hJ1 (p j) j (not_lt.1 h))
  let pick : ℕ → ℕ := fun P => if h : (Jf P).Nonempty then
    Classical.choose ((Jf P).exists_max_image (fun j => f (n j) P) h) else 0
  have hpick : ∀ P (h : (Jf P).Nonempty), pick P ∈ Jf P ∧ ∀ j ∈ Jf P, f (n j) P ≤ f (n (pick P)) P :=
    fun P h => by
      simp only [pick, dif_pos h]
      exact Classical.choose_spec ((Jf P).exists_max_image (fun j => f (n j) P) h)
  let nseq : ℕ → ℕ := fun P => if (Jf P).Nonempty then n (pick P) else ⌈α * P⌉₊
  have hratio : Tendsto (fun P : ℕ => (nseq P : ℝ) / P) atTop (𝓝 α) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J0, hJ0⟩ := Metric.tendsto_atTop.1 hs.ratio ε hε
    obtain ⟨P1, hP1⟩ := exists_nat_gt (1 / ε)
    refine ⟨max (P1 + 1) (Finset.sup (Finset.range J0) p + 1), fun P hP => ?_⟩
    have hP1' : P1 + 1 ≤ P := le_trans (le_max_left _ _) hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
    by_cases h : (Jf P).Nonempty
    · simp only [nseq, if_pos h]
      obtain ⟨hmem, -⟩ := hpick P h
      simp only [Jf, Finset.mem_filter, Finset.mem_range] at hmem
      have hj0 : J0 ≤ pick P := by
        by_contra hlt
        have : p (pick P) ≤ Finset.sup (Finset.range J0) p :=
          Finset.le_sup (f := p) (Finset.mem_range.2 (not_le.1 hlt))
        have := le_trans (le_max_right _ _) hP
        omega
      have := hJ0 (pick P) hj0
      rwa [hmem.2] at this
    · simp only [nseq, if_neg h]
      have hαP : 0 ≤ α * P := by positivity
      have h1 := Nat.le_ceil (α * P)
      have h2 := Nat.ceil_lt_add_one hαP
      have hPε : 1 / ε < P := lt_of_lt_of_le hP1 (by exact_mod_cast (show P1 ≤ P by omega))
      have h3 : 1 / P < ε := by
        rw [div_lt_iff₀ hP0]; rw [div_lt_iff₀ hε] at hPε; linarith
      rw [Real.dist_eq, abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hP0]; nlinarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hP0]
        have : 1 < ε * P := by rwa [div_lt_iff₀ hP0] at h3
        nlinarith
  have hlim := (H nseq hratio).comp hs.tend
  refine squeeze_zero (fun j => hf0 _ _) (fun j => ?_) hlim
  have hne : (Jf (p j)).Nonempty := ⟨j, hmemJ j⟩
  show f (n j) (p j) ≤ f (nseq (p j)) (p j)
  simp only [nseq, if_pos hne]
  exact (hpick (p j) hne).2 j (hmemJ j)

end Transfer

/-! ### The Gaussian space of Paper I and `Xlaw` -/

section GaussGlue

open GaussianComparison.Gauss Real

variable {n p : ℕ}

/-- The matrix block of a point of `ℝ^{np+p+n+1}`. -/
def Tg (x : Fin (n * p + p + n + 1) → ℝ) : Fin n × Fin p → ℝ := fun ij => x (iG ij.1 ij.2)

lemma iG_injective' : Function.Injective (fun ij : Fin n × Fin p => iG (n := n) (p := p) ij.1 ij.2) := by
  intro a b h
  simp only [iG] at h
  have h1 := Fin.castSucc_injective _ h
  have h2 := Fin.castAdd_injective _ _ h1
  have h3 := Fin.castAdd_injective _ _ h2
  exact finProdFinEquiv.injective h3

lemma mp_Tg : MeasurePreserving (Tg (n := n) (p := p)) (gaussPi (n * p + p + n + 1)) (Ridge.Pg (Fin n) (Fin p)) := by
  set e : Fin n × Fin p → Fin (n * p + p + n + 1) := fun ij => iG ij.1 ij.2
  refine ⟨measurable_pi_iff.2 fun t => measurable_pi_apply (e t), ?_⟩
  have h0 : ProbabilityTheory.iIndepFun (fun (c : Fin (n * p + p + n + 1)) (g : Fin (n * p + p + n + 1) → ℝ) => g c)
      (gaussPi (n * p + p + n + 1)) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ => ProbabilityTheory.gaussianReal 0 1)
      (X := fun _ x => x) fun _ => aemeasurable_id
  have h1 := h0.precomp iG_injective'
  have h2 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun t => (measurable_pi_apply (e t)).aemeasurable).1 h1
  change (gaussPi _).map (fun g t => g (e t)) = _
  rw [h2]
  congr 1
  funext t
  exact (measurePreserving_eval (fun _ : Fin (n * p + p + n + 1) => ProbabilityTheory.gaussianReal 0 1) (e t)).map_eq

lemma Xc_Tg_mulVec (x : Fin (n * p + p + n + 1) → ℝ) (v : Fin p → ℝ) :
    Ridge.Xc (Tg x) *ᵥ v = (√(p : ℝ))⁻¹ • Gv x v := by
  funext i
  simp only [mulVec, dotProduct, Ridge.Xc, Tg, Fintype.card_fin, Gv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma Xlaw_real_eq (hp : 0 < p) {E : Set (Matrix (Fin n) (Fin p) ℝ)} (hE : MeasurableSet E) :
    (Xlaw n p).real E = (gaussPi (n * p + p + n + 1)).real {x | Ridge.Xc (Tg x) ∈ E} := by
  rw [measureReal_def, measureReal_def, Xlaw_apply n p hp]
  have hm : MeasurableSet {G : Fin n × Fin p → ℝ | Ridge.Xc G ∈ E} := measurable_Xc n p hE
  rw [← (mp_Tg (n := n) (p := p)).measure_preimage hm.nullMeasurableSet]
  rfl

end GaussGlue

/-! ### The spectral edges -/

section Edges

open GaussianComparison.Gauss Real

variable {m p : ℕ}

/-- If `|Xv| ≤ C` on unit vectors, all eigenvalues of `XᵀX` are `≤ C²`. -/
lemma cntX_eq_of_norm_le (X : Matrix (Fin m) (Fin p) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Fin p → ℝ, enrm v = 1 → enrm (X *ᵥ v) ≤ C) : cntX X (C ^ 2) = p := by
  refine le_antisymm (cntX_le_card X _) ?_
  have := finrank_le_cntX X (lam := C ^ 2) ⊤ fun x _ => by
    by_cases hx : enrm x = 0
    · have hx0 : x = 0 := by
        funext i; have := abs_le_enrm x i; rw [hx] at this; exact abs_nonpos_iff.1 this
      simp [hx0]
    · have hxpos : 0 < enrm x := lt_of_le_of_ne (enrm_nonneg x) (Ne.symm hx)
      have hv := h ((enrm x)⁻¹ • x) (by rw [enrm_smul, abs_of_pos (inv_pos.2 hxpos), inv_mul_cancel₀ hx])
      rw [mulVec_smul, enrm_smul, abs_of_pos (inv_pos.2 hxpos), inv_mul_le_iff₀ hxpos] at hv
      have h2 : enrm (X *ᵥ x) ^ 2 ≤ (C * enrm x) ^ 2 := pow_le_pow_left₀ (enrm_nonneg _) (by linarith) 2
      have e1 : (X *ᵥ x) ⬝ᵥ (X *ᵥ x) = enrm (X *ᵥ x) ^ 2 := by rw [enrm_sq, dotProduct]; simp [pow_two]
      have e2 : x ⬝ᵥ x = enrm x ^ 2 := by rw [enrm_sq, dotProduct]; simp [pow_two]
      rw [e1, e2]; nlinarith
  simpa using this

/-- If `|Xv| ≥ c` on unit vectors, no eigenvalue of `XᵀX` is `< c²`. -/
lemma cntX_eq_zero_of_norm_ge (X : Matrix (Fin m) (Fin p) ℝ) {c t : ℝ} (ht : t < c ^ 2) (hc : 0 ≤ c)
    (h : ∀ v : Fin p → ℝ, enrm v = 1 → c ≤ enrm (X *ᵥ v)) : cntX X t = 0 := by
  obtain ⟨E, hE, hEq⟩ := exists_sub_cntX X t
  by_contra hne
  have hpos : 0 < finrank ℝ E := by rw [hE]; omega
  obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 hpos)
  have hxn : 0 < enrm x := by
    rcases (enrm_nonneg x).lt_or_eq with h' | h'
    · exact h'
    · exfalso; apply hx0; funext i; have := abs_le_enrm x i; rw [← h'] at this
      exact abs_nonpos_iff.1 this
  have hv := h ((enrm x)⁻¹ • x) (by rw [enrm_smul, abs_of_pos (inv_pos.2 hxn), inv_mul_cancel₀ hxn.ne'])
  rw [mulVec_smul, enrm_smul, abs_of_pos (inv_pos.2 hxn), le_inv_mul_iff₀ hxn] at hv
  have h2 : (enrm x * c) ^ 2 ≤ enrm (X *ᵥ x) ^ 2 := pow_le_pow_left₀ (by positivity) hv 2
  have e1 : (X *ᵥ x) ⬝ᵥ (X *ᵥ x) = enrm (X *ᵥ x) ^ 2 := by rw [enrm_sq, dotProduct]; simp [pow_two]
  have e2 : x ⬝ᵥ x = enrm x ^ 2 := by rw [enrm_sq, dotProduct]; simp [pow_two]
  have h3 := hEq x hxE
  rw [e1, e2] at h3
  have : t * enrm x ^ 2 < c ^ 2 * enrm x ^ 2 := mul_lt_mul_of_pos_right ht (by positivity)
  nlinarith

end Edges

section EdgeProb

lemma probTo0_of_subset {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)}
    {E B : ∀ j, Set (Ω j)} (hsub : ∀ᶠ j in atTop, E j ⊆ B j)
    (hB : Tendsto (fun j => (μ j).real (B j)) atTop (𝓝 0)) [∀ j, IsFiniteMeasure (μ j)] : ProbTo0 μ E :=
  squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (hsub.mono fun j hj => measureReal_mono hj) hB

open GaussianComparison.Gauss Real

lemma isOpen_badUp (n p : ℕ) (C : ℝ) :
    IsOpen {X : Matrix (Fin n) (Fin p) ℝ | ∃ v : Fin p → ℝ, enrm v = 1 ∧ C < enrm (X *ᵥ v)} := by
  have : {X : Matrix (Fin n) (Fin p) ℝ | ∃ v : Fin p → ℝ, enrm v = 1 ∧ C < enrm (X *ᵥ v)} =
      ⋃ v ∈ {v : Fin p → ℝ | enrm v = 1}, {X | C < enrm (X *ᵥ v)} := by
    ext X; simp
  rw [this]
  refine isOpen_biUnion fun v _ => isOpen_lt continuous_const ?_
  exact continuous_enrm.comp (Continuous.matrix_mulVec continuous_id continuous_const)

lemma isOpen_badLow (n p : ℕ) (c : ℝ) :
    IsOpen {X : Matrix (Fin n) (Fin p) ℝ | ∃ v : Fin p → ℝ, enrm v = 1 ∧ enrm (X *ᵥ v) < c} := by
  have : {X : Matrix (Fin n) (Fin p) ℝ | ∃ v : Fin p → ℝ, enrm v = 1 ∧ enrm (X *ᵥ v) < c} =
      ⋃ v ∈ {v : Fin p → ℝ | enrm v = 1}, {X | enrm (X *ᵥ v) < c} := by
    ext X; simp
  rw [this]
  refine isOpen_biUnion fun v _ => isOpen_lt ?_ continuous_const
  exact continuous_enrm.comp (Continuous.matrix_mulVec continuous_id continuous_const)

lemma enrm_Xc_Tg {n p : ℕ} (x : Fin (n * p + p + n + 1) → ℝ) (v : Fin p → ℝ) :
    enrm (Ridge.Xc (Tg x) *ᵥ v) = (√(p : ℝ))⁻¹ * enrm (Gv x v) := by
  rw [Xc_Tg_mulVec, enrm_smul, abs_of_nonneg (inv_nonneg.2 (sqrt_nonneg _))]

lemma alpha_wp {α : ℝ} (hα : 0 < α) : α * wp α = (√α + 1) ^ 2 := by
  rw [wp_eq hα, Ridge.lamPlus]; field_simp

lemma alpha_wm {α : ℝ} (hα : 0 < α) : α * wm α = (√α - 1) ^ 2 := by
  rw [wm_eq hα, Ridge.lamMinus]; field_simp

/-- **Upper edge**: with probability `→ 1`, every eigenvalue of `W'` is `≤ w'₊ + δ`. -/
theorem edge_up {α : ℝ} (hα : 1 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {δ : ℝ} (hδ : 0 < δ) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => {X | cntX X (α * (wp α + δ)) ≠ p j} := by
  have hα0 : 0 < α := by linarith
  set ε := min 1 (α * δ / (2 * √α + 3)) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  set C := √α + 1 + ε
  have hC : 0 ≤ C := by positivity
  have hC2 : C ^ 2 ≤ α * (wp α + δ) := by
    rw [mul_add, alpha_wp hα0]
    have h1 : ε ≤ 1 := min_le_left _ _
    have h2 : ε * (2 * √α + 3) ≤ α * δ := by
      have := min_le_right 1 (α * δ / (2 * √α + 3))
      rw [← hεdef, le_div_iff₀ (by positivity)] at this; exact this
    have hs0 : 0 ≤ √α := sqrt_nonneg α
    simp only [C]; nlinarith
  let f : ℕ → ℕ → ℝ := fun n p => (gaussPi (n * p + p + n + 1)).real
    {x | ∃ v ∈ Sph p, C * √(p : ℝ) < enrm (Gv (n := n) x v)}
  have hf := seq_transfer (by linarith) f (fun nseq hr => opnorm_tail nseq hα0 hr hε)
    (fun _ _ => measureReal_nonneg) hs
  refine probTo0_of_subset (B := fun j => {X | ∃ v : Fin (p j) → ℝ, enrm v = 1 ∧ C < enrm (X *ᵥ v)})
    (Eventually.of_forall fun j X hX => ?_) ?_
  · by_contra hB
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at hB
    have h1 := cntX_eq_of_norm_le X hC hB
    have h2 := cntX_mono X hC2
    have h3 := cntX_le_card X (α * (wp α + δ))
    rw [h1] at h2
    exact hX (le_antisymm h3 h2)
  · refine hf.congr' (Eventually.of_forall fun j => ?_)
    have hp0 : 0 < p j := (hs.pos j).2
    have hpR : (0 : ℝ) < √(p j : ℝ) := sqrt_pos.2 (by exact_mod_cast hp0)
    simp only [f]
    rw [Xlaw_real_eq hp0 (isOpen_badUp _ _ C).measurableSet]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, enrm_Xc_Tg, Sph]
    refine exists_congr fun v => and_congr Iff.rfl ?_
    rw [lt_inv_mul_iff₀ hpR, mul_comm]

end EdgeProb

section EdgeLow

open GaussianComparison.Gauss Real

variable {n p : ℕ}

lemma isCompact_ballE (d : ℕ) : IsCompact {u : Fin d → ℝ | enrm u ≤ 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_enrm continuous_const) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun u hu => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; rw [Real.norm_eq_abs]; exact le_trans (abs_le_enrm u i) hu

lemma isCompact_Sph (d : ℕ) : IsCompact (Sph d) := by
  refine (isCompact_ballE d).of_isClosed_subset (isClosed_eq continuous_enrm continuous_const) ?_
  intro u hu; exact le_of_eq hu

lemma Sph_nonempty (hp : 0 < p) : (Sph p).Nonempty := by
  refine ⟨Pi.single ⟨0, hp⟩ 1, ?_⟩
  simp only [Sph, Set.mem_setOf_eq, enrm]
  rw [Finset.sum_eq_single ⟨0, hp⟩ (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp

/-- Gordon's comparison for the smallest singular value: `P(∃ unit v, |Gv| < c) ≤ 2 P(|h| − |g| ≤ c)`. -/
lemma gordon_smin (hp : 0 < p) (c : ℝ) :
    (gaussPi (n * p + p + n + 1)).real {x | ∃ v ∈ Sph p, enrm (Gv (n := n) x v) < c} ≤
      2 * (gaussPi (n * p + p + n + 1)).real {x | enrm (hB (n := n) p x) - enrm (gB n x) ≤ c} := by
  set Su := {u : Fin n → ℝ | enrm u ≤ 1}
  have hSu := isCompact_ballE n
  have hSw := isCompact_Sph p
  have hu0 : Su.Nonempty := ⟨0, by simp [Su, enrm]⟩
  have hw0 := Sph_nonempty hp
  have hV : Continuous (fun w : Fin p → ℝ => w) := continuous_id
  have hψ : Continuous fun q : (Fin n → ℝ) × (Fin p → ℝ) => (fun _ _ => (0 : ℝ)) q.1 q.2 := continuous_const
  have hG := gordon_cgmt_compact (n := n) (p := p) hSu hSw hu0 hw0 (fun w => w) hV (fun _ _ => 0) hψ c
  refine le_trans (measureReal_mono ?_) (le_trans hG (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by norm_num)))
  · rintro x ⟨v, hv, hlt⟩
    have hf : Continuous fun q : (Fin n → ℝ) × (Fin p → ℝ) => fPO (fun w => w) (fun _ _ => 0) x q.1 q.2 := by
      unfold fPO; fun_prop
    show mmS Su (Sph p) (fPO (fun w => w) (fun _ _ => 0) x) < c
    refine lt_of_le_of_lt (mmS_le hSu hSw hu0 hw0 hf hv) (lt_of_le_of_lt ?_ hlt)
    refine supU_le hSu hSw hu0 hw0 hf fun u hu => ?_
    have e : fPO (fun w => w) (fun _ _ => 0) x u v = ∑ i, u i * Gv x v i := by
      simp only [fPO, Gv, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    calc ∑ i, u i * Gv x v i ≤ enrm u * enrm (Gv x v) := inner_le_enrm _ _
      _ ≤ 1 * enrm (Gv x v) := mul_le_mul_of_nonneg_right hu (enrm_nonneg _)
      _ = enrm (Gv x v) := one_mul _
  · intro x hx
    have hf : Continuous fun q : (Fin n → ℝ) × (Fin p → ℝ) => fAO (fun w => w) (fun _ _ => 0) x q.1 q.2 := by
      unfold fAO
      have := (continuous_enrm (d := n)).comp (continuous_fst (X := Fin n → ℝ) (Y := Fin p → ℝ))
      have := (continuous_enrm (d := p)).comp (continuous_snd (X := Fin n → ℝ) (Y := Fin p → ℝ))
      fun_prop
    simp only [Set.mem_setOf_eq] at hx ⊢
    refine le_trans ?_ hx
    refine le_mmS hSu hSw hu0 hw0 hf fun w hw => ?_
    have hw1 : enrm w = 1 := hw
    have hgw : -enrm (gB n x) ≤ ∑ j, x (ig n j) * w j := by
      have := inner_le_enrm (fun j => -gB n x j) w
      have e1 : enrm (fun j => -gB n x j) = enrm (gB n x) := by simp [enrm]
      rw [e1, hw1, mul_one] at this
      have e2 : ∑ j, (fun j => -gB n x j) j * w j = -∑ j, x (ig n j) * w j := by
        simp [gB, Finset.sum_neg_distrib]
      linarith
    by_cases hh : enrm (hB (n := n) p x) = 0
    · have h0 := le_supU hSu hSw hu0 hw0 hf (show (0 : Fin n → ℝ) ∈ Su by simp [Su, enrm]) w
      have e : fAO (fun w => w) (fun _ _ => 0) x 0 w = 0 := by simp [fAO, enrm]
      rw [e] at h0
      rw [hh]; linarith [enrm_nonneg (gB n x)]
    · have hpos : 0 < enrm (hB (n := n) p x) := lt_of_le_of_ne (enrm_nonneg _) (Ne.symm hh)
      set u := (enrm (hB (n := n) p x))⁻¹ • hB (n := n) p x
      have hu1 : enrm u = 1 := by
        simp only [u]; rw [enrm_smul, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hh]
      have h0 := le_supU hSu hSw hu0 hw0 hf (show u ∈ Su from le_of_eq hu1) w
      have e1 : ∑ i, x (ih p i) * u i = enrm (hB (n := n) p x) := by
        have : ∑ i, x (ih p i) * u i = (enrm (hB (n := n) p x))⁻¹ * ∑ i, hB (n := n) p x i ^ 2 := by
          simp only [u, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, hB]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, ← enrm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
      have e : fAO (fun w => w) (fun _ _ => 0) x u w =
          ∑ j, x (ig n j) * w j + enrm (hB (n := n) p x) := by
        simp only [fAO, hu1, hw1, one_mul, add_zero, e1]
      rw [e] at h0
      linarith

end EdgeLow

section EdgeLowProb

open GaussianComparison.Gauss Real

/-- **Lower edge**: for `α > 1`, with probability `→ 1` no eigenvalue of `W'` is `≤ w'₋ − δ`. -/
theorem edge_low {α : ℝ} (hα : 1 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {δ : ℝ} (hδ : 0 < δ) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => {X | cntX X (α * (wm α - δ)) ≠ 0} := by
  have hα0 : 0 < α := by linarith
  have hsa : 1 < √α := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hα
  set a := √α - 1 with ha
  have ha0 : 0 < a := by linarith
  set ε := min (a / 2) (α * δ / (4 * a)) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  set c := a - ε
  have hεa : ε ≤ a / 2 := min_le_left _ _
  have hc : 0 ≤ c := by simp only [c]; linarith
  have hct : α * (wm α - δ) < c ^ 2 := by
    rw [mul_sub, alpha_wm hα0, ← ha]
    have h2 : ε * (4 * a) ≤ α * δ := by
      have := min_le_right (a / 2) (α * δ / (4 * a))
      rw [← hεdef, le_div_iff₀ (by positivity)] at this; exact this
    simp only [c]; nlinarith
  let f : ℕ → ℕ → ℝ := fun n p => (gaussPi (n * p + p + n + 1)).real
    {x | ∃ v ∈ Sph p, enrm (Gv (n := n) x v) < c * √(p : ℝ)}
  have hlim : ∀ nseq : ℕ → ℕ, Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α) →
      Tendsto (fun p => f (nseq p) p) atTop (𝓝 0) := by
    intro nseq hr
    have h1 := H1_of_ratio nseq hα0 hr (ε / 2) (by positivity)
    have h2 := H2_auto nseq (ε / 4) (by positivity)
    have hsum := ((h1.add h2).const_mul 2)
    rw [add_zero, mul_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsum
    filter_upwards [eventually_gt_atTop 0] with P hP
    refine le_trans (gordon_smin hP _) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_union] at hx ⊢
    by_contra hno
    push Not at hno
    obtain ⟨hH, hg⟩ := hno
    have hpR : 0 < √(P : ℝ) := sqrt_pos.2 (by exact_mod_cast hP)
    rw [div_le_iff₀ hpR] at hg
    have hH' := (abs_le.1 hH).1
    rw [le_sub_iff_add_le, le_div_iff₀ hpR] at hH'
    nlinarith
  have hf := seq_transfer hα0 f hlim (fun _ _ => measureReal_nonneg) hs
  refine probTo0_of_subset (B := fun j => {X | ∃ v : Fin (p j) → ℝ, enrm v = 1 ∧ enrm (X *ᵥ v) < c})
    (Eventually.of_forall fun j X hX => ?_) ?_
  · by_contra hB
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at hB
    exact hX (cntX_eq_zero_of_norm_ge X hct hc hB)
  · refine hf.congr' (Eventually.of_forall fun j => ?_)
    have hp0 : 0 < p j := (hs.pos j).2
    have hpR : (0 : ℝ) < √(p j : ℝ) := sqrt_pos.2 (by exact_mod_cast hp0)
    simp only [f]
    rw [Xlaw_real_eq hp0 (isOpen_badLow _ _ c).measurableSet]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, enrm_Xc_Tg, Sph]
    refine exists_congr fun v => and_congr Iff.rfl ?_
    rw [inv_mul_lt_iff₀ hpR, mul_comm]

end EdgeLowProb

end GaussianComparison.Limit
