/-
Paper V: a perturbed system is a system with more columns (tools for `lem:contactgg` and `thm:lowerall_k`; no claim of
the paper).

A finite family of Gaussian fields `Σ_τ w_τ(R) z_τ`, grouped by `grp τ ∈ ι`, with increments along the tree, is added to
the exponent of a system. Put the numbers `w_τ(R)` in `|ι|` extra columns and `|T|` extra rows of the outer variable
(`upR`), let the landscape ignore the extra columns, and extend the tuples `a_l`, `b_l` by diagonal blocks (`bl`). The
result is again a system in the sense of `Setting.lean` (`liftSys`, `liftSys_good`), and its exponent is the perturbed
exponent, up to a change of variables in the marks (`liftSys_H`). So the sum rule, the continuity and the monotonicity
proved for systems hold for perturbed systems.

Everything here is proved.
-/
import GaussianComparison.Cascade.MarkMap

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r p' k' : ℕ} {T ι : Type} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]

/-! ### Block matrices -/

section Bl

variable (ek : Fin k ⊕ ι ≃ Fin k')

/-- `A ⊕ diag(d)`. -/
def bl (A : KM k) (d : ι → ℝ) : KM k' := (Matrix.fromBlocks A 0 0 (Matrix.diagonal d)).submatrix ek.symm ek.symm

lemma bl_mul (A B : KM k) (d e : ι → ℝ) : bl ek A d * bl ek B e = bl ek (A * B) (fun m => d m * e m) := by
  unfold bl
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma bl_sub (A B : KM k) (d e : ι → ℝ) : bl ek A d - bl ek B e = bl ek (A - B) (fun m => d m - e m) := by
  ext i j
  simp only [bl, Matrix.sub_apply, Matrix.submatrix_apply]
  rcases ek.symm i with a | a <;> rcases ek.symm j with b | b <;>
    simp [Matrix.fromBlocks, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma bl_smul (c : ℝ) (A : KM k) (d : ι → ℝ) : c • bl ek A d = bl ek (c • A) (fun m => c * d m) := by
  ext i j
  simp only [bl, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
  rcases ek.symm i with a | a <;> rcases ek.symm j with b | b <;>
    simp [Matrix.fromBlocks, Matrix.diagonal_apply]

lemma bl_transpose (A : KM k) (d : ι → ℝ) : (bl ek A d)ᵀ = bl ek Aᵀ d := by
  unfold bl
  rw [Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]
  simp

lemma bl_zero : bl ek (0 : KM k) (fun _ => 0) = 0 := by
  ext i j
  simp only [bl, Matrix.submatrix_apply]
  rcases ek.symm i with a | a <;> rcases ek.symm j with b | b <;> simp [Matrix.fromBlocks, Matrix.diagonal_apply]

lemma bl_psd {A : KM k} (hA : A.PosSemidef) {d : ι → ℝ} (hd : ∀ m, 0 ≤ d m) : (bl ek A d).PosSemidef := by
  have e : bl ek A d = (bl ek (msq A) fun m => √(d m))ᵀ * bl ek (msq A) fun m => √(d m) := by
    rw [bl_transpose, msq_transpose, bl_mul, msq_mul_self hA]
    congr 1; funext m; exact (Real.mul_self_sqrt (hd m)).symm
  rw [e, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma msq_bl {A : KM k} (hA : A.PosSemidef) {d : ι → ℝ} (hd : ∀ m, 0 ≤ d m) :
    msq (bl ek A d) = bl ek (msq A) fun m => √(d m) := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [bl_mul, msq_mul_self hA]
    congr 1; funext m; exact Real.mul_self_sqrt (hd m)
  · exact (bl_psd ek (CFC.sqrt_nonneg A).posSemidef fun m => Real.sqrt_nonneg _).nonneg

lemma frob_bl (A B : KM k) (d e : ι → ℝ) : frob (bl ek A d) (bl ek B e) = frob A B + ∑ m, d m * e m := by
  unfold Static.frob
  rw [← ek.sum_comp]
  simp only [← ek.sum_comp (fun j => bl ek A d _ j * bl ek B e _ j)]
  simp only [bl, Matrix.submatrix_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single m (fun m' _ hm => by simp [Matrix.diagonal_apply, Ne.symm hm]) (by simp)]
  simp

lemma trace_bl (A : KM k) (d : ι → ℝ) : trace (bl ek A d) = trace A + ∑ m, d m := by
  unfold Matrix.trace
  rw [← ek.sum_comp]
  simp [bl, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks]

lemma bl_inl (A : KM k) (d : ι → ℝ) (a b : Fin k) : bl ek A d (ek (Sum.inl a)) (ek (Sum.inl b)) = A a b := by
  simp [bl, Matrix.fromBlocks]

lemma bl_inr (A : KM k) (d : ι → ℝ) (a b : ι) : bl ek A d (ek (Sum.inr a)) (ek (Sum.inr b)) = if a = b then d a else 0 := by
  simp [bl, Matrix.fromBlocks, Matrix.diagonal_apply]

lemma bl_inl_inr (A : KM k) (d : ι → ℝ) (a : Fin k) (b : ι) : bl ek A d (ek (Sum.inl a)) (ek (Sum.inr b)) = 0 := by
  simp [bl, Matrix.fromBlocks]

lemma bl_inr_inl (A : KM k) (d : ι → ℝ) (a : ι) (b : Fin k) : bl ek A d (ek (Sum.inr a)) (ek (Sum.inl b)) = 0 := by
  simp [bl, Matrix.fromBlocks]

lemma prevM_bl (a : ℕ → KM k) (d : ℕ → ι → ℝ) (l : ℕ) :
    prevM (fun l => bl ek (a l) (d l)) l = bl ek (prevM a l) (fun m => if l = 0 then 0 else d (l - 1) m) := by
  unfold prevM
  split_ifs
  · exact (bl_zero ek).symm
  · rfl

lemma monoT_bl {a : ℕ → KM k} (ha : MonoT r a) {d : ℕ → ι → ℝ} (h0 : ∀ m, 0 ≤ d 0 m)
    (hd : ∀ l < r, ∀ m, d l m ≤ d (l + 1) m) : MonoT r fun l => bl ek (a l) (d l) :=
  ⟨bl_psd ek ha.zero h0, fun l hl => by
    rw [bl_sub]; exact bl_psd ek (ha.step l hl) fun m => sub_nonneg.2 (hd l hl m)⟩

lemma continuous_bl : Continuous fun x : KM k × (ι → ℝ) => bl ek x.1 x.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [bl, Matrix.submatrix_apply]
  rcases ek.symm i with a | a <;> rcases ek.symm j with b | b <;>
    simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, Matrix.diagonal_apply]
  · exact (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
  · exact continuous_const
  · exact continuous_const
  · split_ifs
    · exact (continuous_apply a).comp continuous_snd
    · exact continuous_const

end Bl

/-! ### The outer variable -/

section Up

variable (ek : Fin k ⊕ ι ≃ Fin k') (ep : Fin p ⊕ T ≃ Fin p') (grp : T → ι) (w : T → Mat p k → ℝ)

/-- `√(p'/p) R ⊕ √p' W(R)`, with `W(R)_{τ,m} = w_τ(R) 1{grp τ = m}`. -/
def upR (R : Mat p k) : Mat p' k' :=
  (Matrix.fromBlocks (√((p' : ℝ) / p) • R) 0 0
    (Matrix.of fun τ m => if grp τ = m then √(p' : ℝ) * w τ R else 0)).submatrix ep.symm ek.symm

/-- The left inverse of `upR`. -/
def dnR (R' : Mat p' k') : Mat p k := √((p : ℝ) / p') • R'.submatrix (fun j => ep (Sum.inl j)) fun a => ek (Sum.inl a)

/-- The first `k` columns. -/
def rstY (Y : Mat n k') : Mat n k := Y.submatrix id fun a => ek (Sum.inl a)

lemma upR_inl (R : Mat p k) (j : Fin p) (a : Fin k) :
    upR ek ep grp w R (ep (Sum.inl j)) (ek (Sum.inl a)) = √((p' : ℝ) / p) * R j a := by simp [upR, Matrix.fromBlocks]
lemma upR_inr (R : Mat p k) (τ : T) (m : ι) :
    upR ek ep grp w R (ep (Sum.inr τ)) (ek (Sum.inr m)) = if grp τ = m then √(p' : ℝ) * w τ R else 0 := by
  simp [upR, Matrix.fromBlocks]
lemma upR_inl_inr (R : Mat p k) (j : Fin p) (m : ι) : upR ek ep grp w R (ep (Sum.inl j)) (ek (Sum.inr m)) = 0 := by
  simp [upR, Matrix.fromBlocks]
lemma upR_inr_inl (R : Mat p k) (τ : T) (a : Fin k) : upR ek ep grp w R (ep (Sum.inr τ)) (ek (Sum.inl a)) = 0 := by
  simp [upR, Matrix.fromBlocks]

lemma dnR_upR (hp : 0 < p) (hp' : 0 < p') (R : Mat p k) : dnR ek ep (upR ek ep grp w R) = R := by
  have h1 : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < p' := by exact_mod_cast hp'
  ext j a
  simp only [dnR, Matrix.smul_apply, Matrix.submatrix_apply, upR_inl, smul_eq_mul]
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity), show (p : ℝ) / p' * (p' / p) = 1 by field_simp, Real.sqrt_one, one_mul]

/-- `K_m(R,R') = Σ_{grp τ = m} w_τ(R) w_τ(R')`. -/
def Kw (m : ι) (R R' : Mat p k) : ℝ := ∑ τ, if grp τ = m then w τ R * w τ R' else 0

lemma cg_upR (hp : 0 < p) (hp' : 0 < p') (R R' : Mat p k) :
    cg (p' : ℝ) (upR ek ep grp w R) (upR ek ep grp w R') = bl ek (cg (p : ℝ) R R') fun m => Kw grp w m R R' := by
  have h1 : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < p' := by exact_mod_cast hp'
  have hs : √((p' : ℝ) / p) * √((p' : ℝ) / p) = p' / p := Real.mul_self_sqrt (by positivity)
  have hs' : √(p' : ℝ) * √(p' : ℝ) = p' := Real.mul_self_sqrt h2.le
  ext x y
  obtain ⟨a, rfl⟩ := ek.surjective x
  obtain ⟨b, rfl⟩ := ek.surjective y
  rw [cg_apply, ← ep.sum_comp, Fintype.sum_sum_type]
  rcases a with a | a <;> rcases b with b | b
  · simp only [upR_inl, upR_inr_inl, bl_inl, mul_zero, Finset.sum_const_zero, add_zero, cg_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc (p' : ℝ)⁻¹ * (√((p' : ℝ) / p) * R j a * (√((p' : ℝ) / p) * R' j b)) =
        (p' : ℝ)⁻¹ * (√((p' : ℝ) / p) * √((p' : ℝ) / p)) * (R j a * R' j b) := by ring
      _ = _ := by rw [hs]; field_simp
  · simp only [upR_inl, upR_inr_inl, upR_inl_inr, bl_inl_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [upR_inl, upR_inr_inl, upR_inl_inr, bl_inr_inl, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [upR_inr, upR_inl_inr, bl_inr, mul_zero, Finset.sum_const_zero, zero_add]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, Kw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs
      · calc (p' : ℝ)⁻¹ * (√(p' : ℝ) * w τ R * (√(p' : ℝ) * w τ R')) =
            (p' : ℝ)⁻¹ * (√(p' : ℝ) * √(p' : ℝ)) * (w τ R * w τ R') := by ring
          _ = _ := by rw [hs']; field_simp
      · simp
    · simp only [hab, ite_false]
      rw [Finset.sum_eq_zero, mul_zero]
      intro τ _
      by_cases h3 : grp τ = a
      · have : grp τ ≠ b := fun h => hab (h3.symm.trans h)
        simp [this]
      · simp [h3]

lemma continuous_upR (hw : ∀ τ, Continuous (w τ)) : Continuous (upR ek ep grp w) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  obtain ⟨a, rfl⟩ := ep.surjective x
  obtain ⟨b, rfl⟩ := ek.surjective y
  rcases a with a | a <;> rcases b with b | b
  · simp only [upR_inl]
    exact continuous_const.mul ((continuous_apply b).comp (continuous_apply a))
  · simp only [upR_inl_inr]; exact continuous_const
  · simp only [upR_inr_inl]; exact continuous_const
  · simp only [upR_inr]
    split_ifs
    · exact continuous_const.mul (hw a)
    · exact continuous_const

lemma continuous_dnR : Continuous (dnR (p := p) (k := k) ek ep) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [dnR, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
  exact continuous_const.mul ((continuous_apply _).comp (continuous_apply _))

lemma measurable_dnR : Measurable (dnR (p := p) (k := k) ek ep) := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_
  simp only [dnR, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
  have h1 : Measurable fun R' : Mat p' k' => R' (ep (Sum.inl x)) (ek (Sum.inl y)) :=
    (measurable_pi_apply (ek (Sum.inl y))).comp (measurable_pi_apply (ep (Sum.inl x)))
  exact h1.const_mul _

lemma measurable_upR (hw : ∀ τ, Measurable (w τ)) : Measurable (upR ek ep grp w) := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_
  obtain ⟨a, rfl⟩ := ep.surjective x
  obtain ⟨b, rfl⟩ := ek.surjective y
  rcases a with a | a <;> rcases b with b | b
  · simp only [upR_inl]
    have h1 : Measurable fun R : Mat p k => R a b := (measurable_pi_apply b).comp (measurable_pi_apply a)
    exact h1.const_mul _
  · simp only [upR_inl_inr]; exact measurable_const
  · simp only [upR_inr_inl]; exact measurable_const
  · simp only [upR_inr]
    split_ifs
    · exact (hw a).const_mul _
    · exact measurable_const

/-- The restriction to the first columns, as a linear map. -/
def rstLin : Mat n k' →ₗ[ℝ] Mat n k where
  toFun := rstY ek
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The restriction to the first columns, as a continuous linear map. -/
def rstL : Mat n k' →L[ℝ] Mat n k := LinearMap.toContinuousLinearMap (rstLin ek)

lemma rstL_apply (Y : Mat n k') : rstL ek Y = rstY ek Y := rfl

lemma measurable_rstY : Measurable (rstY (n := n) (k := k) ek) :=
  measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => by
    have h1 : Measurable fun Y : Mat n k' => Y x (ek (Sum.inl y)) :=
      (measurable_pi_apply (ek (Sum.inl y))).comp (measurable_pi_apply x)
    exact h1

lemma norm_rstY_le (Y : Mat n k') : ‖rstY ek Y‖ ≤ ‖Y‖ :=
  (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j => Matrix.norm_apply_le_norm Y

end Up

/-- Composition with a linear contraction does not increase the derivatives. -/
lemma norm_iterFDeriv_comp_le {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] (f : V' →ₗ[ℝ] V) (hf : ∀ y, ‖f y‖ ≤ ‖y‖) {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (fun y => φ (f y)) ∧ ∀ (i : ℕ), i ≤ 2 → ∀ y,
      ‖iteratedFDeriv ℝ i (fun y => φ (f y)) y‖ ≤ ‖iteratedFDeriv ℝ i φ (f y)‖ := by
  set L : V' →L[ℝ] V := f.mkContinuous 1 fun y => by rw [one_mul]; exact hf y
  have hL : ‖L‖ ≤ 1 := f.mkContinuous_norm_le zero_le_one _
  refine ⟨hφ.comp L.contDiff, fun i hi y => ?_⟩
  have e : (fun y => φ (f y)) = φ ∘ L := rfl
  rw [e, L.iteratedFDeriv_comp_right hφ y (i := i) (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL

/-! ### The lifted system -/

section Sys

variable (ek : Fin k ⊕ ι ≃ Fin k') (ep : Fin p ⊕ T ≃ Fin p') (grp : T → ι) (w : T → Mat p k → ℝ)

/-- The lifted system. -/
def liftSys (S : Sys n p k) : Sys n p' k' where
  lam := S.lam
  π₀ := S.π₀.map (upR ek ep grp w)
  Φ R' Y' := S.Φ (dnR ek ep R') (rstY ek Y')

/-- The lifted state. -/
def liftSt (s : State k) (d : ℕ → ι → ℝ) : State k' :=
  (s.1, fun l => bl ek (s.2.1 l) (d l), fun l => bl ek (s.2.2 l) fun _ => s.1)

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma gradM_rst {φ : Mat n k → ℝ} (hφ : Differentiable ℝ φ) (Y' : Mat n k') :
    (gradM (fun Y => φ (rstY ek Y)) Y')ᵀ * gradM (fun Y => φ (rstY ek Y)) Y' =
      bl ek ((gradM φ (rstY ek Y'))ᵀ * gradM φ (rstY ek Y')) fun _ => 0 := by
  have hf : fderiv ℝ (fun Y => φ (rstY ek Y)) Y' = (fderiv ℝ φ (rstY ek Y')).comp (rstL ek) :=
    ((hφ (rstY ek Y')).hasFDerivAt.comp Y' (rstL ek).hasFDerivAt).fderiv
  have h1 : ∀ i a, gradM (fun Y => φ (rstY ek Y)) Y' i (ek (Sum.inl a)) = gradM φ (rstY ek Y') i a := fun i a => by
    simp only [gradM, Matrix.of_apply, hf, ContinuousLinearMap.comp_apply, rstL_apply]
    congr 1
    ext i' b
    simp [rstY, Matrix.single_apply]
  have h2 : ∀ i m, gradM (fun Y => φ (rstY ek Y)) Y' i (ek (Sum.inr m)) = 0 := fun i m => by
    simp only [gradM, Matrix.of_apply, hf, ContinuousLinearMap.comp_apply, rstL_apply]
    have : rstY ek (Matrix.single i (ek (Sum.inr m)) (1 : ℝ)) = 0 := by
      ext i' b
      simp [rstY, Matrix.single_apply]
    rw [this, map_zero]
  ext x y
  obtain ⟨a, rfl⟩ := ek.surjective x
  obtain ⟨b, rfl⟩ := ek.surjective y
  rw [Matrix.mul_apply]
  rcases a with a | a <;> rcases b with b | b
  · simp only [Matrix.transpose_apply, h1, bl_inl, Matrix.mul_apply]
  · simp only [Matrix.transpose_apply, h2, bl_inl_inr, mul_zero, Finset.sum_const_zero]
  · simp only [Matrix.transpose_apply, h2, bl_inr_inl, zero_mul, Finset.sum_const_zero]
  · simp only [Matrix.transpose_apply, h2, bl_inr, mul_zero, Finset.sum_const_zero, ite_self]

/-- **The lifted system is a system.** -/
theorem liftSys_good (h : S.Good QL QR SR) (hp' : 0 < p') (hw : ∀ τ, Continuous (w τ)) (hwm : ∀ τ, Measurable (w τ))
    (hK : ∀ R ∈ SR, ∀ m, Kw grp w m R R = 1) :
    (liftSys ek ep grp w S).Good (bl ek QL fun _ => 0) (bl ek QR fun _ => 1) (upR ek ep grp w '' SR) := by
  have hc := continuous_upR ek ep grp w hw
  have hm := measurable_upR ek ep grp w hwm
  have hcpt : IsCompact (upR ek ep grp w '' SR) := h.outer.cpt.image hc
  have hp'' : (0 : ℝ) < p' := by exact_mod_cast hp'
  have hdn : ∀ R, dnR ek ep (upR ek ep grp w R) = R := dnR_upR ek ep grp w h.hp hp'
  have := h.prob
  have := h.outer.fin
  refine ⟨h.hn, hp', h.hlam, bl_psd ek h.hQL fun _ => le_rfl, bl_psd ek h.hQR fun _ => zero_le_one,
    ⟨hcpt, h.outer.ne.image _, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨R, hR, rfl⟩
    have e := cg_upR ek ep grp w h.hp hp' R R
    have e1 : cg (p : ℝ) R R = QR := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast h.hp
      rw [cg, show Rᵀ * R = (p : ℝ) • QR from h.outer.shell R hR, smul_smul, inv_mul_cancel₀ hp0.ne', one_smul]
    rw [e1, funext (hK R hR)] at e
    show (upR ek ep grp w R)ᵀ * upR ek ep grp w R = (p' : ℝ) • bl ek QR fun _ => 1
    rw [← e, cg, smul_smul, mul_inv_cancel₀ hp''.ne', one_smul]
  · show IsFiniteMeasure (S.π₀.map (upR ek ep grp w)); infer_instance
  · exact fun h0 => h.outer.nz ((Measure.map_eq_zero_iff hm.aemeasurable).1 h0)
  · show S.π₀.map (upR ek ep grp w) _ = 0
    rw [Measure.map_apply hm hcpt.isClosed.measurableSet.compl]
    exact measure_mono_null (t := SRᶜ) (fun R hR hRS => hR ⟨R, hRS, rfl⟩) h.outer.supp
  · show IsProbabilityMeasure (S.π₀.map (upR ek ep grp w))
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 h.prob
  · exact h.land.meas.comp (((measurable_dnR ek ep).comp measurable_fst).prodMk ((measurable_rstY ek).comp measurable_snd))
  · rintro _ ⟨R, hR, rfl⟩
    have e : (liftSys ek ep grp w S).Φ (upR ek ep grp w R) = fun Y => S.Φ R (rstLin ek Y) := by
      funext Y; show S.Φ (dnR ek ep (upR ek ep grp w R)) _ = _; rw [hdn]; rfl
    rw [e]
    exact (norm_iterFDeriv_comp_le (rstLin ek) (norm_rstY_le ek) (h.land.smooth R hR)).1
  · obtain ⟨C, hC⟩ := h.land.bdd
    refine ⟨C, ?_⟩
    rintro _ ⟨R, hR, rfl⟩ Y
    have e : (liftSys ek ep grp w S).Φ (upR ek ep grp w R) = fun Y => S.Φ R (rstLin ek Y) := by
      funext Y; show S.Φ (dnR ek ep (upR ek ep grp w R)) _ = _; rw [hdn]; rfl
    rw [e]
    have key := (norm_iterFDeriv_comp_le (rstLin ek) (norm_rstY_le ek) (h.land.smooth R hR)).2
    exact ⟨(key 1 (by norm_num) Y).trans (hC R hR _).1, (key 2 le_rfl Y).trans (hC R hR _).2⟩
  · obtain ⟨C, hC⟩ := h.land.bdd0
    refine ⟨C, ?_⟩
    rintro _ ⟨R, hR, rfl⟩
    show |S.Φ (dnR ek ep (upR ek ep grp w R)) (rstY ek 0)| ≤ C
    rw [hdn]; exact hC R hR
  · rintro _ ⟨R, hR, rfl⟩ Y
    have e : (liftSys ek ep grp w S).Φ (upR ek ep grp w R) = fun Y => S.Φ R (rstY ek Y) := by
      funext Y; show S.Φ (dnR ek ep (upR ek ep grp w R)) _ = _; rw [hdn]
    rw [e, gradM_rst ek ((h.land.smooth R hR).differentiable (by norm_num)), bl_smul, bl_sub]
    exact bl_psd ek (h.land.grad R hR _) fun m => by simp

lemma liftSt_isState {s : State k} (hs : IsState r s) {d : ℕ → ι → ℝ} (h0 : ∀ m, 0 ≤ d 0 m)
    (hd : ∀ l < r, ∀ m, d l m ≤ d (l + 1) m) : IsState r (liftSt ek s d) :=
  ⟨hs.1, monoT_bl ek hs.2.1 h0 hd, monoT_bl ek hs.2.2 (d := fun _ _ => s.1) (fun _ => hs.1.1) fun _ _ _ => le_rfl⟩

end Sys

/-! ### The perturbed exponent -/

section Pert

variable (ek : Fin k ⊕ ι ≃ Fin k') (ep : Fin p ⊕ T ≃ Fin p') (grp : T → ι) (w : T → Mat p k → ℝ)

/-- The marks of a perturbed system. -/
abbrev WMark (n p k : ℕ) (T : Type) := (Noise n p k → ℝ) × (T → ℝ)

/-- The law of these marks. -/
def wLaw (n p k : ℕ) (T : Type) [Fintype T] : ℕ → Measure (WMark n p k T) := fun _ =>
  (gam n p k).prod (gaussV (E := T) 1)

/-- The perturbed exponent `S.H + λ√n Σ_l Σ_τ e_l(grp τ) w_τ(R) z_τ^{(l)}`. -/
def Sys.Hw (S : Sys n p k) (s : State k) (e : ℕ → ι → ℝ) (ω : Branch (WMark n p k T) r) (R : Mat p k) : ℝ :=
  S.H s (fun l => (ω l).1) R + S.lam * √(n : ℝ) * ∑ l : Fin (r + 1), ∑ τ, e l (grp τ) * w τ R * (ω l).2 τ

/-- The change of variables in the marks: the coordinates of the lifted noise that are seen, with signs `−σ`. -/
def mkφ (σ : ι → ℝ) (z : Noise n p' k' → ℝ) : WMark n p k T :=
  (fun q => match q with
    | Sum.inl (i, j) => z (Sum.inl (i, ep (Sum.inl j)))
    | Sum.inr (Sum.inl (j, a)) => z (Sum.inr (Sum.inl (ep (Sum.inl j), ek (Sum.inl a))))
    | Sum.inr (Sum.inr (i, a)) => z (Sum.inr (Sum.inr (i, ek (Sum.inl a)))),
   fun τ => -σ (grp τ) * z (Sum.inr (Sum.inl (ep (Sum.inr τ), ek (Sum.inr (grp τ))))))

lemma measurable_mkφ (σ : ι → ℝ) : Measurable (mkφ (n := n) (p := p) (k := k) ek ep grp σ) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun q => ?_) (measurable_pi_iff.2 fun τ => (measurable_pi_apply _).const_mul _)
  rcases q with ⟨i, j⟩ | ⟨j, a⟩ | ⟨i, a⟩ <;> exact measurable_pi_apply _

/-- The increment of `d` at depth `l`. -/
def incD (d : ℕ → ι → ℝ) (l : ℕ) (m : ι) : ℝ := d l m - if l = 0 then 0 else d (l - 1) m

/-- **The exponent of the lifted system is the perturbed exponent.** -/
theorem liftSys_H (S : Sys n p k) (hn : 0 < n) (hp : 0 < p) (hp' : 0 < p') {s : State k} (hs : IsState r s)
    {d : ℕ → ι → ℝ} (h0 : ∀ m, 0 ≤ d 0 m) (hd : ∀ l < r, ∀ m, d l m ≤ d (l + 1) m) {σ : ι → ℝ} (hσ : ∀ m, σ m * σ m = 1)
    (ω : Branch (Noise n p' k' → ℝ) r) (R : Mat p k) :
    (liftSys ek ep grp w S).H (liftSt ek s d) ω (upR ek ep grp w R) =
      S.Hw grp w s (fun l m => σ m * √(incD d l m)) (mapB (mkφ ek ep grp σ) ω) R := by
  have h1 : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < p' := by exact_mod_cast hp'
  have h3 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinc : ∀ l : Fin (r + 1), ∀ m, 0 ≤ incD d l m := fun l m => by
    unfold incD
    split_ifs with h
    · rw [h]; simpa using h0 m
    · have := hd (l - 1) (by have := l.2; omega) m
      rw [Nat.sub_add_cancel (by omega)] at this
      linarith
  -- the square roots of the increments
  have hma : ∀ l : Fin (r + 1), msq ((liftSt ek s d).2.1 l - prevM (liftSt ek s d).2.1 l) =
      bl ek (msq (s.2.1 l - prevM s.2.1 l)) fun m => √(incD d l m) := fun l => by
    show msq (bl ek (s.2.1 l) (d l) - prevM (fun l => bl ek (s.2.1 l) (d l)) l) = _
    rw [prevM_bl, bl_sub]
    exact msq_bl ek (hs.2.1.incr_psd (by have := l.2; omega)) (hinc l)
  have hmb : ∀ l : Fin (r + 1), ∃ c : ι → ℝ, msq ((liftSt ek s d).2.2 l - prevM (liftSt ek s d).2.2 l) =
      bl ek (msq (s.2.2 l - prevM s.2.2 l)) c := fun l => by
    show ∃ c : ι → ℝ, msq (bl ek (s.2.2 l) (fun _ => s.1) - prevM (fun l => bl ek (s.2.2 l) fun _ => s.1) l) = _
    refine ⟨fun m => √(s.1 - if (l : ℕ) = 0 then 0 else s.1), ?_⟩
    rw [prevM_bl ek _ (fun _ _ => s.1), bl_sub]
    refine msq_bl ek (hs.2.2.incr_psd (by have := l.2; omega)) fun m => ?_
    split_ifs
    · simpa using hs.1.1
    · simp
  -- the inner field
  have hY : rstY ek (Yst (liftSt ek s d) ω (upR ek ep grp w R)) = Yst s (fun l => (mkφ ek ep grp σ (ω l)).1) R := by
    ext i a
    simp only [rstY, Matrix.submatrix_apply, id, Yst, hF, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply]
    congr 1
    · show √(1 - s.1) * _ = √(1 - s.1) * _
      congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply, ← ep.sum_comp, Fintype.sum_sum_type]
      simp only [upR_inl, upR_inr_inl, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : (Xc (ω 0)) i (ep (Sum.inl j)) = (√(p' : ℝ))⁻¹ * ω 0 (Sum.inl (i, ep (Sum.inl j))) := rfl
      have e2 : (Xc (mkφ ek ep grp σ (ω 0)).1) i j = (√(p : ℝ))⁻¹ * ω 0 (Sum.inl (i, ep (Sum.inl j))) := rfl
      rw [e1, e2, Real.sqrt_div h2.le]
      have := (Real.sqrt_pos.2 h2).ne'
      field_simp
    · refine Finset.sum_congr rfl fun l _ => ?_
      obtain ⟨c, hc⟩ := hmb l
      rw [hc, Matrix.mul_apply, Matrix.mul_apply, ← ek.sum_comp, Fintype.sum_sum_type]
      simp only [bl_inl, bl_inr_inl, mul_zero, Finset.sum_const_zero, add_zero]
      rfl
  -- the outer field
  have hg : √((n : ℝ) / p') * trace ((gF (liftSt ek s d).2.1 ω)ᵀ * upR ek ep grp w R) =
      √((n : ℝ) / p) * trace ((gF s.2.1 fun l => (mkφ ek ep grp σ (ω l)).1)ᵀ * R) +
        √(n : ℝ) * ∑ l : Fin (r + 1), ∑ τ, √(incD d l (grp τ)) * w τ R *
          ω l (Sum.inr (Sum.inl (ep (Sum.inr τ), ek (Sum.inr (grp τ))))) := by
    have eg : ∀ x y, gF (liftSt ek s d).2.1 ω x y = ∑ l : Fin (r + 1), (gc (ω l) *
        bl ek (msq (s.2.1 l - prevM s.2.1 l)) fun m => √(incD d l m)) x y := fun x y => by
      simp only [gF, Matrix.sum_apply, hma]
    have g1 : ∀ j a, gF (liftSt ek s d).2.1 ω (ep (Sum.inl j)) (ek (Sum.inl a)) =
        gF s.2.1 (fun l => (mkφ (p := p) (k := k) ek ep grp σ (ω l)).1) j a := fun j a => by
      rw [eg]
      simp only [gF, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply, ← ek.sum_comp, Fintype.sum_sum_type]
      simp only [bl_inl, bl_inr_inl, mul_zero, Finset.sum_const_zero, add_zero]
      rfl
    have g2 : ∀ τ m, gF (liftSt ek s d).2.1 ω (ep (Sum.inr τ)) (ek (Sum.inr m)) =
        ∑ l : Fin (r + 1), √(incD d l m) * ω l (Sum.inr (Sum.inl (ep (Sum.inr τ), ek (Sum.inr m)))) := fun τ m => by
      rw [eg]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, ← ek.sum_comp, Fintype.sum_sum_type]
      simp only [bl_inl_inr, bl_inr, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single m (fun m' _ hm => by simp [hm]) (by simp)]
      simp only [ite_true]
      rw [mul_comm]; rfl
    rw [← frob_eq_trace, ← frob_eq_trace]
    unfold Static.frob
    rw [← ep.sum_comp, Fintype.sum_sum_type]
    simp only [← ek.sum_comp (fun y => gF (liftSt ek s d).2.1 ω _ y * upR ek ep grp w R _ y), Fintype.sum_sum_type,
      upR_inl, upR_inr, upR_inl_inr, upR_inr_inl, mul_zero, Finset.sum_const_zero, add_zero, zero_add, g1, g2]
    rw [mul_add]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.sqrt_div h3.le, Real.sqrt_div h2.le, Real.sqrt_div h3.le]
      have := (Real.sqrt_pos.2 h2).ne'
      field_simp
    · rw [Finset.sum_comm (s := (univ : Finset (Fin (r + 1)))), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_eq_single (grp τ) (fun m' _ hm => by simp [Ne.symm hm]) (by simp)]
      simp only [ite_true]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Real.sqrt_div h3.le]
      have := (Real.sqrt_pos.2 h2).ne'
      field_simp
  have hΦ : (liftSys ek ep grp w S).Φ (upR ek ep grp w R) (Yst (liftSt ek s d) ω (upR ek ep grp w R)) =
      S.Φ R (Yst s (fun l => (mkφ ek ep grp σ (ω l)).1) R) := by
    show S.Φ (dnR ek ep (upR ek ep grp w R)) (rstY ek _) = _
    rw [dnR_upR ek ep grp w hp hp', hY]
  have hlast : ∑ l : Fin (r + 1), ∑ τ, σ (grp τ) * √(incD d l (grp τ)) * w τ R *
      (mapB (mkφ (n := n) (p := p) (k := k) ek ep grp σ) ω l).2 τ = -∑ l : Fin (r + 1), ∑ τ, √(incD d l (grp τ)) * w τ R *
          ω l (Sum.inr (Sum.inl (ep (Sum.inr τ), ek (Sum.inr (grp τ))))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    show σ (grp τ) * √(incD d l (grp τ)) * w τ R * (-σ (grp τ) * _) = _
    linear_combination (-(√(incD d l (grp τ)) * w τ R *
      ω l (Sum.inr (Sum.inl (ep (Sum.inr τ), ek (Sum.inr (grp τ))))))) * hσ (grp τ)
  simp only [Sys.Hw]
  rw [hlast]
  show -S.lam * (_ + √((n : ℝ) / p') * _) = -S.lam * (_ + _) + _
  rw [hΦ, hg]
  show _ = -S.lam * (S.Φ R (Yst s (fun l => (mkφ ek ep grp σ (ω l)).1) R) +
    √((n : ℝ) / p) * trace ((gF s.2.1 fun l => (mkφ ek ep grp σ (ω l)).1)ᵀ * R)) + _
  ring

end Pert

end GaussianComparison.Cascade
