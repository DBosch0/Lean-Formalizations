/-
Paper V, `thm:highT` (b): the outer term on the Stiefel set.

**Status: proved** (no `sorry`).

`Tout_stief`: on `stiefM p Q_R`, the cascade of the outer term is that of `G_p` at
`q_l = (λ²(n/p)/2) Q_R^{1/2} A_l Q_R^{1/2}`, exactly, at every size. The rotation `R ↦ RQ_R^{1/2}` moves `Q_R` into the
field; on each level the field `−λ√(n/p) ξ (A_l − A_{l−1})^{1/2} Q_R^{1/2}` and `ξ' (2(q_l − q_{l−1}))^{1/2}` have the same
Gram matrix, so they differ by an orthogonal matrix `O_l` (`exists_orth_of_gram`), which preserves the Gaussian marks.
-/
import GaussianComparison.Cascade.StiefelM

open Matrix MeasureTheory ProbabilityTheory Finset Real
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### Bounded support -/

lemma stU_entry_le (x : Fin p × Fin k → ℝ) (i : Fin p) (j : Fin k) : |stU x i j| ≤ 1 := by
  by_cases hx : ((Xof x)ᵀ * Xof x).PosDef
  · have h1 := congrFun (congrFun (stU_orth hx) j) j
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] at h1
    have h2 : stU x i j * stU x i j ≤ 1 := h1 ▸ Finset.single_le_sum (f := fun l => stU x l j * stU x l j)
      (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact abs_le_one_iff_mul_self_le_one.2 h2
  · have hpsd : ((Xof x)ᵀ * Xof x).PosSemidef := posSemidef_conjTranspose_mul_self (Xof x)
    have hdet : ((Xof x)ᵀ * Xof x).det = 0 := by
      by_contra h; exact hx (hpsd.posDef_iff_det_ne_zero.2 h)
    have hinv : ((Xof x)ᵀ * Xof x)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ (by
      rw [hdet]; exact not_isUnit_zero)
    have h0 : msq (0 : KM k) = 0 := CFC.sqrt_zero
    simp [stU, hinv, h0]

/-- The entries of a point of `stiefM p 1` are at most `√p`, everywhere. -/
lemma stiefM_one_bdd : ∀ᵐ R ∂stiefM p (1 : KM k), ∀ i j, |R i j| ≤ √(p : ℝ) := by
  rw [stiefM_eq, ae_map_iff (measurable_stiefMap 1).aemeasurable]
  · refine Filter.Eventually.of_forall fun x i j => ?_
    rw [msq_one', Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (stU_entry_le x i j)
  · have : {R : Mat p k | ∀ i j, |R i j| ≤ √(p : ℝ)} = ⋂ i, ⋂ j, {R | |R i j| ≤ √(p : ℝ)} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le ((continuous_id.matrix_elem i j).abs.measurable) measurable_const

lemma stiefM_map_msq (Q : KM k) : stiefM p Q = (stiefM p (1 : KM k)).map fun R : Mat p k => R * msq Q := by
  have hm : Measurable fun R : Mat p k => R * msq Q := (continuous_id.matrix_mul continuous_const).measurable
  rw [stiefM_eq, stiefM_eq, Measure.map_map hm (measurable_stiefMap 1)]
  congr 1
  funext x
  simp only [Function.comp_apply, msq_one', Matrix.mul_one, Matrix.smul_mul]

/-! ### A linear bound on the field term -/

lemma trace_Xof_le (u : Fin p × Fin k → ℝ) (M : KM k) (R : Mat p k) {B : ℝ} (hR : ∀ i j, |R i j| ≤ B) :
    |trace ((Xof u * M)ᵀ * R)| ≤ (∑ i : Fin p, ∑ a : Fin k, ∑ b : Fin k, B * |M a b|) * ‖u‖ := by
  have e : trace ((Xof u * M)ᵀ * R) = ∑ i : Fin p, ∑ a : Fin k, ∑ b : Fin k, u (i, a) * M a b * R i b := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, Xof, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [e, Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  have hu : |u (i, a)| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u (i, a)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hR i b)
  calc |u (i, a)| * |M a b| * |R i b| ≤ ‖u‖ * |M a b| * B :=
        mul_le_mul (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) (hR i b) (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    _ = B * |M a b| * ‖u‖ := by ring

lemma Xof_sub (u v : Fin p × Fin k → ℝ) : Xof (u - v) = Xof u - Xof v := by ext i j; simp [Xof]

/-- The leaf of `G_p` is Lipschitz in the marks. -/
lemma lipB_GpLeaf (q : ℕ → KM k) :
    ∃ K, 0 ≤ K ∧ LipB (r := r) K (lfE (stiefM p (1 : KM k)) fun ω R => trace ((wF q ω)ᵀ * R)) := by
  set M : Fin (r + 1) → KM k := fun l => msq (q l - prevM q l)
  set K := ∑ l : Fin (r + 1), ∑ i : Fin p, ∑ a : Fin k, ∑ b : Fin k, √(p : ℝ) * |M l a b|
  have hK : 0 ≤ K := by positivity
  have hw : ∀ ω : Branch (Fin p × Fin k → ℝ) r, wF q ω = ∑ l, Xof (ω l) * M l := fun ω => rfl
  have hlin : ∀ (ω ω' : Branch (Fin p × Fin k → ℝ) r) (R : Mat p k),
      trace ((wF q ω)ᵀ * R) - trace ((wF q ω')ᵀ * R) = ∑ l, trace ((Xof (ω l - ω' l) * M l)ᵀ * R) := by
    intro ω ω' R
    rw [hw, hw, ← trace_sub, ← Matrix.sub_mul, ← transpose_sub, ← Finset.sum_sub_distrib]
    simp only [Xof_sub, Matrix.sub_mul, transpose_sum]
    rw [Matrix.sum_mul, trace_sum]
  have hbd : ∀ (ω ω' : Branch (Fin p × Fin k → ℝ) r) (R : Mat p k), (∀ i j, |R i j| ≤ √(p : ℝ)) →
      trace ((wF q ω)ᵀ * R) ≤ trace ((wF q ω')ᵀ * R) + K * ∑ l, ‖ω l - ω' l‖ := by
    intro ω ω' R hR
    have h1 := hlin ω ω' R
    have h2 : ∑ l, trace ((Xof (ω l - ω' l) * M l)ᵀ * R) ≤ K * ∑ l, ‖ω l - ω' l‖ := by
      refine (Finset.sum_le_sum fun l _ => (le_abs_self _).trans (trace_Xof_le _ (M l) R hR)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Finset.single_le_sum (f := fun l : Fin (r + 1) => ∑ i : Fin p, ∑ a : Fin k, ∑ b : Fin k,
        √(p : ℝ) * |M l a b|) (fun _ _ => by positivity) (Finset.mem_univ l)
    linarith
  refine ⟨K, hK, lfE_lip (IsProbabilityMeasure.ne_zero _) (fun ω => ?_) (stiefM_one_bdd.mono fun R hR =>
    fun ω ω' => hbd ω ω' R hR)⟩
  have hc : Continuous fun R : Mat p k => Real.exp (trace ((wF q ω)ᵀ * R)) := by fun_prop
  refine (integrable_const (Real.exp (K * ∑ l, ‖ω l - 0‖))).mono' hc.aestronglyMeasurable
    (stiefM_one_bdd.mono fun R hR => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  have h0 : trace ((wF q (0 : Branch (Fin p × Fin k → ℝ) r))ᵀ * R) = 0 := by
    have : Xof (0 : Fin p × Fin k → ℝ) = 0 := by ext; simp [Xof]
    simp [wF, this]
  have := hbd ω 0 R hR
  rw [h0, zero_add] at this
  exact this.trans_eq (by simp)

lemma expMom_gPK (p k : ℕ) : ExpMom (gPK p k) where
  prob _ := inferInstance
  exp _ c := by
    refine (integrable_exp_sum_abs (ι := Fin p × Fin k) |c|).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)))
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i =>
      Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (mem_univ i)

/-! ### The marks: one block, rotated -/

lemma map_blk : (gam n p k).map (fun z (e : Fin p × Fin k) => z (Sum.inr (Sum.inl e))) =
    gaussV (E := Fin p × Fin k) 1 := by
  have h1 := (measurePreserving_sumPiEquivProdPi (X := fun _ : Noise n p k => ℝ)
    (fun _ => ProbabilityTheory.gaussianReal 0 1)).map_eq
  have e1 : (fun z : Noise n p k → ℝ => fun b => z (Sum.inr b)) =
      Prod.snd ∘ MeasurableEquiv.sumPiEquivProdPi (fun _ : Noise n p k => ℝ) := rfl
  have h2 : (gam n p k).map (fun z : Noise n p k → ℝ => fun b => z (Sum.inr b)) =
      gaussV (E := (Fin p × Fin k) ⊕ (Fin n × Fin k)) 1 := by
    rw [e1, ← Measure.map_map measurable_snd (MeasurableEquiv.measurable _), h1, Measure.map_snd_prod]
    simp
  have h3 := (measurePreserving_sumPiEquivProdPi (X := fun _ : (Fin p × Fin k) ⊕ (Fin n × Fin k) => ℝ)
    (fun _ => ProbabilityTheory.gaussianReal 0 1)).map_eq
  have e2 : (fun w : (Fin p × Fin k) ⊕ (Fin n × Fin k) → ℝ => fun e => w (Sum.inl e)) =
      Prod.fst ∘ MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin p × Fin k) ⊕ (Fin n × Fin k) => ℝ) := rfl
  have h4 : (gaussV (E := (Fin p × Fin k) ⊕ (Fin n × Fin k)) 1).map
      (fun w : (Fin p × Fin k) ⊕ (Fin n × Fin k) → ℝ => fun e => w (Sum.inl e)) = gaussV (E := Fin p × Fin k) 1 := by
    rw [e2, ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _), h3, Measure.map_fst_prod]
    simp
  have hm1 : Measurable fun z : Noise n p k → ℝ => fun b => z (Sum.inr b) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hm2 : Measurable fun w : (Fin p × Fin k) ⊕ (Fin n × Fin k) → ℝ => fun e => w (Sum.inl e) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have e3 : (fun z (e : Fin p × Fin k) => z (Sum.inr (Sum.inl e))) =
      (fun w : (Fin p × Fin k) ⊕ (Fin n × Fin k) → ℝ => fun e => w (Sum.inl e)) ∘
        fun z : Noise n p k → ℝ => fun b => z (Sum.inr b) := rfl
  rw [e3, ← Measure.map_map hm2 hm1, h2, h4]

/-- The rotated block of the marks is again standard Gaussian. -/
lemma map_blkO {O : KM k} (hO : Oᵀ * O = 1) :
    (gam n p k).map (fun z (e : Fin p × Fin k) => (gc z * O) e.1 e.2) = gaussV (E := Fin p × Fin k) 1 := by
  have hm1 : Measurable fun z : Noise n p k → ℝ => fun (e : Fin p × Fin k) => z (Sum.inr (Sum.inl e)) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hT : Measurable fun y : Fin p × Fin k → ℝ => rmulT (p := p) O *ᵥ y :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have e : (fun z (e : Fin p × Fin k) => (gc z * O) e.1 e.2) =
      (fun y => rmulT (p := p) O *ᵥ y) ∘ fun z : Noise n p k → ℝ => fun e => z (Sum.inr (Sum.inl e)) := by
    funext z e
    have := congrFun (congrFun (Xof_rmulT (p := p) O (fun e => z (Sum.inr (Sum.inl e)))) e.1) e.2
    simp only [Xof, Matrix.of_apply] at this
    simp only [Function.comp_apply, ← this, gc, Xof]
  rw [e, ← Measure.map_map hT hm1, map_blk, gaussV_map_lin _ (rmulT_orth hO)]

/-! ### The identity -/

/-- `q_l = s Q^{1/2} A_l Q^{1/2}`. -/
def qS (s : ℝ) (Q : KM k) (A : ℕ → KM k) : ℕ → KM k := fun l => s • (msq Q * A l * msq Q)

lemma qS_incr (s : ℝ) (Q : KM k) (A : ℕ → KM k) (l : ℕ) :
    (fun l => (2 : ℝ) • qS s Q A l) l - prevM (fun l => (2 : ℝ) • qS s Q A l) l =
      (2 * s) • (msq Q * (A l - prevM A l) * msq Q) := by
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; simp [prevM, qS, smul_smul]
  · simp only [prevM, h.ne', if_false, qS, smul_smul, Matrix.mul_sub, Matrix.sub_mul, smul_sub]

lemma msq_incr_gram {Q D : KM k} (hQ : Q.PosSemidef) (hD : D.PosSemidef) (c : ℝ) :
    (c • (msq D * msq Q))ᵀ * (c • (msq D * msq Q)) = (msq ((c ^ 2) • (msq Q * D * msq Q)))ᵀ *
      msq ((c ^ 2) • (msq Q * D * msq Q)) := by
  have hS : ((c ^ 2) • (msq Q * D * msq Q)).PosSemidef := by
    have := hD.mul_mul_conjTranspose_same (msq Q)
    rw [conjTranspose_eq_transpose_of_trivial, msq_symm] at this
    exact this.smul (sq_nonneg c)
  rw [msq_symm, msq_mul_self hS, transpose_smul, transpose_mul, msq_symm, msq_symm, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← _root_.sq]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (msq D), msq_mul_self hD, ← Matrix.mul_assoc]

/-- **The outer term on the Stiefel set**: the cascade of `𝖳_out` is that of `G_p` at `q_l = (λ²(n/p)/2) Q^{1/2}A_lQ^{1/2}`. -/
theorem casc_stief {lam : ℝ} {A : ℕ → KM k} (hA : MonoT r A) {Q : KM k} (hQ : Q.PosSemidef) :
    casc (r := r) (mkL n p k) (lfE (stiefM p Q) fun ω R => -lam * (√((n : ℝ) / p) * trace ((gF A ω)ᵀ * R))) =
      casc (r := r) (gPK p k) (lfE (stiefM p (1 : KM k)) fun ω R =>
        trace ((wF (fun l => (2 : ℝ) • qS (lam ^ 2 * ((n : ℝ) / p) / 2) Q A l) ω)ᵀ * R)) := by
  classical
  set c : ℝ := -lam * √((n : ℝ) / p)
  have hc2 : c ^ 2 = 2 * (lam ^ 2 * ((n : ℝ) / p) / 2) := by
    simp only [c]; rw [mul_pow, neg_sq, Real.sq_sqrt (by positivity)]; ring
  set q2 : ℕ → KM k := fun l => (2 : ℝ) • qS (lam ^ 2 * ((n : ℝ) / p) / 2) Q A l
  have hD : ∀ l : ℕ, l ≤ r → (A l - prevM A l).PosSemidef := fun l hl => by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; simpa [prevM] using hA.zero
    · have := hA.step (l - 1) (by omega)
      rw [show l - 1 + 1 = l by omega] at this
      simpa [prevM, h.ne'] using this
  have hO : ∀ l : ℕ, ∃ O : KM k, Oᵀ * O = 1 ∧ (l ≤ r → O * msq (q2 l - prevM q2 l) =
      c • (msq (A l - prevM A l) * msq Q)) := fun l => by
    by_cases hl : l ≤ r
    · have hg := msq_incr_gram hQ (hD l hl) c
      obtain ⟨O, hOm, hOe⟩ := exists_orth_of_gram hg.symm
      have hO2 : Oᵀ * O = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff' _ _).1 hOm
      refine ⟨O, hO2, fun _ => ?_⟩
      rw [show q2 l - prevM q2 l = (c ^ 2) • (msq Q * (A l - prevM A l) * msq Q) by rw [hc2]; exact qS_incr _ _ _ l]
      exact hOe
    · exact ⟨1, by simp, fun h => absurd h hl⟩
  choose O hOo hOe using hO
  set φ : ℕ → (Noise n p k → ℝ) → (Fin p × Fin k → ℝ) := fun l z e => (gc z * O l) e.1 e.2
  have hφm : ∀ l, Measurable (φ l) := fun l => by
    have := map_blkO (n := n) (p := p) (hOo l)
    refine measurable_pi_iff.2 fun e => ?_
    simp only [φ, gc, Matrix.mul_apply, Xof, Matrix.of_apply]
    exact Finset.measurable_sum _ fun b _ => (measurable_pi_apply _).mul_const _
  have hφmap : ∀ l, (mkL n p k l).map (φ l) = gPK p k l := fun l => map_blkO (hOo l)
  have hXφ : ∀ l z, Xof (φ l z) = gc z * O l := fun l z => by ext i a; rfl
  obtain ⟨K, hK, hL⟩ := lipB_GpLeaf (r := r) (p := p) q2
  have hw : ∀ ω : Branch (Noise n p k → ℝ) r, wF q2 (fun i => φ i (ω i)) = c • (gF A ω * msq Q) := fun ω => by
    simp only [wF, gF, hXφ, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_assoc, hOe l (by omega), Matrix.mul_smul, Matrix.mul_assoc]
  have hleaf : lfE (r := r) (stiefM p Q) (fun ω R => -lam * (√((n : ℝ) / p) * trace ((gF A ω)ᵀ * R))) =
      fun ω => lfE (r := r) (stiefM p (1 : KM k)) (fun ω R => trace ((wF q2 ω)ᵀ * R)) fun i => φ i (ω i) := by
    funext ω
    simp only [lfE]
    congr 1
    have hm : Measurable fun R : Mat p k => R * msq Q := (continuous_id.matrix_mul continuous_const).measurable
    have hcont : Continuous fun R : Mat p k => Real.exp (-lam * (√((n : ℝ) / p) * trace ((gF A ω)ᵀ * R))) := by
      fun_prop
    rw [stiefM_map_msq Q, integral_map hm.aemeasurable hcont.aestronglyMeasurable]
    congr 1
    funext R
    rw [hw ω]
    congr 1
    rw [transpose_smul, transpose_mul, msq_symm, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc,
      trace_mul_comm (msq Q), Matrix.mul_assoc]
    ring
  rw [hleaf]
  exact casc_mapL (expMom_mkL n p k).prob (expMom_gPK p k) hφm hφmap hK hL

end GaussianComparison.Cascade
