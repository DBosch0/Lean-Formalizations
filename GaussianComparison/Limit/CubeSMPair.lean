/-
Paper III, `prop:cubesm`, Steps 4–6 at finite size: the probability that two sign vectors both satisfy the
restricted event and that the Gram matrix of the two block sums lies in a given cell.
-/
import GaussianComparison.Limit.CubeSMPhi

open Finset Real MeasureTheory Matrix Filter Topology Set ProbabilityTheory
open GaussianComparison.Static

noncomputable section

namespace GaussianComparison.Limit

namespace CubeSM

variable {n p : ℕ}

local notation "γG" => gaussV (E := Fin n × Fin p) 1

/-! ### Two copies along a projection of the columns -/

/-- `G ↦ GP`. -/
def pr (P : Matrix (Fin p) (Fin p) ℝ) (G : Fin n × Fin p → ℝ) : Fin n × Fin p → ℝ := fun x => ∑ k, P x.2 k * G (x.1, k)

def TP (P : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin n × Fin p) ((Fin n × Fin p) ⊕ (Fin n × Fin p)) ℝ := fun x z =>
  match z with
  | Sum.inl y => if x.1 = y.1 then P x.2 y.2 else 0
  | Sum.inr y => if x.1 = y.1 then (1 - P) x.2 y.2 else 0

lemma TP_orth {P : Matrix (Fin p) (Fin p) ℝ} (hs : Pᵀ = P) (hi : P * P = P) : TP (n := n) P * (TP (n := n) P)ᵀ = 1 := by
  have h1 : P * Pᵀ + (1 - P) * (1 - P)ᵀ = 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hs, hi, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hi]
    simp
  ext x x'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, TP]
  rw [sum_ite_mul_ite x.1 x'.1 (P x.2) (P x'.2), sum_ite_mul_ite x.1 x'.1 ((1 - P) x.2) ((1 - P) x'.2), Matrix.one_apply]
  have h2 := congrFun (congrFun h1 x.2) x'.2
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h2
  by_cases h : x.1 = x'.1
  · rw [if_pos h, if_pos h]
    refine h2.trans ?_
    have : (x.2 = x'.2) ↔ x = x' := ⟨fun e => Prod.ext h e, fun e => e ▸ rfl⟩
    simp only [this]
  · rw [if_neg h, if_neg h, if_neg fun e : x = x' => h (congrArg Prod.fst e), add_zero]

/-- `(G, G') ↦ GP + G'(1 − P)`. -/
def tc (P : Matrix (Fin p) (Fin p) ℝ) (z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ)) : Fin n × Fin p → ℝ :=
  fun x => pr P z.1 x + (z.2 x - pr P z.2 x)

lemma mp_tc {P : Matrix (Fin p) (Fin p) ℝ} (hs : Pᵀ = P) (hi : P * P = P) :
    MeasurePreserving (tc (n := n) P) ((γG).prod (γG)) (γG) := by
  have h := (measurePreserving_lin (TP (n := n) P) (TP_orth hs hi)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : (Fin n × Fin p) ⊕ (Fin n × Fin p) => gaussianReal 0 1))
  have e : tc (n := n) P = (fun g => TP (n := n) P *ᵥ g) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin n × Fin p) ⊕ (Fin n × Fin p) => ℝ)).symm := by
    funext z x
    simp only [Function.comp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, TP, tc, pr]
    have h1 : ∀ y : Fin n × Fin p, (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (Fin n × Fin p) ⊕ (Fin n × Fin p) => ℝ)).symm z (Sum.inl y) = z.1 y := fun y => rfl
    have h2 : ∀ y : Fin n × Fin p, (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (Fin n × Fin p) ⊕ (Fin n × Fin p) => ℝ)).symm z (Sum.inr y) = z.2 y := fun y => rfl
    simp only [h1, h2, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single x.1, Finset.sum_eq_single x.1]
    · simp only [ite_true, Matrix.sub_apply, Matrix.one_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ]
    all_goals first
      | (intro b _ hb; simp [Ne.symm hb])
      | simp
  rw [e]; exact h

lemma pr_pr {P : Matrix (Fin p) (Fin p) ℝ} (hi : P * P = P) (G : Fin n × Fin p → ℝ) : pr P (pr P G) = pr P G := by
  funext x
  simp only [pr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← Matrix.mul_apply, hi]

lemma pr_add (P : Matrix (Fin p) (Fin p) ℝ) (G H : Fin n × Fin p → ℝ) : pr P (fun x => G x + H x) = fun x => pr P G x + pr P H x := by
  funext x; simp only [pr, mul_add, Finset.sum_add_distrib]

lemma pr_sub (P : Matrix (Fin p) (Fin p) ℝ) (G H : Fin n × Fin p → ℝ) : pr P (fun x => G x - H x) = fun x => pr P G x - pr P H x := by
  funext x; simp only [pr, mul_sub, Finset.sum_sub_distrib]

lemma pr_tc {P : Matrix (Fin p) (Fin p) ℝ} (hi : P * P = P) (z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ)) :
    pr P (tc P z) = pr P z.1 := by
  have h : tc P z = fun x => pr P z.1 x + (fun x => z.2 x - pr P z.2 x) x := rfl
  rw [h, pr_add, pr_sub, pr_pr hi, pr_pr hi]; funext x; simp

lemma measurable_pr (P : Matrix (Fin p) (Fin p) ℝ) : Measurable (pr (n := n) P) := by
  refine measurable_pi_iff.2 fun x => ?_
  simp only [pr]; fun_prop

/-- `GP` and `G(1 − P)` are independent. -/
lemma indep_pr {P : Matrix (Fin p) (Fin p) ℝ} (hs : Pᵀ = P) (hi : P * P = P) {B C : Set (Fin n × Fin p → ℝ)}
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (γG).real {G | pr P G ∈ B ∧ (fun x => G x - pr P G x) ∈ C} =
      (γG).real {G | pr P G ∈ B} * (γG).real {G | (fun x => G x - pr P G x) ∈ C} := by
  have hm := measurable_pr (n := n) P
  have hm2 : Measurable fun G : Fin n × Fin p → ℝ => fun x => G x - pr P G x := measurable_id.sub hm
  have h1 : MeasurableSet {G : Fin n × Fin p → ℝ | pr P G ∈ B ∧ (fun x => G x - pr P G x) ∈ C} := (hm hB).inter (hm2 hC)
  rw [← (mp_tc (n := n) hs hi).measureReal_preimage h1.nullMeasurableSet]
  have e : tc (n := n) P ⁻¹' {G | pr P G ∈ B ∧ (fun x => G x - pr P G x) ∈ C} =
      {G | pr P G ∈ B} ×ˢ {G | (fun x => G x - pr P G x) ∈ C} := by
    ext z
    have h2 : (fun x => tc P z x - pr P z.1 x) = fun x => z.2 x - pr P z.2 x := by
      funext x; simp [tc]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, pr_tc hi, h2]
  rw [e, measureReal_prod_prod]

/-! ### Independent columns -/

lemma mp_cols : MeasurePreserving (fun (G : Fin n × Fin p → ℝ) (j : Fin p) (i : Fin n) => G (i, j)) γG
    (Measure.pi fun _ : Fin p => gaussV (E := Fin n) 1) := by
  let e : (Fin p → Fin n → ℝ) ≃ᵐ (Fin n × Fin p → ℝ) :=
    { toFun := fun H x => H x.2 x.1
      invFun := fun G j i => G (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_iff.2 fun x => (measurable_pi_apply x.1).comp (measurable_pi_apply x.2)
      measurable_invFun := measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i => measurable_pi_apply (i, j) }
  have h : MeasurePreserving e (Measure.pi fun _ : Fin p => gaussV (E := Fin n) 1) γG := by
    refine ⟨e.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have h1 : e ⁻¹' (Set.univ.pi s) = Set.univ.pi fun j => Set.univ.pi fun i => s (i, j) := by
      ext H
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h j i => h (i, j), fun h x => h x.2 x.1⟩
    rw [h1, Measure.pi_pi]
    have h2 : ∀ j, gaussV (E := Fin n) 1 (Set.univ.pi fun i => s (i, j)) = ∏ i, gaussianReal 0 1 (s (i, j)) := fun j => Measure.pi_pi _ _
    simp_rw [h2]
    rw [Fintype.prod_prod_type, Finset.prod_comm]
  exact h.symm

lemma integral_cols (F : Fin p → (Fin n → ℝ) → ℝ) :
    ∫ G, ∏ j, F j (fun i => G (i, j)) ∂γG = ∏ j, ∫ x, F j x ∂gaussV (E := Fin n) 1 := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin p => gaussV (E := Fin n) 1) F
  rw [← h, ← (mp_cols (n := n) (p := p)).map_eq]
  let e : (Fin n × Fin p → ℝ) ≃ᵐ (Fin p → Fin n → ℝ) :=
    { toFun := fun G j i => G (i, j)
      invFun := fun H x => H x.2 x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i => measurable_pi_apply (i, j)
      measurable_invFun := measurable_pi_iff.2 fun x => (measurable_pi_apply x.1).comp (measurable_pi_apply x.2) }
  exact (e.measurableEmbedding.integral_map (μ := γG) (fun H : Fin p → Fin n → ℝ => ∏ j, F j (H j))).symm

lemma integrable_cols {F : Fin p → (Fin n → ℝ) → ℝ} (hF : ∀ j, Integrable (F j) (gaussV (E := Fin n) 1)) :
    Integrable (fun G : Fin n × Fin p → ℝ => ∏ j, F j fun i => G (i, j)) γG :=
  (mp_cols (n := n) (p := p)).integrable_comp_of_integrable
    (Integrable.fintype_prod (μ := fun _ : Fin p => gaussV (E := Fin n) 1) (f := F) hF)

/-- The law of two linear forms. -/
lemma integral_two_forms (a b : Fin n → ℝ) (l c : Fin 2 → ℝ) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![∑ i, a i ^ 2, ∑ i, a i * b i; ∑ i, a i * b i, ∑ i, b i ^ 2]
    S.PosSemidef ∧ Integrable (fun x => (orth c).indicator (fun g => exp (l ⬝ᵥ g)) ![∑ i, a i * x i, ∑ i, b i * x i]) (gaussV (E := Fin n) 1) ∧
    ∫ x, (orth c).indicator (fun g => exp (l ⬝ᵥ g)) ![∑ i, a i * x i, ∑ i, b i * x i] ∂gaussV (E := Fin n) 1 = phi S l c := by
  intro S
  let A : Matrix (Fin 2) (Fin n) ℝ := Matrix.of ![a, b]
  have hA : A * Aᵀ = S := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [A, S, pow_two, mul_comm]
  have hS : S.PosSemidef := by
    rw [← hA]; have := Matrix.posSemidef_self_mul_conjTranspose A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hv : ∀ x : Fin n → ℝ, A *ᵥ x = ![∑ i, a i * x i, ∑ i, b i * x i] := fun x => by
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
  have hm := measurable_mulVec2 A
  have hlaw := gaussCov_eq_map_of_mul_transpose hS A hA
  refine ⟨hS, ?_, ?_⟩
  · have h := integrable_phi hS l c
    rw [← hlaw] at h
    have h2 := h.comp_measurable hm
    refine h2.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp, hv]
  · rw [phi, ← hlaw, integral_map hm.aemeasurable (measurable_phi_int l c).aestronglyMeasurable]
    simp only [hv]

/-- Chebyshev for a linear form. -/
lemma lin_cheb {E : Type*} [Fintype E] [DecidableEq E] (c : E → ℝ) {η : ℝ} (hη : 0 < η) :
    (gaussV (E := E) 1).real {x | η < |∑ e, c e * x e|} ≤ (∑ e, c e ^ 2) / η ^ 2 := by
  have hLp : ∀ e, MemLp (fun x : ℝ => c e * x) 2 (gaussianReal 0 1) := fun e => (memLp_id_gaussianReal 2).const_mul (c e)
  have hvar : Var[fun x : E → ℝ => ∑ e, c e * x e; gaussV (E := E) 1] = ∑ e, c e ^ 2 := by
    have h := variance_sum_pi (μ := fun _ : E => gaussianReal 0 1) (X := fun e x => c e * x) hLp
    have h2 : (∑ e : E, fun ω : E → ℝ => c e * ω e) = fun x => ∑ e, c e * x e := by funext x; simp
    rw [h2] at h
    refine h.trans (Finset.sum_congr rfl fun e _ => ?_)
    rw [variance_const_mul]
    have := variance_id_gaussianReal (μ := 0) (v := 1)
    have h3 : Var[fun x : ℝ => x; gaussianReal 0 1] = 1 := by simpa using this
    rw [h3, mul_one]
  have hmean : ∫ x, ∑ e, c e * x e ∂gaussV (E := E) 1 = 0 := by
    rw [integral_finsetSum _ fun e _ => ?_]
    · refine Finset.sum_eq_zero fun e _ => ?_
      rw [integral_const_mul]
      have h := (measurePreserving_eval (fun _ : E => gaussianReal 0 1) e)
      have h2 := integral_map (μ := gaussV (E := E) 1) h.measurable.aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
      have h3 : ∫ x, x ∂(gaussV (E := E) 1).map (Function.eval e) = 0 := by
        have h4 : (gaussV (E := E) 1).map (Function.eval e) = gaussianReal 0 1 := h.map_eq
        rw [h4]; exact integral_id_gaussianReal
      rw [h3] at h2
      have h5 : ∫ x : E → ℝ, x e ∂gaussV (E := E) 1 = 0 := h2.symm
      rw [h5, mul_zero]
    · exact ((measurePreserving_eval (fun _ : E => gaussianReal 0 1) e).integrable_comp_of_integrable
        ((hLp e).integrable (by norm_num)))
  have hL : MemLp (fun x : E → ℝ => ∑ e, c e * x e) 2 (gaussV (E := E) 1) :=
    memLp_finsetSum _ fun e _ => (hLp e).comp_measurePreserving (measurePreserving_eval (fun _ : E => gaussianReal 0 1) e)
  have h1 := meas_ge_le_variance_div_sq hL hη
  rw [hvar, hmean] at h1
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    ((measure_mono fun x hx => ?_).trans h1)
  have hx' : η < |∑ e, c e * x e| := hx
  change η ≤ |∑ e, c e * x e - 0|
  rw [sub_zero]; exact hx'.le

/-! ### The blocks of a sign vector -/

/-- The size of the block of `j`. -/
def bl (σ : Fin p → ℝ) (j : Fin p) : ℝ := ∑ k, if σ j = σ k then 1 else 0

/-- The projection on block-constant vectors. -/
def Pb (σ : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ := fun j k => if σ j = σ k then (bl σ j)⁻¹ else 0

lemma bl_pos (σ : Fin p → ℝ) (j : Fin p) : 0 < bl σ j :=
  lt_of_lt_of_le (by simp : (0 : ℝ) < if σ j = σ j then 1 else 0)
    (Finset.single_le_sum (f := fun k => if σ j = σ k then (1 : ℝ) else 0) (fun k _ => by positivity) (Finset.mem_univ j))

lemma bl_congr {σ : Fin p → ℝ} {j k : Fin p} (h : σ j = σ k) : bl σ j = bl σ k := by simp only [bl, h]

lemma Pb_symm (σ : Fin p → ℝ) : (Pb σ)ᵀ = Pb σ := by
  ext j k
  simp only [Matrix.transpose_apply, Pb]
  by_cases h : σ j = σ k
  · rw [if_pos h, if_pos h.symm, bl_congr h]
  · rw [if_neg h, if_neg fun e => h e.symm]

/-- `P` fixes block-constant vectors. -/
lemma Pb_fix (σ : Fin p → ℝ) (f : Fin p → ℝ) (hf : ∀ j k, σ j = σ k → f j = f k) (j : Fin p) : ∑ k, Pb σ j k * f k = f j := by
  have h : ∀ k, Pb σ j k * f k = (if σ j = σ k then 1 else 0) * ((bl σ j)⁻¹ * f j) := fun k => by
    simp only [Pb]; by_cases h : σ j = σ k
    · rw [if_pos h, if_pos h, hf j k h, one_mul]
    · rw [if_neg h, if_neg h, zero_mul, zero_mul]
  simp_rw [h]
  rw [← Finset.sum_mul]
  change bl σ j * _ = _
  rw [← mul_assoc, mul_inv_cancel₀ (bl_pos σ j).ne', one_mul]

lemma Pb_idem (σ : Fin p → ℝ) : Pb σ * Pb σ = Pb σ := by
  ext j k
  rw [Matrix.mul_apply]
  refine Pb_fix σ (fun l => Pb σ l k) (fun a b hab => ?_) j
  simp only [Pb, hab, bl_congr hab]

/-- Sums against block-constant vectors are preserved by the projection. -/
lemma sum_pr (σ : Fin p → ℝ) (f : Fin p → ℝ) (hf : ∀ j k, σ j = σ k → f j = f k) (G : Fin n × Fin p → ℝ) (i : Fin n) :
    ∑ j, pr (Pb σ) G (i, j) * f j = ∑ j, G (i, j) * f j := by
  simp only [pr, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := Pb_fix σ f hf k
  have h2 : ∀ j, Pb σ j k = Pb σ k j := fun j => congrFun (congrFun (Pb_symm σ) k) j
  simp_rw [h2]
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### The field events, given the block sums -/

/-- `(Xσ)_i √p`. -/
def vv (G : Fin n × Fin p → ℝ) (f : Fin p → ℝ) (i : Fin n) : ℝ := ∑ k, G (i, k) * f k

/-- The linear forms `(Z_j·v, σ_j Z_j·v')`, normalised by `1/p`. -/
def zt (σ : Fin p → ℝ) (v v' : Fin n → ℝ) (G' : Fin n × Fin p → ℝ) (j : Fin p) : Fin 2 → ℝ :=
  ![∑ i, v i / p * G' (i, j), ∑ i, σ j * v' i / p * G' (i, j)]

lemma zt_block (σ : Fin p → ℝ) (v v' : Fin n → ℝ) (G' : Fin n × Fin p → ℝ) (j : Fin p) (t : Fin 2) :
    zt σ v v' (pr (Pb σ) G') j t = ∑ k, Pb σ j k * zt σ v v' G' k t := by
  fin_cases t
  · simp only [zt, pr, Finset.mul_sum, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  · simp only [zt, pr, Finset.mul_sum, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Pb]
    by_cases h : σ j = σ k
    · rw [if_pos h, h]; ring
    · rw [if_neg h]; ring

/-- The covariance of the linear forms. -/
def Sz (p : ℕ) (e : ℝ) (v v' : Fin n → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(∑ i, v i ^ 2) / p ^ 2, e * (∑ i, v i * v' i) / p ^ 2; e * (∑ i, v i * v' i) / p ^ 2, (∑ i, v' i ^ 2) / p ^ 2]

set_option maxHeartbeats 1600000 in
/-- **The field events, given the block sums.** -/
lemma field_bound {σ : Fin p → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {jA jD : Fin p} (hA : σ jA = 1) (hD : σ jD = -1)
    (v v' : Fin n → ℝ) (l τ : Fin p → Fin 2 → ℝ) (hl : ∀ j k, σ j = σ k → l j = l k) {η : ℝ} (hη : 0 < η)
    (hch : ∀ j, 8 * (∑ i, v i ^ 2) / (bl σ j * p ^ 2) ≤ η ^ 2 ∧ 8 * (∑ i, v' i ^ 2) / (bl σ j * p ^ 2) ≤ η ^ 2) :
    (γG).real {G' | ∀ j t, zt σ v v' G' j t - ∑ k, Pb σ j k * zt σ v v' G' k t ≤ τ j t} ≤
      2 * ∏ j, (exp (η * (|l j 0| + |l j 1|)) * phi (Sz p (σ j) v v') (l j) fun t => τ j t + η) := by
  set P := Pb σ with hP
  have hztm : ∀ j t, Measurable fun G' : Fin n × Fin p → ℝ => zt σ v v' G' j t := fun j t => by
    fin_cases t
    · simp only [zt, Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
    · simp only [zt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
  have hztsub : ∀ G' j t, zt σ v v' (fun x => G' x - pr P G' x) j t = zt σ v v' G' j t - ∑ k, P j k * zt σ v v' G' k t := fun G' j t => by
    rw [← zt_block]
    fin_cases t
    · simp only [zt, Fin.zero_eta, Matrix.cons_val_zero, mul_sub, Finset.sum_sub_distrib]; rfl
    · simp only [zt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_sub, Finset.sum_sub_distrib]; rfl
  set C : Set (Fin n × Fin p → ℝ) := {H | ∀ j t, zt σ v v' H j t ≤ τ j t} with hC
  set B : Set (Fin n × Fin p → ℝ) := {H | ∀ j t, |zt σ v v' H j t| ≤ η} with hB
  have hCm : MeasurableSet C := by
    rw [hC]; simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun t => measurableSet_le (hztm j t) measurable_const
  have hBm : MeasurableSet B := by
    rw [hB]; simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun t => measurableSet_le (hztm j t).abs measurable_const
  have hset : {G' : Fin n × Fin p → ℝ | ∀ j t, zt σ v v' G' j t - ∑ k, P j k * zt σ v v' G' k t ≤ τ j t} =
      {G' | (fun x => G' x - pr P G' x) ∈ C} := by
    ext G'; simp only [hC, Set.mem_ofPred_eq, hztsub]
  -- the block means are small
  have hsum : ∀ (w : Fin n → ℝ) (j : Fin p), (∑ x : Fin n × Fin p, (P j x.2 * (w x.1 / p)) ^ 2) = (∑ i, w i ^ 2) / (bl σ j * p ^ 2) := fun w j => by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow]
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
    have h1 : ∑ k, P j k ^ 2 = (bl σ j)⁻¹ := by
      have h2 : ∑ k, P j k ^ 2 = (P * P) j j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_two]; congr 1; exact congrFun (congrFun (Pb_symm σ).symm j) k
      rw [h2, hP, Pb_idem]; simp [Pb]
    rw [h1]
    simp_rw [div_pow]
    rw [← Finset.sum_div]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hchb : ∀ j t, (γG).real {G' | η < |zt σ v v' (pr P G') j t|} ≤ 1 / 8 := fun j t => by
    have key : ∀ w : Fin n → ℝ, 8 * (∑ i, w i ^ 2) / (bl σ j * p ^ 2) ≤ η ^ 2 →
        (γG).real {G' | η < |∑ x : Fin n × Fin p, P j x.2 * (w x.1 / p) * G' x|} ≤ 1 / 8 := fun w hw => by
      refine (lin_cheb _ hη).trans ?_
      rw [hsum, div_le_iff₀ (by positivity)]
      rw [mul_div_assoc] at hw; linarith
    have e : ∀ G', zt σ v v' (pr P G') j t = ∑ x : Fin n × Fin p, P j x.2 * ((![v, fun i => σ j * v' i] t) x.1 / p) * G' x := fun G' => by
      rw [Fintype.sum_prod_type]
      fin_cases t
      · simp only [zt, pr, Fin.zero_eta, Matrix.cons_val_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      · simp only [zt, pr, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [e]
    refine key _ ?_
    fin_cases t
    · exact (hch j).1
    · have h2 : ∀ i, (σ j * v' i) ^ 2 = v' i ^ 2 := fun i => by
        rcases hσ j with h | h <;> rw [h] <;> ring
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, h2]; exact (hch j).2
  have hBhalf : 1 / 2 ≤ (γG).real {G' | pr P G' ∈ B} := by
    have hBm' : MeasurableSet {G' : Fin n × Fin p → ℝ | pr P G' ∈ B} := (measurable_pr P) hBm
    have hzc : ∀ G' j k t, σ j = σ k → zt σ v v' (pr P G') j t = zt σ v v' (pr P G') k t := fun G' j k t h => by
      rw [zt_block, zt_block]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Pb, h, bl_congr h]
    have hsub : {G' : Fin n × Fin p → ℝ | pr P G' ∈ B}ᶜ ⊆ ({G' | η < |zt σ v v' (pr P G') jA 0|} ∪ {G' | η < |zt σ v v' (pr P G') jA 1|}) ∪
        ({G' | η < |zt σ v v' (pr P G') jD 0|} ∪ {G' | η < |zt σ v v' (pr P G') jD 1|}) := fun G' hG => by
      have hG' : ¬ ∀ j t, |zt σ v v' (pr P G') j t| ≤ η := hG
      push Not at hG'
      obtain ⟨j, t, hjt⟩ := hG'
      rcases hσ j with h | h
      · left; rw [hzc G' j jA t (h.trans hA.symm)] at hjt
        fin_cases t
        · left; exact hjt
        · right; exact hjt
      · right; rw [hzc G' j jD t (h.trans hD.symm)] at hjt
        fin_cases t
        · left; exact hjt
        · right; exact hjt
    have h1 := measureReal_mono (μ := γG) hsub (measure_ne_top _ _)
    have h2 := measureReal_union_le (μ := γG) ({G' | η < |zt σ v v' (pr P G') jA 0|} ∪ {G' | η < |zt σ v v' (pr P G') jA 1|})
      ({G' | η < |zt σ v v' (pr P G') jD 0|} ∪ {G' | η < |zt σ v v' (pr P G') jD 1|})
    have h3 := measureReal_union_le (μ := γG) {G' | η < |zt σ v v' (pr P G') jA 0|} {G' | η < |zt σ v v' (pr P G') jA 1|}
    have h4 := measureReal_union_le (μ := γG) {G' | η < |zt σ v v' (pr P G') jD 0|} {G' | η < |zt σ v v' (pr P G') jD 1|}
    rw [measureReal_compl hBm', probReal_univ] at h1
    linarith [hchb jA 0, hchb jA 1, hchb jD 0, hchb jD 1]
  have hind := indep_pr (n := n) (Pb_symm σ) (Pb_idem σ) hBm hCm
  rw [hset]
  have h5 : (γG).real {G' | (fun x => G' x - pr P G' x) ∈ C} ≤ 2 * (γG).real {G' | pr P G' ∈ B ∧ (fun x => G' x - pr P G' x) ∈ C} := by
    rw [hind]
    nlinarith [measureReal_nonneg (μ := γG) (s := {G' | (fun x => G' x - pr P G' x) ∈ C})]
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
  -- Markov's inequality
  set F : Fin p → (Fin n → ℝ) → ℝ := fun j x => exp (η * (|l j 0| + |l j 1|)) *
    (orth fun t => τ j t + η).indicator (fun g => exp (l j ⬝ᵥ g)) ![∑ i, v i / p * x i, ∑ i, σ j * v' i / p * x i] with hF
  have hcov : ∀ j, (!![∑ i, (v i / p) ^ 2, ∑ i, v i / p * (σ j * v' i / p); ∑ i, v i / p * (σ j * v' i / p),
      ∑ i, (σ j * v' i / p) ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) = Sz p (σ j) v v' := fun j => by
    have h2 : σ j ^ 2 = 1 := by rcases hσ j with h | h <;> rw [h] <;> norm_num
    have e1 : ∑ i, (v i / p) ^ 2 = (∑ i, v i ^ 2) / (p : ℝ) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => div_pow _ _ _
    have e2 : ∑ i, v i / p * (σ j * v' i / p) = σ j * (∑ i, v i * v' i) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, (σ j * v' i / p) ^ 2 = (∑ i, v' i ^ 2) / (p : ℝ) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [div_pow, mul_pow, h2, one_mul]
    rw [e1, e2, e3, Sz]
  have hFi : ∀ j, Integrable (F j) (gaussV (E := Fin n) 1) := fun j =>
    (integral_two_forms (fun i => v i / p) (fun i => σ j * v' i / p) (l j) fun t => τ j t + η).2.1.const_mul _
  have hFint : ∀ j, ∫ x, F j x ∂gaussV (E := Fin n) 1 = exp (η * (|l j 0| + |l j 1|)) * phi (Sz p (σ j) v v') (l j) fun t => τ j t + η := fun j => by
    rw [← hcov, ← (integral_two_forms (fun i => v i / p) (fun i => σ j * v' i / p) (l j) fun t => τ j t + η).2.2, ← integral_const_mul]
  simp_rw [← hFint]
  rw [← integral_cols]
  have hSm : MeasurableSet {G' : Fin n × Fin p → ℝ | pr P G' ∈ B ∧ (fun x => G' x - pr P G' x) ∈ C} :=
    ((measurable_pr P) hBm).inter ((measurable_id.sub (measurable_pr P)) hCm)
  rw [← mul_one ((γG).real _), ← smul_eq_mul, ← integral_indicator_const _ hSm]
  refine integral_mono ((integrable_const _).indicator hSm) (integrable_cols hFi) fun G' => ?_
  have hF0 : ∀ j x, 0 ≤ F j x := fun j x => mul_nonneg (exp_pos _).le (Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _)
  by_cases hG : G' ∈ {G' : Fin n × Fin p → ℝ | pr P G' ∈ B ∧ (fun x => G' x - pr P G' x) ∈ C}
  · rw [Set.indicator_of_mem hG]
    have hzB : ∀ j t, |∑ k, P j k * zt σ v v' G' k t| ≤ η := fun j t => by rw [← zt_block]; exact hG.1 j t
    have hmem : ∀ j, zt σ v v' G' j ∈ orth fun t => τ j t + η := fun j t => by
      have h1 := hG.2 j t
      rw [hztsub] at h1
      have h2 := (abs_le.1 (hzB j t)).2
      linarith
    have hFz : ∀ j, F j (fun i => G' (i, j)) = exp (η * (|l j 0| + |l j 1|) + l j ⬝ᵥ zt σ v v' G' j) := fun j => by
      simp only [hF]
      have : (![∑ i, v i / p * G' (i, j), ∑ i, σ j * v' i / p * G' (i, j)] : Fin 2 → ℝ) = zt σ v v' G' j := rfl
      rw [this, Set.indicator_of_mem (hmem j), exp_add]
    simp_rw [hFz]
    rw [← exp_sum]
    refine Real.one_le_exp ?_
    have h6 : ∑ j, l j ⬝ᵥ zt σ v v' G' j = ∑ j, l j ⬝ᵥ (fun t => ∑ k, P j k * zt σ v v' G' k t) := by
      simp only [dotProduct, Fin.sum_univ_two, Finset.sum_add_distrib]
      have h7 : ∀ t, ∑ j, l j t * ∑ k, P j k * zt σ v v' G' k t = ∑ j, l j t * zt σ v v' G' j t := fun t => by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h8 := Pb_fix σ (fun j => l j t) (fun a b hab => by simp only [hl a b hab]) k
        have h9 : ∀ j, P j k = P k j := fun j => congrFun (congrFun (Pb_symm σ) k) j
        simp_rw [h9]
        rw [← h8, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h7, h7]
    rw [Finset.sum_add_distrib, h6, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [dotProduct, Fin.sum_univ_two]
    have a0 : -(|l j 0| * η) ≤ l j 0 * ∑ k, P j k * zt σ v v' G' k 0 := by
      refine (neg_le_neg ?_).trans (neg_abs_le _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hzB j 0) (abs_nonneg _)
    have a1 : -(|l j 1| * η) ≤ l j 1 * ∑ k, P j k * zt σ v v' G' k 1 := by
      refine (neg_le_neg ?_).trans (neg_abs_le _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hzB j 1) (abs_nonneg _)
    linarith
  · rw [Set.indicator_of_notMem hG]; exact Finset.prod_nonneg fun j _ => hF0 j _

/-! ### The Gram matrix of the block sums -/

lemma integral_quad_lin {b : ℝ} (hb : 0 < b) (m : ℝ) :
    ∫ y, exp (-((b - 1) * y ^ 2) / 2 + m * y) ∂gaussianReal 0 1 = (√b)⁻¹ * exp (m ^ 2 / (2 * b)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ y : ℝ, gaussianPDFReal 0 1 y • exp (-((b - 1) * y ^ 2) / 2 + m * y) =
      (√(2 * π))⁻¹ * exp (m ^ 2 / (2 * b)) * exp (-(b / 2) * (y - m / b) ^ 2) := fun y => by
    rw [gaussianPDFReal, smul_eq_mul]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    congr 2
    field_simp; ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => exp (-(b / 2) * y ^ 2)) (m / b), integral_gaussian]
  have h1 : √(π / (b / 2)) = √(2 * π) * (√b)⁻¹ := by
    rw [show π / (b / 2) = 2 * π / b by field_simp, Real.sqrt_div (by positivity)]; rfl
  rw [h1]
  have : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

lemma integrable_quad_lin {b : ℝ} (hb : 0 < b) (m : ℝ) :
    Integrable (fun y => exp (-((b - 1) * y ^ 2) / 2 + m * y)) (gaussianReal 0 1) := by
  by_contra h
  have h1 := integral_undef h
  rw [integral_quad_lin hb] at h1
  exact (mul_pos (inv_pos.2 (Real.sqrt_pos.2 hb)) (exp_pos _)).ne' h1

/-- `exp(−½((a−1)x² + (b−1)y² + 2cxy))`. -/
def qf (a b c : ℝ) (z : Fin 2 → ℝ) : ℝ := exp (-((a - 1) * z 0 ^ 2 + (b - 1) * z 1 ^ 2 + 2 * c * (z 0 * z 1)) / 2)

lemma integral_qf {a b c : ℝ} (hb : 0 < b) (hd : 0 < a * b - c ^ 2) :
    Integrable (qf a b c) (gaussV (E := Fin 2) 1) ∧ ∫ z, qf a b c z ∂gaussV (E := Fin 2) 1 = (√(a * b - c ^ 2))⁻¹ := by
  have hmp := measurePreserving_finTwoArrow (gaussianReal 0 1)
  have hcomp : qf a b c = (fun x : ℝ × ℝ => exp (-((a - 1) * x.1 ^ 2 + (b - 1) * x.2 ^ 2 + 2 * c * (x.1 * x.2)) / 2)) ∘ MeasurableEquiv.finTwoArrow := by
    funext z; rfl
  have hm : Measurable fun x : ℝ × ℝ => exp (-((a - 1) * x.1 ^ 2 + (b - 1) * x.2 ^ 2 + 2 * c * (x.1 * x.2)) / 2) := by fun_prop
  have hin : ∀ x : ℝ, (fun y => exp (-((a - 1) * x ^ 2 + (b - 1) * y ^ 2 + 2 * c * (x * y)) / 2)) =
      fun y => exp (-((a - 1) * x ^ 2) / 2) * exp (-((b - 1) * y ^ 2) / 2 + (-c * x) * y) := fun x => by
    funext y; rw [← exp_add]; congr 1; ring
  have hinner : ∀ x : ℝ, ∫ y, exp (-((a - 1) * x ^ 2 + (b - 1) * y ^ 2 + 2 * c * (x * y)) / 2) ∂gaussianReal 0 1 =
      (√b)⁻¹ * exp (-((a - c ^ 2 / b - 1) * x ^ 2) / 2 + 0 * x) := fun x => by
    rw [hin, integral_const_mul, integral_quad_lin hb, mul_left_comm, ← exp_add]
    congr 2; field_simp; ring
  have ha' : 0 < a - c ^ 2 / b := by
    rw [sub_pos, div_lt_iff₀ hb]; linarith
  have hI : Integrable (fun x : ℝ × ℝ => exp (-((a - 1) * x.1 ^ 2 + (b - 1) * x.2 ^ 2 + 2 * c * (x.1 * x.2)) / 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => ?_, ?_⟩
    · simp only; rw [hin]; exact (integrable_quad_lin hb _).const_mul _
    · simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _), hinner]
      exact (integrable_quad_lin ha' 0).const_mul _
  rw [hcomp]
  refine ⟨hmp.integrable_comp_of_integrable hI, ?_⟩
  have h1 := hmp.integral_comp (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
    (fun x : ℝ × ℝ => exp (-((a - 1) * x.1 ^ 2 + (b - 1) * x.2 ^ 2 + 2 * c * (x.1 * x.2)) / 2))
  refine h1.trans ?_
  rw [integral_prod _ hI]
  simp only [hinner]
  rw [integral_const_mul, integral_quad_lin ha']
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, exp_zero, mul_one]
  rw [← mul_inv, ← Real.sqrt_mul hb.le]
  congr 2; field_simp

/-- `Σ_{σ_k = e} G_{ik}`. -/
def us (σ : Fin p → ℝ) (e : ℝ) (G : Fin n × Fin p → ℝ) (i : Fin n) : ℝ := ∑ k, if σ k = e then G (i, k) else 0

def TB (n : ℕ) (σ : Fin p → ℝ) (m : Fin 2 → ℝ) : Matrix (Fin 2 × Fin n) (Fin n × Fin p) ℝ := fun t y =>
  if t.2 = y.1 then (if σ y.2 = ![1, -1] t.1 then (√(m t.1))⁻¹ else 0) else 0

lemma TB_orth {σ : Fin p → ℝ} {m : Fin 2 → ℝ} (hm : ∀ t, m t = ∑ k, if σ k = ![1, -1] t then (1 : ℝ) else 0) (hm0 : ∀ t, 0 < m t) :
    TB n σ m * (TB n σ m)ᵀ = 1 := by
  ext t t'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, TB]
  rw [sum_ite_mul_ite t.2 t'.2 (fun k => if σ k = ![1, -1] t.1 then (√(m t.1))⁻¹ else 0)
    (fun k => if σ k = ![1, -1] t'.1 then (√(m t'.1))⁻¹ else 0), Matrix.one_apply]
  by_cases h : t.2 = t'.2
  · rw [if_pos h]
    by_cases h1 : t.1 = t'.1
    · rw [if_pos (Prod.ext h1 h), ← h1]
      have : ∀ k, (if σ k = ![1, -1] t.1 then (√(m t.1))⁻¹ else 0) * (if σ k = ![1, -1] t.1 then (√(m t.1))⁻¹ else 0) =
          (if σ k = ![1, -1] t.1 then (1 : ℝ) else 0) * (m t.1)⁻¹ := fun k => by
        split_ifs
        · rw [← mul_inv, Real.mul_self_sqrt (hm0 _).le, one_mul]
        · simp
      simp_rw [this]
      rw [← Finset.sum_mul, ← hm, mul_inv_cancel₀ (hm0 _).ne']
    · rw [if_neg fun e : t = t' => h1 (congrArg Prod.fst e)]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h2 : σ k = ![1, -1] t.1
      · have h3 : ¬ σ k = ![1, -1] t'.1 := fun h3 => by
          rw [h2] at h3
          revert h1 h3
          generalize t.1 = a; generalize t'.1 = b
          fin_cases a <;> fin_cases b <;> norm_num
        rw [if_neg h3, mul_zero]
      · rw [if_neg h2, zero_mul]
  · rw [if_neg h, if_neg fun e : t = t' => h (congrArg Prod.snd e)]

lemma TB_mulVec (σ : Fin p → ℝ) (m : Fin 2 → ℝ) (G : Fin n × Fin p → ℝ) (t : Fin 2 × Fin n) :
    (TB n σ m *ᵥ G) t = us σ (![1, -1] t.1) G t.2 / √(m t.1) := by
  simp only [Matrix.mulVec, dotProduct, TB, Fintype.sum_prod_type, ite_mul, zero_mul, us]
  rw [Finset.sum_eq_single t.2]
  · simp only [ite_true]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [div_eq_inv_mul]
    · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- **Chernoff bound for the Gram matrix of the block sums.** -/
lemma gram_bound {σ : Fin p → ℝ} {mA mD : ℝ} (hmA : mA = ∑ k, if σ k = 1 then (1 : ℝ) else 0)
    (hmD : mD = ∑ k, if σ k = -1 then (1 : ℝ) else 0) (hA0 : 0 < mA) (hD0 : 0 < mD) {a b c T : ℝ} (hb : 0 < b)
    (hd : 0 < a * b - c ^ 2) {S : Set (Fin n × Fin p → ℝ)} (hS : MeasurableSet S)
    (h : ∀ G ∈ S, (a - 1) * ((∑ i, us σ 1 G i ^ 2) / mA) + (b - 1) * ((∑ i, us σ (-1) G i ^ 2) / mD) +
      2 * c * ((∑ i, us σ 1 G i * us σ (-1) G i) / √(mA * mD)) ≤ T) :
    (γG).real S ≤ exp (T / 2) * (√(a * b - c ^ 2))⁻¹ ^ n := by
  set m : Fin 2 → ℝ := ![mA, mD] with hm
  have hm1 : ∀ t, m t = ∑ k, if σ k = ![1, -1] t then (1 : ℝ) else 0 := fun t => by
    fin_cases t
    · exact hmA
    · exact hmD
  have hm0 : ∀ t, 0 < m t := fun t => by
    fin_cases t
    · exact hA0
    · exact hD0
  have hmp := measurePreserving_lin (TB n σ m) (TB_orth hm1 hm0)
  obtain ⟨hqi, hqv⟩ := integral_qf hb hd
  have hint := integrable_cols (n := 2) (p := n) (F := fun _ => qf a b c) fun _ => hqi
  have hval := integral_cols (n := 2) (p := n) fun _ => qf a b c
  simp only [hqv, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hval
  set Y : (Fin 2 × Fin n → ℝ) → ℝ := fun g => ∏ j, qf a b c fun i => g (i, j) with hY
  have hint' : Integrable (fun G => Y (TB n σ m *ᵥ G)) γG := hmp.integrable_comp_of_integrable hint
  have hval' : ∫ G, Y (TB n σ m *ᵥ G) ∂γG = (√(a * b - c ^ 2))⁻¹ ^ n := by
    rw [← hval, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable)]
  rw [← hval', ← integral_const_mul, ← mul_one ((γG).real _), ← smul_eq_mul, ← integral_indicator_const _ hS]
  refine integral_mono ((integrable_const _).indicator hS) (hint'.const_mul _) fun G => ?_
  have hY0 : 0 ≤ Y (TB n σ m *ᵥ G) := Finset.prod_nonneg fun _ _ => (exp_pos _).le
  by_cases hG : G ∈ S
  · rw [Set.indicator_of_mem hG]
    simp only [hY, qf]
    rw [← exp_sum, ← exp_add]
    refine Real.one_le_exp ?_
    have h1 := h G hG
    simp only [TB_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hm]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    have e : ∑ i, ((a - 1) * (us σ 1 G i / √mA) ^ 2 + (b - 1) * (us σ (-1) G i / √mD) ^ 2 +
        2 * c * (us σ 1 G i / √mA * (us σ (-1) G i / √mD))) = (a - 1) * ((∑ i, us σ 1 G i ^ 2) / mA) +
        (b - 1) * ((∑ i, us σ (-1) G i ^ 2) / mD) + 2 * c * ((∑ i, us σ 1 G i * us σ (-1) G i) / √(mA * mD)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_div, Finset.sum_div, Finset.sum_div]
      congr 1
      · congr 1
        · congr 1; exact Finset.sum_congr rfl fun i _ => by rw [div_pow, Real.sq_sqrt hA0.le]
        · congr 1; exact Finset.sum_congr rfl fun i _ => by rw [div_pow, Real.sq_sqrt hD0.le]
      · congr 1; exact Finset.sum_congr rfl fun i _ => by rw [div_mul_div_comm, ← Real.sqrt_mul hA0.le]
    rw [e]; linarith
  · rw [Set.indicator_of_notMem hG]; exact mul_nonneg (exp_pos _).le hY0

/-! ### The pair bound in a cell -/

def gU (σ : Fin p → ℝ) (G : Fin n × Fin p → ℝ) : ℝ := (∑ i, us σ 1 G i ^ 2) / (n * p)
def gW (σ : Fin p → ℝ) (G : Fin n × Fin p → ℝ) : ℝ := (∑ i, us σ (-1) G i ^ 2) / (n * p)
def gC (σ : Fin p → ℝ) (G : Fin n × Fin p → ℝ) : ℝ := (∑ i, us σ 1 G i * us σ (-1) G i) / (n * p)

/-- The restricted event for `σ`, in the variables `G = √p X`. -/
def Ev (n p : ℕ) (s θ : ℝ) (σ : Fin p → ℝ) : Set (Fin n × Fin p → ℝ) :=
  {G | cubeF G σ ≤ s * n * p ∧ ∀ j, σ j * ∑ i, G (i, j) * (∑ k, G (i, k) * σ k) ≤ θ * p}

lemma measurableSet_Ev (s θ : ℝ) (σ : Fin p → ℝ) : MeasurableSet (Ev n p s θ σ) := by
  have : Ev n p s θ σ = {G | cubeF G σ ≤ s * n * p} ∩ ⋂ j, {G | σ j * ∑ i, G (i, j) * (∑ k, G (i, k) * σ k) ≤ θ * p} := by
    ext; simp [Ev]
  rw [this]
  exact (measurableSet_le (measurable_cubeF σ) measurable_const).inter
    (MeasurableSet.iInter fun j => measurableSet_le (measurable_flipsum σ j) measurable_const)

lemma measurable_us (σ : Fin p → ℝ) (e : ℝ) (i : Fin n) : Measurable fun G : Fin n × Fin p → ℝ => us σ e G i := by
  unfold us
  refine Finset.measurable_sum _ fun k _ => ?_
  by_cases h : σ k = e
  · simp only [h, ite_true]; exact measurable_pi_apply _
  · simp only [h, ite_false]; exact measurable_const

lemma measurable_gram (σ : Fin p → ℝ) : Measurable fun G : Fin n × Fin p → ℝ => (gU σ G, gW σ G, gC σ G) := by
  have h1 := fun i => measurable_us (n := n) σ 1 i
  have h2 := fun i => measurable_us (n := n) σ (-1) i
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact (Finset.measurable_sum _ fun i _ => (h1 i).pow_const 2).div_const _
  · exact (Finset.measurable_sum _ fun i _ => (h2 i).pow_const 2).div_const _
  · exact (Finset.measurable_sum _ fun i _ => (h1 i).mul (h2 i)).div_const _

/-- The Gram matrices of vectors whose energies are at most `s`. -/
def GramS (s : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2 ^ 2 ≤ q.1 * q.2.1 ∧ q.1 + q.2.1 + 2 * q.2.2 ≤ s ∧ q.1 + q.2.1 - 2 * q.2.2 ≤ s}

lemma isClosed_GramS (s : ℝ) : IsClosed (GramS s) := by
  have : GramS s = {q : ℝ × ℝ × ℝ | 0 ≤ q.1} ∩ ({q | 0 ≤ q.2.1} ∩ ({q | q.2.2 ^ 2 ≤ q.1 * q.2.1} ∩
    ({q | q.1 + q.2.1 + 2 * q.2.2 ≤ s} ∩ {q | q.1 + q.2.1 - 2 * q.2.2 ≤ s}))) := rfl
  rw [this]
  refine (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop)))))

lemma vv_split {σ : Fin p → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (G : Fin n × Fin p → ℝ) (i : Fin n) :
    vv G (fun _ => 1) i = us σ 1 G i + us σ (-1) G i ∧ vv G σ i = us σ 1 G i - us σ (-1) G i := by
  have h1 : ¬ (1 : ℝ) = -1 := by norm_num
  have h2 : ¬ (-1 : ℝ) = 1 := by norm_num
  simp only [vv, us]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  constructor <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rcases hσ k with h | h <;> simp [h, h1, h2]

lemma sums_eq (hn : 0 < n) (hp : 0 < p) (σ : Fin p → ℝ) (G : Fin n × Fin p → ℝ) :
    ∑ i, us σ 1 G i ^ 2 = n * p * gU σ G ∧ ∑ i, us σ (-1) G i ^ 2 = n * p * gW σ G ∧
      ∑ i, us σ 1 G i * us σ (-1) G i = n * p * gC σ G := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have h : (n * p : ℝ) ≠ 0 := by positivity
  simp only [gU, gW, gC]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

lemma vv_sums (hn : 0 < n) (hp : 0 < p) {σ : Fin p → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (G : Fin n × Fin p → ℝ) :
    ∑ i, vv G (fun _ => 1) i ^ 2 = n * p * (gU σ G + gW σ G + 2 * gC σ G) ∧
      ∑ i, vv G σ i ^ 2 = n * p * (gU σ G + gW σ G - 2 * gC σ G) ∧
      ∑ i, vv G (fun _ => 1) i * vv G σ i = n * p * (gU σ G - gW σ G) := by
  obtain ⟨h1, h2, h3⟩ := sums_eq hn hp σ G
  have e1 : ∑ i, vv G (fun _ => 1) i ^ 2 = ∑ i, us σ 1 G i ^ 2 + ∑ i, us σ (-1) G i ^ 2 + 2 * ∑ i, us σ 1 G i * us σ (-1) G i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(vv_split hσ G i).1]; ring
  have e2 : ∑ i, vv G σ i ^ 2 = ∑ i, us σ 1 G i ^ 2 + ∑ i, us σ (-1) G i ^ 2 - 2 * ∑ i, us σ 1 G i * us σ (-1) G i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(vv_split hσ G i).2]; ring
  have e3 : ∑ i, vv G (fun _ => 1) i * vv G σ i = ∑ i, us σ 1 G i ^ 2 - ∑ i, us σ (-1) G i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(vv_split hσ G i).1, (vv_split hσ G i).2]; ring
  rw [e1, e2, e3, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The thresholds of the two blocks. -/
def tA (r a θ : ℝ) (q : ℝ × ℝ × ℝ) : Fin 2 → ℝ := fun i => θ - r / a * ![q.1 + q.2.2, q.1 - q.2.2] i
def tD (r d θ : ℝ) (q : ℝ × ℝ × ℝ) : Fin 2 → ℝ := fun i => θ - r / d * ![q.2.2 + q.2.1, q.2.1 - q.2.2] i

lemma zt_add (σ : Fin p → ℝ) (v v' : Fin n → ℝ) (A B C : Fin n × Fin p → ℝ) (j : Fin p) (t : Fin 2) :
    zt σ v v' (fun x => A x + (B x - C x)) j t = zt σ v v' A j t + (zt σ v v' B j t - zt σ v v' C j t) := by
  fin_cases t
  · simp only [zt, Fin.zero_eta, Matrix.cons_val_zero, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  · simp only [zt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma pr_blk (σ : Fin p → ℝ) (G : Fin n × Fin p → ℝ) (i : Fin n) (j : Fin p) :
    pr (Pb σ) G (i, j) = us σ (σ j) G i / bl σ j := by
  simp only [pr, Pb, us]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : σ j = σ k
  · rw [if_pos h, if_pos h.symm]; ring
  · rw [if_neg h, if_neg fun e => h e.symm]; ring

/-- The mean part of the fields. -/
lemma zt_mean (hn : 0 < n) (hp : 0 < p) {σ : Fin p → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (G : Fin n × Fin p → ℝ) (j : Fin p) (t : Fin 2) :
    zt σ (vv G fun _ => 1) (vv G σ) (pr (Pb σ) G) j t =
      if σ j = 1 then (n : ℝ) / bl σ j * ![gU σ G + gC σ G, gU σ G - gC σ G] t
      else (n : ℝ) / bl σ j * ![gC σ G + gW σ G, gW σ G - gC σ G] t := by
  obtain ⟨h1, h2, h3⟩ := sums_eq hn hp σ G
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hp).ne'
  have hb := (bl_pos σ j).ne'
  have key : ∀ x y : ℝ, ∑ i, (x * us σ 1 G i + y * us σ (-1) G i) / p * (us σ (σ j) G i / bl σ j) =
      if σ j = 1 then (n : ℝ) / bl σ j * (x * gU σ G + y * gC σ G) else (n : ℝ) / bl σ j * (x * gC σ G + y * gW σ G) := fun x y => by
    rcases hσ j with h | h
    · rw [if_pos h, h]
      have : ∑ i, (x * us σ 1 G i + y * us σ (-1) G i) / p * (us σ 1 G i / bl σ j) =
          (x * ∑ i, us σ 1 G i ^ 2 + y * ∑ i, us σ 1 G i * us σ (-1) G i) / (p * bl σ j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by field_simp
      rw [this, h1, h3]; field_simp
    · rw [if_neg (by rw [h]; norm_num), h]
      have : ∑ i, (x * us σ 1 G i + y * us σ (-1) G i) / p * (us σ (-1) G i / bl σ j) =
          (x * ∑ i, us σ 1 G i * us σ (-1) G i + y * ∑ i, us σ (-1) G i ^ 2) / (p * bl σ j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by field_simp
      rw [this, h2, h3]; field_simp
  fin_cases t
  · simp only [zt, Fin.zero_eta, Matrix.cons_val_zero, pr_blk]
    have h4 := key 1 1
    simp only [one_mul] at h4
    rw [← h4]
    exact Finset.sum_congr rfl fun i _ => by rw [(vv_split hσ G i).1]
  · simp only [zt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, pr_blk]
    have h4 := key (σ j) (-σ j)
    have h5 : ∀ i, σ j * vv G σ i / p = (σ j * us σ 1 G i + -σ j * us σ (-1) G i) / p := fun i => by rw [(vv_split hσ G i).2]; ring
    simp_rw [h5]
    rw [h4]
    rcases hσ j with h | h
    · rw [if_pos h, if_pos h, h]; ring
    · have h6 : ¬ σ j = 1 := by rw [h]; norm_num
      rw [if_neg h6, if_neg h6, h]; ring

set_option maxHeartbeats 1600000 in
/-- **The pair bound in a cell of Gram matrices.** -/
lemma pair_cell (hn : 0 < n) (hp : 0 < p) {σ : Fin p → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {mA mD s θ : ℝ}
    (hmA : mA = ∑ k, if σ k = 1 then (1 : ℝ) else 0) (hmD : mD = ∑ k, if σ k = -1 then (1 : ℝ) else 0)
    (hA0 : 0 < mA) (hD0 : 0 < mD) (hs : 0 ≤ s) {N : Set (ℝ × ℝ × ℝ)} (hN : MeasurableSet N)
    {lA lD : Fin 2 → ℝ} {η kA kD : ℝ} (hη : 0 < η)
    (hchA : 8 * (n / p) * s / mA ≤ η ^ 2) (hchD : 8 * (n / p) * s / mD ≤ η ^ 2)
    (hkA : ∀ q ∈ N, q ∈ GramS s → exp (η * (|lA 0| + |lA 1|)) *
      phi (((n : ℝ) / p) • MA q.1 q.2.1 q.2.2) lA (fun t => tA (n / p) (mA / p) θ q t + η) ≤ exp kA)
    (hkD : ∀ q ∈ N, q ∈ GramS s → exp (η * (|lD 0| + |lD 1|)) *
      phi (((n : ℝ) / p) • MD q.1 q.2.1 q.2.2) lD (fun t => tD (n / p) (mD / p) θ q t + η) ≤ exp kD)
    {a b c T : ℝ} (hb : 0 < b) (hd : 0 < a * b - c ^ 2)
    (hT : ∀ q ∈ N, q ∈ GramS s → (a - 1) * (n * p * q.1 / mA) + (b - 1) * (n * p * q.2.1 / mD) + 2 * c * (n * p * q.2.2 / √(mA * mD)) ≤ T) :
    (γG).real {G | G ∈ Ev n p s θ (fun _ => 1) ∧ G ∈ Ev n p s θ σ ∧ (gU σ G, gW σ G, gC σ G) ∈ N} ≤
      2 * exp (mA * kA + mD * kD) * (exp (T / 2) * (√(a * b - c ^ 2))⁻¹ ^ n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set gr : (Fin n × Fin p → ℝ) → ℝ × ℝ × ℝ := fun G => (gU σ G, gW σ G, gC σ G) with hgr
  have hgrm : Measurable gr := measurable_gram σ
  have hblA : ∀ j, σ j = 1 → bl σ j = mA := fun j h => by
    rw [hmA, bl]; exact Finset.sum_congr rfl fun k _ => by rw [h]; simp only [eq_comm]
  have hblD : ∀ j, σ j = -1 → bl σ j = mD := fun j h => by
    rw [hmD, bl]; exact Finset.sum_congr rfl fun k _ => by rw [h]; simp only [eq_comm]
  obtain ⟨jA, hjA⟩ : ∃ j, σ j = 1 := by
    by_contra h; push Not at h
    rw [hmA, Finset.sum_eq_zero fun k _ => if_neg (h k)] at hA0; exact lt_irrefl _ hA0
  obtain ⟨jD, hjD⟩ : ∃ j, σ j = -1 := by
    by_contra h; push Not at h
    rw [hmD, Finset.sum_eq_zero fun k _ => if_neg (h k)] at hD0; exact lt_irrefl _ hD0
  set E : Set (Fin n × Fin p → ℝ) := {G | G ∈ Ev n p s θ (fun _ => 1) ∧ G ∈ Ev n p s θ σ ∧ gr G ∈ N} with hE
  have hEm : MeasurableSet E := (measurableSet_Ev s θ _).inter ((measurableSet_Ev s θ σ).inter (hgrm hN))
  have hGSm : MeasurableSet (GramS s) := (isClosed_GramS s).measurableSet
  set S : Set (Fin n × Fin p → ℝ) := {G | gr G ∈ N ∧ gr G ∈ GramS s} with hSd
  have hSm : MeasurableSet S := (hgrm hN).inter (hgrm hGSm)
  set KK := 2 * exp (mA * kA + mD * kD) with hKK
  have hKK0 : 0 ≤ KK := by positivity
  -- block sums are preserved
  have hvv : ∀ (z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ)) (f : Fin p → ℝ), (∀ j k, σ j = σ k → f j = f k) →
      vv (tc (Pb σ) z) f = vv z.1 f := fun z f hf => by
    funext i
    simp only [vv]
    rw [← sum_pr σ f hf (tc (Pb σ) z) i, pr_tc (Pb_idem σ), sum_pr σ f hf]
  have hus : ∀ (z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ)) (e : ℝ) (i : Fin n), us σ e (tc (Pb σ) z) i = us σ e z.1 i := fun z e i => by
    have h := congrFun (hvv z (fun k => if σ k = e then 1 else 0) fun j k hjk => by simp only [hjk]) i
    simp only [vv, mul_ite, mul_one, mul_zero] at h
    exact h
  have hgrt : ∀ z, gr (tc (Pb σ) z) = gr z.1 := fun z => by
    simp only [hgr, gU, gW, gC, hus]
  -- the slice bound
  have hslice : ∀ G, (γG) (Prod.mk G ⁻¹' (tc (Pb σ) ⁻¹' E)) ≤ S.indicator (fun _ => ENNReal.ofReal KK) G := fun G => by
    by_cases hG : G ∈ S
    · rw [Set.indicator_of_mem hG]
      obtain ⟨hGN, hGS⟩ := hG
      obtain ⟨hU, hW, hC, hS1, hS2⟩ := hGS
      obtain ⟨hv1, hv2, hv3⟩ := vv_sums hn hp hσ G
      set l : Fin p → Fin 2 → ℝ := fun j => if σ j = 1 then lA else lD with hl
      set τ : Fin p → Fin 2 → ℝ := fun j => if σ j = 1 then tA (n / p) (mA / p) θ (gr G) else tD (n / p) (mD / p) θ (gr G) with hτ
      have hsub : Prod.mk G ⁻¹' (tc (Pb σ) ⁻¹' E) ⊆ {G' | ∀ j t, zt σ (vv G fun _ => 1) (vv G σ) G' j t -
          ∑ k, Pb σ j k * zt σ (vv G fun _ => 1) (vv G σ) G' k t ≤ τ j t} := fun G' hG' j t => by
        obtain ⟨hE1, hE2, _⟩ : tc (Pb σ) (G, G') ∈ E := hG'
        set H := tc (Pb σ) (G, G') with hH
        have h1 : vv H (fun _ => 1) = vv G fun _ => 1 := hvv (G, G') _ fun _ _ _ => rfl
        have h2 : vv H σ = vv G σ := hvv (G, G') σ fun _ _ h => h
        have h3 : zt σ (vv G fun _ => 1) (vv G σ) H j t ≤ θ := by
          rw [← h1, ← h2]
          fin_cases t
          · have h4 := hE1.2 j
            rw [one_mul] at h4
            simp only [zt, Fin.zero_eta, Matrix.cons_val_zero]
            have e : ∑ i, vv H (fun _ => 1) i / p * H (i, j) = (∑ i, H (i, j) * ∑ k, H (i, k) * 1) / p := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [vv]; ring
            rw [e, div_le_iff₀ hp0]; exact h4
          · have h4 := hE2.2 j
            simp only [zt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            have e : ∑ i, σ j * vv H σ i / p * H (i, j) = (σ j * ∑ i, H (i, j) * ∑ k, H (i, k) * σ k) / p := by
              rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [vv]; ring
            rw [e, div_le_iff₀ hp0]; exact h4
        have h5 : H = fun x => pr (Pb σ) G x + (G' x - pr (Pb σ) G' x) := rfl
        rw [h5, zt_add, zt_mean hn hp hσ, zt_block] at h3
        have h6 : τ j t = θ - (if σ j = 1 then (n : ℝ) / bl σ j * ![gU σ G + gC σ G, gU σ G - gC σ G] t
            else (n : ℝ) / bl σ j * ![gC σ G + gW σ G, gW σ G - gC σ G] t) := by
          rcases hσ j with h | h
          · simp only [hτ, if_pos h, tA, hblA j h, hgr]
            rw [div_div_div_cancel_right₀ hp0.ne']
          · have h' : ¬ σ j = 1 := by rw [h]; norm_num
            simp only [hτ, if_neg h', tD, hblD j h, hgr]
            rw [div_div_div_cancel_right₀ hp0.ne']
        rw [h6]; linarith
      have hch : ∀ j, 8 * (∑ i, vv G (fun _ => 1) i ^ 2) / (bl σ j * p ^ 2) ≤ η ^ 2 ∧ 8 * (∑ i, vv G σ i ^ 2) / (bl σ j * p ^ 2) ≤ η ^ 2 := fun j => by
        have h7 : 8 * (n / p) * s / bl σ j ≤ η ^ 2 := by
          rcases hσ j with h | h
          · rw [hblA j h]; exact hchA
          · rw [hblD j h]; exact hchD
        have hbj := bl_pos σ j
        have h8 : ∀ X ≤ s, 8 * (n * p * X) / (bl σ j * p ^ 2) ≤ η ^ 2 := fun X hX => by
          refine le_trans ?_ h7
          have e : 8 * (n * p * X) / (bl σ j * p ^ 2) = 8 * (n / p) * X / bl σ j := by field_simp
          rw [e]; gcongr
        rw [hv1, hv2]; exact ⟨h8 _ hS1, h8 _ hS2⟩
      have hfb := field_bound hσ hjA hjD (vv G fun _ => 1) (vv G σ) l τ (fun j k h => by simp only [hl, h]) hη hch
      have hSzA : Sz p 1 (vv G fun _ => 1) (vv G σ) = ((n : ℝ) / p) • MA (gU σ G) (gW σ G) (gC σ G) := by
        rw [Sz, hv1, hv2, hv3, MA]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
      have hSzD : Sz p (-1) (vv G fun _ => 1) (vv G σ) = ((n : ℝ) / p) • MD (gU σ G) (gW σ G) (gC σ G) := by
        rw [Sz, hv1, hv2, hv3, MD]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
      have hprod : ∏ j, (exp (η * (|l j 0| + |l j 1|)) * phi (Sz p (σ j) (vv G fun _ => 1) (vv G σ)) (l j) fun t => τ j t + η) ≤ exp (mA * kA + mD * kD) := by
        have h9 : exp (mA * kA + mD * kD) = ∏ j : Fin p, exp (if σ j = 1 then kA else kD) := by
          rw [← exp_sum]; congr 1
          have : ∀ j, (if σ j = 1 then kA else kD) = (if σ j = 1 then (1 : ℝ) else 0) * kA + (if σ j = -1 then (1 : ℝ) else 0) * kD := fun j => by
            rcases hσ j with h | h <;> rw [h] <;> norm_num
          simp_rw [this]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hmA, ← hmD]
        rw [h9]
        refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (exp_pos _).le (phi_nonneg _ _ _)) fun j _ => ?_
        rcases hσ j with h | h
        · simp only [hl, hτ, if_pos h]; rw [h, hSzA]
          exact hkA (gr G) hGN ⟨hU, hW, hC, hS1, hS2⟩
        · have h' : ¬ σ j = 1 := by rw [h]; norm_num
          simp only [hl, hτ, if_neg h']; rw [h, hSzD]
          exact hkD (gr G) hGN ⟨hU, hW, hC, hS1, hS2⟩
      refine (measure_mono hsub).trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top (γG) _)]
      exact ENNReal.ofReal_le_ofReal (hfb.trans (mul_le_mul_of_nonneg_left hprod two_pos.le))
    · rw [Set.indicator_of_notMem hG]
      refine le_of_eq (measure_mono_null (t := ∅) (fun G' hG' => ?_) measure_empty)
      obtain ⟨hE1, hE2, hE3⟩ : tc (Pb σ) (G, G') ∈ E := hG'
      refine hG ⟨by rw [← hgrt (G, G')]; exact hE3, ?_⟩
      obtain ⟨hv1, hv2, hv3⟩ := vv_sums hn hp hσ G
      have hnp : (0 : ℝ) < n * p := by positivity
      have h1 : vv (tc (Pb σ) (G, G')) (fun _ => 1) = vv G fun _ => 1 := hvv (G, G') _ fun _ _ _ => rfl
      have h2 : vv (tc (Pb σ) (G, G')) σ = vv G σ := hvv (G, G') σ fun _ _ h => h
      have g1 : ∑ i, vv G (fun _ => 1) i ^ 2 ≤ s * n * p := by rw [← h1]; exact hE1.1
      have g2 : ∑ i, vv G σ i ^ 2 ≤ s * n * p := by rw [← h2]; exact hE2.1
      rw [hv1] at g1; rw [hv2] at g2
      refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hnp.le, div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hnp.le, ?_, ?_, ?_⟩
      · change gC σ G ^ 2 ≤ gU σ G * gW σ G
        rw [gC, gU, gW, div_pow, div_mul_div_comm, ← pow_two]
        exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
      · exact le_of_mul_le_mul_left (by linarith) hnp
      · exact le_of_mul_le_mul_left (by linarith) hnp
  have hmp := mp_tc (n := n) (Pb_symm σ) (Pb_idem σ)
  have hEm' : MeasurableSet (tc (Pb σ) ⁻¹' E) := hmp.measurable hEm
  have hmain : (γG) E ≤ ENNReal.ofReal KK * (γG) S := by
    rw [← hmp.measure_preimage hEm.nullMeasurableSet, Measure.prod_apply hEm']
    refine (lintegral_mono hslice).trans ?_
    rw [lintegral_indicator_const hSm]
  have hgram := gram_bound (n := n) hmA hmD hA0 hD0 (a := a) (b := b) (c := c) (T := T) hb hd hSm fun G hG => by
    obtain ⟨e1, e2, e3⟩ := sums_eq hn hp σ G
    rw [e1, e2, e3]; exact hT (gr G) hG.1 hG.2
  have h10 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hKK0] at h10
  exact h10.trans (mul_le_mul_of_nonneg_left hgram hKK0)

end CubeSM

end GaussianComparison.Limit
