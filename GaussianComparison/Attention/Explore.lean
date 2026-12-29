/-
Paper IV, `app:ampub`, `app:ubk`: exploring a Gaussian matrix along adaptively chosen directions.

**Status: proved.** This replaces the cited state-evolution theorem in the proofs of `prop:ampub` and `prop:ampubk`.

Let `G` be a matrix with i.i.d. `N(0,1)` entries. Let `w_1, …, w_J` (rows side) and `u_1, …, u_J` (columns side) be
orthonormal (or zero), `w_j` a function of Gaussian vectors `g_1, …, g_{j-1}` and `u_j` a function of Gaussian vectors
`h_1, …, h_j`. Then `G` can be realised, jointly with independent `g`, `h`, so that
`G u_j = (h_j·u_j) w_j + |u_j|² (g_j − Σ_{i ≤ j} (w_i·g_j) w_i)` (`explore`).
-/
import GaussianComparison.Limit.CubeLM

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit

noncomputable section

namespace GaussianComparison.Attention

namespace Explore

/-! ### Gram–Schmidt -/

section GS

variable {ι : Type*} [Fintype ι] {J : ℕ}

/-- Gram–Schmidt with normalisation; a vector in the span of the previous ones gives `0`. -/
def gs (a : Fin J → ι → ℝ) (j : Fin J) : ι → ℝ :=
  let r := a j - ∑ i : Fin J, if _h : i < j then (a j ⬝ᵥ gs a i) • gs a i else 0
  (√(r ⬝ᵥ r))⁻¹ • r
termination_by j.val

/-- The residual. -/
def gr (a : Fin J → ι → ℝ) (j : Fin J) : ι → ℝ := a j - ∑ i : Fin J, if i < j then (a j ⬝ᵥ gs a i) • gs a i else 0

lemma gs_eq (a : Fin J → ι → ℝ) (j : Fin J) : gs a j = (√(gr a j ⬝ᵥ gr a j))⁻¹ • gr a j := by
  rw [gs]; simp only [gr, dite_eq_ite]

lemma dot_self_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma dot_self_zero {x : ι → ℝ} (h : x ⬝ᵥ x = 0) : x = 0 := by
  funext i
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h i (Finset.mem_univ i))

lemma gs_smul (a : Fin J → ι → ℝ) (j : Fin J) : √(gr a j ⬝ᵥ gr a j) • gs a j = gr a j := by
  rw [gs_eq, smul_smul]
  by_cases h : √(gr a j ⬝ᵥ gr a j) = 0
  · have : gr a j = 0 := dot_self_zero ((Real.sqrt_eq_zero (dot_self_nonneg _)).1 h)
    rw [this, smul_zero]
  · rw [mul_inv_cancel₀ h, one_smul]

lemma gs_self (a : Fin J → ι → ℝ) (j : Fin J) : gs a j ⬝ᵥ gs a j = 1 ∨ gs a j = 0 := by
  by_cases h : gr a j ⬝ᵥ gr a j = 0
  · right; rw [gs_eq, h]; simp
  · left
    rw [gs_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (dot_self_nonneg _), inv_mul_cancel₀ h]

lemma gs_cube (a : Fin J → ι → ℝ) (j : Fin J) : (gs a j ⬝ᵥ gs a j) • gs a j = gs a j := by
  rcases gs_self a j with h | h
  · rw [h, one_smul]
  · rw [h, smul_zero]


lemma gs_orth_lt (a : Fin J → ι → ℝ) : ∀ (m : ℕ) (j : Fin J), j.val = m → ∀ i < j, gs a i ⬝ᵥ gs a j = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hj i hi
    have horth : ∀ l l' : Fin J, l < j → l' < j → l ≠ l' → gs a l ⬝ᵥ gs a l' = 0 := fun l l' h1 h2 hne => by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ih l'.val (by rw [← hj]; exact h2) l' rfl l h
      · rw [dotProduct_comm]; exact ih l.val (by rw [← hj]; exact h1) l rfl l' h
    have hr : gs a i ⬝ᵥ gr a j = 0 := by
      rw [gr, dotProduct_sub, dotProduct_sum]
      have : ∀ l, gs a i ⬝ᵥ (if l < j then (a j ⬝ᵥ gs a l) • gs a l else 0) = if l = i then a j ⬝ᵥ gs a i else 0 := fun l => by
        by_cases hl : l < j
        · rw [if_pos hl, dotProduct_smul, smul_eq_mul]
          by_cases hli : l = i
          · rw [if_pos hli, hli, mul_comm, ← smul_eq_mul, ← dotProduct_smul, gs_cube]
          · rw [if_neg hli, horth i l hi hl (Ne.symm hli), mul_zero]
        · rw [if_neg hl, dotProduct_zero, if_neg (fun h : l = i => hl (by rw [h]; exact hi))]
      rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), dotProduct_comm, sub_self]
    rw [gs_eq a j, dotProduct_smul, hr, smul_zero]

lemma gs_orth (a : Fin J → ι → ℝ) {i j : Fin J} (h : i ≠ j) : gs a i ⬝ᵥ gs a j = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact gs_orth_lt a _ j rfl i h
  · rw [dotProduct_comm]; exact gs_orth_lt a _ i rfl j h

/-- `a_j = Σ_{i<j} (a_j·w_i) w_i + |r_j| w_j`. -/
lemma gs_expand (a : Fin J → ι → ℝ) (j : Fin J) :
    a j = (∑ i : Fin J, if i < j then (a j ⬝ᵥ gs a i) • gs a i else 0) + √(gr a j ⬝ᵥ gr a j) • gs a j := by
  rw [gs_smul, gr]; abel

lemma dot_gs_of_lt (a : Fin J → ι → ℝ) {i j : Fin J} (h : i < j) : a i ⬝ᵥ gs a j = 0 := by
  rw [gs_expand a i, add_dotProduct, sum_dotProduct, smul_dotProduct, gs_orth a h.ne, smul_zero, add_zero]
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs with hl
  · rw [smul_dotProduct, gs_orth a (hl.trans h).ne, smul_zero]
  · rw [zero_dotProduct]

lemma dot_gs_self (a : Fin J → ι → ℝ) (j : Fin J) : a j ⬝ᵥ gs a j = √(gr a j ⬝ᵥ gr a j) := by
  have h1 : a j ⬝ᵥ gs a j = √(gr a j ⬝ᵥ gr a j) * (gs a j ⬝ᵥ gs a j) := by
    conv_lhs => rw [gs_expand a j]
    rw [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_eq_zero, zero_add]
    intro l _
    split_ifs with hl
    · rw [smul_dotProduct, gs_orth a hl.ne, smul_zero]
    · rw [zero_dotProduct]
  rcases gs_self a j with h | h
  · rw [h1, h, mul_one]
  · have : gr a j = 0 := by rw [← gs_smul, h, smul_zero]
    rw [h1, this]; simp

lemma gr_self (a : Fin J → ι → ℝ) (j : Fin J) :
    gr a j ⬝ᵥ gr a j = a j ⬝ᵥ a j - ∑ i : Fin J, if i < j then (a j ⬝ᵥ gs a i) ^ 2 else 0 := by
  have h1 : a j ⬝ᵥ gr a j = gr a j ⬝ᵥ gr a j := by
    have := dot_gs_self a j
    rw [← gs_smul a j, dotProduct_smul, this, smul_eq_mul, Real.mul_self_sqrt (dot_self_nonneg _), gs_smul]
  rw [← h1, gr, dotProduct_sub, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [dotProduct_smul, smul_eq_mul, pow_two]
  · rw [dotProduct_zero]

/-- `gs a j` depends only on `a_i`, `i ≤ j`. -/
lemma gs_congr (a b : Fin J → ι → ℝ) : ∀ (m : ℕ) (j : Fin J), j.val = m → (∀ i ≤ j, a i = b i) → gs a j = gs b j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hj hab
    have : gr a j = gr b j := by
      rw [gr, gr, hab j le_rfl]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [ih i.val (by rw [← hj]; exact hi) i rfl fun l hl => hab l (hl.trans hi.le)]
      · rfl
    rw [gs_eq, gs_eq, this]

lemma measurable_gs {Ω : Type*} [MeasurableSpace Ω] {a : Ω → Fin J → ι → ℝ} (ha : Measurable a) :
    ∀ (m : ℕ) (j : Fin J), j.val = m → Measurable fun ω => gs (a ω) j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hj
    have haj : ∀ i, Measurable fun ω => a ω i := fun i => (measurable_pi_apply i).comp ha
    have hdot : ∀ {x y : Ω → ι → ℝ}, Measurable x → Measurable y → Measurable fun ω => x ω ⬝ᵥ y ω := fun hx hy =>
      Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hx).mul ((measurable_pi_apply i).comp hy)
    have hr : Measurable fun ω => gr (a ω) j := by
      unfold gr
      refine (haj j).sub (Finset.measurable_sum _ fun i _ => ?_)
      split_ifs with hi
      · have h := ih i.val (by rw [← hj]; exact hi) i rfl
        exact (hdot (haj j) h).smul h
      · exact measurable_const
    simp_rw [gs_eq]
    exact ((hdot hr hr).sqrt.inv).smul hr

end GS

/-! ### Replacing one row direction or one column direction -/

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Replace `Bᵀw` by `h`. -/
def Rr (w : ι → ℝ) (h : κ → ℝ) (B : ι × κ → ℝ) : ι × κ → ℝ :=
  fun x => B x + w x.1 * (h x.2 - ∑ i, w i * B (i, x.2))

/-- Replace `Bu` by `g`. -/
def Cr (u : κ → ℝ) (g : ι → ℝ) (B : ι × κ → ℝ) : ι × κ → ℝ :=
  fun x => B x + u x.2 * (g x.1 - ∑ k, u k * B (x.1, k))

lemma mp_Rr {w : ι → ℝ} (hw : w ⬝ᵥ w = 1 ∨ w = 0) :
    MeasurePreserving (fun q : (κ → ℝ) × (ι × κ → ℝ) => Rr w q.1 q.2)
      ((gaussV (E := κ) 1).prod (gaussV (E := ι × κ) 1)) (gaussV (E := ι × κ) 1) := by
  let T : Matrix (ι × κ) (κ ⊕ (ι × κ)) ℝ := fun x e => Sum.elim (fun k => if x.2 = k then w x.1 else 0)
    (fun y => (if x = y then 1 else 0) - if x.2 = y.2 then w x.1 * w y.1 else 0) e
  have hw3 : ∀ i i', w i * w i' * (w ⬝ᵥ w) = w i * w i' := fun i i' => by
    rcases hw with h | h
    · rw [h, mul_one]
    · rw [h]; simp
  have hT : T * Tᵀ = 1 := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change ∑ k, (if x.2 = k then w x.1 else 0) * (if y.2 = k then w y.1 else 0) + ∑ v : ι × κ,
      ((if x = v then (1 : ℝ) else 0) - if x.2 = v.2 then w x.1 * w v.1 else 0) *
        ((if y = v then (1 : ℝ) else 0) - if y.2 = v.2 then w y.1 * w v.1 else 0) = _
    have e1 : ∀ v : ι × κ, ((if x = v then (1 : ℝ) else 0) - if x.2 = v.2 then w x.1 * w v.1 else 0) *
        ((if y = v then (1 : ℝ) else 0) - if y.2 = v.2 then w y.1 * w v.1 else 0) =
        (if x = v then (if y = v then (1 : ℝ) else 0) else 0) - (if x = v then (if y.2 = v.2 then w y.1 * w v.1 else 0) else 0) -
        (if y = v then (if x.2 = v.2 then w x.1 * w v.1 else 0) else 0) +
        (if x.2 = v.2 then (if y.2 = v.2 then w x.1 * w y.1 * (w v.1 * w v.1) else 0) else 0) := fun v => by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    have e2 : ∑ v : ι × κ, (if x.2 = v.2 then (if y.2 = v.2 then w x.1 * w y.1 * (w v.1 * w v.1) else 0) else 0) =
        if y.2 = x.2 then w x.1 * w y.1 else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      by_cases h : y.2 = x.2
      · simp only [h, if_true]; rw [← Finset.mul_sum]; exact hw3 x.1 y.1
      · simp only [h, if_false, Finset.sum_const_zero]
    rw [e2, Matrix.one_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h2 : x.2 = y.2
    · by_cases h : x = y
      · simp only [h, if_true]; ring
      · simp only [h, h2, Ne.symm h, if_true, if_false]; ring
    · have h : x ≠ y := fun h => h2 (by rw [h])
      simp only [h, h2, Ne.symm h, Ne.symm h2, if_false]; ring
  have h1 := (measurePreserving_lin T hT).comp (measurePreserving_sumPiEquivProdPi_symm (fun _ : κ ⊕ (ι × κ) => gaussianReal 0 1))
  convert h1 using 1
  funext q x
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, T, Sum.elim_inl, Sum.elim_inr]
  have e1 : ∀ k, (MeasurableEquiv.sumPiEquivProdPi fun _ : κ ⊕ (ι × κ) => ℝ).symm q (Sum.inl k) = q.1 k := fun k => rfl
  have e2 : ∀ k, (MeasurableEquiv.sumPiEquivProdPi fun _ : κ ⊕ (ι × κ) => ℝ).symm q (Sum.inr k) = q.2 k := fun k => rfl
  simp only [e1, e2, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Rr, mul_sub, Finset.mul_sum, mul_assoc]
  ring

lemma mp_Cr {u : κ → ℝ} (hu : u ⬝ᵥ u = 1 ∨ u = 0) :
    MeasurePreserving (fun q : (ι → ℝ) × (ι × κ → ℝ) => Cr u q.1 q.2)
      ((gaussV (E := ι) 1).prod (gaussV (E := ι × κ) 1)) (gaussV (E := ι × κ) 1) := by
  have hsw : ∀ (α β : Type) [Fintype α] [Fintype β], MeasurePreserving (fun (B : α × β → ℝ) (x : β × α) => B x.swap)
      (gaussV (E := α × β) 1) (gaussV (E := β × α) 1) := fun α β _ _ =>
    measurePreserving_piCongrLeft (fun _ : β × α => gaussianReal 0 1) (Equiv.prodComm α β)
  have h := (hsw κ ι).comp ((mp_Rr (κ := ι) hu).comp ((MeasurePreserving.id (gaussV (E := ι) 1)).prod (hsw ι κ)))
  convert h using 1
  funext q x
  rfl

/-! ### The exploration -/

lemma measurable_Rr : Measurable fun q : (ι → ℝ) × (κ → ℝ) × (ι × κ → ℝ) => Rr q.1 q.2.1 q.2.2 := by
  unfold Rr; fun_prop

lemma measurable_Cr : Measurable fun q : (κ → ℝ) × (ι → ℝ) × (ι × κ → ℝ) => Cr q.1 q.2.1 q.2.2 := by
  unfold Cr; fun_prop

/-- The space of the auxiliary Gaussian variables `(h, g, B)`. -/
abbrev Aux (ι κ : Type) (J : ℕ) := (Fin J → κ → ℝ) × (Fin J → ι → ℝ) × (ι × κ → ℝ)

/-- Their law. -/
abbrev auxLaw (ι κ : Type) [Fintype ι] [Fintype κ] (J : ℕ) : Measure (Aux ι κ J) :=
  (Measure.pi fun _ : Fin J => gaussV (E := κ) 1).prod
    ((Measure.pi fun _ : Fin J => gaussV (E := ι) 1).prod (gaussV (E := ι × κ) 1))

/-- Orthonormal (or zero) families of functions, `w_j` depending on `g_i`, `i < j`, and `u_j` on `h_i`, `i ≤ j`, with
`h_j ⊥ u_i` for `i > j`. -/
structure Adapted (J : ℕ) (w : Fin J → (Fin J → ι → ℝ) → ι → ℝ) (u : Fin J → (Fin J → κ → ℝ) → κ → ℝ) : Prop where
  w1 : ∀ j g, w j g ⬝ᵥ w j g = 1 ∨ w j g = 0
  u1 : ∀ j h, u j h ⬝ᵥ u j h = 1 ∨ u j h = 0
  wo : ∀ i j g, i ≠ j → w i g ⬝ᵥ w j g = 0
  uo : ∀ i j h, i ≠ j → u i h ⬝ᵥ u j h = 0
  wa : ∀ j g g', (∀ i < j, g i = g' i) → w j g = w j g'
  ua : ∀ j h h', (∀ i ≤ j, h i = h' i) → u j h = u j h'
  hu : ∀ i j h, j < i → h j ⬝ᵥ u i h = 0

lemma mp_swap12 {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) (ν : Measure B)
    (ρ : Measure C) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun q : A × B × C => (q.2.1, q.1, q.2.2)) (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) :=
  (measurePreserving_prodAssoc ν μ ρ).comp
    (((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id ρ)).comp (measurePreserving_prodAssoc μ ν ρ).symm)

lemma mp_split (J : ℕ) : MeasurePreserving
    (fun a : Aux ι κ (J + 1) => (a.1 0, a.2.1 0, ((Fin.tail a.1, Fin.tail a.2.1, a.2.2) : Aux ι κ J)))
    (auxLaw ι κ (J + 1)) ((gaussV (E := κ) 1).prod ((gaussV (E := ι) 1).prod (auxLaw ι κ J))) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (J + 1) => gaussV (E := κ) 1) 0
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (J + 1) => gaussV (E := ι) 1) 0
  have h3 := h1.prod (h2.prod (MeasurePreserving.id (gaussV (E := ι × κ) 1)))
  have h4 := (measurePreserving_prodAssoc (gaussV (E := κ) 1) (Measure.pi fun _ : Fin J => gaussV (E := κ) 1)
    (((gaussV (E := ι) 1).prod (Measure.pi fun _ : Fin J => gaussV (E := ι) 1)).prod (gaussV (E := ι × κ) 1))).comp h3
  have h5 := (MeasurePreserving.id (gaussV (E := κ) 1)).prod ((mp_swap12 (Measure.pi fun _ : Fin J => gaussV (E := κ) 1)
    (gaussV (E := ι) 1) ((Measure.pi fun _ : Fin J => gaussV (E := ι) 1).prod (gaussV (E := ι × κ) 1))).comp
    ((MeasurePreserving.id (Measure.pi fun _ : Fin J => gaussV (E := κ) 1)).prod (measurePreserving_prodAssoc (gaussV (E := ι) 1)
      (Measure.pi fun _ : Fin J => gaussV (E := ι) 1) (gaussV (E := ι × κ) 1))))
  exact h5.comp h4

attribute [local irreducible] Rr Cr in
set_option maxHeartbeats 1600000 in
/-- **Exploration.** With a parameter `θ`. -/
theorem explore (J : ℕ) : ∀ (Θ : Type) [MeasurableSpace Θ] (w : Θ → Fin J → (Fin J → ι → ℝ) → ι → ℝ)
    (u : Θ → Fin J → (Fin J → κ → ℝ) → κ → ℝ), (∀ j, Measurable fun q : Θ × (Fin J → ι → ℝ) => w q.1 j q.2) →
    (∀ j, Measurable fun q : Θ × (Fin J → κ → ℝ) => u q.1 j q.2) → (∀ θ, Adapted J (w θ) (u θ)) →
    ∃ Φ : Θ → Aux ι κ J → (ι × κ → ℝ), Measurable (Function.uncurry Φ) ∧
      (∀ θ, MeasurePreserving (Φ θ) (auxLaw ι κ J) (gaussV (E := ι × κ) 1)) ∧
      ∀ θ (a : Aux ι κ J) (j : Fin J) (x : ι),
        ∑ k, Φ θ a (x, k) * u θ j a.1 k = (a.1 j ⬝ᵥ u θ j a.1) * w θ j a.2.1 x +
          (u θ j a.1 ⬝ᵥ u θ j a.1) * (a.2.1 j x - ∑ i, if i ≤ j then (w θ i a.2.1 ⬝ᵥ a.2.1 j) * w θ i a.2.1 x else 0) := by
  induction J with
  | zero => exact fun Θ _ w u _ _ _ => ⟨fun _ q => q.2.2, by fun_prop, fun _ => measurePreserving_snd.comp measurePreserving_snd,
      fun _ _ j => j.elim0⟩
  | succ J ih =>
    intro Θ _ w u hmw hmu hA
    set w0 : Θ → ι → ℝ := fun θ => w θ 0 0 with hw0
    have hw0' : ∀ θ g, w θ 0 g = w0 θ := fun θ g => (hA θ).wa 0 g 0 fun i hi => absurd hi (Fin.not_lt_zero i)
    set u0 : Θ → (κ → ℝ) → κ → ℝ := fun θ h0 => u θ 0 (Fin.cons h0 0) with hu0
    have hu0' : ∀ θ h, u θ 0 h = u0 θ (h 0) := fun θ h => (hA θ).ua 0 h _ fun i hi => by
      rw [Fin.le_zero_iff.1 hi, Fin.cons_zero]
    have hmc : ∀ {E : Type} [Fintype E], Measurable fun q : (E → ℝ) × (Fin J → E → ℝ) => (Fin.cons q.1 q.2 : Fin (J + 1) → E → ℝ) := fun {E} _ =>
      measurable_pi_iff.2 fun i => by
        refine Fin.cases ?_ (fun l => ?_) i
        · simp only [Fin.cons_zero]; exact measurable_fst
        · simp only [Fin.cons_succ]; exact (measurable_pi_apply l).comp measurable_snd
    have hsub : ∀ (θ : Θ) (h0 : κ → ℝ) (g0 : ι → ℝ), Adapted J (fun j g' => w θ j.succ (Fin.cons g0 g')) (fun j h' => u θ j.succ (Fin.cons h0 h')) := fun θ h0 g0 =>
      { w1 := fun j g => (hA θ).w1 _ _
        u1 := fun j g => (hA θ).u1 _ _
        wo := fun i j g h => (hA θ).wo _ _ _ fun he => h (Fin.succ_injective _ he)
        uo := fun i j g h => (hA θ).uo _ _ _ fun he => h (Fin.succ_injective _ he)
        wa := fun j g g' hg => (hA θ).wa _ _ _ fun i => by
          refine Fin.cases (fun _ => rfl) (fun l hl => ?_) i
          simp only [Fin.cons_succ]; exact hg l (Fin.succ_lt_succ_iff.1 hl)
        ua := fun j g g' hg => (hA θ).ua _ _ _ fun i => by
          refine Fin.cases (fun _ => rfl) (fun l hl => ?_) i
          simp only [Fin.cons_succ]; exact hg l (Fin.succ_le_succ_iff.1 hl)
        hu := fun i j h hij => by
          have := (hA θ).hu i.succ j.succ (Fin.cons h0 h) (Fin.succ_lt_succ_iff.2 hij)
          rwa [Fin.cons_succ] at this }
    obtain ⟨Ψ, hΨm, hΨp, hΨ⟩ := ih (Θ × (κ → ℝ) × (ι → ℝ)) (fun θ' j g' => w θ'.1 j.succ (Fin.cons θ'.2.2 g'))
      (fun θ' j h' => u θ'.1 j.succ (Fin.cons θ'.2.1 h'))
      (fun j => (hmw j.succ).comp ((measurable_fst.comp measurable_fst).prodMk
        (hmc.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))))
      (fun j => (hmu j.succ).comp ((measurable_fst.comp measurable_fst).prodMk
        (hmc.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))))
      (fun θ' => hsub _ _ _)
    have hmw0 : Measurable w0 := (hmw 0).comp (measurable_id.prodMk measurable_const)
    have hmu0 : Measurable fun q : Θ × (κ → ℝ) => u0 q.1 q.2 :=
      (hmu 0).comp (measurable_fst.prodMk (hmc.comp (measurable_snd.prodMk measurable_const)))
    have hw01 : ∀ θ, w0 θ ⬝ᵥ w0 θ = 1 ∨ w0 θ = 0 := fun θ => (hA θ).w1 _ _
    have hu01 : ∀ θ h, u0 θ h ⬝ᵥ u0 θ h = 1 ∨ u0 θ h = 0 := fun θ h => (hA θ).u1 _ _
    have hΨm' : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J => Ψ (q.1, q.2.1, q.2.2.1) q.2.2.2 :=
      hΨm.comp ((measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hu0m : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J => u0 q.1 q.2.1 :=
      hmu0.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hg0m : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J => q.2.2.1 := by fun_prop
    have hh0m : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J => q.2.1 := by fun_prop
    have hCm : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J => Cr (u0 q.1 q.2.1) q.2.2.1 (Ψ (q.1, q.2.1, q.2.2.1) q.2.2.2) :=
      Measurable.comp (g := fun q : (κ → ℝ) × (ι → ℝ) × (ι × κ → ℝ) => Cr q.1 q.2.1 q.2.2) measurable_Cr (hu0m.prodMk (hg0m.prodMk hΨm'))
    have hRm : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J =>
        Rr (w0 q.1) q.2.1 (Cr (u0 q.1 q.2.1) q.2.2.1 (Ψ (q.1, q.2.1, q.2.2.1) q.2.2.2)) :=
      Measurable.comp (g := fun q : (ι → ℝ) × (κ → ℝ) × (ι × κ → ℝ) => Rr q.1 q.2.1 q.2.2) measurable_Rr
        ((hmw0.comp measurable_fst).prodMk (hh0m.prodMk hCm))
    have hsp : Measurable fun q : Θ × Aux ι κ (J + 1) => (q.1, q.2.1 0, q.2.2.1 0, ((Fin.tail q.2.1, Fin.tail q.2.2.1, q.2.2.2) : Aux ι κ J)) :=
      measurable_fst.prodMk ((mp_split (ι := ι) (κ := κ) J).measurable.comp measurable_snd)
    have hΦm := hRm.comp hsp
    refine ⟨fun θ a => Rr (w0 θ) (a.1 0) (Cr (u0 θ (a.1 0)) (a.2.1 0) (Ψ (θ, a.1 0, a.2.1 0) (Fin.tail a.1, Fin.tail a.2.1, a.2.2))),
      hΦm, fun θ => ?_, ?_⟩
    · have s1 : ∀ h0 : κ → ℝ, MeasurePreserving (fun q : (ι → ℝ) × Aux ι κ J => Cr (u0 θ h0) q.1 (Ψ (θ, h0, q.1) q.2))
          ((gaussV (E := ι) 1).prod (auxLaw ι κ J)) (gaussV (E := ι × κ) 1) := fun h0 =>
        (mp_Cr (hu01 θ h0)).comp ((MeasurePreserving.id (gaussV (E := ι) 1)).skew_product
          (g := fun g0 a => Ψ (θ, h0, g0) a)
          (hΨm'.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (ae_of_all _ fun g0 => (hΨp (θ, h0, g0)).map_eq))
      have s2 := (mp_Rr (κ := κ) (hw01 θ)).comp ((MeasurePreserving.id (gaussV (E := κ) 1)).skew_product
        (g := fun h0 (q : (ι → ℝ) × Aux ι κ J) => Cr (u0 θ h0) q.1 (Ψ (θ, h0, q.1) q.2))
        (hCm.comp (measurable_const.prodMk measurable_id)) (ae_of_all _ fun h0 => (s1 h0).map_eq))
      exact s2.comp (mp_split J)
    · rintro θ ⟨h, g, B⟩ j x
      simp only
      set M := Ψ (θ, h 0, g 0) (Fin.tail h, Fin.tail g, B) with hM
      have hR : ∀ (v : κ → ℝ) (N : ι × κ → ℝ) (y : ι), ∑ k, Rr (w0 θ) (h 0) N (y, k) * v k =
          ∑ k, N (y, k) * v k + w0 θ y * (h 0 ⬝ᵥ v - ∑ i, w0 θ i * ∑ k, N (i, k) * v k) := fun v N y => by
        have e : ∑ i, w0 θ i * ∑ k, N (i, k) * v k = ∑ k, (∑ i, w0 θ i * N (i, k)) * v k := by
          simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
        rw [e, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp only [Rr]; ring
      have hCc : ∀ (v : κ → ℝ) (y : ι), ∑ k, Cr (u0 θ (h 0)) (g 0) M (y, k) * v k =
          ∑ k, M (y, k) * v k + (u0 θ (h 0) ⬝ᵥ v) * (g 0 y - ∑ k, u0 θ (h 0) k * M (y, k)) := fun v y => by
        rw [dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp only [Cr]; ring
      rw [hR]
      refine Fin.cases ?_ (fun l => ?_) j
      · rw [hu0', hw0', Fin.sum_univ_succ]
        have e1 : ∑ i : Fin J, (if i.succ ≤ (0 : Fin (J + 1)) then (w θ i.succ g ⬝ᵥ g 0) * w θ i.succ g x else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => if_neg (by simp)
        rw [e1, if_pos le_rfl, add_zero, hw0']
        rcases hu01 θ (h 0) with h1 | h1
        · have e2 : ∀ y, ∑ k, Cr (u0 θ (h 0)) (g 0) M (y, k) * u0 θ (h 0) k = g 0 y := fun y => by
            rw [hCc, h1, one_mul, Finset.sum_congr rfl fun k _ => mul_comm (M (y, k)) _]; ring
          simp only [e2, h1]; rw [show ∑ i, w0 θ i * g 0 i = w0 θ ⬝ᵥ g 0 from rfl]; ring
        · simp [h1, hCc]
      · have hne : (0 : Fin (J + 1)) ≠ l.succ := (Fin.succ_ne_zero l).symm
        have e0 : u0 θ (h 0) ⬝ᵥ u θ l.succ h = 0 := by rw [← hu0']; exact (hA θ).uo _ _ _ hne
        have e1 : h 0 ⬝ᵥ u θ l.succ h = 0 := (hA θ).hu _ _ _ (Fin.succ_pos l)
        have hch : (Fin.cons (h 0) (Fin.tail h) : Fin (J + 1) → κ → ℝ) = h := Fin.cons_self_tail h
        have hcg : (Fin.cons (g 0) (Fin.tail g) : Fin (J + 1) → ι → ℝ) = g := Fin.cons_self_tail g
        have e2 : ∀ y, ∑ k, Cr (u0 θ (h 0)) (g 0) M (y, k) * u θ l.succ h k = (h l.succ ⬝ᵥ u θ l.succ h) * w θ l.succ g y +
            (u θ l.succ h ⬝ᵥ u θ l.succ h) * (g l.succ y - ∑ i : Fin J, if i ≤ l then (w θ i.succ g ⬝ᵥ g l.succ) * w θ i.succ g y else 0) := fun y => by
          have := hΨ (θ, h 0, g 0) (Fin.tail h, Fin.tail g, B) l y
          simp only [hch, hcg] at this
          rw [hCc, e0, zero_mul, add_zero, hM, this]; rfl
        have e3 : ∑ i, w0 θ i * ((h l.succ ⬝ᵥ u θ l.succ h) * w θ l.succ g i +
            (u θ l.succ h ⬝ᵥ u θ l.succ h) * (g l.succ i - ∑ i' : Fin J, if i' ≤ l then (w θ i'.succ g ⬝ᵥ g l.succ) * w θ i'.succ g i else 0)) =
            (u θ l.succ h ⬝ᵥ u θ l.succ h) * (w0 θ ⬝ᵥ g l.succ) := by
          have o : ∀ i : Fin J, ∑ y, w0 θ y * w θ i.succ g y = 0 := fun i => by
            have := (hA θ).wo 0 i.succ g (Fin.succ_ne_zero i).symm
            rw [hw0'] at this; exact this
          have e : ∀ i, w0 θ i * ((h l.succ ⬝ᵥ u θ l.succ h) * w θ l.succ g i +
              (u θ l.succ h ⬝ᵥ u θ l.succ h) * (g l.succ i - ∑ i' : Fin J, if i' ≤ l then (w θ i'.succ g ⬝ᵥ g l.succ) * w θ i'.succ g i else 0)) =
              (h l.succ ⬝ᵥ u θ l.succ h) * (w0 θ i * w θ l.succ g i) + (u θ l.succ h ⬝ᵥ u θ l.succ h) * (w0 θ i * g l.succ i) -
              (u θ l.succ h ⬝ᵥ u θ l.succ h) * ∑ i' : Fin J, (if i' ≤ l then w θ i'.succ g ⬝ᵥ g l.succ else 0) * (w0 θ i * w θ i'.succ g i) := fun i => by
            have : ∑ i' : Fin J, (if i' ≤ l then w θ i'.succ g ⬝ᵥ g l.succ else 0) * (w0 θ i * w θ i'.succ g i) =
                w0 θ i * ∑ i' : Fin J, if i' ≤ l then (w θ i'.succ g ⬝ᵥ g l.succ) * w θ i'.succ g i else 0 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => by split_ifs <;> ring
            rw [this]; ring
          rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, o l,
            ← Finset.mul_sum, Finset.sum_comm]
          have : ∑ i' : Fin J, ∑ i, (if i' ≤ l then w θ i'.succ g ⬝ᵥ g l.succ else 0) * (w0 θ i * w θ i'.succ g i) = 0 :=
            Finset.sum_eq_zero fun i' _ => by rw [← Finset.mul_sum, o i', mul_zero]
          rw [this]; simp only [dotProduct]; ring
        simp only [e2]
        rw [e3, e1, Fin.sum_univ_succ, if_pos (Fin.zero_le _), hw0']
        simp only [Fin.succ_le_succ_iff]
        ring

end Explore

end GaussianComparison.Attention
