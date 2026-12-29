/-
Paper V, `app:cavity`: the new column.

Coefficients of the fields, the covariances, and the distance of the added column from its limit.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavMom

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

/-! ### Coefficients on a sum of index sets -/

section Coef

variable {A B' J : Type}

/-- Coefficients on `A ⊕ B`. -/
def sumF (f : A →₀ ℝ) (g : B' →₀ ℝ) : A ⊕ B' →₀ ℝ := f.mapDomain Sum.inl + g.mapDomain Sum.inr

lemma lc_sumF (a : A → ℝ) (b : B' → ℝ) (f : A →₀ ℝ) (g : B' →₀ ℝ) : lc (Sum.elim a b) (sumF f g) = lc a f + lc b g := by
  unfold sumF; rw [map_add, lc_mapDomain, lc_mapDomain]; rfl

lemma sumF_coe (f : A →₀ ℝ) (g : B' →₀ ℝ) : ⇑(sumF f g) = Sum.elim f g := by
  classical
  funext x
  unfold sumF
  rw [Finsupp.add_apply]
  rcases x with a | b
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]; simp
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]; simp

lemma sumF_dot (f f' : A →₀ ℝ) (g g' : B' →₀ ℝ) : lc (sumF f g) (sumF f' g') = lc f f' + lc g g' := by
  rw [sumF_coe f g, lc_sumF]

/-- Coefficients on the rows. -/
def rwF (n : ℕ) (w : ℕ → J →₀ ℝ) : ℕ × J →₀ ℝ := ∑ i ∈ range n, (w i).mapDomain fun j => (i, j)

lemma lc_rwF (ζ : ℕ × J → ℝ) (n : ℕ) (w : ℕ → J →₀ ℝ) : lc ζ (rwF n w) = ∑ i ∈ range n, lc (rw' ζ i) (w i) := by
  unfold rwF; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => lc_mapDomain _ _

lemma rwF_row {n i : ℕ} (hi : i < n) (w : ℕ → J →₀ ℝ) : rw' (⇑(rwF n w)) i = ⇑(w i) := by
  classical
  funext j
  show rwF n w (i, j) = w i j
  unfold rwF
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
  · exact Finsupp.mapDomain_apply_of_injective (fun a b h => (Prod.mk.inj h).2) _ _
  · intro i' _ hne
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨j', h⟩; exact hne (Prod.mk.inj h).1

lemma rwF_dot (n : ℕ) (w w' : ℕ → J →₀ ℝ) : lc (rwF n w) (rwF n w') = ∑ i ∈ range n, lc (w i) (w' i) := by
  rw [lc_rwF]; exact Finset.sum_congr rfl fun i hi => by rw [rwF_row (Finset.mem_range.1 hi)]

end Coef

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-- `s² Σ_i G(y_i)G(y_i')ᵀ`. -/
def RG (B : CavB k m) (s : ℝ) (x : ℕ × (ℕ × ℕ → ℝ)) (c c' : Fin p → Fin m) : KM k :=
  Matrix.of fun a b => s ^ 2 * ∑ i ∈ range x.1, B.G (B.y s x.2 c i) a * B.G (B.y s x.2 c' i) b

/-- `s² Σ_i D²u(y_i)`. -/
def RH (B : CavB k m) (s : ℝ) (x : ℕ × (ℕ × ℕ → ℝ)) (c : Fin p → Fin m) : KM k :=
  Matrix.of fun a b => s ^ 2 * ∑ i ∈ range x.1, B.Hs (B.y s x.2 c i) a b

/-- The limits of the row averages. -/
structure RowLim (B : CavB k m) (r : ℕ) (ℓ : ℕ → KM k) (Sb Hb' : KM k) : Prop where
  mono : MonoT r ℓ
  psd : (Sb - ℓ r).PosSemidef
  bℓ : ∀ l ≤ r, ∀ a b, |ℓ l a b| ≤ B.L ^ 2
  bS : ∀ a b, |Sb a b| ≤ B.L ^ 2
  bH : ∀ a b, |Hb' a b| ≤ B.L

/-- The distance of the row averages from their limits. -/
def eCI (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (ℓ : ℕ → KM k) (Sb Hb' : KM k) (ω : OX k p T) : ℝ :=
  av2 (Gs B r T z s p ω) (fun c c' => n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1))) +
    (∫ c, n1 (RG B s ω.1 c.2 c.2 - B.α • Sb) ∂Gs B r T z s p ω + ∫ c, n1 (RH B s ω.1 c.2 - B.α • Hb') ∂Gs B r T z s p ω)

/-- The distance of the type from its limit. -/
def eTI (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (νb : Fin m → ℝ) (ω : OX k p T) : ℝ :=
  ∫ c, ∑ x, |typ c.2 x - νb x| ∂Gs B r T z s p ω

/-! ### The exponent of the new column -/

/-- The perturbation of the rows. -/
def DN (B : CavB k m) (s : ℝ) (q : (Fin p → Fin m) × Fin m) (a : Fin k) : Unit →₀ ℝ := Finsupp.single () (s * B.V q.2 a)

/-- The change of the deterministic part. -/
def XN (B : CavB k m) (r : ℕ) (z : ZPar k m t) (q : (Fin p → Fin m) × Fin m) : ℝ := B.Dd r z (Fin.snoc q.1 q.2 : Fin (p + 1) → Fin m) - B.Dd r z q.1

/-- The new coordinate of the outer field. -/
def χN (B : CavB k m) (r p : ℕ) (q : Cf r p m × Fin m) : List ℕ × Fin k →₀ ℝ :=
  lift q.1.1 fun l => toF fun a => -B.lam * √B.α * √(B.c * inc r l) * B.V q.2 a

/-- The coefficients of the effective field. -/
def φN (B : CavB k m) (s : ℝ) (x : ℕ × (ℕ × ℕ → ℝ)) (c : Cf r p m) (a : Fin k) : (ℕ × Unit) ⊕ (List ℕ × Fin k) →₀ ℝ :=
  sumF (rwF x.1 fun i => Finsupp.single () (-B.lam * s * B.G (B.y s x.2 c.2 i) a)) (lift c.1 fun l => toF fun a' => -B.lam * √B.α * √(B.c * inc r l) * if a' = a then 1 else 0)

/-- The effective deterministic part. -/
def θN (B : CavB k m) (r : ℕ) (z : ZPar k m t) (s : ℝ) (x : ℕ × (ℕ × ℕ → ℝ)) (q : Cf r p m × Fin m) : ℝ :=
  -(B.lam / 2) * (B.V q.2 ⬝ᵥ (RH B s x q.1.2 *ᵥ B.V q.2)) + XN B r z (q.1.2, q.2)

/-- `v_x(h) = −h·x`. -/
def vN (B : CavB k m) (x : Fin m) (h : Fin k → ℝ) : ℝ := -(h ⬝ᵥ B.V x)

lemma DN_dot (q : (Fin p → Fin m) × Fin m) (a b : Fin k) : lc (DN B s q a) (DN B s q b) = s ^ 2 * (B.V q.2 a * B.V q.2 b) := by
  unfold DN; rw [lc_single, Finsupp.single_eq_same]; ring

/-- **The approximate exponent of the new column** is linear in the effective field. -/
lemma Wa_new (q : ((ℕ × (ℕ × ℕ → ℝ)) × TX (CI k p T)) × YY Unit (List ℕ × Fin k)) (c : Cf r p m × Fin m) :
    Wa B.lam B.G B.Hs (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) q c =
      Wt' (vN B) (θN B r z s q.1.1) (fun c => φN B s q.1.1 c.1) (Sum.elim q.2.1 q.2.2) c := by
  have h1 : SA B.G B.Hs (DN B s (c.1.2, c.2)) (B.y s q.1.1.2 c.1.2) q.1.1.1 q.2.1 =
      ∑ a, (∑ i ∈ range q.1.1.1, rw' q.2.1 i () * (s * B.G (B.y s q.1.1.2 c.1.2 i) a)) * B.V c.2 a + 1 / 2 * (B.V c.2 ⬝ᵥ (RH B s q.1.1 c.1.2 *ᵥ B.V c.2)) := by
    unfold SA wR
    rw [Finset.sum_add_distrib]
    congr 1
    · simp only [dotProduct, dl', DN, lc_single, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    · unfold hC
      rw [← Finset.mul_sum]; congr 1
      simp only [DN_dot, dotProduct, mulVec, RH, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : lc q.2.2 (χN B r p c) = ∑ a, lc q.2.2 (lift c.1.1 fun l => toF fun a' => -B.lam * √B.α * √(B.c * inc r l) * if a' = a then 1 else 0) * B.V c.2 a := by
    unfold χN
    simp only [lc_lift, bEv_toF]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
  have h3 : ∀ a, lc (Sum.elim q.2.1 q.2.2) (φN B s q.1.1 c.1 a) = -B.lam * ∑ i ∈ range q.1.1.1, rw' q.2.1 i () * (s * B.G (B.y s q.1.1.2 c.1.2 i) a) +
      lc q.2.2 (lift c.1.1 fun l => toF fun a' => -B.lam * √B.α * √(B.c * inc r l) * if a' = a then 1 else 0) := fun a => by
    unfold φN
    rw [lc_sumF, lc_rwF]; congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [lc_single]; ring
  unfold Wa Wt' θN vN
  simp only [dotProduct, h3]
  rw [h1, h2]
  simp only [dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- The covariance of the effective field. -/
lemma φN_dot (hB : B.OK) (x : ℕ × (ℕ × ℕ → ℝ)) (c c' : Cf r p m) (a b : Fin k) : lc (φN B s x c a) (φN B s x c' b) =
    B.lam ^ 2 * RG B s x c.2 c'.2 a b + B.lam ^ 2 * B.α * (B.c * (1 + meet c.1 c'.1 * dl r)) * if a = b then 1 else 0 := by
  unfold φN
  rw [sumF_dot, rwF_dot, dot_lift_toF]
  congr 1
  · unfold RG; rw [Matrix.of_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [lc_single, Finsupp.single_eq_same]; ring
  · have h1 : ∀ l, ∑ i, -B.lam * √B.α * √(B.c * inc r l) * (if i = a then (1 : ℝ) else 0) * (-B.lam * √B.α * √(B.c * inc r l) * if i = b then 1 else 0) =
        B.lam ^ 2 * B.α * B.c * (if a = b then 1 else 0) * inc r l := fun l => by
      rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (by simp)]
      have h2 : √B.α * √B.α = B.α := Real.mul_self_sqrt hB.hα.le
      have h3 : √(B.c * inc r l) * √(B.c * inc r l) = B.c * inc r l := Real.mul_self_sqrt (mul_nonneg hB.hc.1.le (inc_nonneg r l))
      rw [if_pos rfl]
      calc _ = B.lam ^ 2 * (√B.α * √B.α) * (√(B.c * inc r l) * √(B.c * inc r l)) * (if a = b then 1 else 0) := by ring
        _ = _ := by rw [h2, h3]; ring
    simp only [h1]
    have h4 := sum_inc r (Nat.findGreatest_le (P := fun l => anc c.1 l = anc c'.1 l) r)
    have h5 : ∀ l, (if l ≤ meet c.1 c'.1 then B.lam ^ 2 * B.α * B.c * (if a = b then (1 : ℝ) else 0) * inc r l else 0) =
        B.lam ^ 2 * B.α * B.c * (if a = b then 1 else 0) * (if l ≤ meet c.1 c'.1 then inc r l else 0) := fun l => by split_ifs <;> ring
    simp only [h5]
    rw [← Finset.mul_sum]
    unfold meet at *
    rw [h4]; ring

/-! ### The deterministic part -/

/-- The indicator of `x`. -/
def ix (x a : Fin m) : ℝ := if x = a then 1 else 0

lemma ix_mem (x a : Fin m) : 0 ≤ ix x a ∧ ix x a ≤ 1 := by unfold ix; split_ifs <;> norm_num

lemma typ_snoc (hp : 0 < p) (c : Fin p → Fin m) (x a : Fin m) : typ (Fin.snoc c x : Fin (p + 1) → Fin m) a = typ c a + (ix x a - typ c a) / (p + 1) := by
  have h1 : ∀ {q : ℕ} (c : Fin q → Fin m), typ c a = (∑ i, ix (c i) a) / q := fun c => by
    unfold typ ix; rw [Finset.sum_boole]
  have hp' : (p : ℝ) ≠ 0 := by positivity
  rw [h1, h1 c, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  push_cast
  field_simp; ring

/-- The tangent of `Υ`: the potential felt by one coordinate. -/
def Ux (B : CavB k m) (ν' : Fin m → ℝ) (x : Fin m) : ℝ := B.vk * ∑ a, ((ν' a - B.ν a) ^ 2 + 2 * (ν' a - B.ν a) * (ix x a - ν' a))

lemma pow34 (hp : 0 < p) : 0 ≤ ((p : ℝ) + 1) ^ (3 / 4 : ℝ) - (p : ℝ) ^ (3 / 4 : ℝ) ∧
    ((p : ℝ) + 1) ^ (3 / 4 : ℝ) - (p : ℝ) ^ (3 / 4 : ℝ) ≤ ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ) ∧
    ((p : ℝ) + 1) ^ (3 / 4 : ℝ) / (p + 1) = ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ) ∧ 0 < ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ) ∧ ((p : ℝ) + 1)⁻¹ ≤ ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ) ∧
    ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ) ≤ 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have h1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have e1 : ((p : ℝ) + 1) ^ (3 / 4 : ℝ) = ((p : ℝ) + 1) * ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_one_add' h1.le (by norm_num)]; norm_num
  have e2 : (p : ℝ) ^ (3 / 4 : ℝ) = (p : ℝ) * (p : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_one_add' hp0.le (by norm_num)]; norm_num
  have h2 : ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ) ≤ (p : ℝ) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos hp0 (by linarith) (by norm_num)
  have h3 : 0 < ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos h1 _
  refine ⟨sub_nonneg.2 (Real.rpow_le_rpow hp0.le (by linarith) (by norm_num)), ?_, ?_, h3, ?_, Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)⟩
  · rw [e1, e2]; nlinarith
  · rw [e1]; field_simp
  · rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

lemma sum_typ (hp : 0 < p) (c : Fin p → Fin m) : ∑ a, typ c a = 1 := by
  have h1 : ∀ a, typ c a = (∑ i, ix (c i) a) / p := fun a => by unfold typ ix; rw [Finset.sum_boole]
  simp only [h1]
  rw [← Finset.sum_div, Finset.sum_comm]
  have h2 : ∀ i, ∑ a, ix (c i) a = 1 := fun i => by unfold ix; simp
  simp only [h2]
  simp [hp.ne']

lemma sum_ix (x : Fin m) : ∑ a, ix x a = 1 := by unfold ix; simp

/-- **The change of the deterministic part**, up to `O(p^{−1/4})`. -/
lemma XN_near (hB : B.OK) (hp : 0 < p) (hz : Z3 z) (c : Fin p → Fin m) (x : Fin m) :
    |XN B r z (c, x) - (-(B.lam ^ 2 * B.α / 2 * (B.c * (1 + r * dl r)) * (B.V x ⬝ᵥ B.V x)) - Ux B (typ c) x)| ≤ (9 + B.vk * m) * ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := pow34 hp
  have hN : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  set N := (p : ℝ) + 1
  set τ := N ^ (-(1 / 4) : ℝ)
  have e0 : (p : ℝ) = N - 1 := by simp [N]
  have eU : N * B.Ups (typ (Fin.snoc c x : Fin (p + 1) → Fin m)) - p * B.Ups (typ c) = Ux B (typ c) x + B.vk * ∑ a, (ix x a - typ c a) ^ 2 / N := by
    unfold CavB.Ups Ux
    rw [show N * (B.vk * ∑ a, (typ (Fin.snoc c x : Fin (p + 1) → Fin m) a - B.ν a) ^ 2) - ↑p * (B.vk * ∑ a, (typ c a - B.ν a) ^ 2) =
      B.vk * (N * ∑ a, (typ (Fin.snoc c x : Fin (p + 1) → Fin m) a - B.ν a) ^ 2 - p * ∑ a, (typ c a - B.ν a) ^ 2) by ring, ← mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [typ_snoc hp]
    have hN' : N ≠ 0 := hN.ne'
    have e3 : ∀ A D : ℝ, N * (A + D / N) ^ 2 - (N - 1) * A ^ 2 = A ^ 2 + 2 * A * D + D ^ 2 / N := fun A D => by field_simp; ring
    have e4 := e3 (typ c a - B.ν a) (ix x a - typ c a)
    rw [← e0] at e4
    rw [← e4]; ring
  have eZ : N ^ (3 / 4 : ℝ) * ∑ a, z (.inl a) * typ (Fin.snoc c x : Fin (p + 1) → Fin m) a - (p : ℝ) ^ (3 / 4 : ℝ) * ∑ a, z (.inl a) * typ c a =
      (N ^ (3 / 4 : ℝ) - (p : ℝ) ^ (3 / 4 : ℝ)) * (∑ a, z (.inl a) * typ c a) + τ * ∑ a, z (.inl a) * (ix x a - typ c a) := by
    rw [← h3]
    have : ∑ a, z (.inl a) * typ (Fin.snoc c x : Fin (p + 1) → Fin m) a = ∑ a, z (.inl a) * typ c a + (∑ a, z (.inl a) * (ix x a - typ c a)) / N := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [typ_snoc hp]; ring
    rw [this]; ring
  have eV : ∑ j, B.V ((Fin.snoc c x : Fin (p + 1) → Fin m) j) ⬝ᵥ B.V ((Fin.snoc c x : Fin (p + 1) → Fin m) j) = ∑ j, B.V (c j) ⬝ᵥ B.V (c j) + B.V x ⬝ᵥ B.V x := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have eX : XN B r z (c, x) - (-(B.lam ^ 2 * B.α / 2 * (B.c * (1 + r * dl r)) * (B.V x ⬝ᵥ B.V x)) - Ux B (typ c) x) =
      -(B.vk * ∑ a, (ix x a - typ c a) ^ 2 / N) + ((N ^ (3 / 4 : ℝ) - (p : ℝ) ^ (3 / 4 : ℝ)) * (∑ a, z (.inl a) * typ c a) + τ * ∑ a, z (.inl a) * (ix x a - typ c a)) := by
    rw [← eZ]
    unfold XN CavB.Dd
    simp only [eV]
    push_cast
    linear_combination -eU
  rw [eX]
  have b1 : |∑ a, z (.inl a) * typ c a| ≤ 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ a, 3 * typ c a := Finset.sum_le_sum fun a _ => by
          rw [abs_mul, abs_of_nonneg (typ_mem c a).1]; exact mul_le_mul_of_nonneg_right (hz _) (typ_mem c a).1
      _ = 3 := by rw [← Finset.mul_sum, sum_typ hp]; ring
  have b2 : |∑ a, z (.inl a) * (ix x a - typ c a)| ≤ 6 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ a, 3 * (ix x a + typ c a) := Finset.sum_le_sum fun a _ => by
          rw [abs_mul]; refine mul_le_mul (hz _) ?_ (abs_nonneg _) (by norm_num)
          rw [abs_le]; have := typ_mem c a; have := ix_mem x a; constructor <;> linarith
      _ = 6 := by rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_typ hp, sum_ix]; norm_num
  have b3 : 0 ≤ ∑ a, (ix x a - typ c a) ^ 2 / N ∧ ∑ a, (ix x a - typ c a) ^ 2 / N ≤ m * τ := by
    refine ⟨Finset.sum_nonneg fun a _ => by positivity, ?_⟩
    calc _ ≤ ∑ _a : Fin m, τ := Finset.sum_le_sum fun a _ => by
          refine le_trans ?_ h5
          rw [div_eq_mul_inv]
          refine mul_le_of_le_one_left (by positivity) ?_
          have := typ_mem c a; have := ix_mem x a
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
      _ = _ := by simp
  have hv := hB.hvk
  have c1 : |-(B.vk * ∑ a, (ix x a - typ c a) ^ 2 / N)| ≤ B.vk * (m * τ) := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg hv b3.1)]; exact mul_le_mul_of_nonneg_left b3.2 hv
  have c2 : |(N ^ (3 / 4 : ℝ) - (p : ℝ) ^ (3 / 4 : ℝ)) * (∑ a, z (.inl a) * typ c a)| ≤ τ * 3 := by
    rw [abs_mul, abs_of_nonneg h1]; exact mul_le_mul h2 b1 (abs_nonneg _) h4.le
  have c3 : |τ * ∑ a, z (.inl a) * (ix x a - typ c a)| ≤ τ * 6 := by
    rw [abs_mul, abs_of_pos h4]; exact mul_le_mul_of_nonneg_left b2 h4.le
  have := abs_add_le (-(B.vk * ∑ a, (ix x a - typ c a) ^ 2 / N)) ((N ^ (3 / 4 : ℝ) - (p : ℝ) ^ (3 / 4 : ℝ)) * (∑ a, z (.inl a) * typ c a) + τ * ∑ a, z (.inl a) * (ix x a - typ c a))
  have := abs_add_le ((N ^ (3 / 4 : ℝ) - (p : ℝ) ^ (3 / 4 : ℝ)) * (∑ a, z (.inl a) * typ c a)) (τ * ∑ a, z (.inl a) * (ix x a - typ c a))
  linarith

/-- The potential is Lipschitz in the type. -/
lemma Ux_lip (hB : B.OK) {ν₁ ν₂ : Fin m → ℝ} (h₁ : ∀ a, 0 ≤ ν₁ a ∧ ν₁ a ≤ 1) (h₂ : ∀ a, 0 ≤ ν₂ a ∧ ν₂ a ≤ 1) (x : Fin m) :
    |Ux B ν₁ x - Ux B ν₂ x| ≤ 6 * B.vk * ∑ a, |ν₁ a - ν₂ a| := by
  have hν : ∀ a, 0 ≤ B.ν a ∧ B.ν a ≤ 1 := fun a => ⟨hB.hν.1 a, by
    have := Finset.single_le_sum (f := B.ν) (fun a _ => hB.hν.1 a) (Finset.mem_univ a); rw [hB.hν.2] at this; exact this⟩
  unfold Ux
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hB.hvk, mul_comm (6 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB.hvk
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have e : (ν₁ a - B.ν a) ^ 2 + 2 * (ν₁ a - B.ν a) * (ix x a - ν₁ a) - ((ν₂ a - B.ν a) ^ 2 + 2 * (ν₂ a - B.ν a) * (ix x a - ν₂ a)) =
      (ν₁ a - ν₂ a) * (2 * ix x a - ν₁ a - ν₂ a) := by ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := h₁ a; have := h₂ a; have := ix_mem x a
  rw [abs_le]; constructor <;> linarith

lemma Ux_abs (hB : B.OK) {ν₁ : Fin m → ℝ} (h₁ : ∀ a, 0 ≤ ν₁ a ∧ ν₁ a ≤ 1) (x : Fin m) : |Ux B ν₁ x| ≤ 3 * B.vk * m := by
  have hν : ∀ a, 0 ≤ B.ν a ∧ B.ν a ≤ 1 := fun a => ⟨hB.hν.1 a, by
    have := Finset.single_le_sum (f := B.ν) (fun a _ => hB.hν.1 a) (Finset.mem_univ a); rw [hB.hν.2] at this; exact this⟩
  unfold Ux
  rw [abs_mul, abs_of_nonneg hB.hvk]
  have : |∑ a, ((ν₁ a - B.ν a) ^ 2 + 2 * (ν₁ a - B.ν a) * (ix x a - ν₁ a))| ≤ ∑ _a : Fin m, (3 : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
      have h1 := h₁ a; have h2 := hν a; have h3 := ix_mem x a
      have a1 : |ν₁ a - B.ν a| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have a2 : |ix x a - ν₁ a| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      refine (abs_add_le _ _).trans ?_
      have a3 : |(ν₁ a - B.ν a) ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) a1
      have a4 : |2 * (ν₁ a - B.ν a) * (ix x a - ν₁ a)| ≤ 2 := by
        rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_one₀ a1 (abs_nonneg _) a2; linarith
      linarith)
  have h2 := mul_le_mul_of_nonneg_left this hB.hvk
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

lemma rdl (r : ℕ) : 0 ≤ (r : ℝ) * dl r ∧ (r : ℝ) * dl r ≤ 1 := by
  unfold dl
  refine ⟨by positivity, ?_⟩
  rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith

/-- The bound of the change of the deterministic part. -/
def CXN (B : CavB k m) : ℝ := B.lam ^ 2 * B.α + 4 * B.vk * m + 9

lemma VV_le (hB : B.OK) (x : Fin m) : 0 ≤ B.V x ⬝ᵥ B.V x ∧ B.V x ⬝ᵥ B.V x ≤ 1 := ⟨by
  have : 0 ≤ ∑ a, B.V x a * B.V x a := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  exact this, hB.hU x⟩

/-- The strength of the outer field at the leaves. -/
lemma cr_le (hB : B.OK) : 0 ≤ B.lam ^ 2 * B.α * (B.c * (1 + r * dl r)) ∧ B.lam ^ 2 * B.α * (B.c * (1 + r * dl r)) ≤ 2 * (B.lam ^ 2 * B.α) := by
  have h1 := rdl r
  have h2 := hB.hc
  have h3 : 0 ≤ B.lam ^ 2 * B.α := mul_nonneg (sq_nonneg _) hB.hα.le
  have h4 : 0 ≤ B.c * (1 + r * dl r) := mul_nonneg h2.1.le (by linarith)
  have h5 : B.c * (1 + r * dl r) ≤ 1 * 2 := mul_le_mul h2.2 (by linarith) (by linarith) (by norm_num)
  exact ⟨mul_nonneg h3 h4, by nlinarith⟩

lemma XN_abs (hB : B.OK) (hp : 0 < p) (hz : Z3 z) (q : (Fin p → Fin m) × Fin m) : |XN B r z q| ≤ CXN B := by
  have h1 := XN_near (r := r) hB hp hz q.1 q.2
  have h2 := Ux_abs hB (typ_mem q.1) q.2
  obtain ⟨-, -, -, h4, -, h5⟩ := pow34 hp
  obtain ⟨h6, h7⟩ := cr_le (r := r) hB
  obtain ⟨h8, h9⟩ := VV_le hB q.2
  have h10 : (9 + B.vk * m) * ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ) ≤ (9 + B.vk * m) * 1 := mul_le_mul_of_nonneg_left h5 (add_nonneg (by norm_num) (mul_nonneg hB.hvk (Nat.cast_nonneg _)))
  have h11 : |-(B.lam ^ 2 * B.α / 2 * (B.c * (1 + r * dl r)) * (B.V q.2 ⬝ᵥ B.V q.2)) - Ux B (typ q.1) q.2| ≤ B.lam ^ 2 * B.α + 3 * B.vk * m := by
    refine (abs_sub _ _).trans (add_le_add ?_ h2)
    rw [abs_neg, show B.lam ^ 2 * B.α / 2 * (B.c * (1 + r * dl r)) * (B.V q.2 ⬝ᵥ B.V q.2) = B.lam ^ 2 * B.α * (B.c * (1 + r * dl r)) / 2 * (B.V q.2 ⬝ᵥ B.V q.2) by ring,
      abs_of_nonneg (mul_nonneg (by linarith) h8)]
    calc _ ≤ B.lam ^ 2 * B.α * (B.c * (1 + r * dl r)) / 2 * 1 := mul_le_mul_of_nonneg_left h9 (by linarith)
      _ ≤ _ := by linarith
  have h12 := abs_sub_abs_le_abs_sub (XN B r z q) (-(B.lam ^ 2 * B.α / 2 * (B.c * (1 + r * dl r)) * (B.V q.2 ⬝ᵥ B.V q.2)) - Ux B (typ q.1) q.2)
  unfold CXN
  have h1' : |XN B r z q - (-(B.lam ^ 2 * B.α / 2 * (B.c * (1 + r * dl r)) * (B.V q.2 ⬝ᵥ B.V q.2)) - Ux B (typ q.1) q.2)| ≤ (9 + B.vk * m) * ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ) := h1
  linarith

end GaussianComparison.Cascade.Cav
