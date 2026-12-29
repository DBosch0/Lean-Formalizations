/-
Paper V, `lem:twopoint_k`: two-point sets `Λ = {x₋, x₊}`.

* Cascade Girsanov (`casc_lin`): a leaf `L + Σ_l b_l·ω_l` with standard Gaussian marks has the recursion of `L` with the
  marks shifted by `ζ_l b_l`, plus `Σ_l ζ_l|b_l|²/2` (Gaussian integration against `e^{ζ b·z}` at each level, `gauss_shift`).
-/
import GaussianComparison.Cascade.GType
import GaussianComparison.Cascade.Product
import GaussianComparison.Limit.CubeSMPhi
import GaussianComparison.Limit.CubeLM

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k m : ℕ}

/-! ### Maps acting on one level -/

section OneLevel

variable {M : Type*} [MeasurableSpace M] {r : ℕ} {P : ℕ → Measure M}

/-- Change one coordinate of a branch by `g`. -/
def updG (i : Fin (r + 1)) (g : M → M) (ω : Branch M r) : Branch M r := Function.update ω i (g (ω i))

/-- A map acting on a level that the recursion has not yet integrated commutes with the recursion. -/
lemma xrec_updG (L : Branch M r → ℝ) (i : Fin (r + 1)) (g : M → M) :
    ∀ m ≤ r, (i : ℕ) ≤ r - m → ∀ ω, Xrec P (fun ω => L (updG i g ω)) m ω = Xrec P L m (updG i g ω)
  | 0, _, _, ω => rfl
  | m + 1, hm, hi, ω => by
      have ih := xrec_updG L i g m (by omega) (by omega)
      simp only [Xrec]
      congr 2
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ih]
      congr 3
      have hne : (⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ : Fin (r + 1)) ≠ i := by
        intro h; have := congrArg Fin.val h; simp only at this; omega
      unfold updG
      rw [Function.update_of_ne hne.symm, Function.update_comm hne]

end OneLevel

/-! ### Cascade Girsanov -/

section Gir

variable {r : ℕ}

/-- The shift `ω_l ↦ ω_l + ζ_l b_l` at the levels `l > r − m`. -/
def shL (b : Fin (r + 1) → Fin k → ℝ) (m : ℕ) (ω : Branch (Fin k → ℝ) r) : Branch (Fin k → ℝ) r :=
  fun l => if r - m < (l : ℕ) then ω l + zt r l • b l else ω l

lemma shL_zero (b : Fin (r + 1) → Fin k → ℝ) (ω : Branch (Fin k → ℝ) r) : shL b 0 ω = ω := by
  funext l; have := l.2; simp only [shL]; rw [if_neg (by omega)]

lemma shL_succ (b : Fin (r + 1) → Fin k → ℝ) {m : ℕ} (hm : m + 1 ≤ r) (ω : Branch (Fin k → ℝ) r) :
    shL b (m + 1) ω = shL b m (updG ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      (fun z => z + zt r (r - m) • b ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩) ω) := by
  funext l
  simp only [shL, updG]
  by_cases hl : (l : ℕ) = r - m
  · have hl' : l = ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ := Fin.ext hl
    subst hl'
    simp only [Function.update_self]
    rw [if_pos (show r - (m + 1) < r - m by omega), if_neg (show ¬ r - m < r - m by omega)]
  · have hne : l ≠ ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ := fun h => hl (by rw [h])
    rw [Function.update_of_ne hne]
    by_cases h2 : r - m < (l : ℕ)
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]

lemma LipB.comp_shL {K : ℝ} {L : Branch (Fin k → ℝ) r → ℝ} (hL : LipB K L) (b : Fin (r + 1) → Fin k → ℝ) (m : ℕ) :
    LipB K fun ω => L (shL b m ω) := fun ω ω' => by
  refine (hL (shL b m ω) (shL b m ω')).trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [shL]
  split_ifs <;> simp

/-- `Σ_l b_l·ω_l`. -/
def linB (b : Fin (r + 1) → Fin k → ℝ) (ω : Branch (Fin k → ℝ) r) : ℝ := ∑ l, b l ⬝ᵥ ω l

lemma abs_dot_le (b z : Fin k → ℝ) : |b ⬝ᵥ z| ≤ (∑ a, |b a|) * ‖z‖ := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z a) (abs_nonneg _)

lemma LipB.add_linB {K : ℝ} {L : Branch (Fin k → ℝ) r → ℝ} (hL : LipB K L) (b : Fin (r + 1) → Fin k → ℝ) :
    LipB (K + ∑ l, ∑ a, |b l a|) fun ω => L ω + linB b ω := fun ω ω' => by
  have h1 := hL ω ω'
  have hB : ∀ l, ∑ a, |b l a| ≤ ∑ l, ∑ a, |b l a| := fun l =>
    Finset.single_le_sum (f := fun l => ∑ a, |b l a|) (fun l _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (mem_univ l)
  have h2 : linB b ω - linB b ω' ≤ (∑ l, ∑ a, |b l a|) * ∑ i, ‖ω i - ω' i‖ := by
    unfold linB
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← dotProduct_sub]
    refine (le_abs_self _).trans ((abs_dot_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (hB l) (norm_nonneg _)
  dsimp only
  nlinarith

/-- **Cascade Girsanov**, along the recursion. -/
lemma xrec_lin {K : ℝ} (hK : 0 ≤ K) {L : Branch (Fin k → ℝ) r → ℝ} (hL : LipB K L) (b : Fin (r + 1) → Fin k → ℝ) :
    ∀ m ≤ r, ∀ ω, Xrec (gK k) (fun ω => L ω + linB b ω) m ω = Xrec (gK k) (fun ω => L (shL b m ω)) m ω +
      (∑ l : Fin (r + 1), if (l : ℕ) ≤ r - m then b l ⬝ᵥ ω l else 0) +
      ∑ l : Fin (r + 1), if r - m < (l : ℕ) then zt r l * (b l ⬝ᵥ b l) / 2 else 0
  | 0, _, ω => by
      have e1 : (fun ω => L (shL b 0 ω)) = L := funext fun ω => by rw [shL_zero]
      have e2 : (∑ l : Fin (r + 1), if (l : ℕ) ≤ r - 0 then b l ⬝ᵥ ω l else 0) = linB b ω :=
        Finset.sum_congr rfl fun l _ => if_pos (by have := l.2; omega)
      have e3 : (∑ l : Fin (r + 1), if r - 0 < (l : ℕ) then zt r l * (b l ⬝ᵥ b l) / 2 else 0) = 0 :=
        Finset.sum_eq_zero fun l _ => if_neg (by have := l.2; omega)
      rw [e1, e2, e3, add_zero]; rfl
  | m + 1, hm, ω => by
      have ih := xrec_lin hK hL b m (by omega)
      set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ with hi
      set ζ := zt r (r - m) with hζ_def
      have hζ : 0 < ζ := zt_pos (by omega)
      set g : (Fin k → ℝ) → Fin k → ℝ := fun z => z + ζ • b i
      set D := (∑ l : Fin (r + 1), if (l : ℕ) ≤ r - (m + 1) then b l ⬝ᵥ ω l else 0) +
        ∑ l : Fin (r + 1), if r - m < (l : ℕ) then zt r l * (b l ⬝ᵥ b l) / 2 else 0
      have hsplit : ∀ z, (∑ l : Fin (r + 1), if (l : ℕ) ≤ r - m then b l ⬝ᵥ Function.update ω i z l else 0) =
          (∑ l : Fin (r + 1), if (l : ℕ) ≤ r - (m + 1) then b l ⬝ᵥ ω l else 0) + b i ⬝ᵥ z := fun z => by
        rw [show b i ⬝ᵥ z = ∑ l : Fin (r + 1), if l = i then b i ⬝ᵥ z else 0 by simp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l = i
        · subst hl; simp only [Function.update_self, if_true]
          rw [if_pos (by simp [hi]), if_neg (by simp [hi]; omega), zero_add]
        · have hl' : (l : ℕ) ≠ r - m := fun h => hl (Fin.ext h)
          rw [Function.update_of_ne hl, if_neg hl, add_zero]
          by_cases h2 : (l : ℕ) ≤ r - m
          · rw [if_pos h2, if_pos (by omega)]
          · rw [if_neg h2, if_neg (by omega)]
      have hA : ∀ z, Xrec (gK k) (fun ω => L (shL b m ω)) m (Function.update ω i (g z)) =
          Xrec (gK k) (fun ω => L (shL b (m + 1) ω)) m (Function.update ω i z) := fun z => by
        have e1 : (fun ω => L (shL b (m + 1) ω)) = fun ω => L (shL b m (updG i g ω)) :=
          funext fun ω => by rw [shL_succ b hm]
        calc Xrec (gK k) (fun ω => L (shL b m ω)) m (Function.update ω i (g z))
            = Xrec (gK k) (fun ω => L (shL b m ω)) m (updG i g (Function.update ω i z)) := by
              unfold updG; rw [Function.update_idem, Function.update_self]
          _ = Xrec (gK k) (fun ω => L (shL b m (updG i g ω))) m (Function.update ω i z) :=
              (xrec_updG (P := gK k) (fun ω => L (shL b m ω)) i g m (by omega) (by simp [hi]) _).symm
          _ = _ := by rw [e1]
      have hint := ((hL.comp_shL b (m + 1)).xrec hK expMom_gauss m (by omega)).integrable_exp_update hK
        expMom_gauss ζ ω i (r - m)
      have hpos := integral_exp_pos hint
      have hI : ∫ z, exp (ζ * Xrec (gK k) (fun ω => L ω + linB b ω) m (Function.update ω i z)) ∂gK k (r - m) =
          exp (ζ * D) * (exp ((∑ a, (ζ • b i) a ^ 2) / 2) *
            ∫ z, exp (ζ * Xrec (gK k) (fun ω => L (shL b (m + 1) ω)) m (Function.update ω i z)) ∂gK k (r - m)) := by
        have e : ∀ z, exp (ζ * Xrec (gK k) (fun ω => L ω + linB b ω) m (Function.update ω i z)) =
            exp (ζ * D) * (exp ((ζ • b i) ⬝ᵥ z) *
              exp (ζ * Xrec (gK k) (fun ω => L (shL b m ω)) m (Function.update ω i z))) := fun z => by
          rw [ih, hsplit z, ← exp_add, ← exp_add, smul_dotProduct, smul_eq_mul]
          congr 1
          simp only [D]
          ring
        simp only [e]
        rw [integral_const_mul]
        have h2 : ∫ z, exp (ζ * Xrec (gK k) (fun ω => L (shL b m ω)) m (Function.update ω i (z + ζ • b i)))
              ∂gaussV (E := Fin k) 1 =
            ∫ z, exp (ζ * Xrec (gK k) (fun ω => L (shL b (m + 1) ω)) m (Function.update ω i z)) ∂gaussV (E := Fin k) 1 :=
          integral_congr_ae (Eventually.of_forall fun z => by
            show exp (ζ * Xrec (gK k) (fun ω => L (shL b m ω)) m (Function.update ω i (g z))) = _
            rw [hA z])
        have h3 := CubeSM.gauss_shift (ζ • b i)
          fun z => exp (ζ * Xrec (gK k) (fun ω => L (shL b m ω)) m (Function.update ω i z))
        rw [h2] at h3
        exact congrArg (fun t => exp (ζ * D) * t) h3
      show ζ⁻¹ * log (∫ z, exp (ζ * Xrec (gK k) (fun ω => L ω + linB b ω) m (Function.update ω i z)) ∂gK k (r - m)) =
        ζ⁻¹ * log (∫ z, exp (ζ * Xrec (gK k) (fun ω => L (shL b (m + 1) ω)) m (Function.update ω i z)) ∂gK k (r - m)) +
          (∑ l : Fin (r + 1), if (l : ℕ) ≤ r - (m + 1) then b l ⬝ᵥ ω l else 0) +
          ∑ l : Fin (r + 1), if r - (m + 1) < (l : ℕ) then zt r l * (b l ⬝ᵥ b l) / 2 else 0
      rw [hI, Real.log_mul (exp_pos _).ne' (mul_pos (exp_pos _) hpos).ne', Real.log_mul (exp_pos _).ne' hpos.ne',
        Real.log_exp, Real.log_exp]
      have hsq : (∑ a, (ζ • b i) a ^ 2) = ζ ^ 2 * (b i ⬝ᵥ b i) := by
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      have hC : (∑ l : Fin (r + 1), if r - (m + 1) < (l : ℕ) then zt r l * (b l ⬝ᵥ b l) / 2 else 0) =
          (∑ l : Fin (r + 1), if r - m < (l : ℕ) then zt r l * (b l ⬝ᵥ b l) / 2 else 0) + ζ * (b i ⬝ᵥ b i) / 2 := by
        rw [show ζ * (b i ⬝ᵥ b i) / 2 = ∑ l : Fin (r + 1), if l = i then zt r l * (b l ⬝ᵥ b l) / 2 else 0 by
          simp [hζ_def, hi], ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l = i
        · subst hl; rw [if_pos (by simp [hi]; omega), if_neg (by simp [hi]), if_pos rfl, zero_add]
        · have hl' : (l : ℕ) ≠ r - m := fun h => hl (Fin.ext h)
          rw [if_neg hl, add_zero]
          by_cases h2 : r - m < (l : ℕ)
          · rw [if_pos h2, if_pos (by omega)]
          · rw [if_neg h2, if_neg (by omega)]
      rw [hsq, hC]
      field_simp
      ring

lemma integral_coord_gauss (a : Fin k) : ∫ z : Fin k → ℝ, z a ∂gaussV (E := Fin k) 1 = 0 := by
  have h := measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) a
  have h2 := integral_map (μ := gaussV (E := Fin k) 1) h.measurable.aemeasurable (f := fun x : ℝ => x)
    measurable_id.aestronglyMeasurable
  have h4 : (gaussV (E := Fin k) 1).map (Function.eval a) = gaussianReal 0 1 := h.map_eq
  rw [h4, integral_id_gaussianReal] at h2
  exact h2.symm

lemma integrable_coord_gauss (a : Fin k) : Integrable (fun z : Fin k → ℝ => z a) (gaussV (E := Fin k) 1) :=
  ((expMom_gauss (E := Fin k)).norm 0).mono' (measurable_pi_apply a).aestronglyMeasurable (Eventually.of_forall fun z => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm z a)

lemma integral_dot_gauss (b : Fin k → ℝ) : ∫ z : Fin k → ℝ, b ⬝ᵥ z ∂gaussV (E := Fin k) 1 = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun a _ => (integrable_coord_gauss a).const_mul _]
  exact Finset.sum_eq_zero fun a _ => by rw [integral_const_mul, integral_coord_gauss, mul_zero]

/-- **Cascade Girsanov**: `E X₀[L + Σ_l b_l·ω_l] = E X₀[L(ω + ζb)] + Σ_l ζ_l|b_l|²/2`. -/
theorem casc_lin {K : ℝ} (hK : 0 ≤ K) {L : Branch (Fin k → ℝ) r → ℝ} (hL : LipB K L) (b : Fin (r + 1) → Fin k → ℝ) :
    casc (gK k) (fun ω => L ω + linB b ω) =
      casc (gK k) (fun ω => L (shL b r ω)) + ∑ l : Fin (r + 1), zt r l * (b l ⬝ᵥ b l) / 2 := by
  have hP := expMom_gauss (E := Fin k)
  have := brLaw_prob (r := r) hP
  unfold casc
  have e : ∀ ω, Xrec (gK k) (fun ω => L ω + linB b ω) r ω =
      Xrec (gK k) (fun ω => L (shL b r ω)) r ω + b 0 ⬝ᵥ ω 0 + ∑ l : Fin (r + 1), zt r l * (b l ⬝ᵥ b l) / 2 :=
    fun ω => by
      rw [xrec_lin hK hL b r le_rfl ω, Nat.sub_self]
      have h1 : (∑ l : Fin (r + 1), if (l : ℕ) ≤ 0 then b l ⬝ᵥ ω l else 0) = b 0 ⬝ᵥ ω 0 := by
        rw [Fin.sum_univ_succ]; simp
      have h2 : (∑ l : Fin (r + 1), if 0 < (l : ℕ) then zt r l * (b l ⬝ᵥ b l) / 2 else 0) =
          ∑ l : Fin (r + 1), zt r l * (b l ⬝ᵥ b l) / 2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : (l : ℕ) = 0
        · rw [if_neg (by omega), hl]; simp [zt]
        · rw [if_pos (by omega)]
      rw [h1, h2]
  simp only [e]
  have hA := (hL.comp_shL b r).xrec hK hP r le_rfl |>.integrable hP
  have hlin : Integrable (fun ω : Branch (Fin k → ℝ) r => b 0 ⬝ᵥ ω 0) (brLaw (gK k) r) := by
    refine integrable_brLaw_eval hP 0 (f := fun z => b 0 ⬝ᵥ z) ?_
    simp only [dotProduct]
    exact integrable_finsetSum _ fun a _ => (integrable_coord_gauss a).const_mul _
  have hAl : Integrable (fun ω => Xrec (gK k) (fun ω => L (shL b r ω)) r ω + b 0 ⬝ᵥ ω 0) (brLaw (gK k) r) :=
    hA.add hlin
  rw [integral_add hAl (integrable_const _), integral_add hA hlin, integral_const, probReal_univ, one_smul]
  have h0 : ∫ ω : Branch (Fin k → ℝ) r, b 0 ⬝ᵥ ω 0 ∂brLaw (gK k) r = 0 := by
    unfold brLaw
    rw [integral_comp_eval (μ := fun l : Fin (r + 1) => gK k l) (i := 0) (f := fun z => b 0 ⬝ᵥ z)
      (by fun_prop)]
    exact integral_dot_gauss _
  rw [h0, add_zero]

end Gir

/-! ### Level-dependent changes of marks, monotonicity -/

section MapL

variable {M M' : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [NormedAddCommGroup M'] [MeasurableSpace M'] [BorelSpace M'] [SecondCountableTopology M'] {r : ℕ}

lemma comp_updateL (φ : ℕ → M → M') (ω : Branch M r) (i : Fin (r + 1)) (z : M) :
    (fun j : Fin (r + 1) => φ j (Function.update ω i z j)) =
      Function.update (fun j : Fin (r + 1) => φ j (ω j)) i (φ i z) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma xrec_mapL {P : ℕ → Measure M} {P' : ℕ → Measure M'} (hP' : ExpMom P') {φ : ℕ → M → M'}
    (hφ : ∀ l, Measurable (φ l)) (hmap : ∀ l, (P l).map (φ l) = P' l) {K : ℝ} (hK : 0 ≤ K) {L : Branch M' r → ℝ}
    (hL : LipB K L) :
    ∀ m ≤ r, ∀ ω : Branch M r, Xrec P (fun ω => L (fun i => φ i (ω i))) m ω = Xrec P' L m (fun i => φ i (ω i))
  | 0, _, ω => rfl
  | m + 1, hm, ω => by
      have ih := xrec_mapL hP' hφ hmap hK hL m (by omega)
      simp only [Xrec, show gridZ r = zt r from rfl]
      congr 2
      set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      have hc : Continuous fun z' => exp (zt r (r - m) * Xrec P' L m (Function.update (fun j => φ j (ω j)) i z')) :=
        Real.continuous_exp.comp (continuous_const.mul
          ((hL.xrec hK hP' m (by omega)).continuous.comp (continuous_const.update i continuous_id)))
      rw [← hmap (r - m), integral_map (hφ _).aemeasurable hc.aestronglyMeasurable]
      congr 1; funext z
      rw [ih, comp_updateL φ ω i z]

lemma casc_mapL {P : ℕ → Measure M} {P' : ℕ → Measure M'} (hP : ∀ l, IsProbabilityMeasure (P l)) (hP' : ExpMom P')
    {φ : ℕ → M → M'} (hφ : ∀ l, Measurable (φ l)) (hmap : ∀ l, (P l).map (φ l) = P' l) {K : ℝ} (hK : 0 ≤ K)
    {L : Branch M' r → ℝ} (hL : LipB K L) :
    casc P (fun ω => L (fun i => φ i (ω i))) = casc P' L := by
  unfold casc
  simp_rw [xrec_mapL hP' hφ hmap hK hL r le_rfl]
  have : ∀ i : Fin (r + 1), SigmaFinite ((P i).map (φ i)) := fun i => by
    rw [hmap]; have := hP'.prob i; infer_instance
  have hΦ : Measurable fun (ω : Branch M r) (i : Fin (r + 1)) => φ i (ω i) :=
    measurable_pi_iff.2 fun i => (hφ i).comp (measurable_pi_apply i)
  rw [← integral_map hΦ.aemeasurable (hL.xrec hK hP' r le_rfl).continuous.aestronglyMeasurable, brLaw, brLaw,
    Measure.pi_map_pi (μ := fun i : Fin (r + 1) => P i) (f := fun i : Fin (r + 1) => φ i)
      (fun i => (hφ i).aemeasurable)]
  simp only [hmap]

/-- Monotonicity of the recursion up to a constant. -/
lemma xrec_le_add {P : ℕ → Measure M} (hP : ExpMom P) {K : ℝ} (hK : 0 ≤ K) {L L' : Branch M r → ℝ}
    (hL : LipB K L) (hL' : LipB K L') {C : ℝ} (h : ∀ ω, L ω ≤ L' ω + C) :
    ∀ m ≤ r, ∀ ω, Xrec P L m ω ≤ Xrec P L' m ω + C
  | 0, _, ω => h ω
  | m + 1, hm, ω => by
      have ih := xrec_le_add hP hK hL hL' h m (by omega)
      set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      set ζ := gridZ r (r - m)
      have hζ : 0 < ζ := zt_pos (by omega)
      have := hP.prob (r - m)
      have hi := (hL.xrec hK hP m (by omega)).integrable_exp_update hK hP ζ ω i (r - m)
      have hi' := (hL'.xrec hK hP m (by omega)).integrable_exp_update hK hP ζ ω i (r - m)
      have hle : ∫ z, exp (ζ * Xrec P L m (Function.update ω i z)) ∂P (r - m) ≤
          exp (ζ * C) * ∫ z, exp (ζ * Xrec P L' m (Function.update ω i z)) ∂P (r - m) := by
        rw [← integral_const_mul]
        refine integral_mono hi (hi'.const_mul _) fun z => ?_
        dsimp only
        rw [← exp_add]
        exact exp_le_exp.2 (by nlinarith [ih (Function.update ω i z)])
      have hlog := Real.log_le_log (integral_exp_pos hi) hle
      rw [Real.log_mul (exp_pos _).ne' (integral_exp_pos hi').ne', Real.log_exp] at hlog
      show ζ⁻¹ * log _ ≤ ζ⁻¹ * log _ + C
      have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hζ.le)
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hζ.ne', one_mul] at this
      linarith

lemma casc_le_add {P : ℕ → Measure M} (hP : ExpMom P) {K : ℝ} (hK : 0 ≤ K) {L L' : Branch M r → ℝ}
    (hL : LipB K L) (hL' : LipB K L') {C : ℝ} (h : ∀ ω, L ω ≤ L' ω + C) : casc P L ≤ casc P L' + C := by
  have := brLaw_prob (r := r) hP
  unfold casc
  have hX := (hL.xrec hK hP r le_rfl).integrable hP
  have hX' := (hL'.xrec hK hP r le_rfl).integrable hP
  have hX'C : Integrable (fun ω => Xrec P L' r ω + C) (brLaw P r) := hX'.add (integrable_const C)
  have h1 := integral_mono hX hX'C fun ω => xrec_le_add hP hK hL hL' h r le_rfl ω
  rw [integral_add hX' (integrable_const C), integral_const, probReal_univ, one_smul] at h1
  exact h1

lemma LipB.add_const {K : ℝ} {L : Branch M r → ℝ} (hL : LipB K L) (C : ℝ) : LipB K fun ω => L ω + C :=
  fun ω ω' => by have := hL ω ω'; dsimp only; linarith

lemma casc_add_const {P : ℕ → Measure M} (hP : ExpMom P) {K : ℝ} (hK : 0 ≤ K) {L : Branch M r → ℝ}
    (hL : LipB K L) (C : ℝ) : casc P (fun ω => L ω + C) = casc P L + C := by
  have h1 := casc_le_add hP hK (hL.add_const C) hL (C := C) fun ω => le_rfl
  have h2 := casc_le_add hP hK hL (hL.add_const C) (C := -C) fun ω => by linarith
  linarith

end MapL

/-! ### Continuity of `ψ_f` in the field `f` -/

section FieldLip

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V)

include hV in
lemma lfE_Hq_le (f f' : Fin m → ℝ) {r : ℕ} (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) :
    lfE (muM μ) (Hq V f q) ω ≤ lfE (muM μ) (Hq V f' q) ω + ∑ x, |f x - f' x| := by
  simp only [lfE, integral_muM (fun x => (hV.pos x).le)]
  set C := ∑ x, |f x - f' x|
  have hpos : ∀ g : Fin m → ℝ, 0 < ∑ x, μ x * exp (Hq V g q ω x) := fun g => by
    obtain ⟨x₀⟩ : Nonempty (Fin m) := ⟨⟨0, hV.ne⟩⟩
    exact Finset.sum_pos (fun x _ => mul_pos (hV.pos x) (exp_pos _)) ⟨x₀, mem_univ _⟩
  have hle : ∑ x, μ x * exp (Hq V f q ω x) ≤ exp C * ∑ x, μ x * exp (Hq V f' q ω x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : |f x - f' x| ≤ C := Finset.single_le_sum (f := fun x => |f x - f' x|) (fun _ _ => abs_nonneg _)
      (mem_univ x)
    have h2 : Hq V f q ω x ≤ C + Hq V f' q ω x := by
      simp only [Hq]; linarith [le_abs_self (f x - f' x)]
    calc μ x * exp (Hq V f q ω x) ≤ μ x * exp (C + Hq V f' q ω x) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.2 h2) (hV.pos x).le
      _ = exp C * (μ x * exp (Hq V f' q ω x)) := by rw [exp_add]; ring
  have := Real.log_le_log (hpos f) hle
  rw [Real.log_mul (exp_pos _).ne' (hpos f').ne', Real.log_exp] at this
  linarith

include hV hU in
lemma psiStep_field_lip (f f' : Fin m → ℝ) (r : ℕ) (q : ℕ → KM k) :
    |psiStep V μ f r q - psiStep V μ f' r q| ≤ ∑ x, |f x - f' x| := by
  have hK : (0 : ℝ) ≤ Fintype.card (E2 k) * Bc r q q := mul_nonneg (Nat.cast_nonneg _) (Bc_nonneg q q)
  have h1 := casc_le_add (expMom_gauss (E := Fin k)) hK (lfE_Hq_lip hV hU f q) (lfE_Hq_lip hV hU f' q)
    (lfE_Hq_le hV f f' q)
  have h2 := casc_le_add (expMom_gauss (E := Fin k)) hK (lfE_Hq_lip hV hU f' q) (lfE_Hq_lip hV hU f q)
    (lfE_Hq_le hV f' f q)
  have e : ∑ x, |f' x - f x| = ∑ x, |f x - f' x| := Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
  rw [e] at h2
  simp only [psiStep]
  exact abs_le.2 ⟨by linarith, by linarith⟩

include hV hU in
lemma psiF_field_lip (f f' : Fin m → ℝ) {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) :
    |psiF V μ f q - psiF V μ f' q| ≤ ∑ x, |f x - f' x| :=
  le_of_tendsto_of_tendsto' (((hq.psi_tendsto hV hU f).1.sub (hq.psi_tendsto hV hU f').1).abs) tendsto_const_nhds
    fun r => psiStep_field_lip hV hU f f' r _

end FieldLip

/-! ### Matrix algebra -/

lemma symm_dot_swap {A : KM k} (hA : Aᵀ = A) (x y : Fin k → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

lemma psd_transpose {A : KM k} (hA : A.PosSemidef) : Aᵀ = A := by
  have := hA.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma msq_dot_msq {A : KM k} (hA : A.PosSemidef) (x y : Fin k → ℝ) :
    (msq A *ᵥ x) ⬝ᵥ (msq A *ᵥ y) = x ⬝ᵥ (A *ᵥ y) := by
  rw [symm_dot_swap (msq_transpose A), mulVec_mulVec, msq_mul_self hA]

/-- Abel summation: `Σ_{l ≤ n} l (a_l − a_{l−1}) = n a_n − Σ_{l < n} a_l`. -/
lemma abel_sum (a : ℕ → ℝ) : ∀ n : ℕ, ∑ l ∈ range (n + 1), (l : ℝ) * (a l - if l = 0 then 0 else a (l - 1)) =
    n * a n - ∑ l ∈ range n, a l
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, abel_sum a n, Finset.sum_range_succ (f := a)]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      push_cast; ring

/-- `Σ_l ζ_l (a_l − a_{l−1}) = a_r − δ Σ_{l ≤ r} a_l`. -/
lemma zt_abel (r : ℕ) (a : ℕ → ℝ) :
    ∑ l : Fin (r + 1), zt r l * (a l - if (l : ℕ) = 0 then 0 else a ((l : ℕ) - 1)) =
      a r - dl r * ∑ l ∈ range (r + 1), a l := by
  rw [Fin.sum_univ_eq_sum_range (fun l => zt r l * (a l - if l = 0 then 0 else a (l - 1)))]
  simp only [zt, mul_comm _ (dl r), mul_assoc, ← Finset.mul_sum]
  rw [abel_sum a r, Finset.sum_range_succ]
  have : dl r * (r : ℝ) = 1 - dl r := by simp only [dl]; field_simp; ring
  linear_combination (a r) * this

/-! ### Two-point sets at fixed depth -/

section TwoStep

/-- `c = ½(x₊ + x₋)`. -/
def cc (V : Fin 2 → Fin k → ℝ) : Fin k → ℝ := (1 / 2 : ℝ) • (V 1 + V 0)

/-- `d = ½(x₊ − x₋)`. -/
def dd (V : Fin 2 → Fin k → ℝ) : Fin k → ℝ := (1 / 2 : ℝ) • (V 1 - V 0)

/-- The signs `σ(x₋) = −1`, `σ(x₊) = 1`. -/
def sgpm : Fin 2 → ℝ := ![-1, 1]

lemma V_eq (V : Fin 2 → Fin k → ℝ) (x : Fin 2) : V x = cc V + sgpm x • dd V := by
  fin_cases x <;> (funext a; simp [cc, dd, sgpm]; ring)

lemma sgpm_sq (x : Fin 2) : sgpm x * sgpm x = 1 := by fin_cases x <;> simp [sgpm]

/-- The drift `b_l = √2 (q_l − q_{l−1})^{1/2} c` of the common field `√2 w·c`. -/
def bq (V : Fin 2 → Fin k → ℝ) (r : ℕ) (q : ℕ → KM k) : Fin (r + 1) → Fin k → ℝ :=
  fun l => √2 • (msq (q l - prevM q l) *ᵥ cc V)

/-- The scalar tuple `dᵀq_l d`. -/
def qd (V : Fin 2 → Fin k → ℝ) (q : ℕ → KM k) : ℕ → KM 1 := fun l => Matrix.of fun _ _ => dd V ⬝ᵥ (q l *ᵥ dd V)

/-- The Riemann sum `δ Σ_l vᵀ q_l w`. -/
def Rs (r : ℕ) (q : ℕ → KM k) (v w : Fin k → ℝ) : ℝ := dl r * ∑ l ∈ range (r + 1), v ⬝ᵥ (q l *ᵥ w)

/-- The field on `{±1}`: `f + log(2μ) + σh`. -/
def fpm (μ f : Fin 2 → ℝ) (h : ℝ) : Fin 2 → ℝ := fun x => f x + log (2 * μ x) + sgpm x * h

lemma wq_dot {r : ℕ} (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) (v : Fin k → ℝ) :
    wq q ω ⬝ᵥ v = ∑ l : Fin (r + 1), (msq (q l - prevM q l) *ᵥ v) ⬝ᵥ ω l := by
  unfold wq
  rw [sum_dotProduct]
  exact Finset.sum_congr rfl fun l _ => by rw [symm_dot_swap (msq_transpose _), dotProduct_comm]

lemma linB_bq (V : Fin 2 → Fin k → ℝ) {r : ℕ} (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) :
    linB (bq V r q) ω = √2 * (wq q ω ⬝ᵥ cc V) := by
  rw [wq_dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by simp only [bq, smul_dotProduct, smul_eq_mul]

lemma Hq_two (V : Fin 2 → Fin k → ℝ) {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) (f : Fin 2 → ℝ)
    (ω : Branch (Fin k → ℝ) r) (x : Fin 2) :
    Hq V f q ω x = linB (bq V r q) ω - cc V ⬝ᵥ (q r *ᵥ cc V) +
      (sgpm x * (√2 * (wq q ω ⬝ᵥ dd V) - 2 * (cc V ⬝ᵥ (q r *ᵥ dd V))) - dd V ⬝ᵥ (q r *ᵥ dd V) + f x) := by
  have hs := symm_dot_swap (psd_transpose (hq.psd r le_rfl)) (dd V) (cc V)
  rw [dotProduct_comm (q r *ᵥ dd V)] at hs
  have e1 : wq q ω ⬝ᵥ V x = wq q ω ⬝ᵥ cc V + sgpm x * (wq q ω ⬝ᵥ dd V) := by
    rw [V_eq V x, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have e2 : V x ⬝ᵥ (q r *ᵥ V x) = cc V ⬝ᵥ (q r *ᵥ cc V) + 2 * sgpm x * (cc V ⬝ᵥ (q r *ᵥ dd V)) +
      sgpm x * sgpm x * (dd V ⬝ᵥ (q r *ᵥ dd V)) := by
    rw [V_eq V x]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    rw [hs]; ring
  unfold Hq
  rw [e1, e2, linB_bq, sgpm_sq]
  ring

/-- The leaf without the common field. -/
def Ltwo (V : Fin 2 → Fin k → ℝ) (μ f : Fin 2 → ℝ) (r : ℕ) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) : ℝ :=
  log (∑ x, μ x * exp (sgpm x * (√2 * (wq q ω ⬝ᵥ dd V) - 2 * (cc V ⬝ᵥ (q r *ᵥ dd V))) -
    dd V ⬝ᵥ (q r *ᵥ dd V) + f x)) - cc V ⬝ᵥ (q r *ᵥ cc V)

lemma lfE_two {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ) {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q)
    (f : Fin 2 → ℝ) (ω : Branch (Fin k → ℝ) r) :
    lfE (muM μ) (Hq V f q) ω = Ltwo V μ f r q ω + linB (bq V r q) ω := by
  simp only [lfE, integral_muM (fun x => (hV.pos x).le), Hq_two V hq f ω, Ltwo]
  set A := linB (bq V r q) ω - cc V ⬝ᵥ (q r *ᵥ cc V)
  set B : Fin 2 → ℝ := fun x => sgpm x * (√2 * (wq q ω ⬝ᵥ dd V) - 2 * (cc V ⬝ᵥ (q r *ᵥ dd V))) -
    dd V ⬝ᵥ (q r *ᵥ dd V) + f x
  have e : ∑ x, μ x * exp (A + B x) = exp A * ∑ x, μ x * exp (B x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [exp_add]; ring
  have hpos : 0 < ∑ x, μ x * exp (B x) := Finset.sum_pos (fun x _ => mul_pos (hV.pos x) (exp_pos _))
    ⟨0, mem_univ _⟩
  rw [e, Real.log_mul (exp_pos _).ne' hpos.ne', Real.log_exp]
  ring

lemma shL_full {r : ℕ} (b : Fin (r + 1) → Fin k → ℝ) (ω : Branch (Fin k → ℝ) r) :
    shL b r ω = fun l => ω l + zt r l • b l := by
  funext l
  simp only [shL, Nat.sub_self]
  split_ifs with h
  · rfl
  · have : (l : ℕ) = 0 := by omega
    simp [zt, this]

lemma dot_incr (q : ℕ → KM k) (v w : Fin k → ℝ) (l : ℕ) :
    v ⬝ᵥ ((q l - prevM q l) *ᵥ w) = v ⬝ᵥ (q l *ᵥ w) - if l = 0 then 0 else v ⬝ᵥ (q (l - 1) *ᵥ w) := by
  rw [sub_mulVec, dotProduct_sub]
  unfold prevM
  split_ifs <;> simp

lemma sum_zt_incr (r : ℕ) (q : ℕ → KM k) (v w : Fin k → ℝ) :
    ∑ l : Fin (r + 1), zt r l * (v ⬝ᵥ ((q l - prevM q l) *ᵥ w)) = v ⬝ᵥ (q r *ᵥ w) - Rs r q v w := by
  simp only [dot_incr]
  exact zt_abel r fun l => v ⬝ᵥ (q l *ᵥ w)

lemma wq_shL_dot (V : Fin 2 → Fin k → ℝ) {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) (ω : Branch (Fin k → ℝ) r) :
    wq q (shL (bq V r q) r ω) ⬝ᵥ dd V =
      wq q ω ⬝ᵥ dd V + √2 * (cc V ⬝ᵥ (q r *ᵥ dd V) - Rs r q (cc V) (dd V)) := by
  rw [shL_full, wq_dot, wq_dot, ← sum_zt_incr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hD := incr_psd hq (Nat.lt_succ_iff.1 l.2)
  simp only [incr] at hD
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [bq, dotProduct_smul, smul_eq_mul]
  rw [msq_dot_msq hD, dotProduct_comm (dd V), symm_dot_swap (psd_transpose hD)]
  ring

lemma bq_dot (V : Fin 2 → Fin k → ℝ) {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) (l : Fin (r + 1)) :
    bq V r q l ⬝ᵥ bq V r q l = 2 * (cc V ⬝ᵥ ((q l - prevM q l) *ᵥ cc V)) := by
  have hD := incr_psd hq (Nat.lt_succ_iff.1 l.2)
  simp only [incr] at hD
  simp only [bq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [msq_dot_msq hD, ← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma Ltwo_shL (V : Fin 2 → Fin k → ℝ) (μ f : Fin 2 → ℝ) {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q)
    (ω : Branch (Fin k → ℝ) r) :
    Ltwo V μ f r q (shL (bq V r q) r ω) =
      log (∑ x, μ x * exp (sgpm x * (√2 * (wq q ω ⬝ᵥ dd V) + -2 * Rs r q (cc V) (dd V)) -
        dd V ⬝ᵥ (q r *ᵥ dd V) + f x)) - cc V ⬝ᵥ (q r *ᵥ cc V) := by
  unfold Ltwo
  rw [wq_shL_dot V hq]
  congr 3
  funext x
  congr 3
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (sgpm x) * (cc V ⬝ᵥ (q r *ᵥ dd V) - Rs r q (cc V) (dd V)) * this

/-! #### The scalar side -/


lemma finSet_pm : FinSet Vpm mupm where
  ne := by norm_num
  inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | (have := congrFun h 0; norm_num [Vpm] at this)
  pos := fun _ => by norm_num [mupm]
  sum := by simp [mupm]

lemma unitV_pm : UnitV Vpm := fun x => by fin_cases x <;> simp [Vpm, dotProduct]

lemma Vpm_eq (x : Fin 2) : Vpm x = fun _ => sgpm x := by fin_cases x <;> (funext a; simp [Vpm, sgpm])

lemma qd_incr (V : Fin 2 → Fin k → ℝ) (q : ℕ → KM k) (l : ℕ) :
    qd V q l - prevM (qd V q) l = Matrix.of fun _ _ => dd V ⬝ᵥ ((q l - prevM q l) *ᵥ dd V) := by
  ext i j
  rw [dot_incr]
  unfold prevM
  split_ifs <;> simp [qd]

lemma wq_qd (V : Fin 2 → Fin k → ℝ) {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) (ω' : Branch (Fin 1 → ℝ) r) :
    wq (qd V q) ω' 0 = ∑ l : Fin (r + 1), √(dd V ⬝ᵥ ((q l - prevM q l) *ᵥ dd V)) * ω' l 0 := by
  unfold wq
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hD := incr_psd hq (Nat.lt_succ_iff.1 l.2)
  simp only [incr] at hD
  have h0 : 0 ≤ (qd V q l - prevM (qd V q) l) 0 0 := by
    rw [qd_incr]; simpa using hD.dotProduct_mulVec_nonneg (dd V)
  rw [msq_one h0, smul_mulVec, one_mulVec, qd_incr]
  simp

lemma lfE_pm {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ) {r : ℕ} (q : ℕ → KM k) (f : Fin 2 → ℝ)
    (h : ℝ) (ω' : Branch (Fin 1 → ℝ) r) :
    lfE (muM mupm) (Hq Vpm (fpm μ f h) (qd V q)) ω' =
      log (∑ x, μ x * exp (sgpm x * (√2 * wq (qd V q) ω' 0 + h) - dd V ⬝ᵥ (q r *ᵥ dd V) + f x)) := by
  simp only [lfE, integral_muM (fun x => (finSet_pm.pos x).le)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hμ := hV.pos x
  set Q := dd V ⬝ᵥ (q r *ᵥ dd V)
  set w := wq (qd V q) ω' 0
  have e1 : Vpm x ⬝ᵥ (qd V q r *ᵥ Vpm x) = Q := by
    have : Vpm x ⬝ᵥ (qd V q r *ᵥ Vpm x) = sgpm x * sgpm x * Q := by
      simp only [Vpm_eq, qd, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, Q]; ring
    rw [this, sgpm_sq, one_mul]
  have e2 : wq (qd V q) ω' ⬝ᵥ Vpm x = w * sgpm x := by simp [Vpm_eq, dotProduct, w]
  simp only [Hq, e1, e2, fpm, mupm]
  have e3 : √2 * (w * sgpm x) - Q + (f x + log (2 * μ x) + sgpm x * h) =
      log (2 * μ x) + (sgpm x * (√2 * w + h) - Q + f x) := by ring
  rw [e3, exp_add, Real.exp_log (by positivity)]
  ring

/-- A unit vector in the direction of `D^{1/2} d` (or `e`). -/
def uvec (D : KM k) (d e : Fin k → ℝ) : Fin k → ℝ :=
  if d ⬝ᵥ (D *ᵥ d) = 0 then e else (√(d ⬝ᵥ (D *ᵥ d)))⁻¹ • (msq D *ᵥ d)

lemma uvec_unit {D : KM k} (hD : D.PosSemidef) (d : Fin k → ℝ) {e : Fin k → ℝ} (he : e ⬝ᵥ e = 1) :
    uvec D d e ⬝ᵥ uvec D d e = 1 := by
  unfold uvec
  split_ifs with h
  · exact he
  · have h0 : 0 < d ⬝ᵥ (D *ᵥ d) := lt_of_le_of_ne (by simpa using hD.dotProduct_mulVec_nonneg d) (Ne.symm h)
    rw [smul_dotProduct, dotProduct_smul, msq_dot_msq hD, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']

lemma uvec_scale {D : KM k} (hD : D.PosSemidef) (d e : Fin k → ℝ) :
    √(d ⬝ᵥ (D *ᵥ d)) • uvec D d e = msq D *ᵥ d := by
  unfold uvec
  split_ifs with h
  · rw [h, Real.sqrt_zero, zero_smul]
    have : (msq D *ᵥ d) ⬝ᵥ (msq D *ᵥ d) = 0 := by rw [msq_dot_msq hD, h]
    exact (dotProduct_self_eq_zero.1 this).symm
  · have h0 : 0 < d ⬝ᵥ (D *ᵥ d) := lt_of_le_of_ne (by simpa using hD.dotProduct_mulVec_nonneg d) (Ne.symm h)
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h0).ne', one_smul]

lemma gauss_map_unit {u : Fin k → ℝ} (hu : u ⬝ᵥ u = 1) :
    (gaussV (E := Fin k) 1).map (fun z => fun _ : Fin 1 => u ⬝ᵥ z) = gaussV (E := Fin 1) 1 := by
  have hT : (Matrix.of fun (_ : Fin 1) a => u a) * (Matrix.of fun (_ : Fin 1) a => u a)ᵀ = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [Matrix.mul_apply, dotProduct] using hu
  have := gaussV_map_lin _ hT
  convert this using 2
  funext z i
  simp [mulVec, dotProduct]

/-! #### The fixed-depth identity -/

lemma psd_one {a : ℝ} (ha : 0 ≤ a) : (Matrix.of fun (_ _ : Fin 1) => a).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply]
  · simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
    nlinarith [mul_self_nonneg (x 0)]

lemma exists_unit {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ) :
    ∃ e : Fin k → ℝ, e ⬝ᵥ e = 1 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact absurd (hV.inj (Subsingleton.elim (V 0) (V 1))) (by decide)
  · exact ⟨Pi.single ⟨0, hk⟩ 1, by simp [dotProduct, Pi.single_apply]⟩

open Classical in
/-- The unit directions of the scalar reduction. -/
noncomputable def uu (V : Fin 2 → Fin k → ℝ) (q : ℕ → KM k) (e : Fin k → ℝ) (l : ℕ) : Fin k → ℝ :=
  if (q l - prevM q l).PosSemidef then uvec (q l - prevM q l) (dd V) e else e

lemma uu_unit (V : Fin 2 → Fin k → ℝ) (q : ℕ → KM k) {e : Fin k → ℝ} (he : e ⬝ᵥ e = 1) (l : ℕ) :
    uu V q e l ⬝ᵥ uu V q e l = 1 := by
  unfold uu
  split_ifs with h
  · exact uvec_unit h _ he
  · exact he

lemma wq_reduce (V : Fin 2 → Fin k → ℝ) {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) (e : Fin k → ℝ)
    (ω : Branch (Fin k → ℝ) r) :
    wq (qd V q) (fun i => fun _ : Fin 1 => uu V q e i ⬝ᵥ ω i) 0 = wq q ω ⬝ᵥ dd V := by
  rw [wq_qd V hq, wq_dot]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hD := incr_psd hq (Nat.lt_succ_iff.1 l.2)
  simp only [incr] at hD
  have : uu V q e l = uvec (q l - prevM q l) (dd V) e := if_pos hD
  rw [this, ← uvec_scale hD (dd V) e, smul_dotProduct, smul_eq_mul]

lemma gK_map_uu (V : Fin 2 → Fin k → ℝ) (q : ℕ → KM k) {e : Fin k → ℝ} (he : e ⬝ᵥ e = 1) (l : ℕ) :
    (gK k l).map (fun z => fun _ : Fin 1 => uu V q e l ⬝ᵥ z) = gK 1 l :=
  gauss_map_unit (uu_unit V q he l)

lemma Ltwo_lip {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ) (hU : UnitV V) {r : ℕ} {q : ℕ → KM k}
    (hq : MonoT r q) (f : Fin 2 → ℝ) :
    LipB (Fintype.card (E2 k) * Bc r q q + ∑ l, ∑ a, |(-bq V r q) l a|) (Ltwo V μ f r q) := by
  have h := (lfE_Hq_lip hV hU f q).add_linB (-bq V r q)
  intro ω ω'
  have e : ∀ ω, Ltwo V μ f r q ω = lfE (muM μ) (Hq V f q) ω + linB (-bq V r q) ω := fun ω => by
    rw [lfE_two hV hq f ω]
    simp only [linB, Pi.neg_apply, neg_dotProduct, Finset.sum_neg_distrib]
    ring
  rw [e, e]; exact h ω ω'

/-- **Two-point sets at fixed depth**: the value is that of `{±1}` with the scalar path `dᵀq d`, a field shifted by
`−2δΣ cᵀq_l d` and `+δΣ cᵀq_l c`. -/
theorem psiStep_two {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ) (hU : UnitV V) {r : ℕ}
    {q : ℕ → KM k} (hq : MonoT r q) (f : Fin 2 → ℝ) :
    psiStep V μ f r q = psiStep Vpm mupm (fpm μ f (-2 * Rs r q (cc V) (dd V))) r (qd V q) +
      Rs r q (cc V) (cc V) := by
  obtain ⟨e, he⟩ := exists_unit hV
  set h := -2 * Rs r q (cc V) (dd V)
  set Qcc := cc V ⬝ᵥ (q r *ᵥ cc V)
  set S : Branch (Fin 1 → ℝ) r → ℝ := lfE (muM mupm) (Hq Vpm (fpm μ f h) (qd V q))
  have hK0 : (0 : ℝ) ≤ Fintype.card (E2 k) * Bc r q q + ∑ l, ∑ a, |(-bq V r q) l a| :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Bc_nonneg q q))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hS := lfE_Hq_lip (r := r) finSet_pm unitV_pm (fpm μ f h) (qd V q)
  have hK1 : (0 : ℝ) ≤ Fintype.card (E2 1) * Bc r (qd V q) (qd V q) :=
    mul_nonneg (Nat.cast_nonneg _) (Bc_nonneg _ _)
  -- the leaf
  have e1 : lfE (muM μ) (Hq V f q) = fun ω => Ltwo V μ f r q ω + linB (bq V r q) ω :=
    funext fun ω => lfE_two hV hq f ω
  -- the shifted leaf
  have e2 : (fun ω => Ltwo V μ f r q (shL (bq V r q) r ω)) =
      fun ω => (fun ω' => S ω' + -Qcc) (fun i => fun _ : Fin 1 => uu V q e i ⬝ᵥ ω i) := by
    funext ω
    rw [Ltwo_shL V μ f hq ω]
    simp only [S, lfE_pm hV q f h, wq_reduce V hq e ω]
    simp only [h, Qcc]
    rw [sub_eq_add_neg, add_comm]
  have hmap := casc_mapL (P := gK k) (P' := gK 1) (fun _ => by infer_instance) (expMom_gauss (E := Fin 1))
    (φ := fun l z => fun _ : Fin 1 => uu V q e l ⬝ᵥ z) (fun l => by fun_prop) (gK_map_uu V q he) hK1
    (hS.add_const (-Qcc))
  have hsum : ∑ l : Fin (r + 1), zt r l * (bq V r q l ⬝ᵥ bq V r q l) / 2 = Qcc - Rs r q (cc V) (cc V) := by
    rw [← sum_zt_incr]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [bq_dot V hq]; ring
  unfold psiStep
  rw [e1, casc_lin hK0 (Ltwo_lip hV hU hq f), e2, hmap, casc_add_const (expMom_gauss (E := Fin 1)) hK1 hS, hsum]
  ring

/-! #### Riemann sums of bilinear forms -/

/-- `ℓ¹` norm. -/
def l1 (v : Fin k → ℝ) : ℝ := ∑ i, |v i|

lemma l1_nonneg (v : Fin k → ℝ) : 0 ≤ l1 v := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma diag_le_tr {A : KM k} (hA : A.PosSemidef) (i : Fin k) : A i i ≤ trK A :=
  Finset.single_le_sum (f := fun j => A j j) (fun j _ => psd_diag_nonneg hA j) (mem_univ i)

lemma bil_le {A : KM k} (hA : A.PosSemidef) (v w : Fin k → ℝ) : |v ⬝ᵥ (A *ᵥ w)| ≤ l1 v * l1 w * trK A := by
  have hent : ∀ i j, |A i j| ≤ trK A := fun i j =>
    (psd_abs_le hA i j).trans (by linarith [diag_le_tr hA i, diag_le_tr hA j])
  calc |v ⬝ᵥ (A *ᵥ w)| = |∑ i, ∑ j, v i * A i j * w j| := by
        simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, ∑ j, |v i * A i j * w j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |v i| * |w j| * trK A := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_mul]
        have := hent i j
        have h1 := abs_nonneg (v i)
        have h2 := abs_nonneg (w j)
        calc |v i| * |A i j| * |w j| = (|v i| * |w j|) * |A i j| := by ring
          _ ≤ (|v i| * |w j|) * trK A := mul_le_mul_of_nonneg_left this (mul_nonneg h1 h2)
    _ = l1 v * l1 w * trK A := by
        rw [l1, l1, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

lemma WPath.bil_intg {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) (v w : Fin k → ℝ) :
    IntervalIntegrable (fun s => v ⬝ᵥ (q s *ᵥ w)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one]
  have hm : AEMeasurable (fun s => v ⬝ᵥ (q s *ᵥ w)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    simp only [dotProduct, mulVec]
    refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
    refine (Finset.aemeasurable_fun_sum _ fun j _ => ?_).const_mul _
    exact (hq.entry_aemeas i j).mul_const _
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
  refine Integrable.of_bound hm.aestronglyMeasurable (l1 v * l1 w * T)
    ((ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall fun s hs => ?_))
  rw [Real.norm_eq_abs]
  exact (bil_le (hq.psd s hs) v w).trans
    (mul_le_mul_of_nonneg_left (hq.tr s hs) (mul_nonneg (l1_nonneg v) (l1_nonneg w)))

lemma Rs_eq_integral (r : ℕ) (a : ℕ → KM k) (v w : Fin k → ℝ) :
    Rs r a v w = ∫ s in (0 : ℝ)..1, v ⬝ᵥ (stp r a s *ᵥ w) := by
  rw [Rs, ← integral_floor (fun l => v ⬝ᵥ (a l *ᵥ w)) r]
  rfl

lemma WPath.riemann {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) (v w : Fin k → ℝ) (r : ℕ) :
    |Rs r (smp r q) v w - ∫ s in (0 : ℝ)..1, v ⬝ᵥ (q s *ᵥ w)| ≤ l1 v * l1 w * (T - trK (q 0)) * dl r := by
  rw [Rs_eq_integral, ← intervalIntegral.integral_sub (by
    have := ii_floor (fun l => v ⬝ᵥ (smp r q l *ᵥ w)) r; exact this) (hq.bil_intg v w)]
  have hC := mul_nonneg (l1_nonneg v) (l1_nonneg w)
  have hG := (ii_floor (gR q T r) r).const_mul (l1 v * l1 w)
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine (integral_le_of_Ioo (fun s => abs_nonneg _) hG fun s hs => ?_).trans_eq ?_
  · have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    obtain ⟨a1, a2, -⟩ := floor_cell (R := r) hs'
    have hD := hq.mono _ (zt_mem a1) s hs' a2
    have e : v ⬝ᵥ (GaussianComparison.Cascade.stp r (smp r q) s *ᵥ w) - v ⬝ᵥ (q s *ᵥ w) =
        -(v ⬝ᵥ ((q s - q (zt r ⌊s * (r + 1)⌋₊)) *ᵥ w)) := by
      rw [sub_mulVec, dotProduct_sub]; simp only [GaussianComparison.Cascade.stp, smp]; ring
    rw [e, abs_neg]
    refine (bil_le hD v w).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := hq.cell r hs'
    simpa [GaussianComparison.Cascade.stp, smp] using this
  · rw [intervalIntegral.integral_const_mul, integral_floor, hq.sum_gR]
    ring

lemma WPath.riemann_tendsto {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) (v w : Fin k → ℝ) :
    Tendsto (fun r => Rs r (smp r q) v w) atTop (𝓝 (∫ s in (0 : ℝ)..1, v ⬝ᵥ (q s *ᵥ w))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun r => norm_nonneg _) (fun r => (hq.riemann v w r).trans_eq' (Real.norm_eq_abs _)) ?_
  simpa using dl_tendsto.const_mul (l1 v * l1 w * (T - trK (q 0)))

/-! #### The limit -/

/-- The scalar path `dᵀq(s)d`. -/
def qdP (V : Fin 2 → Fin k → ℝ) (q : ℝ → KM k) (s : ℝ) : KM 1 := Matrix.of fun _ _ => dd V ⬝ᵥ (q s *ᵥ dd V)

lemma qd_smp (V : Fin 2 → Fin k → ℝ) (r : ℕ) (q : ℝ → KM k) : qd V (smp r q) = smp r (qdP V q) := rfl

lemma of_sub_of (a b : ℝ) :
    ((Matrix.of fun (_ _ : Fin 1) => a) - Matrix.of fun (_ _ : Fin 1) => b : KM 1) =
      Matrix.of fun (_ _ : Fin 1) => a - b := by
  ext i j; simp

lemma qdP_mem (V : Fin 2 → Fin k → ℝ) {q : ℝ → KM k} (hq : q ∈ QP k) : qdP V q ∈ QP 1 := by
  obtain ⟨h1, h2, h3, M, hM⟩ := hq
  have hnn : ∀ {A : KM k}, A.PosSemidef → 0 ≤ dd V ⬝ᵥ (A *ᵥ dd V) := fun {A} hA => by
    simpa using hA.dotProduct_mulVec_nonneg (dd V)
  refine ⟨fun s hs => psd_one (hnn (h1 s hs)), fun s hs t ht hst => ?_, fun s hs => ?_, M * (dd V ⬝ᵥ dd V),
    fun s hs => ?_⟩
  · have := hnn (h2 s hs t ht hst)
    rw [sub_mulVec, dotProduct_sub] at this
    simp only [qdP]; rw [of_sub_of]; exact psd_one this
  · have hΦ : Continuous fun A : KM k => (Matrix.of fun (_ _ : Fin 1) => dd V ⬝ᵥ (A *ᵥ dd V) : KM 1) :=
      continuous_pi fun _ => continuous_pi fun _ =>
        continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact hΦ.continuousAt.comp_continuousWithinAt (h3 s hs)
  · have := hnn (hM s hs)
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at this
    have e : (M * (dd V ⬝ᵥ dd V)) • (1 : KM 1) - qdP V q s =
        Matrix.of fun _ _ => M * (dd V ⬝ᵥ dd V) - dd V ⬝ᵥ (q s *ᵥ dd V) := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [qdP]
    rw [e]; exact psd_one this

lemma fpm_dist (μ f : Fin 2 → ℝ) (h h' : ℝ) : ∑ x, |fpm μ f h x - fpm μ f h' x| = 2 * |h - h'| := by
  have e : ∀ x, fpm μ f h x - fpm μ f h' x = sgpm x * (h - h') := fun x => by simp only [fpm]; ring
  simp only [e, abs_mul, Fin.sum_univ_two, sgpm]
  norm_num; ring

/-- The bilinear integral `∫₀¹ vᵀq(s)w ds`. -/
def Ib (q : ℝ → KM k) (v w : Fin k → ℝ) : ℝ := ∫ s in (0 : ℝ)..1, v ⬝ᵥ (q s *ᵥ w)

/-- **Two-point sets**, the value: `ψ_f(q) = ψ^{±}_{f'}(dᵀqd) + ∫cᵀqc` with `f' = f + log 2μ − 2σ∫cᵀqd`. -/
theorem psiF_two {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ) (hU : UnitV V) {q : ℝ → KM k}
    (hq : q ∈ QP k) (f : Fin 2 → ℝ) :
    psiF V μ f q = psiF Vpm mupm (fpm μ f (-2 * Ib q (cc V) (dd V))) (qdP V q) + Ib q (cc V) (cc V) := by
  obtain ⟨T, hT⟩ := QP.wpath hq
  obtain ⟨T', hT'⟩ := QP.wpath (qdP_mem V hq)
  set h := -2 * Ib q (cc V) (dd V)
  have hA := (hT.psi_tendsto hV hU f).1
  have hB := (hT'.psi_tendsto finSet_pm unitV_pm (fpm μ f h)).1
  have hR := hT.riemann_tendsto (cc V) (cc V)
  have hh : Tendsto (fun r => -2 * Rs r (smp r q) (cc V) (dd V)) atTop (𝓝 h) :=
    (hT.riemann_tendsto (cc V) (dd V)).const_mul (-2)
  have hD : Tendsto (fun r => psiStep Vpm mupm (fpm μ f (-2 * Rs r (smp r q) (cc V) (dd V))) r (smp r (qdP V q)) -
      psiStep Vpm mupm (fpm μ f h) r (smp r (qdP V q))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun r => 2 * |(-2 * Rs r (smp r q) (cc V) (dd V)) - h|)
      (fun r => norm_nonneg _) (fun r => ?_) ?_
    · rw [sub_zero, Real.norm_eq_abs, ← fpm_dist μ f]
      exact psiStep_field_lip finSet_pm unitV_pm _ _ r _
    · have := ((hh.sub_const h).abs).const_mul 2
      simpa using this
  have hsum := (hD.add hB).add hR
  rw [zero_add] at hsum
  refine tendsto_nhds_unique hA (hsum.congr fun r => ?_)
  rw [psiStep_two hV hU (hT.monoT r) f, qd_smp]
  ring

lemma numean_eq {ν : Fin 2 → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin 2)) : numean (ν 1 - ν 0) = ν := by
  have h := hν.2
  rw [Fin.sum_univ_two] at h
  funext x; fin_cases x <;> simp [numean] <;> linarith

lemma sum_sgpm {ν : Fin 2 → ℝ} : ∑ x, ν x * sgpm x = ν 1 - ν 0 := by
  simp [Fin.sum_univ_two, sgpm]; ring

/-- The pointwise form of the two-point identity. -/
lemma val_two {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ) (hU : UnitV V) {ν : Fin 2 → ℝ}
    (hν : ν ∈ stdSimplex ℝ (Fin 2)) {q : ℝ → KM k} (hq : q ∈ QP k) (f : Fin 2 → ℝ) :
    psiF V μ f q + ∑ x, ν x * f x =
      psiF Vpm mupm (fpm μ f (-2 * Ib q (cc V) (dd V))) (qdP V q) +
        ∑ x, numean (ν 1 - ν 0) x * fpm μ f (-2 * Ib q (cc V) (dd V)) x +
        (Ib q (cc V) (cc V) + 2 * (ν 1 - ν 0) * Ib q (cc V) (dd V) - ∑ x, ν x * log (2 * μ x)) := by
  rw [psiF_two hV hU hq f, numean_eq hν]
  have e : ∑ x, ν x * fpm μ f (-2 * Ib q (cc V) (dd V)) x =
      ∑ x, ν x * f x + ∑ x, ν x * log (2 * μ x) + (-2 * Ib q (cc V) (dd V)) * ∑ x, ν x * sgpm x := by
    simp only [fpm, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, sum_sgpm]
  ring

lemma fpm_surj (μ f' : Fin 2 → ℝ) (h : ℝ) :
    fpm μ (fun x => f' x - log (2 * μ x) - sgpm x * h) h = f' := by
  funext x; simp only [fpm]; ring

/-- The two-point identity with the bilinear integrals named. -/
theorem gnu_two {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ) (hU : UnitV V) {ν : Fin 2 → ℝ}
    (hν : ν ∈ stdSimplex ℝ (Fin 2)) {q : ℝ → KM k} (hq : q ∈ QP k) :
    gnu V μ ν q = gnu Vpm mupm (numean (ν 1 - ν 0)) (qdP V q) +
      (Ib q (cc V) (cc V) + 2 * (ν 1 - ν 0) * Ib q (cc V) (dd V) - ∑ x, ν x * log (2 * μ x)) := by
  have hν' : numean (ν 1 - ν 0) ∈ stdSimplex ℝ (Fin 2) := by rw [numean_eq hν]; exact hν
  set K := Ib q (cc V) (cc V) + 2 * (ν 1 - ν 0) * Ib q (cc V) (dd V) - ∑ x, ν x * log (2 * μ x)
  set h := -2 * Ib q (cc V) (dd V)
  refine le_antisymm (gnu_le fun f => ?_) ?_
  · rw [val_two hV hU hν hq f]
    linarith [le_gnu finSet_pm unitV_pm hν' (qdP_mem V hq) (fpm μ f h)]
  · have : gnu Vpm mupm (numean (ν 1 - ν 0)) (qdP V q) ≤ gnu V μ ν q - K := gnu_le fun f' => by
      have h1 := val_two hV hU hν hq (fun x => f' x - log (2 * μ x) - sgpm x * h)
      rw [fpm_surj] at h1
      linarith [le_gnu hV hU hν hq (fun x => f' x - log (2 * μ x) - sgpm x * h)]
    linarith

/-- **`lem:twopoint_k`** (two-point sets), the formula: with `c = ½(x₊+x₋)`, `d = ½(x₊−x₋)`, `m = ν_{x₊} − ν_{x₋}`,
`g_ν(q) = g_m(dᵀqd) + ∫₀¹(cᵀqc + 2m cᵀqd) ds − Σ_x ν_x log(2μ(x))`. Here `x₋ = V 0`, `x₊ = V 1`. (Moved here from
`Product.lean`.) -/
theorem lem_twopoint_k {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ) (hU : UnitV V) {ν : Fin 2 → ℝ}
    (hν : ν ∈ stdSimplex ℝ (Fin 2)) {q : ℝ → KM k} (hq : q ∈ QP k) :
    let c : Fin k → ℝ := (1 / 2 : ℝ) • (V 1 + V 0)
    let d : Fin k → ℝ := (1 / 2 : ℝ) • (V 1 - V 0)
    gnu V μ ν q = gnu Vpm mupm (numean (ν 1 - ν 0)) (fun s => Matrix.of fun _ _ => d ⬝ᵥ (q s *ᵥ d)) +
      (∫ s in (0 : ℝ)..1, (c ⬝ᵥ (q s *ᵥ c) + 2 * (ν 1 - ν 0) * (c ⬝ᵥ (q s *ᵥ d)))) -
      ∑ x, ν x * log (2 * μ x) := by
  intro c d
  obtain ⟨T, hT⟩ := QP.wpath hq
  have hint : (∫ s in (0 : ℝ)..1, (c ⬝ᵥ (q s *ᵥ c) + 2 * (ν 1 - ν 0) * (c ⬝ᵥ (q s *ᵥ d)))) =
      Ib q (cc V) (cc V) + 2 * (ν 1 - ν 0) * Ib q (cc V) (dd V) := by
    rw [intervalIntegral.integral_add (hT.bil_intg _ _) ((hT.bil_intg _ _).const_mul _),
      intervalIntegral.integral_const_mul]
    rfl
  show gnu V μ ν q = gnu Vpm mupm (numean (ν 1 - ν 0)) (qdP V q) + _ - _
  rw [hint, gnu_two hV hU hν hq]
  ring

/-! #### Convexity -/

lemma convex_QP : Convex ℝ (QP k) := by
  intro q hq q' hq' a b ha hb hab
  obtain ⟨p1, m1, c1, M1, hM1⟩ := hq
  obtain ⟨p2, m2, c2, M2, hM2⟩ := hq'
  have hsm : ∀ {A B : KM k} {x y : ℝ}, A.PosSemidef → B.PosSemidef → 0 ≤ x → 0 ≤ y → (x • A + y • B).PosSemidef :=
    fun hA hB hx hy => (hA.smul hx).add (hB.smul hy)
  refine ⟨fun s hs => hsm (p1 s hs) (p2 s hs) ha hb, fun s hs t ht hst => ?_, fun s hs => ?_, a * M1 + b * M2,
    fun s hs => ?_⟩
  · have e : (a • q + b • q') t - (a • q + b • q') s = a • (q t - q s) + b • (q' t - q' s) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_sub]; abel
    rw [e]; exact hsm (m1 s hs t ht hst) (m2 s hs t ht hst) ha hb
  · exact ((c1 s hs).const_smul a).add ((c2 s hs).const_smul b)
  · have e : (a * M1 + b * M2) • (1 : KM k) - (a • q + b • q') s = a • (M1 • 1 - q s) + b • (M2 • 1 - q' s) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_sub, add_smul, mul_smul]; abel
    rw [e]; exact hsm (hM1 s hs) (hM2 s hs) ha hb

lemma qdP_comb (V : Fin 2 → Fin k → ℝ) (q q' : ℝ → KM k) (a b : ℝ) :
    qdP V (a • q + b • q') = a • qdP V q + b • qdP V q' := by
  funext s; ext i j
  simp [qdP, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]

lemma Ib_comb {q q' : ℝ → KM k} {T T' : ℝ} (hq : WPath q T) (hq' : WPath q' T') (a b : ℝ) (v w : Fin k → ℝ) :
    Ib (a • q + b • q') v w = a * Ib q v w + b * Ib q' v w := by
  unfold Ib
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hq.bil_intg v w).const_mul a) ((hq'.bil_intg v w).const_mul b)]
  congr 1; funext s
  simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]

end TwoStep

-- The convexity consequence is in TwoPointConvex, after the Ising proof.
end GaussianComparison.Cascade
