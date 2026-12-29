/-
Paper V, tools for `app:cavity`: exponents that are linear in the marks of the cascade.

* `dt`: the inner product of finitely supported coefficient vectors.
* `lift γ φ`: the coefficients `φ_l`, `l ≤ r`, placed at the ancestors of the leaf `γ`; `dot_lift` gives the covariances.
* `toF`: coefficients on a finite index set.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavTwo
import GaussianComparison.Cascade.Genuine
import GaussianComparison.Cascade.FunctionalsB
import GaussianComparison.Cascade.ContactC
import GaussianComparison.Cascade.NoSyncCor

open Finset Real MeasureTheory Matrix
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {r : ℕ}

/-! ### The inner product of coefficient vectors -/

section Dot

variable {I : Type}

/-- The inner product. -/
def dt (f g : I →₀ ℝ) : ℝ := lc f g

lemma dt_comm (f g : I →₀ ℝ) : dt f g = dt g f := lc_comm _ _
lemma dt_add_right (f g g' : I →₀ ℝ) : dt f (g + g') = dt f g + dt f g' := map_add _ _ _
lemma dt_smul_right (f g : I →₀ ℝ) (t : ℝ) : dt f (t • g) = t * dt f g := map_smul _ _ _
lemma dt_sum_right {ι : Type*} (s : Finset ι) (f : I →₀ ℝ) (g : ι → I →₀ ℝ) : dt f (∑ i ∈ s, g i) = ∑ i ∈ s, dt f (g i) :=
  map_sum _ _ _
lemma dt_add_left (f f' g : I →₀ ℝ) : dt (f + f') g = dt f g + dt f' g := by
  rw [dt_comm, dt_add_right, dt_comm g, dt_comm g]
lemma dt_smul_left (f g : I →₀ ℝ) (t : ℝ) : dt (t • f) g = t * dt f g := by rw [dt_comm, dt_smul_right, dt_comm]
lemma dt_sum_left {ι : Type*} (s : Finset ι) (f : ι → I →₀ ℝ) (g : I →₀ ℝ) : dt (∑ i ∈ s, f i) g = ∑ i ∈ s, dt (f i) g := by
  rw [dt_comm, dt_sum_right]; exact Finset.sum_congr rfl fun i _ => dt_comm _ _

end Dot

/-! ### Coefficients along a branch -/

section Lift

variable {I : Type}

/-- `Σ_l ⟨φ_l, ω_l⟩`. -/
def bEv (ω : Branch (I → ℝ) r) (φ : ℕ → I →₀ ℝ) : ℝ := ∑ l : Fin (r + 1), lc (ω l) (φ l)

/-- The coefficients `φ_l` at the ancestors of `γ`. -/
def lift (γ : Leaf r) (φ : ℕ → I →₀ ℝ) : (List ℕ × I) →₀ ℝ := ∑ l : Fin (r + 1), (φ l).mapDomain fun i => (anc γ l, i)

lemma lc_lift (ξ : List ℕ × I → ℝ) (γ : Leaf r) (φ : ℕ → I →₀ ℝ) :
    lc ξ (lift γ φ) = bEv (br (fun u i => ξ (u, i)) γ) φ := by
  unfold lift bEv
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [lc_mapDomain]; rfl

lemma lift_apply (γ : Leaf r) (φ : ℕ → I →₀ ℝ) (u : List ℕ) (i : I) :
    lift γ φ (u, i) = ∑ l : Fin (r + 1), if anc γ l = u then φ l i else 0 := by
  unfold lift
  rw [Finset.sum_apply']
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply_of_injective (fun a b h => (Prod.mk.inj h).2) _ _
  · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨j, hj⟩; exact h (Prod.mk.inj hj).1

lemma dot_lift (γ γ' : Leaf r) (φ φ' : ℕ → I →₀ ℝ) :
    lc (lift γ φ) (lift γ' φ') = ∑ l ∈ range (r + 1), if l ≤ meet γ γ' then lc (φ l) (φ' l) else 0 := by
  rw [lc_lift, bEv, Finset.sum_range fun l => if l ≤ meet γ γ' then lc (φ l) (φ' l) else 0]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.1 l.2
  have e : (br (fun u i => lift γ φ (u, i)) γ' l : I → ℝ) = fun i => if (l : ℕ) ≤ meet γ γ' then φ l i else 0 := by
    funext i
    simp only [br, lift_apply]
    rw [Finset.sum_eq_single l]
    · simp only [le_meet_iff hl]
    · intro l' _ hne
      rw [if_neg]
      intro h
      have := congrArg List.length h
      rw [anc_length γ (Nat.lt_succ_iff.1 l'.2), anc_length γ' hl] at this
      exact hne (Fin.ext this)
    · simp
  rw [e]
  split_ifs with h
  · rfl
  · simp [lc_def, Finsupp.sum]

lemma bEv_add (ω : Branch (I → ℝ) r) (φ φ' : ℕ → I →₀ ℝ) : bEv ω (fun l => φ l + φ' l) = bEv ω φ + bEv ω φ' := by
  simp only [bEv, map_add, Finset.sum_add_distrib]

lemma bEv_smul (ω : Branch (I → ℝ) r) (t : ℝ) (φ : ℕ → I →₀ ℝ) : bEv ω (fun l => t • φ l) = t * bEv ω φ := by
  simp only [bEv, map_smul, smul_eq_mul, Finset.mul_sum]

lemma bEv_sum {ι : Type*} (s : Finset ι) (ω : Branch (I → ℝ) r) (φ : ι → ℕ → I →₀ ℝ) :
    bEv ω (fun l => ∑ i ∈ s, φ i l) = ∑ i ∈ s, bEv ω (φ i) := by
  simp only [bEv, map_sum]; exact Finset.sum_comm

end Lift

/-! ### Finite index sets -/

section Fin

variable {I : Type} [Fintype I]

/-- Coefficients on a finite index set. -/
def toF (f : I → ℝ) : I →₀ ℝ := Finsupp.equivFunOnFinite.symm f

@[simp] lemma toF_apply (f : I → ℝ) (i : I) : toF f i = f i := rfl

lemma lc_toF (ξ f : I → ℝ) : lc ξ (toF f) = ∑ i, ξ i * f i := by
  rw [lc_def, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun i _ => by rw [toF_apply]; first | rfl | ring

lemma bEv_toF (ω : Branch (I → ℝ) r) (φ : ℕ → I → ℝ) : bEv ω (fun l => toF (φ l)) = ∑ l : Fin (r + 1), ∑ i, ω l i * φ l i := by
  simp only [bEv, lc_toF]

lemma dot_lift_toF (γ γ' : Leaf r) (φ φ' : ℕ → I → ℝ) :
    lc (lift γ fun l => toF (φ l)) (lift γ' fun l => toF (φ' l)) =
      ∑ l ∈ range (r + 1), if l ≤ meet γ γ' then ∑ i, φ l i * φ' l i else 0 := by
  rw [dot_lift]
  exact Finset.sum_congr rfl fun l _ => by rw [lc_toF]; simp only [toF_apply]

end Fin

/-! ### Increments -/

/-- The increments of `1 + lδ`. -/
def inc (r l : ℕ) : ℝ := if l = 0 then 1 else dl r

lemma inc_nonneg (r l : ℕ) : 0 ≤ inc r l := by unfold inc; split_ifs; exacts [zero_le_one, (dl_pos r).le]

lemma sum_inc (r : ℕ) {J : ℕ} (hJ : J ≤ r) : ∑ l ∈ range (r + 1), (if l ≤ J then inc r l else 0) = 1 + J * dl r := by
  rw [← Finset.sum_filter]
  have : (range (r + 1)).filter (· ≤ J) = range (J + 1) := by ext; simp; omega
  rw [this, Finset.sum_range_succ']
  simp [inc, add_comm]

lemma sum_Jinc (r b : ℕ) {J : ℕ} (hJ : J ≤ r) :
    ∑ l ∈ range (r + 1), (if l ≤ J then Jinc r b l else 0) = (((J : ℝ) + 1) * dl r) ^ b := by
  rw [← Finset.sum_filter]
  have : (range (r + 1)).filter (· ≤ J) = range (J + 1) := by ext; simp; omega
  rw [this, Finset.sum_range_succ']
  set F : ℕ → ℝ := fun l => (((l : ℝ) + 1) * dl r) ^ b with hF
  have h2 : ∀ l : ℕ, Jinc r b (l + 1) = F (l + 1) - F l := fun l => by
    simp only [Jinc, Nat.succ_ne_zero, ite_false, hF, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_range_sub]
  simp [Jinc, hF]

end GaussianComparison.Cascade.Cav
